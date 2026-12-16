/- Tightness with actual signed group placements and a verified CCZ
decoder at every accepted chart. Equal potential keys alone never allow a
branch to continue in a different chart. -/
import SevenFirstAudit
import SevenSliceAudit

namespace SevenPlaced
open SevenFlags SevenFlagData SevenFlagAudit SevenGame SevenAchieve SevenFirst
open SevenPaths SevenFirstAudit SevenSlices SevenSliceAudit

inductive Path (x y : ℂ) : Labels → ℕ → ℝ → Prop where
  | fail (h : Labels) (k : ℕ) : Path x y h k 0
  | pay {g h p} : g ∈ groups → aligns p g h = true → Solves g →
      Path x y h (key (tokens g) full 0) ((gram g).q x y)
  | fork {g h p u v a b} : g ∈ groups → v ∈ levels → u ∈ parents v →
      aligns p (part g u 0) h = true →
      Path x y (part g v 0) (key (tokens g) v 0) a →
      Path x y (part g v (v ^^^ u)) (key (tokens g) v (v ^^^ u)) b →
      Path x y h (key (tokens g) u 0) (a+b)
  | mix {h k a b t} : 0 ≤ t → t ≤ 1 → Path x y h k a → Path x y h k b →
      Path x y h k (t*a+(1-t)*b)

theorem forget {x y : ℂ} {h k r} (f : Path x y h k r) : R x y k r := by
  induction f with
  | fail => exact .abandon _
  | pay hg => exact .win hg
  | fork hg hv hu _ _ _ a b => exact .fork hg hv hu a b
  | mix a b _ _ u v => exact .mix a b u v

theorem follow {p : Plan} {h : Labels} {k : ℕ} (hp : Placed p h) (hv : verify p k = true)
    (x y : ℂ) : Path x y h k ((bound k).q x y) := by
  induction hp generalizing k with
  | skip g =>
    simp only [verify,decide_eq_true_eq] at hv
    rw [hv]
    simpa [M.q,M.scalar] using (Path.fail (x := x) (y := y) g k)
  | leaf i p g e =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
    obtain ⟨hi,rfl⟩ := hv
    have a := List.all_eq_true.mp all_valid _ (at_mem i hi)
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at a
    unfold bound
    rw [← a.1.1.2]
    exact .pay (at_mem i hi) e (all_groups _ (at_mem i hi))
  | @fork i u v a b g p e _ _ ha hb =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] at hv
    obtain ⟨⟨⟨⟨⟨⟨hi,hv⟩,hu⟩,rfl⟩,r⟩,l⟩,t⟩ := hv
    rw [← r,plus_q]
    exact .fork (at_mem i hi) hv hu e (ha l) (hb t)

inductive Batch (x y : ℂ) : List Labels → List ℕ → ℝ → Prop where
  | nil : Batch x y [] [] 0
  | cons {h hs k ks a b} : Path x y h k a → Batch x y hs ks b →
      Batch x y (h::hs) (k::ks) (a+b)

theorem forget_batch {x y : ℂ} {hs ks a} (v : Batch x y hs ks a) :
    SevenFlags.Fixed groups x y ks a := by
  induction v with
  | nil => exact .nil
  | cons p _ ih => exact .cons (forget p) ih

theorem follow_all {ps : List Plan} {hs : List Labels} {ks : List ℕ}
    (hp : List.Forall₂ Placed ps hs) (v : verifyAll ps ks = true) (x y : ℂ) :
    Batch x y hs ks ((sumM (ks.map bound)).q x y) := by
  induction hp generalizing ks with
  | nil =>
    cases ks with
    | nil => simpa [sumM,M.scalar,M.q] using (Batch.nil (x := x) (y := y))
    | cons => contradiction
  | cons f _ ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      rw [verifyAll,Bool.and_eq_true] at v
      simp only [List.map_cons,sumM,List.foldr_cons,plus_q]
      exact .cons (follow f v.1 x y) (ih v.2)

def changing (t : Counts) (x y : ℂ) : Set ℝ :=
  {z | ∃ a b, Path x y [0,word t 0] (signed t 0) a ∧ Path x y [0,word t 1] (signed t 1) b ∧
                       z = factor x y*(a+b)/16}

def constant (t : Counts) (x y : ℂ) : Set ℝ :=
  {z | z = 0 ∨ ∃ g ∈ groups, admits t g = true ∧
      ∃ a, Batch x y (kernels.map fun k => part g full (full ^^^ k)) (fixedKeys g) a ∧
             z = factor x y*a/16}

theorem all_first (t : Counts) (ht : t ∈ types) (x y : ℂ)
    (h : Complex.normSq x + Complex.normSq y = 1) :
    IsGreatest (changing t x y) (target t * m3 x y / 96) ∧
    IsGreatest (constant t x y) (if available t then m3 x y/3 else 0) := by
  obtain ⟨c,p,r⟩ := every t ht
  obtain ⟨a,b⟩ := exact_bounds t ht x y h
  simp only [checkAll,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨⟨pl,pr⟩,e⟩,f⟩ := p
  constructor
  · constructor
    · refine ⟨_,_,follow r.1 pl x y,follow r.2.1 pr x y,?_⟩
      rw [← plus_q,e,scalar_q x y h,invariant _ _ h]
      ring
    · rintro z ⟨u,v,hu,hv,hz⟩
      exact a.2 ⟨u,v,forget hu,forget hv,hz⟩
  · constructor
    · by_cases u : available t = true
      · rw [if_pos u]
        simp only [fixedTest,u,if_true,Bool.and_eq_true,decide_eq_true_eq] at f
        obtain ⟨⟨⟨hi,ad⟩,v⟩,d⟩ := f
        right
        refine ⟨_,at_mem _ hi,ad,_,follow_all (r.2.2 u) v x y,?_⟩
        rw [d,scalar_q _ _ h,invariant _ _ h]
        norm_num
        ring
      · rw [if_neg u]
        exact Or.inl rfl
    · rintro z (rfl|⟨g,hg,ad,k,v,hz⟩)
      · exact b.2 (Or.inl rfl)
      · exact b.2 (Or.inr ⟨g,hg,ad,k,forget_batch v,hz⟩)

#print axioms all_first
end SevenPlaced
