/- Equality certificates for the signed flag bound. A choice of branch
contains only the actual terminal chart, a restricted subspace and a
hyperplane. The kernel recomputes both child keys and the sum. -/
import SevenFlagAudit
namespace SevenAchieve
open SevenFlags SevenFlagData SevenFlagAudit SevenGame

inductive Plan where
  | skip
  | terminal (i : ℕ)
  | split (i u v : ℕ) (a b : Plan)

def listAt (i : ℕ) := groups[i]?.getD []
def bound (k : ℕ) := potential table k

theorem at_mem (i : ℕ) (hi : i < groups.length) : listAt i ∈ groups := by
  rw [listAt,List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

def verify : Plan → ℕ → Bool
  | .skip, k => decide (bound k = .scalar 0)
  | .terminal i,k => i < groups.length && key (tokens (listAt i)) full 0 == k
  | .split i u v a b,k =>
    let l := tokens (listAt i)
    let x := key l v 0
    let y := key l v (v ^^^ u)
    i < groups.length && levels.contains v && (parents v).contains u &&
      key l u 0 == k && decide ((bound x).plus (bound y) = bound k) &&
      verify a x && verify b y

abbrev R (x y : ℂ) := SevenFlags.Run groups x y

theorem attains {p : Plan} {k : ℕ} (h : verify p k = true) (x y : ℂ) :
    R x y k ((bound k).q x y) := by
  induction p generalizing k with
  | skip =>
    simp only [verify,decide_eq_true_eq] at h
    rw [h]
    simpa [M.q,M.scalar] using (SevenFlags.Run.abandon (gs := groups) (x := x) (y := y) k)
  | terminal i =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨hi,rfl⟩ := h
    have e := List.all_eq_true.mp all_valid _ (at_mem i hi)
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at e
    unfold bound
    rw [← e.1.1.2]
    exact .win (at_mem i hi)
  | split i u v a b ha hb =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨⟨hi,hv⟩,hu⟩,rfl⟩,h⟩,l⟩,r⟩ := h
    rw [← h,plus_q]
    exact .fork (at_mem i hi) hv hu (ha l) (hb r)

def verifyAll : List Plan → List ℕ → Bool
  | [],[] => true
  | a::ps,k::ks => verify a k && verifyAll ps ks
  | _,_ => false

theorem joint {ps : List Plan} {ks : List ℕ} (h : verifyAll ps ks = true) (x y : ℂ) :
    SevenFlags.Fixed groups x y ks ((sumM (ks.map bound)).q x y) := by
  induction ps generalizing ks with
  | nil =>
    cases ks with
    | nil =>
      simpa [sumM,M.scalar,M.q] using (SevenFlags.Fixed.nil (gs := groups) (x := x) (y := y))
    | cons => contradiction
  | cons a ps ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      rw [verifyAll,Bool.and_eq_true] at h
      simp only [List.map_cons,sumM,List.foldr_cons,plus_q]
      exact SevenFlags.Fixed.cons (attains h.1 x y) (ih h.2)

#print axioms attains
#print axioms joint
end SevenAchieve
