/- Bridge from exact amplitude replays to records with complex vectors,
a positive real squared denominator, and real Born weights. -/
import StrangeComplex

namespace StrangeBorn
open StrangePlan StrangePhase StrangeComplex
noncomputable section

/-- A rejecting subtree is discarded, a kept leaf must have a correct ray.
The factor in the denominator is 1, 3 or 9 according to the Fourier sums. -/
inductive Realizes (g : Goal) : Plan → ℕ → ℝ → Vec → ℝ → Prop where
  | stop {n d v} : Realizes g .reject n d v 0
  | keep {d : ℝ} {v : Vec} {c : Corr} :
      0 < d → 0 < energy v →
      c.f ≤ 3 → c.j < 3 → c.l < 3 → c.k < 3 →
      Ray g (correctC c v) →
      Realizes g (.accept c) 1 d v (energy v / d)
  | split {n : ℕ} {d : ℝ} {v : Vec} {x : Axis} {a b c : Plan} {p q r : ℝ} :
      1 < n → x.valid n = true →
      Realizes g a (n-1) (d*x.scale) (branchC n x 0 v) p →
      Realizes g b (n-1) (d*x.scale) (branchC n x 1 v) q →
      Realizes g c (n-1) (d*x.scale) (branchC n x 2 v) r →
      Realizes g (.measure x a b c) n d v (p+q+r)

theorem decompose {x y z : Option ℕ} {m : ℕ} (h : combine x y z = some m) :
    ∃ a b c, x = some a ∧ y = some b ∧ z = some c ∧ m = a+b+c := by
  cases x <;> cases y <;> cases z <;> simp [combine] at h ⊢
  exact h.symm

theorem scale_pos (d : Axis) : 0 < d.scale := by
  unfold Axis.scale
  split
  · decide
  · split <;> decide

theorem leaf_mass {m d u : ℕ} {v : Ket} (hd : 0 < d) (hu : 0 < u)
    (h : intEnergy v * u % d = 0) (k : intEnergy v * u / d = m) :
    (m:ℝ) / u = energy (vec v) / d := by
  have e := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  rw [k] at e
  rw [← energy_exact]
  apply (div_eq_div_iff (by exact_mod_cast hu.ne') (by exact_mod_cast hd.ne')).2
  exact_mod_cast e

theorem sound {g : Goal} {u n d m : ℕ} {v : Ket} {p : Plan}
    (hu : 0 < u) (hd : 0 < d) (h : replay g u p n d v = some m) :
    Realizes g p n d (vec v) ((m:ℝ)/u) := by
  induction p generalizing n d v m with
  | reject =>
    simp only [replay,Option.some.injEq] at h
    rw [← h,Nat.cast_zero,zero_div]
    exact .stop
  | accept c =>
    rw [replay] at h
    split at h
    · rename_i k
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at k
      obtain ⟨⟨⟨⟨⟨rfl,hf⟩,hj⟩,hl⟩,hk⟩,hr⟩ := k
      change (if (d != 0 && intEnergy v * u != 0 && intEnergy v * u % d == 0)
        then some (intEnergy v * u / d) else none) = some m at h
      split at h
      · rename_i w
        simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at w
        have e : intEnergy v ≠ 0 := fun z => w.1.2 (by rw [z,zero_mul])
        rw [leaf_mass hd hu w.2 (Option.some.inj h)]
        have ray := ray_of_test g (applyCorr c v) hr
        rw [correct_commutes] at ray
        refine .keep (by exact_mod_cast hd) ?_ hf hj hl hk ray
        rw [← energy_exact]
        exact_mod_cast Nat.pos_of_ne_zero e
      · contradiction
    · contradiction
  | measure x a b c ia ib ic =>
    rw [replay] at h
    split at h
    · rename_i k
      simp only [Bool.and_eq_true,decide_eq_true_eq] at k
      obtain ⟨l,r,t,hl,hr,ht,rfl⟩ := decompose h
      have h' := Nat.mul_pos hd (scale_pos x)
      have pa := ia h' hl
      have pb := ib h' hr
      have pc := ic h' ht
      rw [Nat.cast_mul,branch_commutes] at pa pb pc
      rw [Nat.cast_add,Nat.cast_add,add_div,add_div]
      exact .split k.1 k.2 pa pb pc
    · contradiction

/-- The product input has amplitudes 0, 1 or -1 over the common denominator
√(2ⁿ). This spelling uses the complex embedding only in the proof. -/
def product (n : ℕ) : Vec := fun w => (coeff n w : ℂ)

theorem certify {g : Goal} {n m : ℕ} {p : Plan} (h : score n g p = some m) :
    Realizes g p n (2^n) (product n) ((m:ℝ)/6^n) := by
  have r := sound (v := fun w => (coeff n w,0)) (p := p) (g := g)
    (u := 6^n) (d := 2^n) (n := n) (m := m)
    (pow_pos (by decide) _) (pow_pos (by decide) _) h
  have e : vec (fun w => (coeff n w,0)) = product n := by
    funext w
    simp [vec,embed,product]
  rw [e] at r
  simpa using r

theorem reflect_flat {p : Plan} {n : ℕ} {d v z} (h : Realizes .reflection p n d v z) :
    Realizes .flat p n d v z := by
  induction h with
  | stop => exact .stop
  | keep hd hv hf hj hl hk hr =>
    exact .keep hd hv hf hj hl hk ⟨hr.1,Or.inl hr.2⟩
  | split hn hx _ _ _ a b c => exact .split hn hx a b c

#print axioms certify
end
end StrangeBorn
