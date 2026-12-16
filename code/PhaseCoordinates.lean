import PlanarAnchor
import Coherent
open RankTransfer Amplification Finset Real ComplexConjugate
namespace FlatAnchor
noncomputable section
variable {D F : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D]
variable (χ : AddChar F ℂ) (prim : χ.IsPrimitive)

def dot (x e : D → F) : F := ∑ i, x i * e i

omit [Fintype F] [DecidableEq F] [DecidableEq D] in
theorem joint (x e : D → F) : χ (dot x e) = ∏ i, χ (x i * e i) := by
  classical
  unfold dot
  generalize (univ : Finset D) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]

include prim in
omit [DecidableEq F] in
theorem vanish (x : D → F) (hx : x ≠ 0) : ∑ e, χ (dot x e) = 0 := by
  simp only [joint]
  rw [← Fintype.prod_sum (κ := fun _ : D => F) (fun i a => χ (x i * a))]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact prod_eq_zero (mem_univ i) (AddChar.sum_eq_zero_of_ne_one (prim hi))

include prim in
theorem orthogonal (x y : D → F) :
    ∑ e, conj (χ (dot x e)) * χ (dot y e) =
    if x=y then (Fintype.card (D → F) : ℂ) else 0 := by
  have key (e) : -dot x e + dot y e = dot (y-x) e := by
    simp only [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    ring
  simp only [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,key]
  by_cases h : x=y
  · simp [h,dot]
  · rw [if_neg h]
    exact vanish χ prim (y-x) (sub_ne_zero.mpr (Ne.symm h))

variable (h : (D → F) → F)
def target (x : D → F) := χ (h x)
def coeff (v : (D → F) → ℂ) (e : D → F) := ∑ x, χ (dot x e-h x) * v x

omit [DecidableEq F] in
theorem pivot (v : (D → F) → ℂ) : coeff χ h v 0 = bracket (target χ h) v := by
  simp [coeff,bracket,target,dot,AddChar.map_neg_eq_conj]

omit [DecidableEq F] in
theorem target_mass : mass (target χ h) = Fintype.card (D → F) := by
  simp [mass,target,χ.norm_apply]

include prim in
theorem parseval (v : (D → F) → ℂ) :
    mass (coeff χ h v) = mass (target χ h)*mass v := by
  let g := fun x => χ (-h x) * v x
  have rep (e) : coeff χ h v e = ∑ x, χ (dot x e)*g x := by
    simp [coeff,g,sub_eq_add_neg,AddChar.map_add_eq_mul,mul_assoc]
  have eq : mass g = mass v := by simp [mass,g,χ.norm_apply]
  rw [target_mass,← eq]
  apply Complex.ofReal_injective
  have batch (x y : D → F) :
      ∑ e, conj (χ (dot x e)*g x) * (χ (dot y e)*g y) =
        if x=y then (Fintype.card (D → F) : ℂ) * (conj (g y) * g y) else 0 := by
    have q (e) : conj (χ (dot x e)*g x) * (χ (dot y e)*g y) =
        (conj (χ (dot x e))*χ (dot y e)) * (conj (g x)*g y) := by
      rw [map_mul]
      ring
    simp only [q,← sum_mul,orthogonal χ prim]
    by_cases hx : x=y <;> simp [hx]
  simp only [mass,rep,Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,
    Complex.ofReal_natCast,Complex.normSq_eq_conj_mul_self,map_sum,sum_mul_sum]
  rw [sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [sum_comm]
  simp only [batch,sum_ite_eq,mem_univ,ite_true]

def translate (w : D → F) (v : (D → F) → ℂ) (x : D → F) :=
  χ (h x - h (x-w)) * v (x-w)

omit [DecidableEq F] in
theorem action (w : D → F) (v : (D → F) → ℂ) :
    coeff χ h (translate χ h w v) = (fun e => χ (dot w e)) * coeff χ h v := by
  funext e
  simp only [coeff,translate,Pi.mul_apply,mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addRight w)
  intro x
  simp only [Equiv.coe_addRight,add_sub_cancel_right,← mul_assoc,← AddChar.map_add_eq_mul]
  have d : dot (x+w) e = dot x e + dot w e := by simp [dot,add_mul,sum_add_distrib]
  rw [d]
  congr 2
  ring


def image (A : Set ((D → F) → ℂ)) : Set ((D → F) → ℂ) :=
  coeff χ h '' A

omit [DecidableEq F] in
theorem scale {A : Set ((D → F) → ℂ)}
    (sc : ∀ a : ℂ, ∀ v ∈ A, a • v ∈ A) :
    ∀ a : ℂ, ∀ v ∈ image χ h A, a • v ∈ image χ h A := by
  rintro a _ ⟨v,hv,rfl⟩
  refine ⟨a • v,sc _ _ hv,?_⟩
  ext e : 1
  simp [coeff,Finset.mul_sum,mul_left_comm]

def twirl (pr : χ.IsPrimitive) (A : Set ((D → F) → ℂ))
    (closed : ∀ w, ∀ v ∈ A, translate χ h w v ∈ A) :
    Twirl (image χ h A) 0 (D → F) where
  phase w e := χ (dot w e)
  unitary _ _ := χ.norm_apply _
  fixed _ := by simp [dot]
  kill e he := by
    have sym (x : D → F) : dot x e = dot e x := by simp [dot,mul_comm]
    simp only [sym]
    exact vanish χ pr e he
  closed := by
    rintro w _ ⟨v,hv,rfl⟩
    exact ⟨_,closed w v hv,action χ h w v⟩

omit [DecidableEq F] in
theorem dictionary {A : Set ((D → F) → ℂ)} {L : Type} [Fintype L]
    (v : (D → F) → ℂ) (decomp : Decomposes A L v) :
    Decomposes (image χ h A) L (coeff χ h v) := by
  obtain ⟨g,hg,rfl⟩ := decomp
  refine ⟨fun i => coeff χ h (g i),fun i => ⟨_,hg i,rfl⟩,?_⟩
  funext e
  simp only [coeff,Finset.sum_apply,mul_sum]
  rw [sum_comm]

include prim in
theorem estimate (A : Set ((D → F) → ℂ))
    (closed : ∀ w, ∀ v ∈ A, translate χ h w v ∈ A)
    (sc : ∀ a : ℂ, ∀ y ∈ A, a • y ∈ A)
    (price : ℝ) (hp : 0 < price) (step : ℕ) (hs : 0 < step)
    (B : (n : ℕ) → Set ((Fin n → (D → F)) → ℂ))
    (scB : ∀ n, ∀ a : ℂ, ∀ y ∈ B n, a • y ∈ B n)
    (tensor : ∀ n, tensorClosed (image χ h A) n (B n))
    (build : ∀ k : ℕ, 0 < k →
      Planar.Scheme (B (step*k)) (fun _ => 0) (price^(step*k))) :
    Estimate A (target χ h) (price⁻¹) := by
  intro K inst y hy
  have b := Planar.anchor (twirl χ h prim A closed) (scale χ h sc)
    price hp step hs B scB tensor build K _ (dictionary χ h y hy)
  have hd : bracket (delta (0 : D → F)) (coeff χ h y) = bracket (target χ h) y := by
    simpa [bracket,delta] using pivot χ h y
  have md : mass (delta (0 : D → F)) = 1 := by
    rw [mass,sum_eq_single 0]
    · simp [delta]
    · intro x _ hx; simp [delta,hx]
    · simp
  rw [hd,md,parseval χ prim h] at b
  exact b.trans (le_of_eq (by ring))

end
end FlatAnchor
#print axioms FlatAnchor.estimate
