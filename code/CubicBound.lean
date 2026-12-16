import PhaseCoordinates
import BlockReduction
open RankTransfer FlatAnchor AffinePhase Finset
namespace CubicBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev Samples (p n : ℕ) := Fin n × Fin 3 → ZMod p
def poly (v : Samples p n) := ∑ i : Fin n, v (i,0)*v (i,1)*v (i,2)
def derivative (w x : Samples p n) := poly x - poly (x-w)
def rays (p n : ℕ) [Fact p.Prime] : Set (Samples p n → ℂ) :=
  {v | v=0 ∨ Stabilizer p v}


theorem second (w o x d : Samples p n) :
    derivative w (o+(x+d))+derivative w (o+(x-d))-2*derivative w (o+x) =
    derivative w (o+d)+derivative w (o+(-d))-2*derivative w (o+0) := by
  simp only [derivative,poly,← sum_sub_distrib,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply]
  ring

theorem scales (a : ℂ) (v : Samples p n → ℂ) (hv : v ∈ rays p n) :
    a • v ∈ rays p n := by
  by_cases ha : a=0
  · exact Or.inl (by simp [ha])
  rcases hv with rfl|⟨o,L,q,h0,supp,eq,hq⟩
  · exact Or.inl (smul_zero _)
  refine Or.inr ⟨o,L,q,mul_ne_zero ha h0,?_,?_,hq⟩
  · intro x; simp [ha,supp]
  · intro x; simp only [Pi.smul_apply,smul_eq_mul,eq,mul_assoc]

theorem preserves (odd : (2 : ZMod p) ≠ 0) (w : Samples p n)
    (v : Samples p n → ℂ) (hv : v ∈ rays p n) :
    translate ZMod.stdAddChar poly w v ∈ rays p n := by
  rcases hv with rfl|⟨o,L,q,h0,supp,eq,hq⟩
  · left; ext x; simp [translate]
  let a := o+w
  let r (x : L) := derivative w (a+x.val) - derivative w a + q x
  have non (x : Samples p n) : ZMod.stdAddChar (derivative w x) ≠ 0 :=
    PrimeFourier.char_ne _ _
  have aeq (x : Samples p n) : a+x-w = o+x := by dsimp [a]; abel
  have a0 : a-w=o := add_sub_cancel_right o w
  have tr (x : Samples p n) :
      translate ZMod.stdAddChar poly w v x = ZMod.stdAddChar (derivative w x)*v (x-w) := rfl
  refine Or.inr ⟨a,L,r,?_,?_,?_,?_⟩
  · rw [tr,a0]
    exact mul_ne_zero (non _) h0
  · intro x; rw [tr,aeq,mul_ne_zero_iff]
    exact (and_iff_right (non _)).trans (supp x)
  · intro x
    rw [tr,tr,a0,aeq,eq]
    have ch : ZMod.stdAddChar (derivative w a) * ZMod.stdAddChar (r x) =
        ZMod.stdAddChar (derivative w (a+x.val)) * ZMod.stdAddChar (q x) := by
      rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      congr 1
      dsimp [r]
      ring
    rw [mul_left_comm _ (v o),← ch]
    ring
  · apply quadratic_of_second odd
    intro x d
    obtain ⟨B,l,hq⟩ := hq
    have b : q (x+d)+q (x-d)-2*q x = q d+q (-d)-2*q 0 := by
      rw [hq (x+d),hq (x-d),hq x,hq d,hq (-d)]
      simp only [map_add,map_sub,map_neg,LinearMap.add_apply,LinearMap.sub_apply,
        LinearMap.neg_apply]
      ring
    dsimp only [r]
    simp only [Submodule.coe_add,Submodule.coe_sub,Submodule.coe_neg,Submodule.coe_zero]
    linear_combination (second w a x.val d.val) + b


/-- The auxiliary powers only need sums of products across blocks.
    Within a block a single ray may entangle all 3n sites. -/
def block (p n k : ℕ) [Fact p.Prime] :
    Set ((Fin k → Samples p n) → ℂ) :=
  {f | ∃ (c : ℂ) (v : Fin k → Samples p n → ℂ),
    (∀ i, v i ∈ image ZMod.stdAddChar poly (rays p n)) ∧
    f = c • (fun x : Fin k → Samples p n => ∏ i, v i (x i))}

theorem tensor (k : ℕ) :
    tensorClosed (image ZMod.stdAddChar poly (rays p n)) k (block p n k) := by
  intro v hv
  exact ⟨1,v,hv,(one_smul _ _).symm⟩

theorem scaled (k : ℕ) : ∀ a : ℂ, ∀ f ∈ block p n k, a • f ∈ block p n k := by
  rintro a _ ⟨c,v,hv,rfl⟩
  exact ⟨a*c,v,hv,smul_smul _ _ _⟩

set_option maxHeartbeats 1600000 in
/-- The hypothesis gives the matrix construction and the planar
    inputs of Sections 2 to 4 at all positive multiples of step. -/
theorem conditional_fidelity (odd : (2 : ZMod p) ≠ 0)
    (price : ℝ) (hp : 0 < price) (step : ℕ) (hs : 0 < step)
    (build : ∀ k : ℕ, 0 < k →
      Planar.Scheme (block p n (step*k)) (fun _ => 0) (price^(step*k))) :
    Estimate (rays p n) (target ZMod.stdAddChar poly) (price⁻¹) :=
  FlatAnchor.estimate (D:=Fin n × Fin 3) (F:=ZMod p) ZMod.stdAddChar
    (ZMod.isPrimitive_stdAddChar p) (poly (p:=p) (n:=n)) (rays p n)
    (preserves (n:=n) odd) (scales (p:=p) (n:=n)) price hp step hs
    (fun k => block p n k) (scaled (p:=p) (n:=n)) (tensor (p:=p) (n:=n)) build

end
end CubicBound
#print axioms CubicBound.conditional_fidelity
