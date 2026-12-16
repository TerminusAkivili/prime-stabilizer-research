/- Integral matrices over number fields admit rational polynomial
   squares for a sufficiently large integral slack. -/
import RationalSquares
import Deterministic
open Finset RationalSquares Polynomial
namespace Slack
noncomputable section

theorem rational_weight (q : ℚ) (h : 0 ≤ q) :
    ∃ (n : ℕ) (r : ℚ), q = (n:ℚ)*r^2 := by
  refine ⟨q.num.natAbs*q.den,(q.den:ℚ)⁻¹,?_⟩
  have nz : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Nat.cast_mul,Nat.cast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr h)]
  calc
    q = (q.num:ℚ)/q.den := q.num_div_den.symm
    _ = _ := by field_simp

theorem unweight {R : Type} [CommRing R] [Algebra ℚ R] {x : R} (h : Cone x) :
    ∃ (I : Type) (_ : Fintype I) (v : I → R), x = ∑ i, (v i)^2 := by
  induction h with
  | square q h y =>
    obtain ⟨n,r,hr⟩ := rational_weight q h
    refine ⟨Fin n,inferInstance,fun _ => algebraMap ℚ R r * y,?_⟩
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hr,map_mul,map_pow,map_natCast]
    ring
  | sum _ _ a b =>
    obtain ⟨I,fi,v,e⟩ := a
    obtain ⟨J,fj,u,t⟩ := b
    letI := fi
    letI := fj
    exact ⟨I ⊕ J,inferInstance,Sum.elim v u,by rw [Fintype.sum_sum_type,e,t]; rfl⟩

theorem polynomial_squares {A : Type} [Ring A] [Algebra ℚ A] [Nontrivial A]
    (x : A) (hx : IsIntegral ℚ x) :
    ∃ (N : ℕ) (_ : 0 < N) (I : Type) (_ : Fintype I) (q : I → Polynomial ℚ),
      (N : A) - x = ∑ i, (aeval x (q i))^2 := by
  let S := Algebra.adjoin ℚ ({x} : Set A)
  letI : CommRing S := Algebra.adjoinCommRingOfComm ℚ (s:={x}) (by
    intro a ha b hb
    rw [Set.mem_singleton_iff] at ha hb
    rw [ha,hb])
  let z : S := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hz : IsIntegral ℚ z := by
    obtain ⟨p,hp,he⟩ := hx
    refine ⟨p,hp,?_⟩
    change aeval z p = 0
    apply Subtype.ext
    change S.val (aeval z p) = 0
    rw [← aeval_algHom_apply]
    exact he
  obtain ⟨N,hN,h⟩ := integral_bound z hz
  obtain ⟨I,fi,v,e⟩ := unweight h
  letI := fi
  have pol (i : I) : ∃ q : Polynomial ℚ, aeval x q = (v i).val := by
    have lift (y : A) (hy : y ∈ S) : ∃ q : Polynomial ℚ, aeval x q = y := by
      unfold S at hy
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      exact hy
    exact lift _ (v i).property
  choose q hq using pol
  refine ⟨N,hN,I,fi,q,?_⟩
  have t := congrArg S.val e
  simp only [map_sum,map_sub,map_pow,map_natCast] at t
  simp_rw [hq]
  exact t

end
end Slack
#print axioms Slack.polynomial_squares

