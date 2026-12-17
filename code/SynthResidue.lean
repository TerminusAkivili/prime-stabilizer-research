import SynthIntegers
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

def Divisible (p : ℕ) [Fact p.Prime] (z : ℂ) := ∃ w∈whole p,z=piFac p*w

theorem Divisible.zero (p : ℕ) [Fact p.Prime] : Divisible p 0 :=
  ⟨0,(whole p).zero_mem,(mul_zero _).symm⟩

theorem Signed.whole_mem (u : Signed p z) : z∈whole p := by
  rcases u with e|e
  · exact whole_root e
  simpa using (whole p).neg_mem (whole_root e)

theorem Signed.inv (u : Signed p z) : conj z*z=1 := by
  rw [Complex.conj_mul',u.norm];simp

omit [Fact p.Prime] in
theorem residue_pair (h : SmallPrime p) (a b : ℤ) :
    (p:ℤ)∣a+b ∨ ∃ x y : ℤ,qNorm p x y=1 ∧ (p:ℤ)∣a-x ∧ (p:ℤ)∣b-y := by
  by_cases d : (p:ℤ)∣a+b
  · exact .inl d
  right
  let x : ℤ := (a+1)%p-1
  let y : ℤ := (b+1)%p-1
  have dx : (p:ℤ)∣a-x := by unfold x;rcases h with rfl|rfl <;> omega
  have dy : (p:ℤ)∣b-y := by unfold y;rcases h with rfl|rfl <;> omega
  have r0 : ¬(p:ℤ)∣x+y := by
    intro t
    exact d (by simpa only [show (a-x)+(b-y)+(x+y)=a+b by ring] using dvd_add (dvd_add dx dy) t)
  refine ⟨x,y,?_,dx,dy⟩
  · obtain ⟨l,r,t,w⟩ : -1≤x ∧ x≤1 ∧ -1≤y ∧ y≤1 := by
      unfold x y;rcases h with rfl|rfl <;> omega
    rcases h with rfl|rfl <;> interval_cases x <;> interval_cases y <;>
      first | norm_num [qNorm];done | omega

theorem divisible_lattice (h : SmallPrime p) {a b : ℤ} (e : (p:ℤ)∣a+b) :
    Divisible p (lattice p a b) := by
  obtain ⟨k,m⟩ := e
  have u : (a:ℂ)+b=p*k := by exact_mod_cast m
  have r : conj (piFac p)∈whole p := by
    rw [piFac,map_sub,map_one];exact (whole p).sub_mem (by simp) (root_bar p)
  refine ⟨conj (piFac p)*k-b,(whole p).sub_mem ((whole p).mul_mem r (by simp)) (by simp),?_⟩
  rw [mul_sub,← mul_assoc,mul_comm (piFac p),pi_mass h,← u,piFac,lattice];ring

theorem round_off (h : SmallPrime p) (g : z∈whole p) (n : ¬Divisible p z) :
    ∃ u : ℂ,Signed p u ∧ ∃ t∈whole p,u*z=1+(p:ℂ)*t := by
  obtain ⟨a,b,rfl⟩ := basis_pair h g
  rcases residue_pair h a b with d|⟨i,j,r,⟨k,x⟩,⟨m,y⟩⟩
  · exact (n (divisible_lattice h d)).elim
  have u := signed_lattice h r
  have e : lattice p a b=lattice p i j+(p:ℂ)*lattice p k m := by
    have t : (a:ℂ)-i=p*k := by exact_mod_cast x
    have w : (b:ℂ)-j=p*m := by exact_mod_cast y
    unfold lattice;linear_combination t + root p*w
  refine ⟨_,u.star,_,(whole p).mul_mem u.star.whole_mem (lattice_mem p k m),?_⟩
  rw [e,mul_add,u.inv,mul_left_comm]

theorem norm_offset (h : SmallPrime p) (g : z∈whole p) :
    ∃ k : ℤ,conj z*z=(if Divisible p z then 0 else 1)+(p:ℂ)*k := by
  by_cases e : Divisible p z
  · rw [if_pos e]
    obtain ⟨w,v,rfl⟩ := e
    obtain ⟨k,d⟩ := whole_norm h v
    refine ⟨k,?_⟩
    rw [map_mul,mul_mul_mul_comm,pi_mass h,d,Int.cast_natCast,zero_add]
  rw [if_neg e]
  obtain ⟨u,m,t,v,r⟩ := round_off h g e
  obtain ⟨k,a⟩ := whole_trace h v
  obtain ⟨j,b⟩ := whole_norm h v
  refine ⟨k+p*j,?_⟩
  have l : conj z*z=conj (u*z)*(u*z) := by rw [map_mul,mul_mul_mul_comm,m.inv,one_mul]
  rw [l,r,map_add,map_one,map_mul,map_natCast]
  push_cast
  linear_combination (p:ℂ)*a + (p:ℂ)^2*b

end
end Synthesis
#print axioms Synthesis.round_off
#print axioms Synthesis.norm_offset
