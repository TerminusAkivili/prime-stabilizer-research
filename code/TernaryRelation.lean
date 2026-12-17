import TernaryExtension

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

variable {k h : Fin r → V n} {P : Action n} {s t : W r} {v w : V n}

/-- Row-by-row containment, including the phase read from the outcome. -/
def Rel (P : Action n) (k h : Fin r → V n) (s t : W r) :=
  ∀ i, ∃ y, P.op (k i)=lin h y ∧ s i=dot y t

theorem rel_refl (k : Fin r → V n) (s : W r) : Rel (ident n) k k s s :=
  fun i => ⟨baseRow i,(lin_row k i).symm,(dot_row s i).symm⟩

theorem Rel.push (a : Rel P k h s t) {z : W r} (e : P.op v=lin h z + w) (c : F) :
    Rel P (sn k v) (sn h w) (sn s (dot z t+c)) (sn t c) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ⟨sn z 1,by simp [e,lin_sn],by simp [dot_sn]⟩
  · obtain ⟨y,e,f⟩ := a j
    exact ⟨sn y 0,by simp [e,lin_sn],by simp [f,dot_sn]⟩

theorem dot_lin (a : Fin l → W r) (x : W l) (s : W r) :
    dot (lin a x) s = ∑ i,x i*dot (a i) s := by
  simp only [dot,lin_apply,sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem act_lin {a : Fin l → V n} {b : Fin l → W r} (p : ∀ i,P.op (a i)=lin h (b i))
    (x : W l) : P.op (lin a x)=lin h (lin b x) := by
  rw [lin_apply,lin_apply b,map_sum,map_sum]
  simp only [map_smul,p]

theorem inject_rows {a : Fin r → W r} (p : ∀ i,P.op (k i)=lin h (a i)) (g : Good k) :
    Function.Bijective (lin a) := by
  have u : Function.Injective (lin a) := by
    intro x y e
    apply g.2
    apply P.op.injective
    rw [act_lin p,act_lin p,e]
  exact ⟨u,Finite.injective_iff_surjective.mp u⟩

theorem Rel.bij (a : Rel P k h s t) (g : Good k) :
    ∃ e : W r ≃ₗ[F] W r, ∀ x, P.op (lin k x)=lin h (e x) ∧ dot x s=dot (e x) t := by
  choose b p q using a
  refine ⟨LinearEquiv.ofBijective _ (inject_rows p g),fun x => ⟨act_lin p x,?_⟩⟩
  change dot x s=dot (lin b x) t
  rw [dot_lin];exact sum_congr rfl fun i _ => congrArg _ (q i)

theorem Rel.symm (a : Rel P k h s t) (g : Good k) : Rel P.symm h k t s := by
  obtain ⟨e,b⟩ := a.bij g
  intro i
  have R := b (e.symm (baseRow i))
  rw [e.apply_symm_apply,lin_row,dot_row] at R
  exact ⟨_,P.op.symm_apply_eq.mpr R.1.symm,R.2.symm⟩

theorem times_bij {a : List ℕ}
    (p : ∀ i,P.op (k i)=lin h (dig r (atN a i))) (g : Good k) :
    Function.Bijective (times (r:=r) a) := by
  have inj : Function.Injective (times (r:=r) a) := by
    intro x y e
    funext i
    obtain ⟨w,t⟩ := (inject_rows p g).surjective (baseRow i)
    rw [← dot_row x i,← dot_row y i,← t,dot_lin,dot_lin]
    exact sum_congr rfl fun j _ => congrArg (fun u => w j*u) (congrFun e j)
  exact ⟨inj,Finite.injective_iff_surjective.mp inj⟩

theorem Rel.ahead (a : Rel P k h s t) (g : Good k) (b : Ahead k v) : Ahead h (P.op v) := by
  obtain ⟨e,p⟩ := a.bij g
  constructor
  · intro i
    rw [← lin_row h i,← e.apply_symm_apply (baseRow i),← (p _).1,P.pair,area_lin]
    simp [b.1]
  · rintro ⟨y,eq⟩
    rw [← e.apply_symm_apply y,← (p _).1] at eq
    exact b.2 ⟨_,P.op.injective eq⟩

end

end Ternary
#print axioms Ternary.Rel.bij
#print axioms Ternary.Rel.ahead
