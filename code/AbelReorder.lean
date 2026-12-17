import AbelFirst
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

variable {T : Type} [AddCommGroup T] [Fintype T] {J : Type} [Fintype J]
    {p : ℕ} {ok : Op X T → Prop} {a : (X → ℂ) → ℝ}

variable {K : AddSubgroup (Label X)} {s : Code X} {I : Type} [Fintype I] {t : I → Code X}

/-- Moving a commuting measurement all the way to the front is valid even
when only successful leaves are known to measure its subspace. -/
theorem Run.prepend (h : Run p (Based K ok) A a) (e : s.group≤K) :
    Run p ok (A.comp s.proj) (fun f => a (s.proj f)) := by
  induction h with
  | quit => exact .quit _
  | accept A b =>
    rcases s.select (e.trans b.1) with g|z
    · have q : A.comp s.proj=A := LinearMap.ext g
      rw [q,show (fun f => mass (A (s.proj f)))=fun f => mass (A f) from
        funext fun f => congrArg _ (g f)]
      exact .accept _ b.2
    have q : (fun f => mass (A (s.proj f)))=0 := by
      funext f;exact (mass_zero _).mpr (LinearMap.congr_fun z f)
    rw [q];exact .quit _
  | step A m v ih => exact .step _ m ih

theorem Run.decompose (h : Run p (Based K ok) A a) (r : Resolution K t) (f : X → ℂ) :
    a f=∑ i,a ((t i).proj f) := by
  induction h with
  | quit => simp
  | accept A b => exact r.split b.1 _
  | step A m v ih =>
    rw [sum_comm (s:=univ) (t:=univ)]
    exact sum_congr rfl fun i _ => ih i

theorem Run.lower (h : Run p (Based K ok) A a) : Run p ok A a := by
  induction h with
  | quit => exact .quit _
  | accept A b => exact .accept _ b.2
  | step A m v ih => exact .step _ m ih

theorem Run.inherit (h : Run p ok A a) (k : K≤checks A) : Run p (Based K ok) A a := by
  induction h with
  | quit => exact .quit _
  | accept A b => exact .accept _ ⟨k,b⟩
  | step A m v ih => exact .step _ m fun i => ih i (k.trans (checks_le _ _))

end
end AbelPauli
#print axioms AbelPauli.Run.prepend
#print axioms AbelPauli.Run.decompose
#print axioms AbelPauli.Run.inherit
