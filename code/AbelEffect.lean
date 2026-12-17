import AbelGram
import AbelOne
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

def Factor (A : Op X Y) (p : Op X X) (t : ℝ) :=
  ∀ f g,bracket (A f) (A g)=(t:ℂ)*bracket f (p g)

omit [AddCommGroup X] [AddCommGroup Y] in
theorem Factor.mass_eq {p : Op X X} {t : ℝ} (a : Factor A p t)
    (e : ∀ f,bracket f (p f)=(mass (p f):ℂ)) (f : X → ℂ) :
    mass (A f)=t*mass (p f) := by
  apply Complex.ofReal_injective
  rw [← bracket_self,a,e,Complex.ofReal_mul]

theorem acts {c : ℂ} (h : u ∈ checks A) (n : A f≠0)
    (p : shift u f=c • f) (g : X → ℂ) : A (shift u g)=c • A g := by
  obtain ⟨d,hd,e⟩ := link_iff.mp (check_iff.mp h)
  have t (x : X → ℂ) : A (shift u x)=d⁻¹ • A x := by
    have q := e x
    rw [shift_zero] at q
    rw [q,inv_smul_smul₀ hd]
  have k := t f
  rw [p,map_smul] at k
  rw [t,scalar_unique n k]

omit [Fintype X] [AddCommGroup Y] in
theorem shifted_dead {u v : Label X} {c : ℂ} (e : shift u f=c • f) (cn : c≠0)
    (a : ∀ g,A (shift u g)=c • A g) (ne : skew u v ≠1) :
    A (shift v f)=0 := by
  have h := a (shift v f)
  rw [swap,e,shift_scale,map_smul,map_smul] at h
  by_contra k
  exact ne (scalar_unique (smul_ne_zero cn k) (h.trans (one_smul _ _).symm))

omit [AddCommGroup Y] in
theorem dead {H : AddSubgroup (Label X)} {l : Lift H} {w : Dual H}
    (b : ∀ u : H,shift u f=l.phase w u • f)
    (a : ∀ (u : H) g,A (shift u g)=l.phase w u • A g) (x : Label X) (h : x ∉ perp H) :
    A (shift x f)=0 := by
  change ¬ ∀ v ∈ H,skew v x=1 at h
  push Not at h
  obtain ⟨u,hu,ne⟩ := h
  exact shifted_dead (b ⟨u,hu⟩) (l.phase_ne w _) (a _) ne

theorem proj_check {H : AddSubgroup (Label X)} (l : Lift H) (w : Dual H) (u : H) (f : X → ℂ) :
    l.proj w (shift u f)=l.phase w u • l.proj w f := by
  by_cases iso : H≤perp H
  · rw [l.commutes w f (iso u.property),l.eigen]
  have z (f : X → ℂ) : l.proj w f=0 := by
    by_contra ne
    have g : H≤modes (l.proj w f) := le_sup_right.trans (l.labels _ _ ne)
    exact iso (g.trans ((isotropic ne).trans (rev g)))
  rw [z,z,smul_zero]

theorem Live.ratio (p : Live A) (q : Ray f) (k : checks A≤modes f) (n : A f≠0) :
    ∃ t : ℝ, 0<t ∧ gram A f = (t:ℂ) • f := by
  obtain ⟨c,eq⟩ : ∃ c : ℂ,gram A f=c • f := by
    apply one_line q.self_dual q.1 le_rfl
    intro x hx d h
    have z : x ∈ perp (checks A) := rev k (by rwa [q.self_dual])
    rw [← p.covariant z,h,map_smul]
  have t := gram_apply A f f
  rw [eq,bracket_scale,bracket_self,bracket_self] at t
  refine ⟨mass (A f)/mass f,div_pos (mass_pos n) (mass_pos q.1),?_⟩
  rw [Complex.ofReal_div,← (eq_div_iff (by exact_mod_cast (mass_pos q.1).ne')).mpr t,eq]

theorem Live.effect (p : Live A) :
    ∃ (l : Lift (checks A)) (t : ℝ),0<t ∧ Factor A (l.proj 0) t ∧
      ∀ (u : checks A) f,A (shift u f)=l.phase 0 u • A f := by
  obtain ⟨a,qa,h,n⟩ := p.witness
  obtain ⟨l,e⟩ := lift_of_vec qa.1 h
  have w (u : checks A) : shift u a=l.phase 0 u • a := by simpa [Lift.phase] using e u
  have m := fun (u : checks A) (f : X → ℂ) => acts u.property n (w u) f
  obtain ⟨t,ht,b⟩ := p.ratio qa h n
  have r (u : Label X) : gram A (shift u a)=(t:ℂ) • l.proj 0 (shift u a) := by
    by_cases g : u∈perp (checks A)
    · rw [p.covariant g,b,shift_scale,l.commutes _ _ g,l.fixes _ _ w]
    rw [gram,LinearMap.comp_apply,dead w m u g,dead w (proj_check _ _) u g,map_zero,smul_zero]
  refine ⟨l,t,ht,?_,m⟩
  intro f g
  have z : gram A g=(t:ℂ) • l.proj 0 g := by
    apply orbit_ext qa.1
    intro u
    rw [gram,LinearMap.comp_apply,pairing',← gram_apply,r,bracket_scale,
      bracket_scale_left,l.on_left,← l.adjoint,Complex.conj_ofReal]
  rw [← gram_apply,z,bracket_scale]

end
end AbelPauli
#print axioms AbelPauli.Live.effect
