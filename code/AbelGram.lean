import AbelCompose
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

def adj (A : Op X Y) : Op Y X where
  toFun g x := bracket (A (point x)) g
  map_add' f g := by funext x; simp [bracket,mul_add,sum_add_distrib]
  map_smul' c f := by funext x;exact bracket_scale _ _ _

omit [AddCommGroup X] [AddCommGroup Y] in
theorem pairing (A : Op X Y) (f : X → ℂ) (g : Y → ℂ) :
    bracket f (adj A g)=bracket (A f) g := by
  conv_rhs => rw [← delta_sum f,map_sum]
  simp only [adj,LinearMap.coe_mk,AddHom.coe_mk,bracket,sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    map_sum,map_mul,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

omit [AddCommGroup X] [AddCommGroup Y] in
theorem pairing' (A : Op X Y) (f : X → ℂ) (g : Y → ℂ) :
    bracket (adj A g) f=bracket g (A f) := by rw [← bracket_symm,pairing,bracket_symm]

omit [AddCommGroup X] in
theorem bracket_ext (h : ∀ a,bracket a f=bracket a g) : f=g := by
  funext x
  simpa [bracket,point] using h (point x)

theorem shift_onto (u : Label X) : Function.Surjective (shift u) := by
  intro f
  refine ⟨((-u).2 u.1)⁻¹ • shift (-u) f,?_⟩
  rw [shift_scale,compose,add_neg_cancel,shift_zero,inv_smul_smul₀ (dne _ _)]

def gram (A : Op X Y) := (adj A).comp A

omit [AddCommGroup X] [AddCommGroup Y] in
theorem gram_apply (A : Op X Y) (f g : X → ℂ) :
    bracket f (gram A g)=bracket (A f) (A g) := pairing _ _ _

theorem Live.translate (p : Live A) (t : u ∈ perp (checks A)) (f g : X → ℂ) :
    bracket (A (shift u f)) (A (shift u g)) = bracket (A f) (A g) := by
  obtain ⟨v,h⟩ := p.from t
  obtain ⟨c,_,e⟩ := link_iff.mp h
  have q := eigen_unit (matrix_ne p.ne) ((link_eigen _ _ _ _).mpr e)
  rw [← shift_bracket v (A f) (A g),e,e,bracket_scale_left,bracket_scale,← mul_assoc,
    Complex.conj_mul',← Complex.ofReal_pow,q,Complex.ofReal_one,one_mul]

theorem Live.covariant (p : Live A) (t : u ∈ perp (checks A)) (f : X → ℂ) :
    gram A (shift u f)=shift u (gram A f) := by
  apply bracket_ext
  intro g
  obtain ⟨h,rfl⟩ := shift_onto u g
  rw [shift_bracket,gram_apply,gram_apply,p.translate t]

theorem orbit_ext {a : X → ℂ} (ha : a≠0)
    (h : ∀ u,bracket f (shift u a)=bracket g (shift u a)) : f=g := by
  have e (u) : bracket (f-g) (shift u a)=0 := by
    have z := sub_eq_zero.mpr (h u)
    simpa [bracket,sub_mul,sum_sub_distrib] using z
  have k := parseval (f-g) a
  simp only [e,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero] at k
  have p := (mul_eq_zero.mp k.symm).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  exact sub_eq_zero.mp ((mass_zero _).mp ((mul_eq_zero.mp p).resolve_right (mt (mass_zero _).mp ha)))

theorem Live.witness (p : Live A) :
    ∃ a : X → ℂ,Ray a ∧ checks A ≤ modes a ∧ A a ≠ 0 := by
  obtain ⟨L,i,t⟩ := lagrangian p.iso
  obtain ⟨l⟩ := has_lift (show L ≤ perp L by rw [t])
  obtain ⟨f,hf⟩ : ∃ f,A f≠0 := by
    by_contra! h
    exact p.ne (LinearMap.ext h)
  obtain ⟨w,hw⟩ : ∃ w,A (l.proj w f)≠0 := by
    by_contra! h
    apply hf
    rw [← l.recovers f,map_sum];simp [h]
  have hn : l.proj w f≠0 := fun z => hw (by rw [z,map_zero])
  have c : L ≤ modes (l.proj w f) := le_sup_right.trans (l.labels _ _ hn)
  exact ⟨_,ray_of_lagrangian hn t c,i.trans c,hw⟩

end
end AbelPauli
#print axioms AbelPauli.Live.covariant
#print axioms AbelPauli.Live.witness
