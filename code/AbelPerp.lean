import AbelMode
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {H K L : AddSubgroup (Label X)}
omit [Fintype X] in
theorem orth : H ≤ perp K ↔ K ≤ perp H :=
  ⟨fun h _ hk _ hh => (skew_sym _ _).mp (h hh _ hk),
   fun h _ hh _ hk => (skew_sym _ _).mp (h hk _ hh)⟩

omit [Fintype X] in
theorem rev (h : H ≤ K) : perp K ≤ perp H := fun _ hx _ hy => hx _ (h hy)

@[simp] theorem twice (H : AddSubgroup (Label X)) : perp (perp H) = H := by
  have h : H ≤ perp (perp H) := orth.mpr le_rfl
  refine (AddSubgroup.eq_of_le_of_card_ge h ?_).symm
  have e := perp_size (perp H)
  rw [← perp_size H,mul_comm (Fintype.card (perp H))] at e
  simpa only [Nat.card_eq_fintype_card] using
    (mul_right_cancel₀ Fintype.card_ne_zero e).le

omit [Fintype X] in
theorem perp_sup (H K : AddSubgroup (Label X)) :
    perp (H ⊔ K) = perp H ⊓ perp K := by
  apply le_antisymm (le_inf (rev le_sup_left) (rev le_sup_right))
  exact orth.mpr (sup_le (orth.mp inf_le_left) (orth.mp inf_le_right))

theorem perp_inf (H K : AddSubgroup (Label X)) :
    perp (H ⊓ K) = perp H ⊔ perp K := by
  rw [← twice (perp H ⊔ perp K),perp_sup,twice,twice]

omit [Fintype X] in
theorem closure_iso {T : Set (Label X)}
    (h : ∀ x ∈ T, ∀ y ∈ T, skew x y = 1) :
    AddSubgroup.closure T ≤ perp (AddSubgroup.closure T) := by
  refine (AddSubgroup.closure_le _).mpr ?_
  intro u hu
  apply mem_perp.mpr
  let A : AddSubgroup (Label X) := {
    carrier := {v | skew u v = 1}
    zero_mem' := by simp
    add_mem' := fun {v w} hv hw => by
      change skew u v = 1 at hv
      change skew u w = 1 at hw
      change skew u (v+w) = 1
      rw [AddChar.map_add_eq_mul,hv,hw,mul_one]
    neg_mem' := fun {v} hv => by
      change skew u v=1 at hv
      simpa [hv] using back (skew u) v }
  have m : AddSubgroup.closure T ≤ A :=
    (AddSubgroup.closure_le _).mpr (fun v hv => h _ hu _ hv)
  exact fun _ hv => m hv

theorem lagrangian (iso : H ≤ perp H) :
    ∃ L, H ≤ L ∧ perp L = L := by
  let s := {B : AddSubgroup (Label X) | H ≤ B ∧ B ≤ perp B}
  obtain ⟨L,hL,hmax⟩ := Set.Finite.exists_maximalFor id s (Set.toFinite _) ⟨H,le_rfl,iso⟩
  refine ⟨L,hL.1,le_antisymm ?_ hL.2⟩
  intro u hu
  let T : Set (Label X) := insert u ↑L
  have i : AddSubgroup.closure T ≤ perp (AddSubgroup.closure T) := by
    apply closure_iso
    rintro x (rfl|hx) y (rfl|hy)
    · exact skew_self _
    · exact (mem_perp.mp hu) _ hy
    · exact hu _ hx
    · exact hL.2 hy _ hx
  have e : L ≤ AddSubgroup.closure T := fun _ h => AddSubgroup.subset_closure (Or.inr h)
  have le : AddSubgroup.closure T ≤ L := hmax ⟨hL.1.trans e,i⟩ e
  exact le (AddSubgroup.subset_closure (Or.inl rfl))

/-- The stabilizer labels after simultaneous commuting projection. -/
theorem update (hl : perp L=L) (hi : H ≤ perp H) :
    perp ((L ⊓ perp H) ⊔ H) = (L ⊓ perp H) ⊔ H := by
  rw [perp_sup,perp_inf,hl,twice]
  apply le_antisymm
  · rintro x ⟨hx,hy⟩
    obtain ⟨y,yL,z,zH,rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact AddSubgroup.mem_sup.mpr ⟨y,⟨yL,by simpa using (perp H).sub_mem hy (hi zH)⟩,z,zH,rfl⟩
  · exact sup_le (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
      (le_inf le_sup_right hi)

theorem ray_of_lagrangian (hn : f ≠ 0) (hl : perp L=L) (h : L ≤ modes f) : Ray f :=
  ⟨hn,(rev h).trans ((le_of_eq hl).trans h)⟩

theorem one_line (hm : perp H=H) (hn : f≠0) (he : H ≤ modes f)
    (j : ∀ u ∈ H, ∀ a : ℂ, shift u f = a • f → shift u g = a • g) :
    ∃ a : ℂ, g = a • f := by
  let a := bracket f g/(mass f:ℂ)
  let r := g-a • f
  have h0 : mass f ≠ 0 := mt (mass_zero _).mp hn
  have hz : bracket f r = 0 := by
    have e : bracket f r = bracket f g - bracket f (a • f) := by
      simp [r,bracket,mul_sub,sum_sub_distrib]
    rw [e,bracket_scale,bracket_self,sub_eq_zero]
    exact (div_mul_cancel₀ _ (by exact_mod_cast h0)).symm
  have kill (v : Label X) : bracket f (shift v r) = 0 := by
    have eig (u : Label X) (hu : u ∈ H) :
        ∃ c : ℂ, shift u f = c • f ∧ shift u r = c • r := by
      obtain ⟨c,hc,e⟩ := (show ∃ c : ℂ, c ≠ 0 ∧ shift u f = c • f from he hu)
      refine ⟨c,e,?_⟩
      rw [show r=g-a • f from rfl,shift_sub,shift_scale,e,j u hu c e,
        smul_sub,smul_comm a]
    by_contra no
    have hv : v∈H := (le_of_eq hm) (show v ∈ perp H from fun u hu => by
      obtain ⟨c,e,t⟩ := eig u hu
      exact commutes hn e t no)
    obtain ⟨c,_,h⟩ := eig v hv
    exact no (by rw [h,bracket_scale,hz,mul_zero])
  have e := parseval f r
  simp only [kill,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sum_const_zero] at e
  have hr := (mul_eq_zero.mp e.symm).resolve_left
    (by exact_mod_cast (Fintype.card_pos (α:=X)).ne')
  exact ⟨a,sub_eq_zero.mp ((mass_zero _).mp ((mul_eq_zero.mp hr).resolve_left h0))⟩


end
end AbelPauli
#print axioms AbelPauli.lagrangian
#print axioms AbelPauli.update
#print axioms AbelPauli.one_line
