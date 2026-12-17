import PlanarBill
open Real Finset
open scoped Classical
namespace Planar
noncomputable section
variable {α β γ : Type} [Fintype α]

def projLog (a : α → β) := log ((univ.image a).card:ℝ)
def cutLog (a : α → β) (b : α → γ) := projLog a+projLog b-dim α

theorem proj_le_domain [Nonempty α] (a : α → β) : projLog a ≤ dim α := by
  have hn : (univ.image a).Nonempty := univ_nonempty.image _
  have hp : 0 < ((univ.image a).card:ℝ) := by exact_mod_cast card_pos.mpr hn
  exact log_le_log hp (by exact_mod_cast (card_image_le.trans_eq card_univ))

theorem proj_le_target [Fintype β] [Nonempty α] (a : α → β) : projLog a ≤ dim β := by
  have hp : 0 < ((univ.image a).card:ℝ) :=
    by exact_mod_cast card_pos.mpr (univ_nonempty.image _)
  exact log_le_log hp (by exact_mod_cast card_le_univ _)

theorem proj_comp [Fintype γ] [Nonempty α] (a : α → γ) (b : γ → β) :
    projLog (b ∘ a) ≤ dim γ := by
  have hp : 0 < ((univ.image (b ∘ a)).card:ℝ) :=
    by exact_mod_cast card_pos.mpr (univ_nonempty.image _)
  apply log_le_log hp
  apply Nat.cast_le.mpr
  rw [← image_image]
  exact card_image_le.trans (card_le_univ _)

theorem cut_le [Fintype β] [Nonempty α] (a : α → β) (b : α → γ) : cutLog a b ≤ dim β := by
  unfold cutLog
  linarith [proj_le_target a,proj_le_domain b]

/-- Gaussian cut weights at the four points. A singleton or its
complement is a single cut. The only other cuts separate the two
horizontal sides or the two vertical sides. -/
def integral4 {L : Type} [Fintype L] {A B C D : Type} (u : Corner)
    (a : L → A) (b : L → B) (c : L → C) (d : L → D) :=
  (u.x+u.y-1)*(cutLog a (fun i => (b i,c i,d i)) +
     cutLog b (fun i => (a i,c i,d i)) + cutLog c (fun i => (a i,b i,d i)) +
     cutLog d (fun i => (a i,b i,c i))) +
  (2-2*u.x)*cutLog (fun i => (a i,b i)) (fun i => (c i,d i)) +
  (2-2*u.y)*cutLog (fun i => (a i,d i)) (fun i => (b i,c i))

theorem rectangle_quadrature {s h v : ℝ} (u : Corner)
    (top : 2*s+v=2*u.x) (left : 2*s+h=2*u.y) (diag : 2*s+h+v=2) :
    s=u.x+u.y-1 ∧ h=2-2*u.x ∧ v=2-2*u.y := by
  constructor <;> [linarith; constructor <;> linarith]

variable {F : Type} [Field F] [Fintype F] {u : Corner}

/-- Item 2, restricted to additive permutation graphs on a rectangle.
All four projection maps are displayed. -/
def GraphRule (r : FourChart u) (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ z : Equiv.Perm (Pair F), (∀ a b, z (a+b) = z a+z b) →
  r.val (site (permK z)) =
    exp (integral4 u (fun i => (z i).1) (fun i => (z i).2) Prod.fst Prod.snd/u.wid)

theorem sides {t : F} (h : special t) :
    cutLog (fun i => ((shearMap t i).1, i.2))
      (fun i => ((shearMap t i).2, i.1)) ≤ dim F := by
  have p := dim_prod F F
  unfold cutLog
  rcases h with rfl|rfl
  · have q := proj_comp (Prod.fst : Pair F → F) (fun a => (-a,a))
    have eq : (fun i : Pair F => ((shearMap (1:F) i).2,i.1)) =
        (fun a : F => (-a,a)) ∘ Prod.fst := by
      funext i
      simp [shearMap,PrimeWitness.shear]
    rw [eq]
    linarith [proj_le_target (fun i : Pair F => ((shearMap (1:F) i).1,i.2))]
  · have q := proj_comp (Prod.snd : Pair F → F) (fun a => (-a,a))
    have eq : (fun i : Pair F => ((shearMap (-1:F) i).1,i.2)) =
        (fun a : F => (-a,a)) ∘ Prod.snd := by
      funext i
      simp [shearMap,PrimeWitness.shear]
    rw [eq]
    linarith [proj_le_target (fun i : Pair F => ((shearMap (-1:F) i).2,i.1))]

theorem integral_bound {t : F} (h : special t) (u : Corner) :
    integral4 u (fun i => (shearMap t i).1) (fun i => (shearMap t i).2)
      Prod.fst Prod.snd ≤ (2+2*u.y)*dim F := by
  let a (i : Pair F) := (shearMap t i).1
  let b (i : Pair F) := (shearMap t i).2
  have hs : 0 ≤ u.x+u.y-1 := by
    have bound := u.width_ge
    unfold Corner.wid at bound
    linarith
  have hx : 0 ≤ 2-2*u.x := by linarith [u.horiz]
  have hy : 0 ≤ 2-2*u.y := by linarith [u.vert]
  have e := add_le_add
    (add_le_add (add_le_add (cut_le a (fun i => (b i,i.1,i.2)))
      (cut_le b (fun i => (a i,i.1,i.2))))
      (cut_le Prod.fst (fun i => (a i,b i,i.2))))
      (cut_le Prod.snd (fun i => (a i,b i,i.1)))
  have top := cut_le (fun i => (a i,b i)) (fun i => (i.1,i.2))
  rw [dim_prod] at top
  unfold integral4
  dsimp only [a,b] at e top
  linarith only [mul_le_mul_of_nonneg_left e hs, mul_le_mul_of_nonneg_left top hx,
    mul_le_mul_of_nonneg_left (sides h) hy]

def shearSaving (u : Corner) (ell : ℝ) := 2*(1-u.y)*ell/u.wid
def swapSaving (u : Corner) (ell : ℝ) := 4*(1-u.y)*ell/u.wid

theorem price_shear {r : FourChart u} (rule : GraphRule r F) {t : F} (h : special t) :
    r.val (site (permK (shearMap t))) ≤ exp (4*dim F/u.wid-shearSaving u (dim F)) := by
  have add (a b : Pair F) : shearMap t (a+b) = shearMap t a+shearMap t b := by
    ext <;> simp [shearMap,PrimeWitness.shear] <;> ring
  rw [rule _ add]
  apply exp_le_exp.mpr
  refine (div_le_div_of_nonneg_right (integral_bound h u) u.width_pos.le).trans ?_
  exact le_of_eq (by unfold shearSaving; ring)

theorem price_swap (r : FourChart u) (F : Type) [Fintype F] [Nonempty F] :
    r.val (site (permK (Equiv.prodComm F F))) ≤ exp (4*dim F/u.wid-swapSaving u (dim F)) := by
  rw [swap_wire,r.reverse]
  exact le_of_eq (by congr 1; unfold swapSaving; ring)

theorem byDiff_cost [DecidableEq F] (r : FourChart u) (h m : ℕ) (rule : GraphRule r F) :
    (Design.byDiff F h m).allowed u r (shearSaving u (dim F)) := by
  intro c k _ i hi
  exact price_shear rule (mem_filter.mp hi).2

theorem byOrder_cost [DecidableEq F] (r : FourChart u) (d : F) (h m : ℕ) :
    (Design.byOrder d h m).allowed u r (swapSaving u (dim F)) := fun _ _ _ _ _ => price_swap _ _

end
end Planar
#print axioms Planar.byDiff_cost
#print axioms Planar.byOrder_cost

