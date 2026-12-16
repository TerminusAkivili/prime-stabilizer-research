/- Replace the continuity step by an eight-point interpolation identity.
Each rational row below is checked over the complex numbers. -/
import SevenLinear
namespace SevenInterpolation
open SevenLinear
noncomputable section
set_option maxHeartbeats 4000000

theorem interpolate (f : ℕ → ℂ) (h : ∀ r : ℂ, F 1 r ≠ 0 → column f 1 r = 0)
    (x y : ℂ) : column f x y = 0 := by
  have h2 := h 2 (by norm_num [F])
  have h3 := h 3 (by norm_num [F])
  have h4 := h 4 (by norm_num [F])
  have h5 := h 5 (by norm_num [F])
  have h6 := h 6 (by norm_num [F])
  have h7 := h 7 (by norm_num [F])
  have h8 := h 8 (by norm_num [F])
  have h9 := h 9 (by norm_num [F])
  unfold column at h2 h3 h4 h5 h6 h7 h8 h9
  have k0 : f 0 = 0 := by
    linear_combination (36)*h2 + (-168)*h3 + (378)*h4 + (-504)*h5 + (420)*h6 + (-216)*h7 + (63)*h8 + (-8)*h9
  have k1 : f 1 = 0 := by
    linear_combination (-3349/70)*h2 + (3769/15)*h3 + (-11937/20)*h4 + (821)*h5 + (-4189/6)*h6 + (1821/5)*h7 + (-2147/20)*h8 + (481/35)*h9
  have k2 : f 2 = 0 := by
    linear_combination (1063/40)*h2 + (-27341/180)*h3 + (381)*h4 + (-2171/4)*h5 + (34039/72)*h6 + (-5019/20)*h7 + (1499/20)*h8 + (-349/36)*h9
  have k3 : f 3 = 0 := by
    linear_combination (-5767/720)*h2 + (2194/45)*h3 + (-30809/240)*h4 + (3413/18)*h5 + (-24433/144)*h6 + (1379/15)*h7 + (-20089/720)*h8 + (329/90)*h9
  have k4 : f 4 = 0 := by
    linear_combination (17/12)*h2 + (-1303/144)*h3 + (149/6)*h4 + (-1823/48)*h5 + (1259/36)*h6 + (-931/48)*h7 + (6)*h8 + (-115/144)*h9
  have k5 : f 5 = 0 := by
    linear_combination (-53/360)*h2 + (703/720)*h3 + (-111/40)*h4 + (631/144)*h5 + (-299/72)*h6 + (189/80)*h7 + (-269/360)*h8 + (73/720)*h9
  have k6 : f 6 = 0 := by
    linear_combination (1/120)*h2 + (-41/720)*h3 + (1/6)*h4 + (-13/48)*h5 + (19/72)*h6 + (-37/240)*h7 + (1/20)*h8 + (-1/144)*h9
  have k7 : f 7 = 0 := by
    linear_combination (-1/5040)*h2 + (1/720)*h3 + (-1/240)*h4 + (1/144)*h5 + (-1/144)*h6 + (1/240)*h7 + (-1/720)*h8 + (1/5040)*h9
  simp [column,k0,k1,k2,k3,k4,k5,k6,k7]

theorem extend (f g : ℕ → ℂ) (z : ℂ)
    (h : ∀ r, F 1 r ≠ 0 → column f 1 r = z * column g 1 r) (x y : ℂ) :
    column f x y = z * column g x y := by
  have e (u v : ℂ) : column (fun j => f j - z*g j) u v = column f u v - z*column g u v := by
    unfold column
    ring
  apply sub_eq_zero.mp
  rw [← e]
  refine interpolate _ (fun r hr => ?_) x y
  rw [e,h r hr,sub_self]

#print axioms extend
end
end SevenInterpolation
