import TernaryLanes

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

def unpackV (n x : ℕ) : V n :=
  (fun i => slot x (2*i.val),fun i => slot x (2*i.val+1))

def area (v w : V n) : F := dot v.1 w.2 - dot v.2 w.1

def rows (n r : ℕ) (a : List ℕ) : Fin r → V n := fun i => unpackV n (atN a i)

def Frame.H (f : Frame) (n r : ℕ) := rows n r f.k
def Frame.L (f : Frame) (n l : ℕ) := rows n l f.u

variable {M : Type} [AddCommGroup M] [Module F M]

def lin (a : Fin r → M) : W r →ₗ[F] M where
  toFun x := ∑ i, x i • a i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [smul_sum,smul_smul]

theorem lin_apply (a : Fin r → M) (x : W r) : lin a x=∑ i, x i • a i := rfl

def rowMap (a : List ℕ) (x : W r) : W r :=
  lin (fun j : Fin r => dig r (atN a j)) x

theorem mix_rows {a : List ℕ} (ha : Clean a) (e : a.length=r) (h : r≤12) (x : ℕ) :
    unpackV n (mix x a) = lin (rows n r a) (dig r x) := by
  ext i <;>
    simp only [lin_apply,rows,unpackV,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
      sum_apply,Pi.smul_apply,smul_eq_mul,slot_mix ha e h]

theorem mix_matrix {a : List ℕ} (e : a.length=r) (h : r≤12) (x : ℕ) :
    dig r (mul r (a.map (wide r)) x) = rowMap a (dig r x) := by
  have t : Clean (a.map (wide r)) := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact wide_fits r w
  rw [mul,dig_small]
  funext i
  rw [lanes,slot_mix t (by simpa using e) h,rowMap,lin_apply,sum_apply]
  apply sum_congr rfl
  intro j _
  rw [atN_map (by rw [e]; exact j.isLt),Pi.smul_apply,smul_eq_mul]
  exact congrArg _ (congrFun (lanes_wide r (atN a j)) i)

theorem unpack_eq {v w : ℕ} (e : small (2*n) v=small (2*n) w) :
    unpackV n v=unpackV n w := by
  have t := congrArg (dig (2*n)) e
  rw [dig_small,dig_small] at t
  apply Prod.ext
  · funext i; exact congrFun t ⟨2*i.val,by omega⟩
  · funext i; exact congrFun t ⟨2*i.val+1,by omega⟩

theorem unpack_add {x y b c : ℕ} (h : fits b x) (g : fits c y) (a : b+c<64) :
    unpackV n (x+y)=unpackV n x + unpackV n y := by
  ext i <;> simp [unpackV,slot_add h g a]

theorem unpack_twice {x : ℕ} (h : fits 2 x) :
    unpackV n (2*x)=2 • unpackV n x := by
  rw [two_mul,two_smul,unpack_add h h (by decide)]

theorem raw_skip (x i : ℕ) : raw x (i+2)=raw (x/4096) i := by
  rw [raw,raw,Nat.div_div_eq_div_mul,pow_add,mul_comm (64^i)];rfl

theorem slot_skip (x i : ℕ) : slot x (i+2)=slot (x/4096) i := by
  rw [slot,slot,raw_skip]

theorem area_eq (v w : V n) :
    area v w=∑ i, (v.1 i*w.2 i - v.2 i*w.1 i) := by
  rw [area,dot,dot,sum_sub_distrib]

theorem symp_eq (n x y : ℕ) :
    (symp n x y : F)=area (unpackV n x) (unpackV n y) := by
  rw [area_eq]
  induction n generalizing x y with
  | zero => simp [symp]
  | succ n ih =>
    rw [symp,ZMod.natCast_mod,Fin.sum_univ_succ]
    push_cast
    rw [ih]
    congr 1
    · have h : (2:F) = -1 := by decide
      simp only [unpackV,Fin.val_zero,mul_zero,zero_add,slot,raw,pow_zero,pow_one,Nat.div_one,h]
      ring
    · refine sum_congr rfl (fun i _ => ?_)
      simp only [unpackV,Fin.val_succ,Nat.mul_succ,show 2*i.val+2+1=2*i.val+1+2 by omega,slot_skip]

theorem area_zero (x : V n) : area x x=0 := by
  rw [area_eq]; simp [mul_comm]

theorem area_flip (x y : V n) : area y x= -area x y := by
  rw [area_eq,area_eq,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem area_add (x y z : V n) : area (x+y) z=area x z+area y z := by
  simp only [area_eq,Prod.fst_add,Prod.snd_add,Pi.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem area_scale (c : F) (x y : V n) : area (c • x) y=c*area x y := by
  simp only [area_eq,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

def form (y : V n) : V n →ₗ[F] F where
  toFun x := area x y
  map_add' _ _ := area_add _ _ _
  map_smul' _ _ := area_scale _ _ _

theorem area_lin (a : Fin r → V n) (x : W r) (y : V n) :
    area (lin a x) y = ∑ i, x i*area (a i) y := by
  change form y _ = _
  rw [lin_apply,map_sum]
  exact sum_congr rfl fun _ _ => area_scale _ _ _

theorem area_lin' (a : Fin r → V n) (x : W r) (y : V n) :
    area y (lin a x) = ∑ i, x i*area y (a i) := by
  rw [area_flip,area_lin,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [area_flip (a i),mul_neg]

def Iso (a : Fin r → V n) := ∀ i j, area (a i) (a j)=0

end

end Ternary
#print axioms Ternary.mix_rows
#print axioms Ternary.symp_eq
