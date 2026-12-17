import TernaryAction

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

theorem raw_even (x i : ℕ) : raw x (2*i)=x/4096^i%64 := by
  rw [raw,pow_mul];rfl

theorem raw_odd (x i : ℕ) : raw x (2*i+1)=x/4096^i/64%64 := by
  rw [raw,pow_succ,pow_mul,Nat.div_div_eq_div_mul];rfl

theorem site_lt (a v : ℕ) : site a v<4096 := by unfold site;dsimp;omega

theorem site_fit (a v : ℕ) : fits 2 (site a v) := by
  unfold site
  dsimp
  apply push_fits (by omega) (by decide)
  intro i
  exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _ |>.trans (by omega))

theorem move_clean (p : List ℕ) (v : ℕ) : fits 2 (move v p) := by
  induction p with
  | nil => intro i;simp [move,raw]
  | cons a p ih =>
    intro i
    rw [move]
    have h := site_lt a v
    match i with
    | 0 => rw [raw_zero];unfold site;dsimp;omega
    | 1 => rw [raw_step,raw_zero];unfold site;dsimp;omega
    | j+2 =>
      rw [raw_skip,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,zero_add]
      exact ih j

theorem move_div {p : List ℕ} {i : ℕ} (hi : i<p.length) (v : ℕ) :
    move v p/4096^i%4096=site (atN p i) v := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a p ih =>
    rw [move]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (site_lt _ _)];rfl
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (site_lt _ _),zero_add]
      exact ih (by simpa using hi)

theorem site_xy (x a y : ℕ) (e : x%4096=site a y) :
    (↑(x%64):F) = localX a (slot y (2*block a)) (slot y (2*block a+1)) ∧
    (↑(x/64%64):F) = localZ a (slot y (2*block a)) (slot y (2*block a+1)) := by
  unfold site at e
  rw [slot,slot,raw_even,raw_odd]
  generalize y/4096^block a = z at e ⊢
  dsimp only at e
  have q : x%64 = (z%64*(a%3)+z/64%64*(a/3%3))%3 := by
    rw [← Nat.mod_mod_of_dvd x (by decide : 64 ∣ 4096),e,Nat.add_mul_mod_self_left]
    omega
  have t : x/64%64 = (z%64*(a/9%3)+z/64%64*(a/27%3))%3 := by
    rw [← Nat.mod_mul_left_div_self x 64 64,show 64*64=4096 by rfl,e,Nat.add_mul_div_left _ _ (by decide)]
    omega
  rw [q,t]
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,localX,localZ,tr,pow_zero,Nat.div_one]
  constructor <;> rw [mul_comm,mul_comm (↑(z/64%64):F)] <;> rfl

theorem move_op {p : List ℕ} (h : permOK n p=true) :
    ∃ P : Action n, ∀ v, unpackV n (move v p)=P.op (unpackV n v) := by
  obtain ⟨e,t⟩ := read_perm h
  have len := eq_of_beq (andB (andB h).1).1
  let q := fun i => (t i).2
  refine ⟨⟨LinearEquiv.ofBijective _ (symp_bij _ (relabel_area e q)),relabel_area e q,relabel_mark e q⟩,?_⟩
  intro v
  have g (i : Fin n) := site_xy _ _ _ (move_div (p:=p) (i:=i.val) (by omega) v)
  change unpackV _ _=relabel _ _ _
  ext i
  · rw [unpackV]
    simp only [slot,raw_even]
    have w := (g i).1
    rw [(t i).1] at w
    exact w
  · rw [unpackV]
    simp only [slot,raw_odd]
    have w := (g i).2
    rw [(t i).1] at w
    exact w

theorem mark_eq (n x : ℕ) : seed n x=mark (unpackV n x) := by
  unfold mark
  induction n generalizing x with
  | zero => simp [seed]
  | succ n ih =>
    rw [seed,Fin.prod_univ_succ,ih]
    have test (a : ℕ) : (a%3==0)=true ↔ (a:F)=0 := by
      rw [beq_iff_eq,← ZMod.val_natCast,ZMod.val_eq_zero]
    simp only [unpackV,Bool.and_eq_true,test,Fin.val_zero,mul_zero,zero_add,
      show slot x 0=↑(x%64) from by rw [slot,raw_zero],show slot x 1=↑(x/64%64) from rfl,Fin.val_succ,
      Nat.mul_succ,show ∀ j : ℕ, 2*j+2+1=2*j+1+2 from fun j => by omega,slot_skip]
    split <;> simp_all <;> rfl

end

end Ternary
#print axioms Ternary.move_op
#print axioms Ternary.mark_eq
