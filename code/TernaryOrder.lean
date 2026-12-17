import TernaryFFT

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

theorem rotation (b c d x y z : ℤ) : rot c d b x y z=rot b c d x y z := by
  unfold rot
  ac_rfl

theorem roll (a b c d x y z : ℤ) :
    orderOK a c d b x y z=orderOK a b c d x y z := by
  unfold orderOK
  rw [rotation b c d,rotation c b a,rotation a d c,rotation d a b]
  ac_rfl

theorem switch (a b c d x y z : ℤ) :
    orderOK b a d c x y z=orderOK a b c d x y z := by
  unfold orderOK
  ac_rfl

theorem kind_roll (m a b c d : ℤ) : kind m a c d b=kind m a b c d := by
  have u : (a==0 || c==0 || d==0 || b==0)=(a==0 || b==0 || c==0 || d==0) := by ac_rfl
  let w := m*m
  have p (t : Bool) : (t || a==w || c==w || d==w || b==w)=(t || a==w || b==w || c==w || d==w) :=
    by ac_rfl
  unfold kind
  dsimp only
  rw [u,p,roll (9*a) (9*b),roll (49*a) (49*b),roll (49*a) (49*b)]

theorem kind_switch (m a b c d : ℤ) : kind m b a d c=kind m a b c d := by
  have u : (b==0 || a==0 || d==0 || c==0)=(a==0 || b==0 || c==0 || d==0) := by ac_rfl
  let w := m*m
  have p (t : Bool) : (t || b==w || a==w || d==w || c==w)=(t || a==w || b==w || c==w || d==w) :=
    by ac_rfl
  unfold kind
  dsimp only
  rw [u,p,switch (9*a) (9*b),switch (49*a) (49*b),switch (49*a) (49*b)]

section
variable {M : Type} [AddCommGroup M] [Module F M]

theorem triple_zero (x : M) : x+x+x=0 := by
  have t : (1:F)+1+1=0 := by decide
  have z := congrArg (fun a : F => a • x) t
  simpa only [add_smul,one_smul,zero_smul] using z

theorem twice (x : M) : 2 • x= -x := by
  rw [two_smul]; exact eq_neg_of_add_eq_zero_left (triple_zero x)

def measure (p : M → ℤ) (m : ℤ) (x z : M) := kind m (p z) (p x) (p (x+z)) (p (x+2 • z))

def step (b : Bool) (a : M × M) : M × M :=
  if b then (a.2,-a.1) else (a.1+a.2,a.2)

def path (a : M × M) : List Bool → M × M
  | [] => a
  | b::t => step b (path a t)

theorem step_kind (p : M → ℤ) (m : ℤ) (h : ∀ t,p (-t)=p t) (a : M × M) (b : Bool) :
    measure p m (step b a).1 (step b a).2=measure p m a.1 a.2 := by
  rcases a with ⟨x,z⟩
  cases b
  · change measure p m (x+z) z=_
    have t : x+z+2 • z=x := by rw [twice,add_neg_cancel_right]
    simp only [measure,t,show x+z+z=x+2 • z by rw [two_smul,add_assoc],kind_roll]
  · change measure p m z (-x)=measure p m x z
    have t : z+-x= -(x+2 • z) := by rw [twice];abel
    have u : z+2 • (-x)=x+z := by rw [twice];abel
    rw [measure,measure,t,u,h,h,kind_switch]

theorem path_kind (p : M → ℤ) (m : ℤ) (h : ∀ t,p (-t)=p t) (a : M × M) (l : List Bool) :
    measure p m (path a l).1 (path a l).2=measure p m a.1 a.2 := by
  induction l with
  | nil => rfl
  | cons b t ih => rw [path,step_kind _ _ h,ih]

def base : (F × F) × (F × F) := ((1,0),(0,1))

def coeff2 (u : F × F) (x z : M) := u.1 • x + u.2 • z

theorem path_map (x z : M) (l : List Bool) :
    path (x,z) l = (coeff2 (path base l).1 x z,coeff2 (path base l).2 x z) := by
  induction l with
  | nil => simp [coeff2,path,base]
  | cons b t ih =>
    rw [path,path,ih]
    cases b <;> simp [step,coeff2,add_smul,neg_smul] <;> abel

def words : List (List Bool) := [[],
  [false],
  [true],
  [false,false],
  [true,false],
  [false,true],
  [true,true],
  [true,false,false],
  [false,true,false],
  [true,true,false],
  [false,false,true],
  [true,false,true],
  [true,true,true],
  [false,true,false,false],
  [true,true,false,false],
  [false,false,true,false],
  [true,false,true,false],
  [true,true,true,false],
  [false,true,false,true],
  [true,true,false,true],
  [false,false,true,false,false],
  [true,false,true,false,false],
  [true,true,false,true,false],
  [false,false,true,false,true]]

set_option maxHeartbeats 1000000 in
theorem all_bases : ∀ a b c d : F,a*d-b*c=1 →
    words.any (fun t => path base t==((a,b),(c,d)))=true := by decide +kernel

theorem oriented (p : M → ℤ) (m : ℤ) (h : ∀ t,p (-t)=p t)
    (x z : M) (a b c d : F) (det : a*d-b*c=1) :
    measure p m (a • x+b • z) (c • x+d • z) = measure p m x z := by
  obtain ⟨t,_,e⟩ := List.any_eq_true.mp (all_bases a b c d det)
  have q := path_kind p m h (x,z) t
  rw [path_map,eq_of_beq e] at q
  exact q
end

end

end Ternary
#print axioms Ternary.oriented
