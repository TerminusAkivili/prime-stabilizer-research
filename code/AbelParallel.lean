import AbelEffect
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

def Parallel {I : Type} (F : I → Op X Y) :=
  ∀ i j,F i≠0 → F j≠0 → ∀ u v, links (F i) u v → links (F j) u v

theorem Parallel.checks_eq {I : Type} {F : I → Op X Y}
    (p : Parallel F) {i j : I} (hi : F i≠0) (hj : F j≠0) : checks (F i)=checks (F j) := by
  ext u
  rw [check_iff,check_iff]
  exact ⟨p i j hi hj _ _,p j i hj hi _ _⟩

omit [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] in
theorem pre_live (h : B.comp A≠0) : A≠0 := fun z => h (by rw [z];simp)
omit [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] in
theorem post_live (h : B.comp A≠0) : B≠0 := fun z => h (by rw [z];simp)

theorem Parallel.seq {I J : Type} {F : I → Op X Y} {G : J → Op Y Z}
    (p : Parallel F) (q : Parallel G) (h : ∀ i,Safe (F i)) (g : ∀ j,Safe (G j)) :
    Parallel (fun t : I × J => (G t.2).comp (F t.1)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ n m x z r
  have a := Live.mk (h i) (pre_live n)
  have b := Live.mk (g j) (post_live n)
  obtain ⟨y,s,t⟩ := (a.compose_iff b n).mp r
  exact (p i k a.ne (pre_live m) _ _ s).comp (q j l b.ne (post_live m) _ _ t)

theorem Parallel.after {J : Type} {G : J → Op Y Z}
    (p : Parallel G) (q : ∀ j,Safe (G j)) (a : Safe A) :
    Parallel (fun j => (G j).comp A) := by
  intro i j n m x z r
  obtain ⟨y,s,t⟩ := (Live.compose_iff ⟨a,pre_live n⟩ ⟨q i,post_live n⟩ n).mp r
  exact s.comp (p i j (post_live n) (post_live m) _ _ t)

theorem echo (u a : Label X) : links (op a) u u :=
  link_iff.mpr ⟨skew u a,dne _ _,fun f => swap u a f⟩

theorem links.scale (h : links A u v) (c : ℂ) : links (c • A) u v := by
  obtain ⟨d,nd,p⟩ := link_iff.mp h
  exact link_iff.mpr ⟨d,nd,by intro f; simp only [LinearMap.smul_apply,shift_scale,p,smul_comm c d]⟩

theorem parallel_read (X Y : Type) [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] :
    Parallel (fun x : X => rows (Y:=Y) x) := by
  intro i j _ _ u v h
  have p : rows (Y:=Y) j=(rows i).comp (op (((j-i,0),0):Label (X × Y))) := by
    apply LinearMap.ext; intro f;funext y
    change f (j,y)=(0:Dual (X×Y)) (i,y)*f (i+(j-i),y+0)
    rw [show i+(j-i)=j by abel,add_zero];simp
  dsimp only
  rw [p]
  exact (echo _ _).comp h

theorem parallel_split {I : Type} [AddCommGroup I] (s : X →+ I) (z : I → X) :
    Parallel (fun i => pull s.ker.subtype (z i)) := by
  intro i j _ _ u v h
  have p : pull s.ker.subtype (z j)=(pull s.ker.subtype (z i)).comp (op (z j-z i,0)) := by
    ext f y
    simp [pull,op,shift]
    congr 1;abel
  dsimp only
  rw [p];exact (echo _ _).comp h

omit [Fintype Y] in
theorem parallel_mask (s : X →+ Y) : Parallel (fun i => clip s i) := by
  intro i j hi hj u v h
  have pre (j : Y) (n : clip s j≠0) : ∃ x,s x=j := by
    by_contra! no
    exact n (by ext f x;simp [clip,no])
  obtain ⟨x,hx⟩ := pre i hi
  obtain ⟨y,hy⟩ := pre j hj
  have p : clip s j=(op (x-y,0)).comp ((clip s i).comp (op (y-x,0))) := by
    apply LinearMap.ext;intro f;funext t
    have e : s (t+(x-y))=i ↔ s t=j := by
      rw [map_add,map_sub,hx,hy,show s t+(i-j)=s t-j+i by abel,add_eq_right,sub_eq_zero]
    change (if s t=j then f t else 0)=(0:Dual X) t *
      (if s (t+(x-y))=i then (0:Dual X) (t+(x-y))*f (t+(x-y)+(y-x)) else 0)
    rw [e,show t+(x-y)+(y-x)=t by abel];simp
  dsimp only
  rw [p];exact ((echo _ _).comp h).comp (echo _ _)

end
end AbelPauli
#print axioms AbelPauli.Parallel.seq
#print axioms AbelPauli.parallel_mask
