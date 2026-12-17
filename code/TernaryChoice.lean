import TernaryGame

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

variable {v : Node} {gs : List Sym} {es : List Edge} {c : Cover} {D : Objective n} {q : Aim}

def choice (n l : ℕ) (v : Node) (e : Edge) := lin (v.f.L n l) (dig l e.x)

theorem reduce (D : Objective n) (d : ℕ) (b : FitsFrame n r l v.f)
    (sg : gs.all (symOK n r l v)=true) (cv : coverOK l gs es 0 l c=true)
    (s : W r) (w : V n) (hw : Ahead (v.f.H n r) w) :
    ∃ e ∈ es, ∃ t : W r,
      score v.adaptive (code t)=score v.adaptive (code s) ∧
      D.branch d (v.f.H n r) s w=D.branch d (v.f.H n r) t (choice n l v e) ∧
      D.fixed d (sn (v.f.H n r) w)=D.fixed d (sn (v.f.H n r) (choice n l v e)) := by
  let k := v.f.H n r
  let u := v.f.L n l
  have g := b.chart.good
  have hl := b.bound
  have gen := List.all_eq_true.mp sg
  have aux (x : W l) (hx : x≠0) (s : W r) :
      ∃ e ∈ es, ∃ t : W r,
        score v.adaptive (code t)=score v.adaptive (code s) ∧
        D.branch d k s (lin u x)=D.branch d k t (choice n l v e) ∧
        D.fixed d (sn k (lin u x))=D.fixed d (sn k (choice n l v e)) := by
    generalize z : code x=j
    induction j using Nat.strong_induction_on generalizing s x with
    | h j ih =>
      rcases coverage cv (by omega) (fun a h => symlen (gen a h)) x hx with
        ⟨e,he,y⟩|⟨a,ha,decrease⟩
      · exact ⟨e,he,s,rfl,by rw [choice,y],by rw [choice,y]⟩
      obtain ⟨P,t,zz,rel,p,tr⟩ := sym_transport b (gen _ ha) x s
      have hy : rowMap a.g x≠0 := by
        intro y
        apply (rel.ahead g (b.chart.ahead hx)).2
        rw [tr,y,map_zero,add_zero]
        exact ⟨_,rfl⟩
      obtain ⟨e,he,o,h0,h1,h2⟩ := ih _ (decrease.trans_eq z) _ hy t rfl
      obtain ⟨u1,u2⟩ := D.branches d g g rel (b.chart.ahead hx) (b.chart.ahead hy) tr
      exact ⟨e,he,o,h0.trans p,u1.trans h1,u2.trans h2⟩
  obtain ⟨x,y,hx,hw'⟩ := b.chart.exhaust hw
  obtain ⟨e,he,t,a,b',d'⟩ := aux x hx s
  obtain ⟨u1,u2⟩ := D.branches d g g (rel_refl _ s) hw (b.chart.ahead hx) (z:=y) hw'
  exact ⟨e,he,t,a,u1.trans b',u2.trans d'⟩

structure Correct (D : Objective n) (q : Aim) (r d : ℕ) (v : Node) : Prop where
  good : Good (v.f.H n r)
  adaptive : ∀ s : W r,D.adaptive d (v.f.H n r) s=promise q v s
  fixed : D.fixed d (v.f.H n r)=read q v.fixed

theorem evaluate {e : Edge} (b : FitsFrame n r l v.f) (m : 2<l)
    (h : edgeOK n r l v.f e=true) (y : Correct D q (r+1) d e.child) :
    Ahead (v.f.H n r) (choice n l v e) ∧
    (∀ s, D.branch d (v.f.H n r) s (choice n l v e)=read q (value r (code s) e)) ∧
    D.fixed d (sn (v.f.H n r) (choice n l v e))=read q e.child.fixed := by
  obtain ⟨hx,len,P,u⟩ := edge_transport b m h
  have a := b.chart.ahead hx
  have j := b.chart.good.next a
  have bd := b.bound
  refine ⟨a,fun s => ?_,(D.fixed_rel d y.good j (u 0)).symm.trans y.fixed⟩
  rw [value_eq _ _ _ len (by omega)]
  exact sum_congr rfl fun t _ => (D.adv_rel d y.good j (u (sn s t))).symm.trans (y.adaptive _)

end

end Ternary
#print axioms Ternary.reduce
#print axioms Ternary.evaluate
