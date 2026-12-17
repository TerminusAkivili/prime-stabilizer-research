import TernaryCover

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

structure FitsFrame (n r l : ℕ) (f : Frame) : Prop where
  bound : 2*r+l≤12
  dim : 2*n=2*r+l
  test : frameOK n r l f=true

variable {f : Frame} {v : Node} {g : Sym} {e : Edge}

theorem FitsFrame.chart (b : FitsFrame n r l f) : Chart (f.H n r) (f.L n l) :=
  read_chart b.dim b.test

theorem FitsFrame.size (b : FitsFrame n r l f) :
    f.k.length=r ∧ f.u.length=l ∧ Clean f.k ∧ Clean f.u := by
  have a := b.test
  simp only [frameOK,Bool.and_eq_true,beq_iff_eq] at a
  obtain ⟨⟨⟨⟨⟨sk,su⟩,_⟩,c⟩,_⟩,_⟩ := a
  have h : Clean (f.k++f.u++f.d) := by
    intro x hx
    have p := eq_of_beq (List.all_eq_true.mp c x hx)
    exact p ▸ wide_fits _ _
  exact ⟨sk,su,fun t ht => h t (by simp [ht]),fun t ht => h t (by simp [ht])⟩

theorem FitsFrame.last (b : FitsFrame n r l f) (e : Edge) (hx : e.x<3^l) :
    unpackV n (lastRow l f e.x)=lin (f.L n l) (dig l e.x) := by
  rw [lastRow,Nat.mod_eq_of_lt hx]
  have := b.bound
  exact mix_rows b.size.2.2.2 b.size.2.1 (by omega) e.x

theorem edge_transport (b : FitsFrame n r l f) (m : 2<l)
    (ok : edgeOK n r l f e=true) :
    dig l e.x≠0 ∧ e.a.length=r+1 ∧ ∃ P : Action n, ∀ s : W (r+1),
      Rel P (e.child.f.H n (r+1)) (sn (f.H n r) (lin (f.L n l) (dig l e.x))) (times e.a s) s := by
  simp only [edgeOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨pos,lt⟩,pg⟩,sz⟩,eq⟩ := ok
  obtain ⟨P,mp⟩ := move_op pg
  have bound := b.bound
  have sk := b.size.1
  let k := f.k ++ [lastRow l f e.x]
  have len : k.length=r+1 := by simp [k,sk]
  have clean : Clean (k.map (fun a => move a e.p)) := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact move_clean _ _
  have chart : rows n (r+1) (k.map (fun a => move a e.p)) =
      fun i => P.op (sn (f.H n r) (lin (f.L n l) (dig l e.x)) i) := by
    rw [← b.last e lt,Frame.H,← rows_sn sk n]
    funext i
    rw [rows,atN_map (by rw [len]; exact i.isLt),mp];rfl
  refine ⟨fun t => ?_,sz,P.symm,fun s i => ⟨dig (r+1) (atN e.a i),?_,rfl⟩⟩
  · rw [← code_dig lt,t,code_zero] at pos;omega
  · have p := unpack_eq (eq_of_beq (allN_get eq i.isLt))
    rw [mix_rows clean (by rw [List.length_map,len]) (by omega),chart] at p
    apply P.op.symm_apply_eq.mpr
    refine p.trans ?_
    simp only [lin_apply,map_sum,map_smul]

theorem symlen (ok : symOK n r l v g=true) : g.g.length=l := by
  simp only [symOK,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.1.1.2

theorem sym_transport (b : FitsFrame n r l v.f)
    (ok : symOK n r l v g=true) (x : W l) (s : W r) :
    ∃ (P : Action n) (t z : W r),
      Rel P (v.f.H n r) (v.f.H n r) s t ∧
      score v.adaptive (code t)=score v.adaptive (code s) ∧
      P.op (lin (v.f.L n l) x) = lin (v.f.H n r) z + lin (v.f.L n l) (rowMap g.g x) := by
  simp only [symOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨pg,len⟩,_⟩,eq⟩,u⟩,value⟩ := ok
  obtain ⟨P,mp⟩ := move_op pg
  have bd := b.bound
  obtain ⟨sk,su,ck,cu⟩ := b.size
  have q (i : Fin r) :
      P.op (v.f.H n r i)=lin (v.f.H n r) (dig r (atN g.b i)) := by
    have h := unpack_eq (eq_of_beq (allN_get eq i.isLt))
    rw [mp,mix_rows ck sk (by omega)] at h
    exact h
  obtain ⟨t,rfl⟩ := (times_bij q b.chart.good).surjective s
  let A := fun i : Fin l => dig r (atN g.a i)
  have q' (i : Fin l) :
      P.op (v.f.L n l i)=lin (v.f.H n r) (A i)+lin (v.f.L n l) (dig l (atN g.g i)) := by
    have h := unpack_eq (eq_of_beq (allN_get u i.isLt))
    rw [mp,unpack_add (mix_fits ck (by omega) _) (mix_fits cu (by omega) _) (by omega),
      mix_rows ck sk (by omega),mix_rows cu su (by omega)] at h
    exact h
  refine ⟨P,t,lin A x,fun i => ⟨_,q i,rfl⟩,?_,?_⟩
  · rcases value with z|z
    · simp [z,score,entry]
    · have h := eq_of_beq (allN_get z (code_lt t))
      rw [mul_code len (by omega)] at h
      exact congrArg unpack h.symm
  · rw [lin_apply,map_sum,rowMap,lin_apply A,lin_apply (fun j : Fin l => dig l (atN g.g j)),
       map_sum,map_sum,← sum_add_distrib]
    simp only [map_smul,q',smul_add]

end

end Ternary
#print axioms Ternary.edge_transport
#print axioms Ternary.sym_transport
