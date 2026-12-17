import TernaryLeaf

namespace Ternary

inductive Verified (n : Nat) : Nat → Node → Prop where
  | final {r : Nat} {v : Node} (size : n=r+1) (h : terminal n r v=true) : Verified n r v
  | next {r l : Nat} {v : Node} {gs : List Sym} {es : List Edge} {c : Cover}
      (size : 2*n=2*r+l) (more : 2<l) (h : checked n r l v gs es c=true)
      (children : ∀ e ∈ es, Verified n (r+1) e.child) : Verified n r v

theorem cons {n r : Nat} {x : Edge} {xs : List Edge} (a : Verified n r x.child)
    (b : ∀ e ∈ xs, Verified n r e.child) : ∀ e ∈ x::xs, Verified n r e.child := by
  intro u h
  rcases List.mem_cons.mp h with h|h
  · exact h.symm ▸ a
  · exact b u h

theorem empty {n r : Nat} : ∀ e ∈ ([] : List Edge), Verified n r e.child := by simp

end Ternary

