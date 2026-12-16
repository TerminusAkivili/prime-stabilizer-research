/-
Generated from the two-child transition relation.  The matrix comparison
and exact optimization, including arbitrary real input amplitudes, are
checked by Lean.  The orbit enumeration yielding the relation is external.
-/
import SevenGame

namespace SevenTable
open SevenGame
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def g0 : Game := .terminal ⟨0,0,0,0⟩
def g1 : Game := .terminal ⟨16,16,16,0⟩
def g2 : Game := .terminal ⟨16,16,-16,0⟩
def g3 : Game := .terminal ⟨32,0,0,0⟩
def g4 : Game := .terminal ⟨16,16,0,-16⟩
def g5 : Game := .terminal ⟨0,32,0,0⟩
def g6 : Game := .terminal ⟨16,16,0,16⟩
def g7 : Game := .terminal ⟨8,8,8,0⟩
def g8 : Game := .terminal ⟨8,8,-8,0⟩
def g9 : Game := .terminal ⟨16,0,0,0⟩
def g10 : Game := .terminal ⟨8,8,0,-8⟩
def g11 : Game := .terminal ⟨8,8,0,8⟩
def g12 : Game := .terminal ⟨0,16,0,0⟩
def g13 : Game := (.outcomes g0 g1)
def g14 : Game := (.outcomes g0 g2)
def g15 : Game := (.outcomes g0 g3)
def g16 : Game := (.outcomes g0 g4)
def g17 : Game := (.outcomes g0 g5)
def g18 : Game := (.outcomes g0 g6)
def g19 : Game := (.choose (.choose (.outcomes g1 g2) (.outcomes g3 g5)) (.outcomes g4 g6))
def g20 : Game := (.outcomes g0 g7)
def g21 : Game := (.outcomes g0 g8)
def g22 : Game := (.outcomes g0 g9)
def g23 : Game := (.outcomes g0 g10)
def g24 : Game := (.outcomes g0 g11)
def g25 : Game := (.outcomes g0 g12)
def g26 : Game := (.choose (.choose (.outcomes g7 g8) (.outcomes g9 g12)) (.outcomes g10 g11))
def g27 : Game := (.outcomes g0 g13)
def g28 : Game := (.outcomes g0 g14)
def g29 : Game := (.outcomes g0 g15)
def g30 : Game := (.outcomes g0 g16)
def g31 : Game := (.outcomes g0 g17)
def g32 : Game := (.outcomes g0 g18)
def g33 : Game := (.choose (.choose (.choose (.outcomes g0 g19) (.outcomes g13 g14)) (.outcomes g15 g17)) (.outcomes g16 g18))
def g34 : Game := (.outcomes g0 g20)
def g35 : Game := (.choose (.choose (.outcomes g0 g13) (.outcomes g20 g20)) (.outcomes g0 g20))
def g36 : Game := (.outcomes g0 g21)
def g37 : Game := (.choose (.choose (.outcomes g0 g14) (.outcomes g21 g21)) (.outcomes g0 g21))
def g38 : Game := (.choose (.outcomes g0 g14) (.outcomes g0 g21))
def g39 : Game := (.outcomes g0 g22)
def g40 : Game := (.choose (.choose (.outcomes g0 g15) (.outcomes g22 g22)) (.outcomes g0 g22))
def g41 : Game := (.outcomes g0 g23)
def g42 : Game := (.choose (.choose (.outcomes g0 g16) (.outcomes g23 g23)) (.outcomes g0 g23))
def g43 : Game := (.outcomes g0 g24)
def g44 : Game := (.choose (.choose (.outcomes g23 g24) (.outcomes g0 g23)) (.outcomes g0 g24))
def g45 : Game := (.choose (.outcomes g0 g16) (.outcomes g0 g23))
def g46 : Game := (.outcomes g0 g25)
def g47 : Game := (.choose (.choose (.outcomes g22 g25) (.outcomes g0 g22)) (.outcomes g0 g25))
def g48 : Game := (.choose (.outcomes g0 g15) (.outcomes g0 g22))
def g49 : Game := (.choose (.choose (.outcomes g20 g21) (.outcomes g0 g20)) (.outcomes g0 g21))
def g50 : Game := (.choose (.outcomes g0 g13) (.outcomes g0 g20))
def g51 : Game := (.choose (.choose (.choose (.outcomes g0 g26) (.outcomes g20 g21)) (.outcomes g22 g25)) (.outcomes g23 g24))
def g52 : Game := (.choose (.choose (.outcomes g0 g17) (.outcomes g25 g25)) (.outcomes g0 g25))
def g53 : Game := (.choose (.outcomes g0 g17) (.outcomes g0 g25))
def g54 : Game := (.choose (.choose (.outcomes g0 g18) (.outcomes g24 g24)) (.outcomes g0 g24))
def g55 : Game := (.choose (.outcomes g0 g18) (.outcomes g0 g24))
def g56 : Game := (.outcomes g0 g27)
def g57 : Game := (.choose (.choose (.choose (.outcomes g0 g33) (.outcomes g27 g28)) (.outcomes g29 g31)) (.outcomes g30 g32))
def g58 : Game := (.choose (.choose (.choose (.outcomes g0 g27) (.outcomes g0 g35)) (.outcomes g34 g34)) (.outcomes g0 g34))
def g59 : Game := (.outcomes g0 g28)
def g60 : Game := (.choose (.choose (.outcomes g36 g38) (.outcomes g0 g28)) (.outcomes g0 g37))
def g61 : Game := (.outcomes g0 g29)
def g62 : Game := (.outcomes g0 g30)
def g63 : Game := (.outcomes g0 g31)
def g64 : Game := (.outcomes g0 g32)
def g65 : Game := (.choose (.choose (.choose (.outcomes g0 g29) (.outcomes g0 g40)) (.outcomes g39 g39)) (.outcomes g0 g39))
def g66 : Game := (.choose (.choose (.choose (.outcomes g0 g30) (.outcomes g0 g42)) (.outcomes g41 g41)) (.outcomes g0 g41))
def g67 : Game := (.choose (.choose (.choose (.choose (.outcomes g43 g45) (.outcomes g0 g30)) (.outcomes g0 g41)) (.outcomes g0 g44)) (.outcomes g41 g43))
def g68 : Game := (.choose (.choose (.choose (.choose (.outcomes g46 g48) (.outcomes g0 g29)) (.outcomes g0 g39)) (.outcomes g0 g47)) (.outcomes g39 g46))
def g69 : Game := (.choose (.choose (.choose (.choose (.outcomes g36 g50) (.outcomes g0 g27)) (.outcomes g0 g34)) (.outcomes g0 g49)) (.outcomes g34 g36))
def g70 : Game := (.choose (.choose (.choose (.outcomes g0 g51) (.outcomes g34 g36)) (.outcomes g39 g46)) (.outcomes g41 g43))
def g71 : Game := (.choose (.choose (.outcomes g46 g53) (.outcomes g0 g31)) (.outcomes g0 g52))
def g72 : Game := (.choose (.choose (.outcomes g43 g55) (.outcomes g0 g32)) (.outcomes g0 g54))
def g73 : Game := (.choose (.choose (.choose (.outcomes g0 g28) (.outcomes g0 g37)) (.outcomes g36 g36)) (.outcomes g0 g36))
def g74 : Game := (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.outcomes g0 g33) (.outcomes g27 g28)) (.outcomes g29 g31)) (.outcomes g30 g32)) (.outcomes g35 g37)) (.outcomes g40 g52)) (.outcomes g42 g54)) (.outcomes g44 g44)) (.outcomes g47 g47)) (.outcomes g49 g49)) (.outcomes g51 g51)) (.outcomes g0 g51)) (.outcomes g34 g36)) (.outcomes g39 g46)) (.outcomes g41 g43))
def g75 : Game := (.choose (.choose (.outcomes g34 g50) (.outcomes g0 g27)) (.outcomes g0 g35))
def g76 : Game := (.choose (.choose (.choose (.outcomes g0 g31) (.outcomes g0 g52)) (.outcomes g46 g46)) (.outcomes g0 g46))
def g77 : Game := (.choose (.choose (.choose (.outcomes g0 g32) (.outcomes g0 g54)) (.outcomes g43 g43)) (.outcomes g0 g43))
def g78 : Game := (.choose (.choose (.choose (.choose (.outcomes g41 g55) (.outcomes g0 g32)) (.outcomes g0 g43)) (.outcomes g0 g44)) (.outcomes g41 g43))
def g79 : Game := (.choose (.choose (.choose (.choose (.outcomes g39 g53) (.outcomes g0 g31)) (.outcomes g0 g46)) (.outcomes g0 g47)) (.outcomes g39 g46))
def g80 : Game := (.choose (.choose (.choose (.choose (.outcomes g34 g38) (.outcomes g0 g28)) (.outcomes g0 g36)) (.outcomes g0 g49)) (.outcomes g34 g36))
def g81 : Game := (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.outcomes g0 g33) (.outcomes g27 g28)) (.outcomes g29 g31)) (.outcomes g30 g32)) (.outcomes g38 g50)) (.outcomes g45 g55)) (.outcomes g48 g53)) (.outcomes g0 g51)) (.outcomes g34 g36)) (.outcomes g39 g46)) (.outcomes g41 g43))
def g82 : Game := (.choose (.choose (.outcomes g39 g48) (.outcomes g0 g29)) (.outcomes g0 g40))
def g83 : Game := (.choose (.choose (.outcomes g41 g45) (.outcomes g0 g30)) (.outcomes g0 g42))
def g84 : Game := (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.choose (.outcomes g60 g75) (.outcomes g67 g78)) (.outcomes g68 g79)) (.outcomes g69 g80)) (.outcomes g70 g81)) (.outcomes g71 g82)) (.outcomes g72 g83)) (.outcomes g0 g57)) (.outcomes g0 g74)) (.outcomes g56 g59)) (.outcomes g58 g73)) (.outcomes g61 g63)) (.outcomes g62 g64)) (.outcomes g65 g76)) (.outcomes g66 g77))

/-- The three counts retain the names of the axes. -/
structure Row where
  x : Nat
  y : Nat
  z : Nat
  adaptive : Game
  fixedGame : Game

def f0 : Game := (.outcomes g0 g0)
def f1 : Game := (.outcomes g1 g2)
def f2 : Game := (.choose (.choose (.outcomes g1 g2) (.outcomes g3 g5)) (.outcomes g4 g6))
def f3 : Game := (.choose (.choose (.choose (.choose (.choose (.outcomes g1 g2) (.outcomes g3 g5)) (.outcomes g4 g6)) (.outcomes g7 g8)) (.outcomes g9 g12)) (.outcomes g10 g11))
def f4 : Game := (.choose (.outcomes g1 g2) (.outcomes g7 g8))
def f5 : Game := (.outcomes g3 g5)
def f6 : Game := (.choose (.outcomes g3 g5) (.outcomes g9 g12))
def f7 : Game := (.outcomes g4 g6)
def f8 : Game := (.choose (.outcomes g4 g6) (.outcomes g10 g11))
def fixedGame : Game := (.choose (.choose (.choose (.choose (.choose (.choose (.outcomes g1 g2) (.outcomes g3 g5)) (.outcomes g4 g6)) (.outcomes g0 g0)) (.outcomes g7 g8)) (.outcomes g9 g12)) (.outcomes g10 g11))
def adaptive : Game := g84

def rows : List Row := [
  ⟨0,0,1,(.outcomes g61 g63),f5⟩,
  ⟨0,0,2,(.outcomes g57 g0),f2⟩,
  ⟨0,0,3,(.outcomes g65 g76),f6⟩,
  ⟨0,0,4,(.outcomes g0 g74),f3⟩,
  ⟨0,0,5,(.outcomes g63 g61),f5⟩,
  ⟨0,0,6,(.outcomes g0 g57),f2⟩,
  ⟨0,0,7,(.outcomes g71 g82),f6⟩,
  ⟨0,1,0,(.outcomes g62 g64),f7⟩,
  ⟨0,1,1,(.outcomes g0 g0),f0⟩,
  ⟨0,1,2,(.outcomes g62 g64),f7⟩,
  ⟨0,1,3,(.outcomes g0 g0),f0⟩,
  ⟨0,1,4,(.outcomes g64 g62),f7⟩,
  ⟨0,1,5,(.outcomes g0 g0),f0⟩,
  ⟨0,1,6,(.outcomes g64 g62),f7⟩,
  ⟨0,2,0,(.outcomes g57 g0),f2⟩,
  ⟨0,2,1,(.outcomes g61 g63),f5⟩,
  ⟨0,2,2,(.outcomes g57 g0),f2⟩,
  ⟨0,2,3,(.outcomes g61 g63),f5⟩,
  ⟨0,2,4,(.outcomes g57 g0),f2⟩,
  ⟨0,2,5,(.outcomes g61 g63),f5⟩,
  ⟨0,3,0,(.outcomes g66 g77),f8⟩,
  ⟨0,3,1,(.outcomes g0 g0),f0⟩,
  ⟨0,3,2,(.outcomes g62 g64),f7⟩,
  ⟨0,3,3,(.outcomes g0 g0),f0⟩,
  ⟨0,3,4,(.outcomes g66 g77),f8⟩,
  ⟨0,4,0,(.outcomes g0 g74),f3⟩,
  ⟨0,4,1,(.outcomes g63 g61),f5⟩,
  ⟨0,4,2,(.outcomes g57 g0),f2⟩,
  ⟨0,4,3,(.outcomes g65 g76),f6⟩,
  ⟨0,5,0,(.outcomes g64 g62),f7⟩,
  ⟨0,5,1,(.outcomes g0 g0),f0⟩,
  ⟨0,5,2,(.outcomes g62 g64),f7⟩,
  ⟨0,6,0,(.outcomes g0 g57),f2⟩,
  ⟨0,6,1,(.outcomes g63 g61),f5⟩,
  ⟨0,7,0,(.outcomes g72 g83),f8⟩,
  ⟨1,0,0,(.outcomes g56 g59),f1⟩,
  ⟨1,0,1,(.outcomes g0 g0),f0⟩,
  ⟨1,0,2,(.outcomes g56 g59),f1⟩,
  ⟨1,0,3,(.outcomes g0 g0),f0⟩,
  ⟨1,0,4,(.outcomes g59 g56),f1⟩,
  ⟨1,0,5,(.outcomes g0 g0),f0⟩,
  ⟨1,0,6,(.outcomes g59 g56),f1⟩,
  ⟨1,1,0,(.outcomes g0 g0),f0⟩,
  ⟨1,1,1,(.outcomes g0 g0),f0⟩,
  ⟨1,1,2,(.outcomes g0 g0),f0⟩,
  ⟨1,1,3,(.outcomes g0 g0),f0⟩,
  ⟨1,1,4,(.outcomes g0 g0),f0⟩,
  ⟨1,1,5,(.outcomes g0 g0),f0⟩,
  ⟨1,2,0,(.outcomes g56 g59),f1⟩,
  ⟨1,2,1,(.outcomes g0 g0),f0⟩,
  ⟨1,2,2,(.outcomes g69 g80),f4⟩,
  ⟨1,2,3,(.outcomes g0 g0),f0⟩,
  ⟨1,2,4,(.outcomes g56 g59),f1⟩,
  ⟨1,3,0,(.outcomes g0 g0),f0⟩,
  ⟨1,3,1,(.outcomes g0 g0),f0⟩,
  ⟨1,3,2,(.outcomes g0 g0),f0⟩,
  ⟨1,3,3,(.outcomes g0 g0),f0⟩,
  ⟨1,4,0,(.outcomes g59 g56),f1⟩,
  ⟨1,4,1,(.outcomes g0 g0),f0⟩,
  ⟨1,4,2,(.outcomes g56 g59),f1⟩,
  ⟨1,5,0,(.outcomes g0 g0),f0⟩,
  ⟨1,5,1,(.outcomes g0 g0),f0⟩,
  ⟨1,6,0,(.outcomes g59 g56),f1⟩,
  ⟨2,0,0,(.outcomes g57 g0),f2⟩,
  ⟨2,0,1,(.outcomes g61 g63),f5⟩,
  ⟨2,0,2,(.outcomes g57 g0),f2⟩,
  ⟨2,0,3,(.outcomes g61 g63),f5⟩,
  ⟨2,0,4,(.outcomes g57 g0),f2⟩,
  ⟨2,0,5,(.outcomes g61 g63),f5⟩,
  ⟨2,1,0,(.outcomes g62 g64),f7⟩,
  ⟨2,1,1,(.outcomes g0 g0),f0⟩,
  ⟨2,1,2,(.outcomes g67 g78),f8⟩,
  ⟨2,1,3,(.outcomes g0 g0),f0⟩,
  ⟨2,1,4,(.outcomes g62 g64),f7⟩,
  ⟨2,2,0,(.outcomes g57 g0),f2⟩,
  ⟨2,2,1,(.outcomes g68 g79),f6⟩,
  ⟨2,2,2,(.outcomes g70 g81),f3⟩,
  ⟨2,2,3,(.outcomes g63 g61),f5⟩,
  ⟨2,3,0,(.outcomes g62 g64),f7⟩,
  ⟨2,3,1,(.outcomes g0 g0),f0⟩,
  ⟨2,3,2,(.outcomes g64 g62),f7⟩,
  ⟨2,4,0,(.outcomes g57 g0),f2⟩,
  ⟨2,4,1,(.outcomes g61 g63),f5⟩,
  ⟨2,5,0,(.outcomes g62 g64),f7⟩,
  ⟨3,0,0,(.outcomes g58 g73),f4⟩,
  ⟨3,0,1,(.outcomes g0 g0),f0⟩,
  ⟨3,0,2,(.outcomes g56 g59),f1⟩,
  ⟨3,0,3,(.outcomes g0 g0),f0⟩,
  ⟨3,0,4,(.outcomes g58 g73),f4⟩,
  ⟨3,1,0,(.outcomes g0 g0),f0⟩,
  ⟨3,1,1,(.outcomes g0 g0),f0⟩,
  ⟨3,1,2,(.outcomes g0 g0),f0⟩,
  ⟨3,1,3,(.outcomes g0 g0),f0⟩,
  ⟨3,2,0,(.outcomes g56 g59),f1⟩,
  ⟨3,2,1,(.outcomes g0 g0),f0⟩,
  ⟨3,2,2,(.outcomes g59 g56),f1⟩,
  ⟨3,3,0,(.outcomes g0 g0),f0⟩,
  ⟨3,3,1,(.outcomes g0 g0),f0⟩,
  ⟨3,4,0,(.outcomes g58 g73),f4⟩,
  ⟨4,0,0,(.outcomes g0 g74),f3⟩,
  ⟨4,0,1,(.outcomes g63 g61),f5⟩,
  ⟨4,0,2,(.outcomes g57 g0),f2⟩,
  ⟨4,0,3,(.outcomes g65 g76),f6⟩,
  ⟨4,1,0,(.outcomes g64 g62),f7⟩,
  ⟨4,1,1,(.outcomes g0 g0),f0⟩,
  ⟨4,1,2,(.outcomes g62 g64),f7⟩,
  ⟨4,2,0,(.outcomes g57 g0),f2⟩,
  ⟨4,2,1,(.outcomes g61 g63),f5⟩,
  ⟨4,3,0,(.outcomes g66 g77),f8⟩,
  ⟨5,0,0,(.outcomes g59 g56),f1⟩,
  ⟨5,0,1,(.outcomes g0 g0),f0⟩,
  ⟨5,0,2,(.outcomes g56 g59),f1⟩,
  ⟨5,1,0,(.outcomes g0 g0),f0⟩,
  ⟨5,1,1,(.outcomes g0 g0),f0⟩,
  ⟨5,2,0,(.outcomes g56 g59),f1⟩,
  ⟨6,0,0,(.outcomes g0 g57),f2⟩,
  ⟨6,0,1,(.outcomes g63 g61),f5⟩,
  ⟨6,1,0,(.outcomes g64 g62),f7⟩,
  ⟨7,0,0,(.outcomes g60 g75),f4⟩
  ]

def Row.isTop (r : Row) : Bool :=
  [(0,0,7),(0,7,0),(7,0,0),(1,2,2),(2,1,2),(2,2,1),(2,2,2)].contains (r.x,r.y,r.z)

def Row.kind (r : Row) : Nat :=
  if check r.adaptive = some (.scalar 48) then 2
  else if check r.adaptive = some (.scalar 32) then 1 else 0

def Row.valid (r : Row) : Bool :=
  decide (check r.adaptive = some (.scalar (if r.kind = 2 then 48
    else if r.kind = 1 then 32 else 0)) ∧
    check r.fixedGame = some (.scalar (if r.kind = 0 then 0 else 32)) ∧
    (r.isTop = true ↔ r.kind = 2))

def allTypes : List (Nat × Nat × Nat) :=
  (List.range 8).flatMap fun i => (List.range (8-i)).flatMap fun j =>
    ((List.range (8-i-j)).filter fun k => i+j+k != 0).map (fun k => (i,j,k))

theorem all_types :
    rows.map (fun r => (r.x,r.y,r.z)) = allTypes ∧ rows.length = 119 := by
  decide +kernel

theorem table_valid : rows.all Row.valid = true := by decide +kernel

theorem multiplicities :
    (rows.filter (fun r => r.kind == 0)).length = 40 ∧
    (rows.filter (fun r => r.kind == 1)).length = 72 ∧
    (rows.filter (fun r => r.kind == 2)).length = 7 := by decide +kernel

theorem first_choice (r : Row) (hr : r ∈ rows) (a b : ℂ)
    (h : Complex.normSq a + Complex.normSq b = 1) :
    (r.isTop = true ↔ r.kind = 2) ∧
    IsGreatest (scaled a b r.adaptive)
      (((if r.kind = 2 then 48 else if r.kind = 1 then 32 else 0 : ℤ):ℝ) * m3 a b / 96) ∧
    IsGreatest (scaled a b r.fixedGame)
      (((if r.kind = 0 then 0 else 32 : ℤ):ℝ) * m3 a b / 96) := by
  have u := List.all_eq_true.mp table_valid r hr
  unfold Row.valid at u
  rw [decide_eq_true_eq] at u
  exact ⟨u.2.2,(optimum u.1 a b h).2,(optimum u.2.1 a b h).2⟩

theorem adaptive_check : check adaptive = some (.scalar 48) := by decide +kernel
theorem fixed_check : check fixedGame = some (.scalar 32) := by decide +kernel

/-- Universal attainability as a matrix, and pointwise optimality against
even randomized strategies on the encoded transition diagrams. -/
theorem seven_optima :
    Policy adaptive (.scalar 48) ∧ Policy fixedGame (.scalar 32) ∧
    ∀ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 →
      IsGreatest (scaled a b adaptive) (m3 a b / 2) ∧
      IsGreatest (scaled a b fixedGame) (m3 a b / 3) := by
  refine ⟨(exact_policy adaptive_check).1,(exact_policy fixed_check).1,?_⟩
  intro a b h
  constructor
  · convert (optimum adaptive_check a b h).2 using 1
    norm_num
    ring
  · convert (optimum fixed_check a b h).2 using 1
    norm_num
    ring

#print axioms seven_optima
#print axioms first_choice
#print axioms all_types
#print axioms multiplicities
end SevenTable
