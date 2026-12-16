import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
namespace BlueEleven
def triples : List (ℕ × ℕ × ℕ) := [(2,14,45),(3,36,105),(3,45,96),(4,60,117),(4,76,189),(2,44,45),(5,110,153),(10,105,1377),(5,140,297),(10,135,2673),(5,155,288),(5,75,648),(2,62,21),(6,234,429),(3,126,105),(1,10,9),(1,57,0),(1,60,9),(2,65,81),(2,15,81),(2,41,225),(1,39,0),(1,60,0),(1,63,0),(1,28,0),(1,49,0),(1,44,0),(1,51,0),(1,19,0),(1,40,0),(1,12,0),(1,33,0),(7,294,225)]
def vals : List ℤ := [1,4,7,9,12,16,19,25,28,36,39]
def pts : List (ℤ × ℤ) := [(420,529200),(-840,0),(210,661500),(-420,529200),(1470,661500),(2100,529200),(140,686000),(-280,627200),(2380,686000),(2800,627200),(525,429975),(105,694575),(-210,661500),(2835,429975),(3255,694575),(3570,661500),(588,359856),(84,698544),(-168,677376),(3612,359856),(4116,698544),(4368,677376),(630,308700),(70,700700),(-140,686000),(4410,308700),(4970,700700),(5180,686000),(660,270000),(5220,270000),(1260,529200),(1050,661500),(2310,661500),(2940,529200),(980,686000),(560,627200),(3220,686000),(3640,627200),(1365,429975),(945,694575),(630,661500),(3675,429975),(4095,694575),(4410,661500),(1428,359856),(924,698544),(672,677376),(4452,359856),(4956,698544),(5208,677376),(1470,308700),(910,700700),(700,686000),(5250,308700),(5810,700700),(6020,686000),(6720,0),(1890,661500),(3150,661500),(3780,529200),(1820,686000),(1400,627200),(4060,686000),(4480,627200),(2205,429975),(1785,694575),(4515,429975),(4935,694575),(5250,661500),(2268,359856),(1764,698544),(1512,677376),(5292,359856),(5796,698544),(6048,677376),(2730,661500),(3990,661500),(4620,529200),(2660,686000),(2240,627200),(4900,686000),(5320,627200),(3045,429975),(2625,694575),(5355,429975),(5775,694575),(6090,661500),(4830,661500),(5460,529200),(3500,686000),(3080,627200),(5740,686000),(6160,627200),(5670,661500),(6300,529200)]
def hit (p : ℤ × ℤ) (i : ℕ) : Bool :=
  [705600,2822400,4939200,6350400,8467200,11289600,13406400,17640000,19756800,25401600,27518400].contains ((p.1-840*(i:ℤ))^2+p.2)
def ok (p : ℤ × ℤ) : Bool :=
  decide (0 ≤ p.2) && ((List.range 8).all fun i => decide (0 < (p.1-840*(i:ℤ))^2+p.2))
def proj (i j : ℕ) (a b : ℤ) : ℤ × ℤ :=
  let k := (j:ℤ)-i
  let X := 840*(i:ℤ) + (420/k)*(a-b+k^2)
  (X, 705600*a - (X-840*(i:ℤ))^2)
def covers (p q : ℤ × ℤ) : Bool :=
  (List.range 8).all fun i => hit p i || hit q i
def leftHole (p : ℤ × ℤ) := ((List.range 8).filter (fun i => !hit p i))[0]?.getD 0
def rightHole (p : ℤ × ℤ) := ((List.range 8).filter (fun i => !hit p i))[1]?.getD 0
def exc (m r : ℤ) : Bool :=
  decide ((m ≤ 5292000 ∧ r ≤ (m-5292000)^2) ∨
    (45158400 < m ∧ r < (m-45158400)^2) ∨
    ((m-5292000)^2 ≤ r ∧ (m-45158400)^2 < r))
def good (p q : ℤ × ℤ) : Bool :=
  let m := (p.1-q.1)^2+p.2+q.2
  let r := 4*p.2*q.2
  exc m r || triples.any fun t =>
    decide (m * t.1 = 705600*(t.2.1:ℤ) ∧ r * (t.1:ℤ)^2 = 705600^2*(t.2.2:ℤ))
def om1 (i : ℕ) := if i = 0 then 1 else 0
def om2 (i : ℕ) := if i < 2 then 2 else 1
theorem scale : ((List.range 8).all fun i => (List.range 8).all fun j =>
    decide (i = j ∨ 420/((j:ℤ)-i)*((j:ℤ)-i) = 420)) = true := by decide +kernel
theorem single : ((List.range 8).all fun i => vals.all fun a => vals.all fun b =>
    let p := proj (om1 i) (om2 i) a b
    !(ok p && ((List.range 8).all fun j => decide (i=j) || hit p j)) ||
    decide ((p.1-840*(i:ℤ))^2 + p.2 = 2116800)) = true := by decide +kernel
theorem allpts : ((List.range 8).all fun i => (List.range 8).all fun j => vals.all fun b =>
    let p := proj i j 1 b
    decide (i=j) || !ok p || pts.contains p) = true := by decide +kernel
theorem holes : (pts.all fun p =>
    decide (leftHole p < 8 ∧ rightHole p < 8 ∧ leftHole p ≠ rightHole p) &&
    !hit p (leftHole p) && !hit p (rightHole p)) = true := by decide +kernel
def check (p : ℤ × ℤ) : Bool := vals.all fun a => vals.all fun b =>
    let q := proj (leftHole p) (rightHole p) a b
    !covers p q || !ok q || good p q
theorem table : (pts.all check) = true := by decide +kernel
#print axioms table
end BlueEleven