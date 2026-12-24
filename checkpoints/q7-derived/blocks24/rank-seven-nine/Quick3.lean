import Test32
section
namespace QuickDonor
open SFE SPL SPP SFS SnakeForestCert SnakePairTail SnakePairSecond LeftToSolvePilot
open C3Joint C3Sat C3Extra C3Rows SnakeCross3PortColor
def packedAdj (x : Nat) : Nat := (426330773284506488918634734865759041919956843959533319933690768247529558188799395712215446423075008058591366298704228052382156035290705594805355797326008656345430976382884644704793815838747426479646427610678507924554229761217219227470873068998288136471101733055146437055591054200049489396547818542127638584078729984152123059286362563567564461701218389382825275571923027468257894398406386537450007469620559809790444332966965101712836129760203217607202553686523550484118794498888998087405724741434040120926560135219397307574002437217860019320176154290286982859306143571386395302492049075037862488404582194490395200617034630435370849810881764417871098062828471680512013766342500009882083287831864769598280796427782079253352467753414067084099529009749310841716158019483591570426310985975244360481910644650705334099521468011318423160985507943967440420335063304346970852155833601505006094802527630580485975440894441077533686879443347828349415299434860114778542645481417844030011732317840312124857577317624806403294574388054782407793941193395139576232216820471248926353033028753066607315177945805410490322510890417889986155290813751020615454150372673790818813879164226820716569511273513116613734799963972530877463950648401174889762511716630 >>> (64*x)) % 18446744073709551616
set_option maxHeartbeats 800000000 in
theorem exactAdj (x : Nat) (hx : x < 64) : packedAdj x = l6.adj[x]! := by
  exact (show ∀ i : Fin 64, packedAdj i.val = l6.adj[i.val]! from by decide +kernel) ⟨x,hx⟩

def atMask (x : Nat) := if x < 64 then packedAdj x else l6.adj[x]!
theorem maskEq (x : Nat) : atMask x = l6.adj[x]! := by
  unfold atMask
  split
  · exact exactAdj x (by assumption)
  · rfl
def cut (x f : Nat) := f &&& (l6.all ^^^ atMask x)
theorem cutEq (x f : Nat) : cut x f = clip l6 x f := by rw [cut,maskEq]; rfl
def endCheck (c : Config) : Nat → Nat → Nat → Bool
| 0,_,_ => true
| n+1,x,f => decide (n+1 ≤ 1 + popBytes 8 (cut x f)) && (List.range 6).any fun i =>
  let v := x ^^^ 2^i
  f.testBit v && endCheck c n v (cut x f)

def pair (lo : Nat) (c : Config) (y z : Nat) : Nat → Nat → Nat → Bool
| 0,x,_ => x == y
| n+1,x,f =>
  if x == y then endCheck c (n+1) z (cut x f)
  else decide (lo ≤ n) && f.testBit y && decide (n+1 ≤ 3 + popBytes 8 (cut z (cut y (cut x f)))) && (List.range 6).any fun i =>
    let v := x ^^^ 2^i
    f.testBit v && !(atMask z).testBit v && pair lo c y z n v (cut x f)

theorem endEq (k x f : Nat) : endCheck l6 k x f = C24Far.finish l6 k x f := by
  induction k generalizing x f with
  | zero => rfl
  | succ n ih => simp only [endCheck,C24Far.finish,cutEq,ih]
theorem pairEq (lo y z k x f : Nat) : pair lo l6 y z k x f = C24Far.joint lo l6 y z k x f := by
  induction k generalizing x f with
  | zero => rfl
  | succ n ih => simp only [pair,C24Far.joint,cutEq,maskEq,endEq,ih]
def quickNbr (m p : Nat) :=
  if p < 64 then (List.range 64).filter fun q => m.testBit q && (packedAdj p).testBit q
  else nbr m p
theorem nbrEq : quickNbr = nbr := by
  funext m p
  unfold quickNbr
  split
  · rename_i hp
    rw [exactAdj p hp,← configure6_exact]
    simp only [nbr,show configure 6 = cfg from rfl,neighbors_exact hp]
  · rfl
def checkedCut (m d : Nat) := (List.range 64).all fun p =>
  !(m.testBit p) || (quickNbr m p).all fun q => d.testBit p == d.testBit q
def proposed (m d : Nat) :=
  let es := (List.range 64).filter fun p => m.testBit p && decide ((quickNbr m p).length ≤ 1)
  let cs := es.flatMap fun x => es.flatMap fun y => es.filterMap fun z =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z then some (m,x,y,z) else none
  cs.filter fun (_,_,y,z) => d.testBit y == d.testBit z
theorem correct (m d : Nat) : proposed m d = live m d := by
  unfold proposed
  rw [nbrEq]
  rfl
def ok (lo m d : Nat) := checkedCut m d && (proposed m d).all
  (fun (_,x,y,z) => !Pool.room lo m x y z || !pair lo l6 y z 24 x ((l6.all ^^^ m) ||| oneBit y))
theorem convertOK (lo m d : Nat) : ok lo m d = Pool.accepted lo m d := by
  simp only [ok,checkedCut,correct,nbrEq,pairEq,Pool.accepted,cutOK,C24Far.possible]
end QuickDonor
end
#print axioms QuickDonor.convertOK
