import Quick
open SPP SPL SnakePairTail SnakePairSecond SnakePairParity SnakePairCounts SnakeCross3PortColor
open C3Extra C3Sat C3Rows C24Far SnakePairPacking
namespace Pool
def n (m x y z : Nat) (b : Bool) :=
  popBytes 8 ((l6.all ^^^ (m ||| l6.adj[x]! ||| l6.adj[y]! ||| l6.adj[z]!)) &&&
    (if b then l6.odd else l6.even))
theorem exactN {m x y z : Nat} (hx : x<64) (hy : y<64) (hz : z<64) (b : Bool) :
    n m x y z b = (farSites m x y z b).length := by
  unfold n
  rw [popBytes_exact,countBits,List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro u hu
  have hu' : u<64 := List.mem_range.mp hu
  have all : l6.all.testBit u = true := by
    change (2^64-1).testBit u = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hu'
  rw [Nat.testBit_and,Nat.testBit_xor,all,← configure6_exact]
  simp only [Nat.testBit_or]
  rw [show configure 6 = cfg from rfl,neighbors_exact hx,neighbors_exact hy,neighbors_exact hz]
  rw [show (if b then cfg.odd else cfg.even).testBit u = (color u == b)
    from palette_lookup ⟨u,hu'⟩ b]
  simp [Bool.not_or]

def fits (m x y z k t : Nat) : Bool :=
  [false,true].all fun c => decide (colorNeed x k c + colorNeed z t c ≤
    n m x y z c + 2 + (if t>0 then 1 else (color z == c).toNat))

def room (lo m x y z : Nat) : Bool :=
  (if lo = 12 then [12] else if lo = 0 then [2,3,24] else [2,3]).any fun k =>
    (color y == (if k%2=0 then color x else !color x)) && fits m x y z k (24-k)

theorem same {m x y z lo s : Nat} (mark : Marked 24 s m x y z) :
    room lo m x y z = parityRoom lo m x y z := by
  obtain ⟨a,c,H,f,_,_,_,_,_,rfl,rfl,rfl⟩ := mark
  simp only [room,parityRoom,fits,splitFits,colorCapacity,exactN (pack_lt (f (H.left (Fin.last a)))) (pack_lt (f (H.right 0))) (pack_lt (f (H.right (Fin.last c))))]
  rfl
def accepted (lo m d : Nat) := cutOK m d && (live m d).all
  (fun (_,x,y,z) => !room lo m x y z || !possible lo m x y z)

theorem applyCheck {lo m d x y z s : Nat} (cert : accepted lo m d = true)
    (bound : lo ≤ s) (mark : Marked 24 s m x y z) : LightExcluded s 24 m x y z := by
  obtain ⟨ok,checks⟩ := Bool.and_eq_true_iff.mp cert
  have h : (!room lo m x y z || !possible lo m x y z) = true :=
    List.all_eq_true.mp checks (m,x,y,z) (live_mem (d:=d) mark ok)
  have small : LightExcluded lo 24 m x y z := by
    by_cases fit : FitsRoot lo 24 m x y z
    · rw [same mark,roomSound fit,Bool.not_true,Bool.false_or] at h
      exact exclude (by simpa using h : possible lo m x y z = false)
    · exact light_of_impossible fit
  intro k hk mk hr
  exact small k hk mk (Nat.le_trans bound hr)
end Pool
#print axioms Pool.applyCheck
