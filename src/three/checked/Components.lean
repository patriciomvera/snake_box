import LocalLedger
namespace C3Sat
open C3Rows SnakeCut SnakePairPacking SnakeCross3PortColor LeftToSolvePilot

def cutOK (m d : Nat) := (List.range 64).all fun p =>
  !(m.testBit p) || (nbr m p).all fun q => d.testBit p == d.testBit q

theorem connected {n s m x y z d : Nat} (mark : Marked n s m x y z) (ok : cutOK m d = true) :
    d.testBit y = d.testBit z := by
  obtain ⟨a,c,H,f,_,_,_,iso,supp,_,hy,hz⟩ := mark
  let p := fun i => pack (f (H.right i))
  have mem (i) : m.testBit (p i) = true := (supp _).mpr (.inr ⟨i,rfl⟩)
  have chain (i : Fin (c+1)) : d.testBit (p 0) = d.testBit (p i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      apply ih.trans
      have good := List.all_eq_true.mp ok (p i.castSucc) (List.mem_range.mpr (pack_lt _))
      rw [mem,Bool.not_true,Bool.false_or] at good
      have edge := (H.rightOrdered.2 i.castSucc i.succ).mpr (Or.inl rfl)
      exact eq_of_beq (List.all_eq_true.mp good (p i.succ)
        (List.mem_filter.mpr ⟨List.mem_range.mpr (pack_lt _),
          Bool.and_eq_true_iff.mpr ⟨mem i.succ,(packAdj _ _).mpr ((iso.2 _ _).mpr edge)⟩⟩))
  rw [←hy,←hz]
  exact chain (Fin.last c)

def cuts : List (Nat × Nat) := [
(9267043763581407371, 1044697227),
(9267043901020360843, 1044697227),
(9267051460162801803, 1044697227),
(9267051597601755275, 1044697227),
(9334593634823360651, 1044697227),
(9334595833846616203, 1044697227),
(13878694735075659915, 1044697227),
(13878702431657054347, 1044697227),
(13878729764828926091, 1044697227),
(13878737461410320523, 1044697227),
(13946246667901915275, 1044697227),
(13946279636070879371, 1044697227),
(13917613168373575819, 13844136104589045899),
(13935032405212844171, 13853072454836342923),
(13953641827953586315, 13880164764169056395),
(14096562001510969483, 216454257599361163),
(14096562001510977675, 216454257599369355),
(16223456040148316299, 16149978976363786379)
]
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
theorem cuts_ok : cuts.all (fun (m,d) => cutOK m d) = true := by decide +kernel

def same (m y z : Nat) := cuts.all fun (a,d) => m != a || d.testBit y == d.testBit z

theorem same_of_marked {n s m x y z : Nat} (mark : Marked n s m x y z) : same m y z = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,d⟩ mem
  by_cases h : m=a
  · subst a
    have ok : cutOK m d = true := List.all_eq_true.mp cuts_ok _ mem
    simp [connected mark ok]
  · simp [h]

def residual := pending.filter fun (m,_,y,z) => same m y z

theorem shard {s m x y z : Nat} (hm : m ∈ scope) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z ∨ (m,x,y,z) ∈ residual :=
  (local_cover hm mark).imp_right (fun mem => List.mem_filter.mpr ⟨mem,same_of_marked mark⟩)


theorem residual_size : residual.length = 62 := by decide +kernel

def OutsideOrPending (s : Nat) :=
  ∀ m ∈ masks 25 s, ∀ x y z, Marked 25 s m x y z → FitsRoot 0 23 m x y z →
    (m ∉ scope ∨ (m,x,y,z) ∈ residual) → LightExcluded 0 23 m x y z

theorem remaining_of_shard {s : Nat} (rest : OutsideOrPending s) : Remaining 25 s := by
  intro m mem x y z mark _ fit
  by_cases h : m ∈ scope
  · exact (shard h mark).elim id (fun row => rest m mem x y z mark fit (.inr row))
  exact rest m mem x y z mark fit (.inl h)

end C3Sat
