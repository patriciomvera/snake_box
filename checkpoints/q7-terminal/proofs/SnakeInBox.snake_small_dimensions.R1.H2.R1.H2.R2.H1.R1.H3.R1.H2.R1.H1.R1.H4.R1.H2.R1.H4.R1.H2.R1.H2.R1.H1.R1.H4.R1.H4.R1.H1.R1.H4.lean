import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit001256
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,20,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,20,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit001256
namespace Q7.Orbit001256
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0,20,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit001256
namespace Cert001256
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert001256
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert001256
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))
def RootsLLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLL
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 7305658333200028598407) (.fork (leaf 1122313) (leaf 13745036271623))))))
def RootsLLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRL
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 7379454317793767399558) (leaf 7379454317793767399556))))))
def RootsLLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLL
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 6346382602072256233604) (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964))))) (.fork (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))))
def RootsLLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRL
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 6420178585566483398790))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574581174410) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 18143082831885) (.fork (leaf 26939175854093) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 26939175854089)) (.fork (leaf 44531361898505) (leaf 26940249612303))) (.fork (.fork (leaf 44533509398543) (leaf 18143082815497)) (.fork (leaf 26939175837705) (.fork (leaf 44531361882121) (leaf 26940249612301))))))
def RootsLLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLL
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26940249612297) (leaf 44533509398537)) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 97316511015053)) (.fork (leaf 114908697059469) (leaf 88520417992841))) (.fork (.fork (leaf 97316511015049) (leaf 114908697059465)) (.fork (leaf 97317584773263) (.fork (leaf 114909770817679) (leaf 114910844559503))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88520417976457) (leaf 97316510998665)) (.fork (leaf 114908697043081) (leaf 97317584773261))) (.fork (.fork (leaf 114909770817677) (leaf 114910844559501)) (.fork (leaf 97317584773257) (.fork (leaf 114910844559497) (leaf 114910844690577))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))))
def RootsLLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRL
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)) (.fork (leaf 7822230218758660702340) (.fork (leaf 7822230220957683957892) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832447049751))))))
def RootsLLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLL
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 6715326495144419672198)) (.fork (leaf 7895918115861830975622) (.fork (leaf 7896026205551489900690) (leaf 7896026202252887867526))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 13745439023113) (leaf 31337759301653))) (.fork (.fork (leaf 48929945346069) (leaf 18143619768329)) (.fork (leaf 48930482233367) (.fork (leaf 31337759301641) (leaf 48929945346057))))) (.fork (.fork (.fork (leaf 48932092846103) (leaf 18143619751945)) (.fork (leaf 48930482233365) (leaf 31337759285257))) (.fork (.fork (leaf 48929945329673) (leaf 48932092846101)) (.fork (leaf 31338296188937) (.fork (leaf 48930482233353) (leaf 48932092846089))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 101715094462613))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 88520954929289)) (.fork (leaf 101715631349911) (.fork (leaf 119307817394327) (leaf 101715094462601)))) (.fork (.fork (leaf 119307280507017) (leaf 119309428007063)) (.fork (leaf 88520954912905) (.fork (leaf 101715631349909) (leaf 119307817394325))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119307280490633)) (.fork (leaf 119309428007061) (leaf 101715631349897))) (.fork (.fork (leaf 119307817394313) (leaf 119309428072601)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 50031738724379) (.fork (leaf 50031738740763) (leaf 85231410240267290920763402))))))
def RootsLLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLL
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 85232590957989897410068490) (leaf 102815008792731))) (.fork (.fork (leaf 120407194837147) (leaf 120409073885339)) (.fork (leaf 120409073901723) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 33537319477275))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 18143888187405)) (.fork (leaf 51129505521685) (leaf 33537319477261))) (.fork (.fork (leaf 51129505521677) (leaf 51131384602653)) (.fork (leaf 33537050976269) (.fork (leaf 51129237020685) (leaf 51131384569877))))) (.fork (.fork (.fork (leaf 51131384569869) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517))))))
def RootsLLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRL
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 88521223348365))))) (.fork (.fork (.fork (leaf 103914654638229) (leaf 121506840682645)) (.fork (leaf 103914654638221) (.fork (leaf 121506840682637) (leaf 121508719763613)))) (.fork (.fork (leaf 103914386137229) (leaf 121506572181645)) (.fork (leaf 121508719730837) (.fork (leaf 121508719730829) (leaf 6936696433977169445004))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 18144022421519))))) (.fork (.fork (.fork (leaf 52229017165847) (leaf 34636831121423)) (.fork (leaf 52229017165839) (leaf 52231030448159))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))))
def RootsLLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLL
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 34636696838159)) (.fork (leaf 52228882882575) (leaf 52231030431767))) (.fork (.fork (leaf 52231030431759) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 105014166282395)))) (.fork (.fork (leaf 122606352326811) (leaf 88521357582479)) (.fork (leaf 105014166282391) (.fork (leaf 122606352326807) (leaf 105014166282383))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122606352326799) (leaf 122608365609119)) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 105014031999119))))) (.fork (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))))
def RootsLLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRL
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87045020344130017658339344) (leaf 87046200935750735069642768))) (.fork (.fork (leaf 87046201075363972919820312) (leaf 87046201075363972919820304)) (.fork (leaf 87046201075363972919787536) (.fork (leaf 87046201075363972785569808) (leaf 88521357631641))))) (.fork (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 88521357598865))) (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623))))))
def RootsLLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLL
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 123705863938201) (leaf 106113677893777))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 7084274890716363292816)) (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784))) (.fork (.fork (leaf 8265006124671624773776) (leaf 8265006124671624741008)) (.fork (leaf 8265006124671490523280) (.fork (leaf 1351717) (leaf 29140078370853))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))))
def RootsLLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRL
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))))) (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628540137479)) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 6715398561535624495238))))))
def RootsLLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLL
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8486322024707362447522) (leaf 8486285992611741450374)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670))) (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 31339370061863))))) (.fork (.fork (.fork (leaf 26940786663433) (leaf 57727649128487)) (.fork (leaf 31338833174537) (.fork (leaf 57728185999399) (leaf 57727112241161)))) (.fork (.fork (leaf 31339370061861) (leaf 26940786647049)) (.fork (leaf 57727649128485) (.fork (leaf 31338833158153) (leaf 57728185999397))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57727112224777) (leaf 31339370061833)) (.fork (leaf 57728186064937) (leaf 57727649128457))) (.fork (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 97318121824393) (.fork (leaf 128104984289447) (leaf 101716168335497))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 101716705222821) (leaf 97318121808009))) (.fork (.fork (leaf 128104984289445) (leaf 101716168319113)) (.fork (leaf 128104447385737) (.fork (leaf 101716705222793) (leaf 128105521225897))))) (.fork (.fork (.fork (leaf 128104984289417) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 42) (.fork (leaf 170) (leaf 3154485291))))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRR
def trieLLRRRR : Replay.Store := .fork trieLLRRRRL trieLLRRRRR
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3959791659) (leaf 3959808043)) (.fork (leaf 737844302088335933838316552202) (leaf 11745468587))) (.fork (.fork (leaf 12550774955) (leaf 12550791339)) (.fork (leaf 70729023419972131312910474) (.fork (leaf 1417261) (leaf 26941055131685))))) (.fork (.fork (.fork (leaf 33538393350187) (leaf 26941055131661)) (.fork (leaf 59926672416811) (leaf 33538124898341))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941))))))
def RootsLRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLL
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 103915728511147) (leaf 97318390292621))) (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 103915460059277))))) (.fork (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 26941189349415) (leaf 34637904994347)) (.fork (leaf 26941189349391) (.fork (leaf 61026184060971) (leaf 34637770743847))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 34637770743823) (leaf 61027123585067))) (.fork (.fork (leaf 61026049810447) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (.fork (leaf 105015240155307) (leaf 97318524510351))))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 105015105904807)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131403384971407) (.fork (leaf 8781505959783715618958) (leaf 1450033))))))
def RootsLRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRL
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 26941189333009)) (.fork (leaf 62125695688745) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 35737416572945) (leaf 62126769446953)))) (.fork (.fork (leaf 62125695639569) (leaf 62126769446929)) (.fork (leaf 91880723694654925561987088) (.fork (leaf 91882494649641645491191848) (leaf 91882494582086001678942224))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91882494649641645491191824) (leaf 91882494649641645491159056)) (.fork (leaf 106114751783081) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 132503030849681) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132503030800529) (leaf 132504104607889))))))
def RootsLRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLL
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)) (.fork (leaf 8855234388183685070992) (leaf 8855301943827497320592))) (.fork (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096)) (.fork (leaf 1466419) (.fork (leaf 32439284441139) (leaf 92487031301390908245950482))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 102816619602099) (.fork (leaf 8929043885775664726162) (leaf 8929061900174174208146)))) (.fork (.fork (leaf 8929061901273685835922) (leaf 1482805)) (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 64325524299827))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 64324987412501) (leaf 64325524332597))) (.fork (.fork (leaf 31339638464533) (leaf 64325255864357)) (.fork (leaf 64325255864341) (.fork (leaf 33538661720085) (leaf 64325524299813))))) (.fork (.fork (.fork (leaf 64325524299797) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103916265447603))))))
def RootsLRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRL
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716973740197) (leaf 101716973740181)) (.fork (leaf 134702591025331) (leaf 103915996995749))) (.fork (.fork (leaf 103915996995733) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 134702859493557) (.fork (leaf 101716973625493) (leaf 134702591025317)))) (.fork (.fork (leaf 134702591025301) (leaf 103915996881045)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (.fork (leaf 34638441930775) (leaf 65425170178103))))) (.fork (.fork (.fork (leaf 31339772698647) (leaf 65424767508503)) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (.fork (leaf 65425170161715) (leaf 30239992635415)) (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 34638307581975))))))
def RootsLRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLL
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 65425170161687)) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))) (.fork (.fork (.fork (leaf 105015777091763) (leaf 101717107957927)) (.fork (leaf 101717107957911) (leaf 135802102669491))) (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 135802505339063) (.fork (leaf 101717107859607) (leaf 135802102669479))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135802102669463) (leaf 105015642841255)) (.fork (leaf 105015642841239) (leaf 135802505322675))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418983)) (.fork (leaf 135801968418967) (.fork (leaf 105015642742935) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))))))
def RootsLRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRL
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297))))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)) (.fork (leaf 94300641436780481776877608) (leaf 94300641405253634983526424))) (.fork (.fork (leaf 94300641436780481776779288) (leaf 94300641436780481642561560)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703145) (leaf 106115288703129))))))
def RootsLRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLL
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 7084382990303170461848))))) (.fork (.fork (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008)) (.fork (leaf 9150418326558640242840) (.fork (leaf 9150449853405433495704) (leaf 9150449853405299277976)))) (.fork (.fork (leaf 1531963) (leaf 34638710399019)) (.fork (leaf 33539064487979) (.fork (leaf 33539064422427) (leaf 67624059232299))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638576115755) (leaf 34638576050203)) (.fork (leaf 67624193450027) (leaf 32439015923739))) (.fork (.fork (leaf 67623924949035) (leaf 67623924883483)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 105016045559979) (leaf 103916399648939))))) (.fork (.fork (.fork (leaf 103916399583387) (leaf 138001394393259)) (.fork (leaf 105015911276715) (leaf 105015911211163))) (.fork (.fork (leaf 138001528610987) (leaf 102816351084699)) (.fork (leaf 138001260109995) (.fork (leaf 138001260044443) (leaf 9224227824150620029082))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026781) (leaf 68723839311931))) (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 68723570860061) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687724))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95509714830349899919622172) (leaf 95509714816837451367415836)) (.fork (leaf 106115557187765) (leaf 106115557187741))) (.fork (.fork (leaf 139101174472891) (leaf 103916399665309)) (.fork (leaf 139100906021045) (.fork (leaf 139100906021021) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905971869) (leaf 139100905906333))))))
def RootsLRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLL
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412))) (.fork (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244511))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638576148511) (leaf 69823216705591))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (.fork (leaf 69823216607263) (leaf 96111964126363120197550110)) (.fork (leaf 96114251527134608856891438) (.fork (leaf 96114251527134608856825886) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))))
def RootsLRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRL
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590))))) (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588751483038)) (.fork (leaf 9371810785588483047582) (.fork (leaf 9371806279240076607646) (leaf 1581121)))) (.fork (.fork (leaf 35738356260921) (leaf 35738356260913)) (.fork (leaf 35738356260897) (.fork (leaf 70922862583869) (leaf 35738356162593))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862583857) (leaf 70922862567481)) (.fork (leaf 35738221944865) (leaf 70922862567473))) (.fork (.fork (leaf 35737953509409) (leaf 70922862469153)) (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 106115691421881))) (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 141300197744829) (.fork (leaf 106115691389105) (leaf 106115691389089))))))
def RootsLRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLL
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197744825) (leaf 106115691323553)) (.fork (leaf 141300197744817) (leaf 141300197744801))) (.fork (.fork (leaf 106115557171377) (leaf 106115557171361)) (.fork (leaf 141300197728441) (.fork (leaf 106115557105825) (leaf 141300197728433))))) (.fork (.fork (.fork (leaf 141300197728417) (leaf 106115288670369)) (.fork (leaf 141300197695665) (.fork (leaf 141300197695649) (leaf 141300197630113)))) (.fork (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776)) (.fork (leaf 9445602264933595545760) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 55531042021381) (leaf 97926681115943860034904130))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))))
def RootsLRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRL
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (.fork (leaf 56630151012359) (leaf 56630687883271)) (.fork (leaf 98531217821735768226848834) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))))) (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))))))
def RootsLRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLL
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 127008023044231) (leaf 8486466157489772093634))) (.fork (.fork (leaf 7896134315035445444742) (leaf 8486430125394151096454)) (.fork (leaf 8486466154191170060422) (.fork (leaf 8486466157489704943750) (leaf 1646665))))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 48933166964745))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 48933703852101)) (.fork (leaf 57729796874309) (leaf 44535120437257))) (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 57729259970569) (.fork (leaf 57730333810761) (leaf 48933703852041))))) (.fork (.fork (.fork (leaf 57729796874249) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))))))
def RootsLRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRL
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 119311039013061) (leaf 128107132035269))))) (.fork (.fork (.fork (leaf 114912455598217) (leaf 128107668906181)) (.fork (leaf 119310502109321) (.fork (leaf 128107668971721) (leaf 119311039013001)))) (.fork (.fork (leaf 128107668906121) (leaf 8560262142083443769540)) (.fork (leaf 7969930299079227113608) (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443769480) (leaf 8560262142083443753096)) (.fork (leaf 1663051) (leaf 50033081294923))) (.fork (.fork (leaf 99740291179273090748661770) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 120410416455883) (leaf 8634004080183119200394))))) (.fork (.fork (.fork (leaf 8634058123378647646346) (leaf 8634058124478159274122)) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59928551710733))))))
def RootsLRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLL
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 59929625501773) (leaf 59928820162573))) (.fork (.fork (leaf 59929625468997) (leaf 51132458639373)) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 121509793849541))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 121510062301381)) (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306960662733))))) (.fork (.fork (.fork (leaf 121510062301325) (leaf 130306155323533)) (.fork (leaf 130306960629957) (leaf 121509793800333))) (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 8707854109071898132676) (.fork (leaf 8117504253868195217548) (leaf 8707800064226900869260))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212)) (.fork (leaf 8707854109071898083468) (leaf 1695823))) (.fork (.fork (leaf 44535523106831) (leaf 52232238784527)) (.fork (leaf 61028331806735) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887)))) (.fork (.fork (leaf 52232104501263) (leaf 61028197523471)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRR
def trieLRRRRR : Replay.Store := .fork trieLRRRRRL trieLRRRRRR
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))) (.fork (.fork (leaf 114912858300615) (leaf 122609573945547)) (.fork (leaf 131405666967755) (.fork (leaf 114912858300559) (leaf 122609573945543))))) (.fork (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 131406606508239) (leaf 122609573945487))) (.fork (.fork (leaf 131405666967695) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))))))
def RootsRLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLL
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532717199)) (.fork (leaf 131406606491847) (leaf 122609439662223))) (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 8781650092566125297862) (.fork (leaf 8191291231262545068174) (leaf 8781587041621250719886))))) (.fork (.fork (.fork (leaf 8781650092566125297806) (leaf 8781650092566125265038)) (.fork (leaf 8781650092016033906830) (leaf 1712209))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 53331750412361))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 53331750363153))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 101553901350691461298487368) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712))))))
def RootsRLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRL
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101553901350691461298487312) (leaf 101553901350691461298454544)) (.fork (leaf 101553901350691461164236816) (leaf 114912858317001))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937)))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (.fork (leaf 8855446076609906966672) (leaf 8855446076609906933904))))) (.fork (.fork (.fork (leaf 8855446076609772716176) (leaf 82)) (.fork (leaf 210) (leaf 5839167571))) (.fork (.fork (leaf 6107603027) (leaf 6107619411)) (.fork (leaf 836881924263577371784019197970) (.fork (leaf 14430150867) (leaf 14698586323))))))
def RootsRLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLL
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698602707) (leaf 73148055830988085085618322)) (.fork (leaf 1744981) (leaf 51133264076883))) (.fork (.fork (leaf 48933972369477) (leaf 64327403610195)) (.fork (leaf 48933972369429) (.fork (leaf 51132995625029) (leaf 64327672045651))))) (.fork (.fork (.fork (leaf 51132995624981) (leaf 64327135158341)) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510599237843) (leaf 119311307530437)) (.fork (leaf 134704738771155) (.fork (leaf 119311307530389) (leaf 121510330785989))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (.fork (leaf 134704470319253) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721043) (leaf 48934106587207))))) (.fork (.fork (.fork (leaf 65426915254355) (leaf 48934106587159)) (.fork (leaf 52232641470535) (leaf 65427317907539))) (.fork (.fork (leaf 52232641470487) (leaf 65426781003847)) (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 103367511432038939215052822))))))
def RootsRLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRL
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110882003) (leaf 119311441748167)) (.fork (leaf 135804250415315) (leaf 119311441748119))) (.fork (.fork (leaf 122609976631495) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 135804116164759) (leaf 9076798002144061472918)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 53332287332425))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584173080) (leaf 103972048106303450790821912))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 119311441666201))))))
def RootsRLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLL
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920)) (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 1794139))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52233044189267) (leaf 51133398278219)) (.fork (leaf 67626206978131) (leaf 51133398278171))) (.fork (.fork (leaf 52232909905995) (leaf 67626341195859)) (.fork (leaf 52232909905947) (.fork (leaf 67626072694859) (leaf 50033349713947))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 104576584825608357357895706)) (.fork (leaf 122610379350227) (leaf 121510733439179))) (.fork (.fork (leaf 138003542139091) (leaf 121510733439131)) (.fork (leaf 122610245066955) (.fork (leaf 138003676356819) (leaf 122610245066907))))))
def RootsRLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRL
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138003407855819) (leaf 120410684874907)) (.fork (leaf 138003407855771) (leaf 9224371956933029609626))) (.fork (.fork (leaf 1810525) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 68725718605901))))) (.fork (.fork (.fork (leaf 51133398229021) (leaf 68725718605853)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 51132995575837))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121517887267174711324)) (.fork (leaf 105181121531399715324264476) (.fork (leaf 123709890977997) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 123709890977949) (leaf 139103053766861)) (.fork (leaf 121510733389981) (leaf 139103053766813))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))))
def RootsRLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLL
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 8265136760400524181660) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (.fork (leaf 53332690034767) (leaf 69825498701915)))) (.fork (.fork (leaf 53332690034719) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 69825364451407) (leaf 52232909873183))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664186910) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025195679) (.fork (leaf 123710025162959) (leaf 140202833862871))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612367) (leaf 122610245034143)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 140202699514015)) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161194654)))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 70925010329693)) (.fork (leaf 53332690051105) (leaf 70925010329689))) (.fork (.fork (leaf 53332690018337) (leaf 70925010313305)) (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 141302345490653) (leaf 123710025212065))))))
def RootsRLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLL
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025179345) (leaf 141302345490649)) (.fork (leaf 123710025179297) (leaf 141302345490641))) (.fork (.fork (leaf 123710025113761) (leaf 141302345490593)) (.fork (leaf 123709890961617) (.fork (leaf 141302345474265) (leaf 123709890961569))))) (.fork (.fork (.fork (leaf 141302345474257) (leaf 123709890896033)) (.fork (leaf 141302345474209) (leaf 141302345441489))) (.fork (.fork (leaf 123709622460577) (leaf 141302345441441)) (.fork (leaf 141302345375905) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 73148646198864834995962018) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))))
def RootsRLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRL
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))))
def RootsRLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLL
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076870068535266164902) (leaf 1908841)) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (.fork (leaf 62129454243881) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744)) (.fork (leaf 108807751456828358694338600) (leaf 108807751488355205487591464))) (.fork (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 132506789159081))))))
def RootsRLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRL
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 110016824868412175078228012)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))))
def RootsRLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLL
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438291535)) (.fork (leaf 69826438291503) (leaf 61029808201775))) (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762366017710)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856946225))))) (.fork (.fork (.fork (leaf 70926084202601) (leaf 62129856913489)) (.fork (leaf 62129856913457) (leaf 70926084202545))) (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 70926084186161) (.fork (leaf 62129722499121) (leaf 70926084153393))))))
def RootsRLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRL
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454063665) (leaf 70926083956785)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507192074417)))) (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 132507191877809) (.fork (leaf 141303419347177) (leaf 132507057856721))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507057856689) (leaf 141303419347153)) (.fork (leaf 141303419347121) (leaf 132507057660081))) (.fork (.fork (leaf 141303419314385) (leaf 141303419314353)) (.fork (leaf 132506789224625) (.fork (leaf 141303419117745) (leaf 9445818464107210014928))))) (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))) (.fork (.fork (leaf 9445818463007429755056) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))))
def RootsRLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLL
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 9298276040563618513108) (leaf 9298276040563618513076))) (.fork (.fork (leaf 9298276040563618382004) (leaf 9150688575524852891828)) (.fork (leaf 9298262528114529304756) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 9372063017957968363734) (leaf 9372063017957968363702)) (.fork (leaf 9372063017957968232630) (.fork (leaf 9150697582724241866934) (leaf 9372058511608756486326))))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRR
def trieRLRRRR : Replay.Store := .fork trieRLRRRRL trieRLRRRRR
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 70926621139061)) (.fork (leaf 66528440393833) (leaf 66528440393817))) (.fork (.fork (leaf 66528440393785) (leaf 70926621139049)) (.fork (leaf 70926621139033) (.fork (leaf 66528440295513) (leaf 66528440295481))))) (.fork (.fork (.fork (leaf 66528440164409) (leaf 70926621122665)) (.fork (leaf 70926621122649) (leaf 66528306077785))) (.fork (.fork (leaf 66528306077753) (leaf 66528305946681)) (.fork (leaf 70926621024345) (.fork (leaf 70926621024313) (leaf 70926620893241))))))
def RootsRRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLL
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300021) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 136905775554745) (leaf 141303956300009)) (.fork (leaf 141303956299993) (leaf 141303956299961))) (.fork (.fork (leaf 136905775456441) (leaf 136905775325369)) (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 141303956283577))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136905641107641) (leaf 141303956185305))) (.fork (.fork (leaf 141303956185273) (leaf 141303956054201)) (.fork (leaf 136904835801273) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 68727731871803) (leaf 69827243499579))))))
def RootsRRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRL
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114248139091603013227069530) (leaf 114248139091603013227069498)) (.fork (leaf 114248065300118170422165562) (leaf 114248139087094465260372026))) (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 139105067032763) (.fork (leaf 140204578660539) (leaf 9372081034555501134042))))) (.fork (.fork (.fork (leaf 9372081034555501134010) (leaf 9298289549712696230074)) (.fork (leaf 9372076526007534436538) (.fork (leaf 2072701) (leaf 70926889607285)))) (.fork (.fork (leaf 70926889607277) (leaf 70926889607229)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (leaf 70926889558125))) (.fork (.fork (leaf 70926889558109) (leaf 70926889492573)) (.fork (leaf 70926889492541) (.fork (leaf 68727329366109) (leaf 68727329366077))))) (.fork (.fork (.fork (leaf 68727329235005) (leaf 68726792364093)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))))))
def RootsRRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLL
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 141304224768189) (leaf 139105067245805))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 141304224719085) (leaf 141304224719069)) (.fork (leaf 141304224719037) (.fork (leaf 141304224653533) (leaf 141304224653501)))) (.fork (.fork (leaf 141304224522429) (leaf 139104664527069)) (.fork (leaf 139104664527037) (.fork (leaf 139104664395965) (leaf 139104127525053))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (.fork (leaf 70927023792239) (leaf 70927023792223))))) (.fork (.fork (.fork (leaf 70927023792191) (leaf 70927023726687)) (.fork (leaf 70927023726655) (leaf 69827243729007))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))))
def RootsRRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRL
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 69826975096895) (leaf 69826438225983))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358985975)) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 141304358985919)))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953183)) (.fork (leaf 141304358953151) (.fork (leaf 141304358887647) (leaf 141304358887615))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358756543) (leaf 140204578889967)) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 140204310388959) (leaf 140204310388927))))) (.fork (.fork (.fork (leaf 140204310257855) (leaf 140203773386943)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 2105473))))))
def RootsRRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLL
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 116061638510497148659695712) (leaf 116061638510497148659695680))) (.fork (.fork (leaf 116061638510497148659564608) (leaf 116061638510497148122693696)) (.fork (leaf 116061638510494949099438144) (.fork (leaf 116061638501487749844697152) (leaf 141304359002361))))) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929))))))
def RootsRRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRL
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (leaf 141304224686305))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 9482770506747171700960)) (.fork (leaf 9482770506747171700928) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3318163) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3391749) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (.fork (leaf 3514795) (leaf 3522821))))))
def RootsRRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLL
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3358983)) (.fork (leaf 3383707) (leaf 3408135))) (.fork (.fork (leaf 3424519) (leaf 3457287)) (.fork (leaf 3490055) (.fork (leaf 3522823) (leaf 3178761))))) (.fork (.fork (.fork (leaf 3211529) (leaf 3227913)) (.fork (leaf 3260681) (.fork (leaf 3326217) (leaf 3178765)))) (.fork (.fork (leaf 3244301) (leaf 3260685)) (.fork (leaf 3293453) (.fork (leaf 3326221) (leaf 3162383))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3260687) (leaf 3293455))) (.fork (.fork (leaf 3326223) (leaf 3375377)) (.fork (leaf 3408145) (.fork (leaf 3440913) (leaf 3457297))))) (.fork (.fork (.fork (leaf 3490065) (leaf 3522833)) (.fork (leaf 3178773) (leaf 3195157))) (.fork (.fork (leaf 3227925) (leaf 3277077)) (.fork (leaf 3293461) (.fork (leaf 3326229) (leaf 3162391))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3293463))) (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3473689))))) (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3162395) (.fork (leaf 3195163) (leaf 3244315)))) (.fork (.fork (leaf 3277083) (leaf 3293467)) (.fork (leaf 3326235) (.fork (leaf 3375389) (leaf 3391773))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3473695) (leaf 3490079))))) (.fork (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3244321) (leaf 3277089))) (.fork (.fork (leaf 3293473) (leaf 3326241)) (.fork (leaf 3178789) (.fork (leaf 3227941) (leaf 3260709))))))
def RootsRRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLL
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309861) (leaf 3326245)) (.fork (leaf 3162407) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3260711)) (.fork (leaf 3309863) (.fork (leaf 3326247) (leaf 3375401))))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3506473))) (.fork (.fork (leaf 3522857) (leaf 3162411)) (.fork (leaf 3195179) (.fork (leaf 3244331) (leaf 3260715))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3506477)) (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3440943))))) (.fork (.fork (.fork (leaf 3457327) (leaf 3506479)) (.fork (leaf 3522863) (leaf 3178801))) (.fork (.fork (leaf 3244337) (leaf 3309873)) (.fork (leaf 3326257) (.fork (leaf 3162419) (leaf 3195187))))))
def RootsRRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRL
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227955) (leaf 3277107)) (.fork (leaf 3309875) (leaf 3326259))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3473719)))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3178809) (.fork (leaf 3227961) (leaf 3277113))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309881) (leaf 3326265)) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3178813))))) (.fork (.fork (.fork (leaf 3277117) (leaf 3309885)) (.fork (leaf 3326269) (leaf 3211583))) (.fork (.fork (leaf 3277119) (leaf 3309887)) (.fork (leaf 3326271) (.fork (leaf 3350935) (leaf 3375425))))))
def RootsRRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLL
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3227973) (leaf 3260741))))) (.fork (.fork (.fork (leaf 3293509) (leaf 3342661)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743)))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3375433) (.fork (leaf 3408201) (leaf 3424585))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457353) (leaf 3490121)) (.fork (leaf 3539273) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667))))) (.fork (.fork (.fork (leaf 3375437) (leaf 3391821)) (.fork (leaf 3440973) (leaf 3457357))) (.fork (.fork (leaf 3490125) (leaf 3539277)) (.fork (leaf 3359055) (.fork (leaf 3408207) (leaf 3440975))))))
def RootsRRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRL
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457359) (leaf 3490127)) (.fork (leaf 3539279) (leaf 3178833))) (.fork (.fork (leaf 3342673) (leaf 3162451)) (.fork (leaf 3195219) (.fork (leaf 3227987) (leaf 3277139))))) (.fork (.fork (.fork (leaf 3293523) (leaf 3342675)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3473749)))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (.fork (leaf 3408215) (leaf 3424599))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473751) (leaf 3490135)) (.fork (leaf 3539287) (leaf 3178841))) (.fork (.fork (leaf 3277145) (leaf 3293529)) (.fork (leaf 3342681) (.fork (leaf 3359067) (leaf 3391835))))) (.fork (.fork (.fork (leaf 3440987) (leaf 3473755)) (.fork (leaf 3490139) (leaf 3539291))) (.fork (.fork (leaf 3178845) (leaf 3244381)) (.fork (leaf 3277149) (.fork (leaf 3293533) (leaf 3342685))))))
def RootsRRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLL
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3293535))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3440993))))) (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3162467)))) (.fork (.fork (leaf 3195235) (leaf 3228003)) (.fork (leaf 3260771) (.fork (leaf 3309923) (leaf 3342691))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3506533) (leaf 3539301)) (.fork (leaf 3359079) (.fork (leaf 3408231) (leaf 3424615))))) (.fork (.fork (.fork (leaf 3457383) (leaf 3506535)) (.fork (leaf 3539303) (leaf 3178857))) (.fork (.fork (leaf 3309929) (leaf 3342697)) (.fork (leaf 3178861) (.fork (leaf 3195245) (leaf 3244397))))))
def RootsRRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRL
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260781) (leaf 3309933)) (.fork (leaf 3342701) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3342703))))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3178869) (.fork (leaf 3228021) (leaf 3277173))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309941) (leaf 3342709)) (.fork (leaf 3211639) (leaf 3228023))) (.fork (.fork (leaf 3252619) (leaf 3277175)) (.fork (leaf 3309943) (.fork (leaf 3342711) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3162491) (.fork (leaf 3187075) (leaf 3195259))))))
def RootsRRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLL
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3244411)) (.fork (leaf 3277179) (leaf 3309947))) (.fork (.fork (leaf 3342715) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178881) (leaf 3211649)) (.fork (leaf 3244417) (leaf 3277185))) (.fork (.fork (leaf 3309953) (leaf 3342721)) (.fork (leaf 11) (.fork (leaf 139) (leaf 1179664))))) (.fork (.fork (.fork (leaf 19) (leaf 147)) (.fork (leaf 1245208) (leaf 1277980))) (.fork (.fork (leaf 1294366) (leaf 35)) (.fork (leaf 163) (.fork (leaf 1376296) (leaf 1474612))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1490998) (leaf 1572928)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1638472) (leaf 1671244)) (.fork (leaf 1687630) (.fork (leaf 1835104) (leaf 107))))) (.fork (.fork (.fork (leaf 235) (leaf 1966192)) (.fork (leaf 115) (.fork (leaf 243) (leaf 2031736)))) (.fork (.fork (leaf 2064508) (leaf 2080894)) (.fork (leaf 631424684781510927709598064791) (.fork (leaf 132505178349713) (leaf 136903761797273))))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRR
def trieRRRRRR : Replay.Store := .fork trieRRRRRRL trieRRRRRRR
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert001256
namespace Cert001256
open Q7.Orbit001256
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,20,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert001256
namespace Q7.Orbit001256
open Cert001256
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit001256
namespace Q7.Orbit001256
open Cert001256
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit001256
namespace Q7.Orbit001256
open Cert001256
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 40 48 = [0, 0, 1, 2, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit001256
namespace Cert001256
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 2] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), ⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 34] (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨linkRootsLLLLLLL m, linkRootsLLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLRL {f : Assignment} (m : Model f) : RootsLLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩, ⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 7, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLRR {f : Assignment} (m : Model f) : RootsLLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 3 0 [2, 7, 19] (by decide)), (m.upC 3 0 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 19] (by decide)), ⟨(m.upC 3 0 [1, 7, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [7, 11, 19] (by decide)), ⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨linkRootsLLLLLRL m, linkRootsLLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRLL {f : Assignment} (m : Model f) : RootsLLLLRLL f :=
  ⟨⟨⟨⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRLR {f : Assignment} (m : Model f) : RootsLLLLRLR f :=
  ⟨⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 21, 37] (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 1, 37] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨linkRootsLLLLRLL m, linkRootsLLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRRL {f : Assignment} (m : Model f) : RootsLLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)), (m.upC 5 1 [7, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)), (m.upC 5 1 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 2, 14] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 2, 22] (by decide)), (m.upC 6 0 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 0 [7, 14, 22] (by decide)), ⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.upC 6 0 [7, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRRR {f : Assignment} (m : Model f) : RootsLLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [2, 22, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨linkRootsLLLLRRL m, linkRootsLLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkRootsLLLLRL m, linkRootsLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkRootsLLLLL m, linkRootsLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLLL {f : Assignment} (m : Model f) : RootsLLLRLLL f :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 15] (by decide)), ⟨(m.upC 7 0 [6, 5, 23] (by decide)), (m.upC 7 0 [6, 5, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [6, 3, 15] (by decide)), (m.upC 7 0 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [6, 15, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 23, 39] (by decide)), (m.upC 7 0 [5, 3, 15] (by decide))⟩, ⟨(m.upC 7 0 [5, 3, 23] (by decide)), ⟨(m.upC 7 0 [5, 3, 39] (by decide)), (m.upC 7 0 [5, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLLR {f : Assignment} (m : Model f) : RootsLLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 7 0 [3, 15, 23] (by decide)), (m.upC 7 0 [3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 5, 15] (by decide)), (m.upC 7 1 [6, 5, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 3, 15] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 3, 23] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 15, 23] (by decide)), ⟨(m.upC 7 1 [6, 15, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨linkRootsLLLRLLL m, linkRootsLLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLRL {f : Assignment} (m : Model f) : RootsLLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 7 1 [5, 3, 15] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩, ⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 15, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 15, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 15, 23] (by decide)), ⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.upC 7 1 [15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLRR {f : Assignment} (m : Model f) : RootsLLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨linkRootsLLLRLRL m, linkRootsLLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRLL {f : Assignment} (m : Model f) : RootsLLLRRLL f :=
  ⟨⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRLR {f : Assignment} (m : Model f) : RootsLLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 26] (by decide)), ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [2, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨linkRootsLLLRRLL m, linkRootsLLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRRL {f : Assignment} (m : Model f) : RootsLLLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)), (m.upC 11 0 [9, 15, 3] (by decide))⟩, ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 11 0 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 0 [15, 3, 27] (by decide)), ⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRRR {f : Assignment} (m : Model f) : RootsLLLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 15] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 15, 27] (by decide)), ⟨(m.upC 11 1 [10, 15, 43] (by decide)), (m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 15, 3] (by decide)), ⟨(m.upC 11 1 [9, 15, 27] (by decide)), (m.upC 11 1 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨linkRootsLLLRRRL m, linkRootsLLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkRootsLLLRRL m, linkRootsLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkRootsLLLRL m, linkRootsLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkRootsLLLL m, linkRootsLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLLL {f : Assignment} (m : Model f) : RootsLLRLLLL f :=
  ⟨⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [15, 3, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)), (m.upC 11 1 [15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)), (m.upC 12 0 [13, 14, 44] (by decide))⟩, ⟨(m.upC 12 0 [13, 28, 44] (by decide)), ⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLLR {f : Assignment} (m : Model f) : RootsLLRLLLR f :=
  ⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)), (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.upC 13 0 [12, 5, 29] (by decide)), (m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨linkRootsLLRLLLL m, linkRootsLLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLRL {f : Assignment} (m : Model f) : RootsLLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)), (m.upC 13 0 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 45] (by decide)), (m.upC 13 0 [15, 5, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 5, 29] (by decide)), ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [5, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 15, 9] (by decide)), (m.upC 13 1 [12, 15, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLRR {f : Assignment} (m : Model f) : RootsLLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)), (m.upC 13 1 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [15, 9, 29] (by decide)), (m.upC 13 1 [15, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [15, 5, 29] (by decide)), ⟨(m.upC 13 1 [15, 5, 45] (by decide)), (m.upC 13 1 [15, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [9, 29, 45] (by decide)), ⟨(m.upC 13 1 [5, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨linkRootsLLRLLRL m, linkRootsLLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRLL {f : Assignment} (m : Model f) : RootsLLRLRLL f :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [15, 12, 6] (by decide)), ⟨(m.upC 14 0 [15, 12, 46] (by decide)), (m.upC 14 0 [15, 10, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)), (m.upC 14 0 [15, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [15, 6, 46] (by decide)), (m.upC 14 0 [15, 30, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 30] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRLR {f : Assignment} (m : Model f) : RootsLLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.upC 14 0 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 46] (by decide)), (m.upC 14 0 [10, 30, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [6, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩, ⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)), ⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 10] (by decide)), ⟨(m.upC 14 1 [15, 12, 6] (by decide)), (m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)), (m.upC 14 1 [15, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [15, 10, 30] (by decide)), ⟨(m.upC 14 1 [15, 10, 46] (by decide)), (m.upC 14 1 [15, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨linkRootsLLRLRLL m, linkRootsLLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRRL {f : Assignment} (m : Model f) : RootsLLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)), (m.upC 14 1 [10, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRRR {f : Assignment} (m : Model f) : RootsLLRLRRR f :=
  ⟨⟨⟨⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 13, 11] (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 7] (by decide)), (m.upC 15 0 [14, 13, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)), (m.upC 15 0 [14, 11, 7] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 7] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)), (m.upC 15 0 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 31, 47] (by decide)), ⟨(m.upC 15 0 [11, 7, 31] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨linkRootsLLRLRRL m, linkRootsLLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkRootsLLRLRL m, linkRootsLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkRootsLLRLL m, linkRootsLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLLL {f : Assignment} (m : Model f) : RootsLLRRLLL f :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide)), ⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 11, 7] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 7, 47] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLLR {f : Assignment} (m : Model f) : RootsLLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)), (m.upC 15 1 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨linkRootsLLRRLLL m, linkRootsLLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLRL {f : Assignment} (m : Model f) : RootsLLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLRR {f : Assignment} (m : Model f) : RootsLLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 25, 1] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.upC 17 1 [25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨linkRootsLLRRLRL m, linkRootsLLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRLL {f : Assignment} (m : Model f) : RootsLLRRRLL f :=
  ⟨⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [22, 26, 2] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.upC 18 1 [26, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRLR {f : Assignment} (m : Model f) : RootsLLRRRLR f :=
  ⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)), (m.upC 19 0 [18, 23, 51] (by decide))⟩, ⟨(m.upC 19 0 [18, 27, 3] (by decide)), ⟨(m.upC 19 0 [18, 27, 51] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [17, 23, 27] (by decide)), (m.upC 19 0 [17, 23, 3] (by decide))⟩, ⟨(m.upC 19 0 [17, 23, 51] (by decide)), ⟨(m.upC 19 0 [17, 27, 3] (by decide)), (m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨linkRootsLLRRRLL m, linkRootsLLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRRL {f : Assignment} (m : Model f) : RootsLLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 19 0 [17, 3, 51] (by decide)), (m.upC 19 0 [23, 27, 3] (by decide))⟩, ⟨(m.upC 19 0 [23, 27, 51] (by decide)), (m.upC 19 0 [23, 3, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [27, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [18, 23, 27] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 3] (by decide)), ⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRRR {f : Assignment} (m : Model f) : RootsLLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.upC 19 1 [17, 23, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [17, 3, 51] (by decide)), ⟨(m.upC 19 1 [23, 27, 3] (by decide)), (m.upC 19 1 [23, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.pinC 20 0 (by decide)), ⟨(m.pinC 20 1 (by decide)), (m.upC 20 0 [21, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨linkRootsLLRRRRL m, linkRootsLLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkRootsLLRRRL m, linkRootsLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkRootsLLRRL m, linkRootsLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkRootsLLRL m, linkRootsLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkRootsLLL m, linkRootsLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLLL {f : Assignment} (m : Model f) : RootsLRLLLLL f :=
  ⟨⟨⟨⟨(m.upC 20 0 [21, 28] (by decide)), (m.upC 20 0 [22, 28] (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide)), (m.upC 20 1 [21, 22] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 28] (by decide)), (m.upC 20 1 [22, 28] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 23, 29] (by decide)), (m.upC 21 0 [20, 23, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [20, 29, 5] (by decide)), ⟨(m.upC 21 0 [20, 29, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLLR {f : Assignment} (m : Model f) : RootsLRLLLLR f :=
  ⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 29] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)), (m.upC 21 1 [20, 17, 29] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 5] (by decide)), ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)), (m.upC 22 0 [23, 20, 30] (by decide))⟩, ⟨(m.upC 22 0 [23, 20, 6] (by decide)), ⟨(m.upC 22 0 [23, 20, 54] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨linkRootsLRLLLLL m, linkRootsLRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLRL {f : Assignment} (m : Model f) : RootsLRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [20, 30, 6] (by decide)), (m.upC 22 0 [20, 30, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [23, 20, 18] (by decide)), ⟨(m.upC 22 1 [23, 20, 30] (by decide)), (m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLRR {f : Assignment} (m : Model f) : RootsLRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [22, 19, 7] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 55] (by decide)), (m.upC 23 0 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 7, 55] (by decide)), ⟨(m.upC 23 0 [19, 31, 7] (by decide)), (m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)), (m.upC 23 0 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨linkRootsLRLLLRL m, linkRootsLRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRLL {f : Assignment} (m : Model f) : RootsLRLLRLL f :=
  ⟨⟨⟨⟨(m.lowC 23 0 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 7, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRLR {f : Assignment} (m : Model f) : RootsLRLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩, ⟨(m.sepC 24 (by decide)), ⟨(m.upC 24 0 [25, 26, 28] (by decide)), (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 26, 28] (by decide)), ⟨(m.lowC 24 1 [25, 26, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 17] (by decide)), ⟨(m.upC 25 0 [24, 29, 9] (by decide)), (m.upC 25 0 [24, 29, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨linkRootsLRLLRLL m, linkRootsLRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRRL {f : Assignment} (m : Model f) : RootsLRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.upC 25 0 [24, 17, 57] (by decide))⟩, ⟨(m.upC 25 0 [24, 9, 57] (by decide)), (m.upC 25 0 [27, 29, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.upC 25 0 [27, 17, 57] (by decide))⟩, ⟨(m.upC 25 0 [27, 9, 57] (by decide)), ⟨(m.upC 25 0 [29, 17, 9] (by decide)), (m.upC 25 0 [29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [29, 9, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRRR {f : Assignment} (m : Model f) : RootsLRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 57] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 29, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)), (m.upC 25 1 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 1 [27, 29, 57] (by decide)), ⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 57] (by decide)), ⟨(m.upC 25 1 [29, 9, 57] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨linkRootsLRLLRRL m, linkRootsLRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkRootsLRLLRL m, linkRootsLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkRootsLRLLL m, linkRootsLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLLL {f : Assignment} (m : Model f) : RootsLRLRLLL f :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [27, 30, 10] (by decide)), (m.upC 26 0 [27, 30, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [27, 18, 10] (by decide)), (m.upC 26 0 [27, 10, 58] (by decide))⟩, ⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [24, 30, 58] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.upC 26 0 [30, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLLR {f : Assignment} (m : Model f) : RootsLRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 26 0 [30, 18, 58] (by decide)), (m.upC 26 0 [30, 10, 58] (by decide))⟩, ⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [27, 24, 30] (by decide)), (m.upC 26 1 [27, 24, 18] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 10] (by decide)), (m.upC 26 1 [27, 24, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)), (m.upC 26 1 [27, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [27, 30, 58] (by decide)), ⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨linkRootsLRLRLLL m, linkRootsLRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLRL {f : Assignment} (m : Model f) : RootsLRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 10, 58] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.upC 26 1 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLRR {f : Assignment} (m : Model f) : RootsLRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 25, 19] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 0 [26, 19, 11] (by decide)), (m.upC 27 0 [26, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨linkRootsLRLRLRL m, linkRootsLRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRLL {f : Assignment} (m : Model f) : RootsLRLRRLL f :=
  ⟨⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩, ⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 11, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRLR {f : Assignment} (m : Model f) : RootsLRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [25, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 19, 59] (by decide)), (m.upC 27 1 [25, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 24, 20] (by decide)), ⟨(m.upC 28 0 [29, 20, 12] (by decide)), (m.upC 28 0 [29, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨linkRootsLRLRRLL m, linkRootsLRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRRL {f : Assignment} (m : Model f) : RootsLRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 20, 12] (by decide))⟩, ⟨(m.upC 28 0 [30, 20, 60] (by decide)), (m.upC 28 0 [24, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [24, 20, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 24, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)), (m.upC 28 1 [29, 20, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 20, 60] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩, ⟨(m.upC 28 1 [24, 20, 60] (by decide)), ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRRR {f : Assignment} (m : Model f) : RootsLRLRRRR f :=
  ⟨⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)), (m.upC 29 0 [28, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [28, 13, 61] (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)), (m.upC 29 0 [25, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [21, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨linkRootsLRLRRRL m, linkRootsLRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkRootsLRLRRL m, linkRootsLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkRootsLRLRL m, linkRootsLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkRootsLRLL m, linkRootsLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLLL {f : Assignment} (m : Model f) : RootsLRRLLLL f :=
  ⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 61] (by decide)), ⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.upC 29 1 [25, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [25, 21, 61] (by decide)), ⟨(m.upC 29 1 [25, 13, 61] (by decide)), (m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLLR {f : Assignment} (m : Model f) : RootsLRRLLLR f :=
  ⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 28, 26] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨linkRootsLRRLLLL m, linkRootsLRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLRL {f : Assignment} (m : Model f) : RootsLRRLLRL f :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)), (m.upC 30 0 [26, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩, ⟨(m.lowC 30 0 [31, 28, 26, 22, 62] (by decide)), ⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)), (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLRR {f : Assignment} (m : Model f) : RootsLRRLLRR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)), (m.upC 30 1 [28, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 14, 62] (by decide)), (m.upC 30 1 [26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.sepC 31 (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 29, 27] (by decide)), (m.upC 31 0 [30, 29, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 15] (by decide)), ⟨(m.upC 31 0 [30, 29, 63] (by decide)), (m.upC 31 0 [30, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨linkRootsLRRLLRL m, linkRootsLRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRLL {f : Assignment} (m : Model f) : RootsLRRLRLL f :=
  ⟨⟨⟨⟨(m.upC 31 0 [30, 23, 63] (by decide)), (m.upC 31 0 [29, 27, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 23, 15] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)), (m.upC 31 0 [23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29, 27] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)), (m.upC 31 1 [30, 29, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 63] (by decide)), ⟨(m.upC 31 1 [30, 27, 23] (by decide)), (m.upC 31 1 [30, 27, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRLR {f : Assignment} (m : Model f) : RootsLRRLRLR f :=
  ⟨⟨⟨⟨(m.upC 31 1 [30, 27, 63] (by decide)), (m.upC 31 1 [30, 23, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 63] (by decide)), (m.upC 31 1 [30, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 27, 23] (by decide)), (m.upC 31 1 [29, 27, 15] (by decide))⟩, ⟨(m.upC 31 1 [29, 27, 63] (by decide)), ⟨(m.upC 31 1 [29, 23, 15] (by decide)), (m.upC 31 1 [29, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 15, 63] (by decide)), (m.upC 31 1 [27, 23, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 23, 63] (by decide)), ⟨(m.upC 31 1 [27, 15, 63] (by decide)), (m.upC 31 1 [23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨linkRootsLRRLRLL m, linkRootsLRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRRL {f : Assignment} (m : Model f) : RootsLRRLRRL f :=
  ⟨⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 33 (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 1] (by decide)), ⟨(m.upC 33 0 [35, 49, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.upC 33 0 [37, 49, 1] (by decide))⟩, ⟨(m.upC 33 0 [41, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRRR {f : Assignment} (m : Model f) : RootsLRRLRRR f :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)), (m.upC 33 1 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [37, 41, 1] (by decide)), ⟨(m.upC 33 1 [37, 49, 1] (by decide)), (m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨linkRootsLRRLRRL m, linkRootsLRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkRootsLRRLRL m, linkRootsLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkRootsLRRLL m, linkRootsLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLLL {f : Assignment} (m : Model f) : RootsLRRRLLL f :=
  ⟨⟨⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [35, 42, 2] (by decide)), ⟨(m.upC 34 1 [35, 50, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLLR {f : Assignment} (m : Model f) : RootsLRRRLLR f :=
  ⟨⟨⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 51] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)), (m.upC 35 0 [34, 39, 51] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 3] (by decide)), ⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨linkRootsLRRRLLL m, linkRootsLRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLRL {f : Assignment} (m : Model f) : RootsLRRRLRL f :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 43] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 43, 51] (by decide)), (m.upC 35 0 [33, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.upC 35 0 [39, 43, 51] (by decide)), (m.upC 35 0 [39, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.upC 35 0 [43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLRR {f : Assignment} (m : Model f) : RootsLRRRLRR f :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.upC 35 1 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 43] (by decide)), (m.upC 35 1 [34, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)), (m.upC 35 1 [34, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [34, 43, 3] (by decide)), ⟨(m.upC 35 1 [33, 39, 43] (by decide)), (m.upC 35 1 [33, 39, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [33, 39, 3] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 3] (by decide)), ⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨linkRootsLRRRLRL m, linkRootsLRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRLL {f : Assignment} (m : Model f) : RootsLRRRRLL f :=
  ⟨⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.sepC 36 (by decide)), (m.upC 36 0 [37, 38, 44] (by decide))⟩⟩, ⟨⟨(m.lowC 36 0 [37, 38, 32, 52, 4] (by decide)), (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.upC 36 1 [37, 38, 44] (by decide)), (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 33, 45] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [36, 45, 53] (by decide)), ⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRLR {f : Assignment} (m : Model f) : RootsLRRRRLR f :=
  ⟨⟨⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 45, 53] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [33, 45, 53] (by decide)), (m.upC 37 0 [33, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.upC 37 0 [45, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)), (m.upC 37 1 [36, 39, 45] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 53] (by decide)), ⟨(m.upC 37 1 [36, 39, 5] (by decide)), (m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨linkRootsLRRRRLL m, linkRootsLRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRRL {f : Assignment} (m : Model f) : RootsLRRRRRL f :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.upC 37 1 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 1 [39, 33, 53] (by decide)), ⟨(m.upC 37 1 [39, 33, 5] (by decide)), (m.upC 37 1 [39, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [39, 45, 5] (by decide)), (m.upC 37 1 [39, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [33, 45, 53] (by decide)), (m.upC 37 1 [33, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [33, 53, 5] (by decide)), (m.upC 37 1 [45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRRR {f : Assignment} (m : Model f) : RootsLRRRRRR f :=
  ⟨⟨⟨⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [39, 34, 6] (by decide)), (m.upC 38 0 [39, 46, 6] (by decide))⟩, ⟨(m.upC 38 0 [39, 54, 6] (by decide)), ⟨(m.upC 38 0 [36, 34, 46] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.upC 38 0 [36, 46, 54] (by decide))⟩, ⟨(m.upC 38 0 [36, 46, 6] (by decide)), ⟨(m.upC 38 0 [36, 54, 6] (by decide)), (m.upC 38 0 [34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [34, 46, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩, ⟨(m.upC 38 0 [46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨linkRootsLRRRRRL m, linkRootsLRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkRootsLRRRRL m, linkRootsLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkRootsLRRRL m, linkRootsLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkRootsLRRL m, linkRootsLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkRootsLRL m, linkRootsLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkRootsLL m, linkRootsLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLLL {f : Assignment} (m : Model f) : RootsRLLLLLL f :=
  ⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)), (m.upC 38 1 [39, 36, 46] (by decide))⟩, ⟨(m.upC 38 1 [39, 36, 54] (by decide)), ⟨(m.upC 38 1 [39, 36, 6] (by decide)), (m.upC 38 1 [39, 34, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [39, 34, 54] (by decide)), (m.upC 38 1 [39, 34, 6] (by decide))⟩, ⟨(m.upC 38 1 [39, 46, 54] (by decide)), (m.upC 38 1 [39, 46, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 54, 6] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 54] (by decide)), ⟨(m.upC 38 1 [36, 34, 6] (by decide)), (m.upC 38 1 [36, 46, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLLR {f : Assignment} (m : Model f) : RootsRLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 38 1 [36, 46, 6] (by decide)), (m.upC 38 1 [36, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 0 [38, 37, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 55] (by decide)), ⟨(m.upC 39 0 [38, 37, 7] (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨linkRootsRLLLLLL m, linkRootsRLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLRL {f : Assignment} (m : Model f) : RootsRLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 39 0 [38, 35, 55] (by decide)), (m.upC 39 0 [38, 35, 7] (by decide))⟩, ⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 55, 7] (by decide)), (m.upC 39 0 [37, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 55] (by decide)), ⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)), (m.upC 39 0 [37, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [35, 47, 55] (by decide)), (m.upC 39 0 [35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)), ⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLRR {f : Assignment} (m : Model f) : RootsRLLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [37, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 35] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 37, 47] (by decide)), (m.upC 39 1 [38, 37, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 37, 7] (by decide)), ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 35, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 55] (by decide)), ⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨linkRootsRLLLLRL m, linkRootsRLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRLL {f : Assignment} (m : Model f) : RootsRLLLRLL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)), (m.pinC 40 0 (by decide))⟩, ⟨(m.pinC 40 1 (by decide)), (m.upC 40 0 [41, 42] (by decide))⟩⟩, ⟨⟨(m.upC 40 0 [41, 44] (by decide)), (m.upC 40 0 [42, 44] (by decide))⟩, ⟨(m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide)), ⟨(m.upC 40 1 [41, 42] (by decide)), (m.upC 40 1 [41, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRLR {f : Assignment} (m : Model f) : RootsRLLLRLR f :=
  ⟨⟨⟨⟨(m.upC 40 1 [42, 44] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 43, 45] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 43, 33] (by decide)), (m.upC 41 0 [40, 43, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 43, 9] (by decide)), ⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)), (m.upC 41 1 [40, 43, 33] (by decide))⟩, ⟨(m.upC 41 1 [40, 43, 57] (by decide)), ⟨(m.upC 41 1 [40, 43, 9] (by decide)), (m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨linkRootsRLLLRLL m, linkRootsRLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRRL {f : Assignment} (m : Model f) : RootsRLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 33, 57] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [40, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.sepC 42 (by decide)), ⟨(m.upC 42 0 [43, 40, 46] (by decide)), (m.upC 42 0 [43, 40, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [43, 40, 58] (by decide)), (m.upC 42 0 [43, 40, 10] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), (m.upC 42 0 [40, 46, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [40, 46, 10] (by decide)), (m.upC 42 0 [40, 34, 58] (by decide))⟩, ⟨(m.upC 42 0 [40, 34, 10] (by decide)), ⟨(m.upC 42 0 [40, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRRR {f : Assignment} (m : Model f) : RootsRLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 40, 46] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩, ⟨(m.upC 42 1 [43, 40, 58] (by decide)), (m.upC 42 1 [43, 40, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), ⟨(m.upC 42 1 [40, 34, 58] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [40, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 47, 35] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨linkRootsRLLLRRL m, linkRootsRLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRootsRLLLRL m, linkRootsRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRootsRLLLL m, linkRootsRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLLL {f : Assignment} (m : Model f) : RootsRLLRLLL f :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [47, 35, 11] (by decide)), ⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLLR {f : Assignment} (m : Model f) : RootsRLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 59, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨linkRootsRLLRLLL m, linkRootsRLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLRL {f : Assignment} (m : Model f) : RootsRLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 44 0 [45, 46, 40] (by decide)), (m.upC 44 0 [45, 40, 36] (by decide))⟩, ⟨(m.upC 44 0 [45, 40, 60] (by decide)), (m.upC 44 0 [45, 40, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 40, 36] (by decide)), (m.upC 44 0 [46, 40, 60] (by decide))⟩, ⟨(m.upC 44 0 [46, 40, 12] (by decide)), ⟨(m.upC 44 0 [40, 36, 60] (by decide)), (m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 40] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [45, 40, 60] (by decide)), (m.upC 44 1 [45, 40, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 40, 36] (by decide)), ⟨(m.upC 44 1 [46, 40, 60] (by decide)), (m.upC 44 1 [46, 40, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLRR {f : Assignment} (m : Model f) : RootsRLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 44 1 [40, 36, 60] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))⟩⟩, ⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [44, 47, 37] (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 61] (by decide)), ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 37, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [44, 37, 13] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 37] (by decide)), ⟨(m.upC 45 0 [47, 41, 61] (by decide)), (m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)), (m.upC 45 0 [47, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 61, 13] (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨linkRootsRLLRLRL m, linkRootsRLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRLL {f : Assignment} (m : Model f) : RootsRLLRRLL f :=
  ⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide)), ⟨(m.upC 45 1 [44, 47, 37] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)), (m.upC 45 1 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 37, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 37, 61] (by decide)), (m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRLR {f : Assignment} (m : Model f) : RootsRLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [47, 44, 38] (by decide)), (m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)), (m.upC 46 0 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 62] (by decide)), ⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨linkRootsRLLRRLL m, linkRootsRLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRRL {f : Assignment} (m : Model f) : RootsRLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 46 0 [47, 38, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 38, 62] (by decide)), (m.upC 46 0 [44, 38, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 38] (by decide)), (m.upC 46 1 [47, 44, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 14] (by decide)), ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRRR {f : Assignment} (m : Model f) : RootsRLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [44, 38, 62] (by decide)), (m.upC 46 1 [44, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 62, 14] (by decide)), ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 46 1 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨linkRootsRLLRRRL m, linkRootsRLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRootsRLLRRL m, linkRootsRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRootsRLLRL m, linkRootsRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRootsRLLL m, linkRootsRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLLL {f : Assignment} (m : Model f) : RootsRLRLLLL f :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)), (m.upC 47 0 [46, 45, 63] (by decide))⟩, ⟨(m.upC 47 0 [46, 45, 15] (by decide)), (m.upC 47 0 [46, 43, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 0 [45, 43, 15] (by decide)), ⟨(m.upC 47 0 [43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLLR {f : Assignment} (m : Model f) : RootsRLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 15] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 39, 15] (by decide)), (m.upC 47 1 [46, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 63] (by decide)), (m.upC 47 1 [45, 43, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)), (m.upC 47 1 [45, 39, 15] (by decide))⟩, ⟨(m.upC 47 1 [45, 63, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.upC 47 1 [43, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨linkRootsRLRLLLL m, linkRootsRLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLRL {f : Assignment} (m : Model f) : RootsRLRLLRL f :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 33] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLRR {f : Assignment} (m : Model f) : RootsRLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨linkRootsRLRLLRL m, linkRootsRLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRLL {f : Assignment} (m : Model f) : RootsRLRLRLL f :=
  ⟨⟨⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRLR {f : Assignment} (m : Model f) : RootsRLRLRLR f :=
  ⟨⟨⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 55, 59] (by decide)), (m.upC 51 0 [50, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)), (m.upC 51 0 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [55, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨linkRootsRLRLRLL m, linkRootsRLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRRL {f : Assignment} (m : Model f) : RootsRLRLRRL f :=
  ⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRRR {f : Assignment} (m : Model f) : RootsRLRLRRR f :=
  ⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [55, 49, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)), (m.upC 53 0 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 0 [55, 61, 37] (by decide)), ⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨linkRootsRLRLRRL m, linkRootsRLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRootsRLRLRL m, linkRootsRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRootsRLRLL m, linkRootsRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLLL {f : Assignment} (m : Model f) : RootsRLRRLLL f :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [61, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 50, 22] (by decide)), ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLLR {f : Assignment} (m : Model f) : RootsRLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 38, 22] (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [50, 62, 22] (by decide)), ⟨(m.upC 54 1 [50, 38, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨linkRootsRLRRLLL m, linkRootsRLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLRL {f : Assignment} (m : Model f) : RootsRLRRLRL f :=
  ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 51] (by decide)), ⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 51, 63] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 23] (by decide)), (m.upC 55 0 [54, 63, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 51, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 63, 23] (by decide)), ⟨(m.upC 55 0 [53, 39, 23] (by decide)), (m.upC 55 0 [51, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLRR {f : Assignment} (m : Model f) : RootsRLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)), (m.upC 55 0 [63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 63] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 39, 23] (by decide)), ⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨linkRootsRLRRLRL m, linkRootsRLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRLL {f : Assignment} (m : Model f) : RootsRLRRRLL f :=
  ⟨⟨⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [51, 63, 23] (by decide))⟩, ⟨(m.upC 55 1 [51, 39, 23] (by decide)), ⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 49] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRLR {f : Assignment} (m : Model f) : RootsRLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨linkRootsRLRRRLL m, linkRootsRLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRRL {f : Assignment} (m : Model f) : RootsRLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [62, 50, 26] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRRR {f : Assignment} (m : Model f) : RootsRLRRRRR f :=
  ⟨⟨⟨⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 42] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 58 1 [50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨linkRootsRLRRRRL m, linkRootsRLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRootsRLRRRL m, linkRootsRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRootsRLRRL m, linkRootsRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRootsRLRL m, linkRootsRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRootsRLL m, linkRootsRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLLL {f : Assignment} (m : Model f) : RootsRRLLLLL f :=
  ⟨⟨⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 63] (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [58, 57, 27] (by decide)), (m.upC 59 0 [58, 63, 51] (by decide))⟩, ⟨(m.upC 59 0 [58, 63, 43] (by decide)), ⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.upC 59 0 [58, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [58, 43, 27] (by decide)), (m.upC 59 0 [57, 63, 51] (by decide))⟩, ⟨(m.upC 59 0 [57, 63, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [57, 51, 27] (by decide)), (m.upC 59 0 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 0 [63, 51, 43] (by decide)), ⟨(m.upC 59 0 [63, 51, 27] (by decide)), (m.upC 59 0 [63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLLR {f : Assignment} (m : Model f) : RootsRRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [58, 57, 63] (by decide)), (m.upC 59 1 [58, 57, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.upC 59 1 [58, 63, 51] (by decide))⟩, ⟨(m.upC 59 1 [58, 63, 43] (by decide)), (m.upC 59 1 [58, 63, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 51] (by decide)), ⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 63, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨linkRootsRRLLLLL m, linkRootsRRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLRL {f : Assignment} (m : Model f) : RootsRRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.upC 59 1 [63, 51, 43] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)), (m.upC 59 1 [63, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.sepC 60 (by decide)), (m.upC 60 0 [61, 62, 44] (by decide))⟩, ⟨(m.upC 60 0 [61, 62, 28] (by decide)), ⟨(m.upC 60 0 [61, 44, 28] (by decide)), (m.upC 60 0 [62, 44, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLRR {f : Assignment} (m : Model f) : RootsRRLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 56, 52, 44, 28] (by decide)), (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 62, 44] (by decide)), (m.upC 60 1 [61, 62, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 44, 28] (by decide)), ⟨(m.upC 60 1 [62, 44, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 28] (by decide)), (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))⟩, ⟨(m.lowC 60 1 [62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 53] (by decide)), (m.upC 61 0 [60, 63, 29] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 53] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨linkRootsRRLLLRL m, linkRootsRRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRLL {f : Assignment} (m : Model f) : RootsRRLLRLL f :=
  ⟨⟨⟨⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.upC 61 0 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 0 [60, 45, 29] (by decide)), (m.upC 61 0 [63, 57, 53] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 57, 45] (by decide)), (m.upC 61 0 [63, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [63, 53, 29] (by decide)), ⟨(m.upC 61 0 [57, 53, 45] (by decide)), (m.upC 61 0 [57, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [57, 45, 29] (by decide)), (m.upC 61 0 [53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 63, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRLR {f : Assignment} (m : Model f) : RootsRRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)), (m.upC 61 1 [60, 63, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 63, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 29] (by decide)), ⟨(m.upC 61 1 [63, 53, 45] (by decide)), (m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)), (m.upC 61 1 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 29] (by decide)), ⟨(m.upC 61 1 [57, 45, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨linkRootsRRLLRLL m, linkRootsRRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRRL {f : Assignment} (m : Model f) : RootsRRLLRRL f :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 58, 54] (by decide)), (m.upC 62 0 [63, 58, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [63, 58, 30] (by decide)), (m.upC 62 0 [63, 54, 46] (by decide))⟩, ⟨(m.upC 62 0 [63, 54, 30] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 0 [60, 54, 46] (by decide)), ⟨(m.upC 62 0 [60, 54, 30] (by decide)), (m.upC 62 0 [60, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRRR {f : Assignment} (m : Model f) : RootsRRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 62 0 [58, 54, 46] (by decide)), (m.upC 62 0 [58, 54, 30] (by decide))⟩, ⟨(m.upC 62 0 [58, 46, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 58] (by decide))⟩, ⟨(m.upC 62 1 [63, 60, 54] (by decide)), ⟨(m.upC 62 1 [63, 60, 46] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 30] (by decide)), ⟨(m.upC 62 1 [63, 54, 46] (by decide)), (m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨linkRootsRRLLRRL m, linkRootsRRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRootsRRLLRL m, linkRootsRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRootsRRLLL m, linkRootsRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLLL {f : Assignment} (m : Model f) : RootsRRLRLLL f :=
  ⟨⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.upC 62 1 [58, 54, 46] (by decide)), (m.upC 62 1 [58, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [58, 46, 30] (by decide)), (m.upC 62 1 [54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLLR {f : Assignment} (m : Model f) : RootsRRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 47, 31] (by decide)), ⟨(m.upC 63 0 [59, 55, 47] (by decide)), (m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨linkRootsRRLRLLL m, linkRootsRRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLRL {f : Assignment} (m : Model f) : RootsRRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)), (m.upC 63 0 [55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))⟩⟩, ⟨⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 0 [62, 59, 55, 47, 31] (by decide)), ⟨(m.lowC 63 0 [61, 59, 55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLRR {f : Assignment} (m : Model f) : RootsRRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 31] (by decide)), (m.upC 63 1 [61, 55, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 55, 47] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩, ⟨(m.bitC 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨linkRootsRRLRLRL m, linkRootsRRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRLL {f : Assignment} (m : Model f) : RootsRRLRRLL f :=
  ⟨⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), (m.bitC 0 3 (by decide))⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 0 5 (by decide)), (m.conC 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.bitC 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRLR {f : Assignment} (m : Model f) : RootsRRLRRLR f :=
  ⟨⟨⟨⟨(m.conC 11 (by decide)), (m.bitC 2 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), (m.bitC 2 1 (by decide))⟩⟩, ⟨⟨(m.bitC 2 2 (by decide)), (m.bitC 2 3 (by decide))⟩, ⟨(m.bitC 2 4 (by decide)), ⟨(m.bitC 2 5 (by decide)), (m.bitC 3 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 (by decide)), (m.bitC 3 2 (by decide))⟩, ⟨(m.bitC 3 3 (by decide)), ⟨(m.bitC 3 5 (by decide)), (m.bitC 5 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 2 (by decide)), (m.bitC 5 3 (by decide))⟩, ⟨(m.bitC 5 4 (by decide)), ⟨(m.bitC 5 5 (by decide)), (m.bitC 6 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨linkRootsRRLRRLL m, linkRootsRRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRRL {f : Assignment} (m : Model f) : RootsRRLRRRL f :=
  ⟨⟨⟨⟨(m.bitC 6 1 (by decide)), (m.bitC 6 2 (by decide))⟩, ⟨(m.bitC 6 3 (by decide)), (m.bitC 6 4 (by decide))⟩⟩, ⟨⟨(m.bitC 6 5 (by decide)), (m.bitC 7 0 (by decide))⟩, ⟨(m.bitC 7 1 (by decide)), ⟨(m.bitC 7 2 (by decide)), (m.bitC 7 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 4 (by decide)), (m.bitC 7 5 (by decide))⟩, ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩⟩, ⟨⟨(m.bitC 9 2 (by decide)), (m.bitC 9 3 (by decide))⟩, ⟨(m.bitC 9 4 (by decide)), ⟨(m.bitC 9 5 (by decide)), (m.bitC 10 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRRR {f : Assignment} (m : Model f) : RootsRRLRRRR f :=
  ⟨⟨⟨⟨(m.bitC 10 1 (by decide)), (m.bitC 10 2 (by decide))⟩, ⟨(m.bitC 10 3 (by decide)), (m.bitC 10 4 (by decide))⟩⟩, ⟨⟨(m.bitC 10 5 (by decide)), (m.bitC 11 0 (by decide))⟩, ⟨(m.bitC 11 1 (by decide)), ⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩, ⟨(m.bitC 12 0 (by decide)), ⟨(m.bitC 12 1 (by decide)), (m.bitC 12 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 3 (by decide)), (m.bitC 12 4 (by decide))⟩, ⟨(m.bitC 12 5 (by decide)), ⟨(m.bitC 13 0 (by decide)), (m.bitC 13 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨linkRootsRRLRRRL m, linkRootsRRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRootsRRLRRL m, linkRootsRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRootsRRLRL m, linkRootsRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRootsRRLL m, linkRootsRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLLL {f : Assignment} (m : Model f) : RootsRRRLLLL f :=
  ⟨⟨⟨⟨(m.bitC 13 2 (by decide)), (m.bitC 13 3 (by decide))⟩, ⟨(m.bitC 13 4 (by decide)), (m.bitC 13 5 (by decide))⟩⟩, ⟨⟨(m.bitC 14 0 (by decide)), (m.bitC 14 1 (by decide))⟩, ⟨(m.bitC 14 2 (by decide)), ⟨(m.bitC 14 3 (by decide)), (m.bitC 14 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 5 (by decide)), (m.bitC 15 0 (by decide))⟩, ⟨(m.bitC 15 2 (by decide)), (m.bitC 15 3 (by decide))⟩⟩, ⟨⟨(m.bitC 15 4 (by decide)), (m.bitC 15 5 (by decide))⟩, ⟨(m.bitC 17 0 (by decide)), ⟨(m.bitC 17 2 (by decide)), (m.bitC 17 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLLR {f : Assignment} (m : Model f) : RootsRRRLLLR f :=
  ⟨⟨⟨⟨(m.bitC 17 4 (by decide)), (m.bitC 17 5 (by decide))⟩, ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩⟩, ⟨⟨(m.bitC 18 2 (by decide)), (m.bitC 18 3 (by decide))⟩, ⟨(m.bitC 18 4 (by decide)), ⟨(m.bitC 18 5 (by decide)), (m.bitC 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩, ⟨(m.bitC 19 3 (by decide)), (m.bitC 19 4 (by decide))⟩⟩, ⟨⟨(m.bitC 19 5 (by decide)), (m.bitC 20 0 (by decide))⟩, ⟨(m.bitC 20 1 (by decide)), ⟨(m.bitC 20 2 (by decide)), (m.bitC 20 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨linkRootsRRRLLLL m, linkRootsRRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLRL {f : Assignment} (m : Model f) : RootsRRRLLRL f :=
  ⟨⟨⟨⟨(m.bitC 20 4 (by decide)), (m.bitC 20 5 (by decide))⟩, ⟨(m.bitC 21 1 (by decide)), (m.bitC 21 2 (by decide))⟩⟩, ⟨⟨(m.bitC 21 3 (by decide)), (m.bitC 21 4 (by decide))⟩, ⟨(m.bitC 21 5 (by decide)), ⟨(m.bitC 22 0 (by decide)), (m.bitC 22 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 3 (by decide)), (m.bitC 22 4 (by decide))⟩, ⟨(m.bitC 22 5 (by decide)), (m.bitC 23 0 (by decide))⟩⟩, ⟨⟨(m.bitC 23 2 (by decide)), (m.bitC 23 4 (by decide))⟩, ⟨(m.bitC 23 5 (by decide)), ⟨(m.bitC 24 0 (by decide)), (m.bitC 24 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLRR {f : Assignment} (m : Model f) : RootsRRRLLRR f :=
  ⟨⟨⟨⟨(m.bitC 24 2 (by decide)), (m.bitC 24 3 (by decide))⟩, ⟨(m.bitC 24 4 (by decide)), (m.bitC 24 5 (by decide))⟩⟩, ⟨⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩, ⟨(m.bitC 25 2 (by decide)), ⟨(m.bitC 25 3 (by decide)), (m.bitC 25 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 5 (by decide)), (m.bitC 26 0 (by decide))⟩, ⟨(m.bitC 26 1 (by decide)), ⟨(m.bitC 26 2 (by decide)), (m.bitC 26 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩, ⟨(m.bitC 27 0 (by decide)), ⟨(m.bitC 27 2 (by decide)), (m.bitC 27 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨linkRootsRRRLLRL m, linkRootsRRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRLL {f : Assignment} (m : Model f) : RootsRRRLRLL f :=
  ⟨⟨⟨⟨(m.bitC 27 4 (by decide)), (m.bitC 27 5 (by decide))⟩, ⟨(m.bitC 28 0 (by decide)), (m.bitC 28 1 (by decide))⟩⟩, ⟨⟨(m.bitC 28 2 (by decide)), (m.bitC 28 3 (by decide))⟩, ⟨(m.bitC 28 4 (by decide)), ⟨(m.bitC 28 5 (by decide)), (m.bitC 29 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 3 (by decide)), (m.bitC 29 4 (by decide))⟩, ⟨(m.bitC 29 5 (by decide)), (m.bitC 30 1 (by decide))⟩⟩, ⟨⟨(m.bitC 30 3 (by decide)), (m.bitC 30 4 (by decide))⟩, ⟨(m.bitC 30 5 (by decide)), ⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRLR {f : Assignment} (m : Model f) : RootsRRRLRLR f :=
  ⟨⟨⟨⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩, ⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩⟩, ⟨⟨(m.bitC 31 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.bitC 33 0 (by decide)), ⟨(m.bitC 33 2 (by decide)), (m.bitC 33 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 4 (by decide)), (m.bitC 33 5 (by decide))⟩, ⟨(m.bitC 34 1 (by decide)), ⟨(m.bitC 34 2 (by decide)), (m.bitC 34 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩, ⟨(m.bitC 35 0 (by decide)), ⟨(m.bitC 35 1 (by decide)), (m.bitC 35 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨linkRootsRRRLRLL m, linkRootsRRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRRL {f : Assignment} (m : Model f) : RootsRRRLRRL f :=
  ⟨⟨⟨⟨(m.bitC 35 3 (by decide)), (m.bitC 35 4 (by decide))⟩, ⟨(m.bitC 35 5 (by decide)), (m.bitC 36 0 (by decide))⟩⟩, ⟨⟨(m.bitC 36 1 (by decide)), (m.bitC 36 2 (by decide))⟩, ⟨(m.bitC 36 3 (by decide)), ⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 (by decide)), (m.bitC 37 1 (by decide))⟩, ⟨(m.bitC 37 2 (by decide)), (m.bitC 37 3 (by decide))⟩⟩, ⟨⟨(m.bitC 37 4 (by decide)), (m.bitC 37 5 (by decide))⟩, ⟨(m.bitC 38 0 (by decide)), ⟨(m.bitC 38 1 (by decide)), (m.bitC 38 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRRR {f : Assignment} (m : Model f) : RootsRRRLRRR f :=
  ⟨⟨⟨⟨(m.bitC 38 3 (by decide)), (m.bitC 38 4 (by decide))⟩, ⟨(m.bitC 38 5 (by decide)), (m.bitC 39 0 (by decide))⟩⟩, ⟨⟨(m.bitC 39 5 (by decide)), (m.bitC 40 0 (by decide))⟩, ⟨(m.bitC 40 1 (by decide)), ⟨(m.bitC 40 2 (by decide)), (m.bitC 40 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 4 (by decide)), (m.bitC 40 5 (by decide))⟩, ⟨(m.bitC 41 1 (by decide)), ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), ⟨(m.bitC 42 1 (by decide)), (m.bitC 42 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨linkRootsRRRLRRL m, linkRootsRRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRootsRRRLRL m, linkRootsRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRootsRRRLL m, linkRootsRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLLL {f : Assignment} (m : Model f) : RootsRRRRLLL f :=
  ⟨⟨⟨⟨(m.bitC 42 3 (by decide)), (m.bitC 42 4 (by decide))⟩, ⟨(m.bitC 42 5 (by decide)), (m.bitC 43 0 (by decide))⟩⟩, ⟨⟨(m.bitC 43 3 (by decide)), (m.bitC 43 4 (by decide))⟩, ⟨(m.bitC 43 5 (by decide)), ⟨(m.bitC 44 0 (by decide)), (m.bitC 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 44 2 (by decide)), (m.bitC 44 3 (by decide))⟩, ⟨(m.bitC 44 4 (by decide)), (m.bitC 44 5 (by decide))⟩⟩, ⟨⟨(m.bitC 45 0 (by decide)), (m.bitC 45 2 (by decide))⟩, ⟨(m.bitC 45 3 (by decide)), ⟨(m.bitC 45 4 (by decide)), (m.bitC 45 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLLR {f : Assignment} (m : Model f) : RootsRRRRLLR f :=
  ⟨⟨⟨⟨(m.bitC 46 1 (by decide)), (m.bitC 46 2 (by decide))⟩, ⟨(m.bitC 46 3 (by decide)), (m.bitC 46 4 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 46 5 (by decide))⟩, ⟨(m.bitC 47 0 (by decide)), ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 47 5 (by decide)), (m.bitC 48 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩, ⟨(m.bitC 48 3 (by decide)), ⟨(m.bitC 48 4 (by decide)), (m.bitC 48 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨linkRootsRRRRLLL m, linkRootsRRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLRL {f : Assignment} (m : Model f) : RootsRRRRLRL f :=
  ⟨⟨⟨⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩, ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨⟨(m.bitC 49 4 (by decide)), (m.bitC 49 5 (by decide))⟩, ⟨(m.bitC 50 0 (by decide)), ⟨(m.bitC 50 1 (by decide)), (m.bitC 50 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 50 3 (by decide)), (m.bitC 50 4 (by decide))⟩, ⟨(m.bitC 50 5 (by decide)), (m.bitC 51 0 (by decide))⟩⟩, ⟨⟨(m.bitC 51 4 (by decide)), (m.bitC 51 5 (by decide))⟩, ⟨(m.bitC 53 0 (by decide)), ⟨(m.bitC 53 1 (by decide)), (m.bitC 53 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLRR {f : Assignment} (m : Model f) : RootsRRRRLRR f :=
  ⟨⟨⟨⟨(m.bitC 53 3 (by decide)), (m.bitC 53 4 (by decide))⟩, ⟨(m.bitC 53 5 (by decide)), (m.bitC 54 1 (by decide))⟩⟩, ⟨⟨(m.bitC 54 2 (by decide)), (m.bitC 54 3 (by decide))⟩, ⟨(m.conC 3 (by decide)), ⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩, ⟨(m.bitC 55 2 (by decide)), ⟨(m.bitC 55 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 4 (by decide)), (m.bitC 55 5 (by decide))⟩, ⟨(m.bitC 57 0 (by decide)), ⟨(m.bitC 57 2 (by decide)), (m.bitC 57 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨linkRootsRRRRLRL m, linkRootsRRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRLL {f : Assignment} (m : Model f) : RootsRRRRRLL f :=
  ⟨⟨⟨⟨(m.bitC 57 4 (by decide)), (m.bitC 57 5 (by decide))⟩, ⟨(m.bitC 58 1 (by decide)), (m.bitC 58 2 (by decide))⟩⟩, ⟨⟨(m.conC 2 (by decide)), (m.bitC 58 3 (by decide))⟩, ⟨(m.bitC 58 4 (by decide)), ⟨(m.bitC 58 5 (by decide)), (m.bitC 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 (by decide)), (m.bitC 59 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), (m.bitC 59 3 (by decide))⟩⟩, ⟨⟨(m.bitC 59 4 (by decide)), (m.bitC 59 5 (by decide))⟩, ⟨(m.bitC 60 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 60 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRLR {f : Assignment} (m : Model f) : RootsRRRRRLR f :=
  ⟨⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 60 2 (by decide))⟩, ⟨(m.bitC 60 3 (by decide)), (m.bitC 60 4 (by decide))⟩⟩, ⟨⟨(m.bitC 60 5 (by decide)), (m.bitC 61 0 (by decide))⟩, ⟨(m.bitC 61 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩, ⟨(m.bitC 61 5 (by decide)), ⟨(m.bitC 62 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 1 (by decide)), (m.bitC 62 2 (by decide))⟩, ⟨(m.bitC 62 3 (by decide)), ⟨(m.bitC 62 4 (by decide)), (m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨linkRootsRRRRRLL m, linkRootsRRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRRL f :=
  ⟨⟨⟨⟨(m.bitC 63 0 (by decide)), (m.bitC 63 1 (by decide))⟩, ⟨(m.bitC 63 2 (by decide)), (m.bitC 63 3 (by decide))⟩⟩, ⟨⟨(m.bitC 63 4 (by decide)), (m.bitC 63 5 (by decide))⟩, ⟨(m.forcedC 4 0 (by decide)), ⟨(m.forcedC 4 1 (by decide)), (m.filledC 7 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.forcedC 8 0 (by decide)), (m.forcedC 8 1 (by decide))⟩, ⟨(m.filledC 11 (by decide)), (m.filledC 13 (by decide))⟩⟩, ⟨⟨(m.filledC 14 (by decide)), (m.forcedC 16 0 (by decide))⟩, ⟨(m.forcedC 16 1 (by decide)), ⟨(m.filledC 19 (by decide)), (m.filledC 25 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRRR f :=
  ⟨⟨⟨⟨(m.filledC 26 (by decide)), (m.filledC 31 (by decide))⟩, ⟨(m.forcedC 32 0 (by decide)), (m.forcedC 32 1 (by decide))⟩⟩, ⟨⟨(m.filledC 35 (by decide)), (m.filledC 37 (by decide))⟩, ⟨(m.filledC 38 (by decide)), ⟨(m.filledC 47 (by decide)), (m.forcedC 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.forcedC 52 1 (by decide)), (m.filledC 55 (by decide))⟩, ⟨(m.forcedC 56 0 (by decide)), ⟨(m.forcedC 56 1 (by decide)), (m.filledC 59 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 61 (by decide)), (m.filledC 62 (by decide))⟩, ⟨(m.cycleC [75, 76, 79, 92, 111, 123, 124, 127] (by decide)), ⟨(m.cycleC [72, 88, 104, 120] (by decide)), (m.cycleC [76, 92, 108, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨linkRootsRRRRRRL m, linkRootsRRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRootsRRRRRL m, linkRootsRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRootsRRRRL m, linkRootsRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRootsRRRL m, linkRootsRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRootsRRL m, linkRootsRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRootsRL m, linkRootsRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRoots {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkRootsL m, linkRootsR m⟩
end Cert001256
namespace Q7.Orbit001256
open Cert001256
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit001256
namespace Packed001256
open Replay
def s0 := Cert001256.trie
theorem start {f : Nat → Bool} (c : Cert001256.Roots f) : Good f s0 := init c
end Packed001256
namespace Packed001256
open Replay
def a0 : List Nat := [36243148800,46182978195458,151742536912900,310099059052549,327691245096966,362875617185799,433244361363464,327692318838793,362876690927626,433245435105291,362878838411276,433247582588941,433251877556238,32987764985871,85765933731856,314497105629201,332089291673618,367273663762451,437642407940116,332090902286357,367275274375190,437644018552855,367277421858840,437646166036505,437650461003802,46981877788,50203103261,50203168798,239705615667232,239709910896673,239705614880802,389273560977443,415662914048036,389273560191013,521216030314534,415661840044071,521214956310568,415661839257641,521219251540010,521214955524139,244108494344237,389274097913902,420060960624687,389274097127472,525614076891185,420060423491634,384873903132723,525613539758132,420060422705205,525617834987574,525613538971703,270496236933176,138554303680569,420064182243386,415665598599227,415665597812796,552005577576509,420063645110334,420063644323903,552006114447424,411265403818049,552005040443458,552005039657027,24430415940,24430481477,57720606791,58794348616,58794414153,257309614444619,486042396954700,538818955087949,477245228093518,486041322688591,538820028829776,486041321115729,538817880821842,468444840104019,538817879248980,208931102888021,261707661021270,490440443531351,477245766602840,543217001664601,477245765029978,490439906136155,543218612277340,490439904563293,543216464269406,472843423551583,543216462696544,204533592854625,270505364787298,270504290521187,490441517404260,486042933497957,552014168559718,486042931925095,490440980009064,552014705430633,490440978436202,552013631164523,481640590446700,552013629591661,62016098417,257313909936245,230924556079222,257314983678071,239720649101432,257312835145849,222119872073850,521231064535163,538823250579580,512433896722557,512433895673982,538824324321407,521229989744768,521229988696193,538822175789186,538822174740611,503629212717188,244119770468485,261711956512902,230925093015687,244119231500424,525629111111817,543221297156234,512434433659019,512434432610444,543222907768973,525628573192334,525628572143759,543220759236752,543220758188177,508027796164754,3837394550944174228,2436495718161785358098028597403,2436534410725430125772654481565,2357306248506169578182467326115,244602129124459298191152251877910712490,6377363184507195566,2297893588805952629207409529007,2297893588805952629211972931760,2297877872327575781263672512690,2139379228401367999610865586356,252583987470257680507739175925788250297,49881743569902033473726,14809458907400877558426659362169588264856621249,2466253432968172721482796110019,547619342684364,442042602000594,336489485734104,3927616117072990425,35974680797,30108185121534821667039,30108185147923906334944,30108185147923100733665,25680714342265933467874,30403369055511730393315,30403369086298324701412,30403369086298055971045,333675923362456689726066918,31288488529470414786791,31288920883831541240040,31288920875034642354409,31288920883830735376618,31583672463447323513067,31584104822205959606508,31584104809011551080685,31584104822205690613998,41617476053705467728112,41617476053706004599026,3351025610319040756,3927486362622464246,3927547935273619704,3927547935810490618,353021097659567380011028731,353021097659576176104050940,26566410312165588340989,33649960036470056161534,33650104151658132017407,33650104160454225039616,26861594246142497067265,33945288098829449793794,33945143970446964887811,33945288098829180276996,5368418311523930375,409065038942474,5512524705117606157,400270556762384,409066649784595,409067186655510,391706724463766643239162135,33650536567599693697305,33650680691583862575386,33945864629959088378139,31584537260141779816732,33945864616764678279453,33945864629958817812766,5944949441162481953,453053558133028,479441837199655,6089064631386116397,479444521849136,778481616163122,61747630388,37192960029470453272885,35422018535401155072310,37192960029464009773367,37192905966477272027448,442485446296803133034533177,37488107939048388497722,35422054568596757483835,37488107939041946046780,37488089904852227264829,449738115878857364645482814,37193104162250715435327,37193104162246419419456,36602754271308789977409,37193050081667495629122,452155967554119818597306691,37488252071828651708740,37488252071828650660165,36602790304504392388934,37488234020042450866503,55785188134816881381705,55785224163613900345675,4576211442653270349,4576211442652221775,4540180437751632209,4576209234770596179,442044749484373,3927616117074071895,442049044451673,154209028357466100936542166939435045223,280504588513333330295165295,2387028893689015838901541572977,4053699316060524914,19311132020761791871055607166669173,4053719109958668663,43979073641707224994169,261151591481528133101588871,29856974738307892275589913531421065,30992789678532008598265452514742667,2297896006953010001630434955665,371673857823123,2297854898456781947083126116756,2297896004443946538637456609688,3242857830970855833,2416685052970234541753693245856,1312283015875476374174933392895580036698583,1355847135183045349683594851681108539609561,4904533534109663008918653688451613172295132078071046214117,111409664486,76513055207,3179184777706134175465432158698,4467971070034219500,170160007804748725372142393020202652158,3242734683520995839]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 702949967606392616548996952092104683277250795530458872022086020217771855130325640445746032303907798046507306169407682612407982758552313980563069280413751792528954223566211249673107937446869501167786459357575367326900889244910488881605529008094813718301844443833596470081490747051667436152689878467854363707001882736009327317818995322045972289772727638026111778892810883446586741914807093670169345883923382112913912639198167687987392754194648559640471799911278130483846197888214442231197030814625493781902935205430989396532194946257299671187989457536213819800886279782954047556226195529932081630935786414223174618608375355921947641449020385088408031815825175447476814569732142092236236380164112108399103436188036781014773558796601295384846919797535549864202984917422354254477753448280829378708823625208260099201143376292782078776723189657790971731083914434685972465184731045895716326464138134736830527049714909520234464561188590160183341486903497120686779519847918433680707141968525367593617529361799925834850485944287705120711885678508923268246309354909737198535861148849741165320243922431214580060505970755459687377537390750923769732378903708405464163012624512718239872959726718910536338884556231330832679483459162537177612997609198649828960488808379808085484630934231598931668062896861786924829028183929874498512529914782519704247835243343046023163114092604718308792961575368125453990394707358939041940669764191976786078957120949006603416735752787332217482287587275182223042421926068386351942461006393311229825355164498008389946377247034539430784405851159967258505320569420585640164054362681434770621736049523566893778454212280206668317790958598859408512107722701046367318982179322347137533548572186221280122653389092800965163952480972778620500351357401013586509260931483940255616934646824430873630669253753971445559784194327779733938071209323414009977666550395546633475489692913518098292073828988531776904097119545099574370668722107620988317656577596549843938716828243638994426422966394531345525682291043458667475821633901618537289656300820342781460907806156875752921956353980560495679444657735148562432407154570808717813267849348962085212395535964743554568614540302720080719428030085860664368736115827820052259033078093460957404100718521198943965302868360548044618315118894134070141235269945643949380031079560516635579643991287566416580841065571647049424371146052696655282095406979756193776145736259465897469937371603254471464421924103973422697566385452720581946203586835650853823812022055044277902246500532504054149597413306067694566157340678131073028553537205117552009577312282606901429828437055022566697108038878322322161205393579745123343327720924585735201765877472048961160451373739285124838333593219744713740154503858940262925871255070372842326436030924822071526385297005007239646529821760121031884648021581123553850683194448629415676299486071132018388897175907085527419513387808917296923615809921124713720532674261828578162479946866728951402104677353052689731833300497025080595281767252933816207118680484884053109810470150848612853596518652852541821000877460822833176105864742570973432983671522605810269427376609780239901271671224605803275360291409779170521150499709097451057344527916890853097459345128122398312447514854921828775916231223722824386994692803486664325046865490509326648787631419807342275016422049054556076029082196605499260055950309279014584002155532823970226166049014942988742036527371465162128275049120251569327534279542261876955618810797002530149635807542404091721407374865059479439315082677976473039058337280041797761836840375701709843650182049128227191109543460779782105150720602464314396288969865885652401210135789964432805269656676726386265858725359467729051615895585723325150971040679982857899936450350817326293523485161064997030051545030447086173084402382002434140693046812306528236845639283070925279234)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3278886625842205380,2297893582902417928509546336973,114094019278,110876398287,4341995662913508048,1822439980205265580131436630738,297423351269384838032593620,162184964378319167754370481954041795286,115167761111,1328615236851923876796930188866467100037853,500948818095706527394396294813466606441183,2416685052970234541753692885736,4630230413755814647,1911605516941799389594850562809,371676005307131,371671706637052,10750222466051253340868082346830256173123867448,3477198974901162810,92816371785561293583341878305742656717347399111490,106041807683,268409573888073368427500356,229719520333741153487622981,2139382856949696260175997637447,1871991435684667214201545757512,2466271571725965886513528738634,2525698738683646215603338580812,264782796429249274263835470,2169104298520069814818603209552,415663719551825,170156843362574579895117981331997004627,2535592585820268684136760644437,35433714529,10750211574355838776251812856033283367678186346,168832077893079548768707332616739296107,28558890620151509686007466094990189,1786190701683265995432755246781157698617659328451171366445404121864375134025946088,2525689065505607306578956358634,415664256422891,276870874105808228413903860,691536854203569661809054811674615001093111,19554540751505621733988483997504508,160190797836323163467165646780162151423]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 123867879678898567238730334494934699819760934723643250555381474747311167311509291496138578984958352399830367496334616420552419863601043578984370458089335096974080263639905132280950261704869598832686994409738026928301213802802218919787103150884680944898425696417472429629242157951555907779038273073358159478176847787379753792457685866735426691184468198145706492224076539602545376426617501498842770538701493398874944630976216099680651123686672614308943209522135482826097843465995211077283117948372669440936214022579125797805726957664489153058646763124982637151264114828759773251194213088530415442636981962293925911350883072328124704615958504470799807228130238341911978055524503160355357052018731944329006925341316117223273787661448646976282510699799134646812942165405852624736366959970094901474735514185860887569842948153187598935807974414053554330063681584745061389925207239701693018029694588052029909424977239043742382403240316535304712746761630793812443924960391197458841229216070546314981722081022909295101206126062199070838892587367790609075830469719365167480146621533080307076338820305457216016004611217389930512164708813508672070207306101014779417203271111143160844538907993725584106103696971769202923986509601411622445222846066644788362113507097603824918845569630054109050312480253376754899714667451401889970211556515100101943780318963513812930551507631470212407834567169358238666507618927460975403369144764545231192733726338831416530273915291852427008100056248206853822784103589397570091710793308843975360399708096598203475003074278082905724804193930891075531460287219993054170797750843103346161065045539175289384789967358164731414363291636162127919107071172846598319865339141444649654856173683467274392672656856962887318481076241527002384173055325429018128345791271020367547581741773961136835334127215535255583981403147876454840331682151075856796778603666465825948605680740608570486779908400821721306642590917849572464989218933379488935799353396588849219188885690743980797970670791915670277813534087039233668477058872175320383441865328951322297192086148018250512699966984038031480354920297155191242493046030815899077586700289884044274336871025803125104129532863486371133015702973515389844667258942280636218872893523415277877222863974024523859022865848652800918226044878784042125450577138657380260360690753427574910952610264931889991969744227228366399961337819581356417884413714311342465800621000238066663882060725178702742060863912657286029692086556480308628719963776433134480818938132695601617837597610992753392918606751381376654990459203847166093117808908066304474833933645520032302025566121746231927082773397004031959133878589663717961846423553556643196124758382319422246495740960653959627976136713841577849567902883166655963017246789188541631235236558949515393895319827284275651067470823874888741847934684986841932987754331326575317157067479247485306951069333735867912064384519897597)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1361294974825547041814316568557560687105173,308311653504102454416348347,3981661515922740524,3279016368213890350,2060124467157618645375054484792,2416686261896018090199500363065,251482546378110312668206394,111946929467,10750222466051253340771366510013311812695725470,296220476486251540264097184,2535592585820304712933779674530,3477194576317846948,308312981975993114133730727,2466273988249097178732351493545,18824364068404809810324266821096877,164844312776090016863052362226432972207,3405130384136410544,2535590162212542693958233363891,36749967913939387487668,1393966071681135048841261553443993367254460,31584104809011551049149,4305850309610444222,33207904783977671005634,111950075331,552014167578054,3477194574438241736,2198831785457429241946085823945,288967511359931377867953611,4449958886924621261,6377345590172620239,2297893584083225794603953427920,2297893583640287757452250977745,37634799043159018935762,111411238355,4594162044787693012,2297893585411445419903467918806,1822466577016091023937175295447,1792741508963406521789499839960,3044800621226694105,309521022045592442388616666,133602830030124009922587909410726876636,4017683700299797982,2287956211631825748207247529440,115170383329,873039616153059,15091935212905884119391658924709349,111412286950,6395309406047311337,30108275193527369078250,2258258954776977436591433848299,2297893588805952629215194256876,111948502509,113558722030,99063207407,113021064688,114094806513,30992789678531418158304713575732722,114634036723,3179141250915274771734955693556,114097165813,107654256118,102822876663,3793203039553154290014651684344,4017696909204035065,2535573240645701392648641353211,295005647204066383082690044,4630124862252127742,2416686262338794032953017112063]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9130244293392942448717965094015869828633332026430133976224612583718758285484621337940352815045320321367001173888311377285936455531087725334628965972342548119630611269373004733916205950100011381144040338709097226572665421566284394421909620425304906030940542291089017928251895505012048834561094006842777929098984438148525153627985261955032101640292260211208794206032721561235913420614529193800124000391949607617870103784045305937488438495930182022488283306319258111452117191938188641712439583065290449061559302699562052752235937177897736840593652302306623492991050204482195202830590199107473896567197574506917769629584636425086747992603529042733577919296142912978189034693300167324149103683108077587524121285541556952961702462363118615471495876225705134291029798158361663719088944465326372063394192582013173387005547208593098294590739250647520391640464155728363086731926879457671193630456033267085186230657882524299666335829445504247743806512756801484180944532010739727777193546947619725823607559838405476692892822013142040414987070335549712231400937562763104768693753970674682484244187823839023819170980662151099673087804020619531209995453827668814846755731037996910074955512763237128548362380764847543922693342692585738862876539449068227864623290791241089288418511611746795803098913702855074938739464232464297956414533316204448538130714012647697966334252009393400111411729898172244283073362643429132055138648911810091560504383739920170184394416472242335631801229490055829956806297329518029130359176790032970573102363242650498402163395041915629785852782291363370027895771873379431554808180925045958815932281756477512594612969102942781823432887588279943126027914448126611320416370630514446306857993944105558552919390307655705415837209482689338502321053645660467761075347882461989503218301251983517273888239625802938043229462620874397947987365729867346834781574266925375871835380215059871476392873569081708660753755836656773396009580942142531385839337171959584995872114990758059522212616597917582510636028186829900867068882913362756448347317151736082237182745412780860921098477251531354719375617475265880279437084553710584560546661346951400544753720483100062955230192254799727229196598193336939590512479124435395558852027792882579341977075663939596475232627398707957236420730222225135581236563240688564859774127834241822503361384144027169144299136263850519423226189460412124473256675451593952759076744047153704855865572626366553932802995755392433719888987511498381849278733605728062670037476871761663472002308531496819265783758878980408275709996830658349927923090051211048405442965108529915345252824818153673034586777893053670734991085118372785797682571068599079974690183677621416129311381469902983464717166900293247514491190650237089001274962072591100482129680122069183913399191231523820507571783069605800245625623689102681581997778645889357388135744352444258674307188512332073865783551724045919739620385337825608938588525289134545055798525024837516534635094317147214343533748911644894728571541896074641699100666933753481643664630002976768524392)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3909566521305732609,2466257053989616840056364078594,165508683404889987938864171556597962246,297423793991205219368375815,1911598259844638403729912239624,15054344731553640617483,7368016546076431886,2466257059745631569768366741007,18824334366307085874446214998660629,2525703575272458474847198975511,287755044179849541635741210,4594096082683041312,2386999880797222384549843179049,4197858482991666730,18580677989513823890618077736113708,280497946748621297888269869,2287952586920456283770721637935,1852179555810615417386215872049,228514579551350975074342450,265991427100934532141815347,2228556853067391886323658200629,268412230975930273119016502,116243076664,3621331742275081785,3351067395250230843,2466257062844324237807165118015,1911605513399592129098072659520,2535581705044791921949191706178,18580826608819051260669910273201735,302267467199971058545202760,309519841453954130643523145,114095986250,3909566512447362636,18824344222669256974597941499827794,99064256083,18256327833180982554855119660488280,2198847505773485527942927554137,302267762383909433500440154,696982703249619787033935636114617226204765,2228552013379598682492070467167,276871169469932398631458401,7296029331521410659,4017690312941639268,1246922877829567902337918225497428056086123,297422908439403290253006445,2179039251496354979897295017584,7205957338974000757,152210317941678858378331836544865572490,696981372074037260412809148551852508714637,101748676249,86176732826,154209028337650595318607792474071209629,110873253534,2198846292567751008456303908511,309521022117658833593439904,2297821045877411490272208754337,84777265281152362372148646492317887818148524201646,4630230415368394416,4129922732009773251053701961396,1188531254173361584019180623544,1252378030660084130047924690936283323930298,4558181645069981371,15659872394785597015835740131169983,30992789678530975490490144638572225,4558058486886766275,287757110233186986440988357,12982297184014200453102525868709576,2003667657164539932852903952363443952555726,2525703574386546343166452045519,29856974740725743914825777273116368,102286005969,696981373615975817302716762630233096328915,3654553757219371163867393496788,408634785099499613906048725,2297837973052585484513167283926,2297893583935651842014277015255,4053730105610933976,3477185777001830108,2535609509748563515424168220381,309521317193497621741442782,268409131166235392758716128,164842446725061282542303185219698824932,7097870947917108965,4558194827937650406,153540681980211564620629114377442957039,1257795960319703238666122392430949640738579,4486062457981245204,158193791400510336743763755016082888470,275663572050089252015445784,256320758936255180925179674,2535609509748545494415703971611,2188942772253486040034348701468,19473460614978174432408318884714271,2535534550296512696125848262434,512426377746213,15659872380277601448450504955041576,525629111015209,4197856283972638506,4161697735453579051,33208048793634645251887,102284433200,2297837972314715655567509854006,170161873994442466179797893304043378489,102285481786,114096052027,230932431190575834840307517,2297829508800366203285520815942,3496097431895766654292889311049,4305949251963656011,2466271570397674159642733451086,29856974738307892383682909443725135,3477198975973398352,164178481843523649295872594431279535955,1822467789041323974903967913812,696981373615926283978763255766194467018582,2436488466673713777686210615129,696981373615926277933395747456360263325533,696981373615975777401079868447918607865696,2387028895017451634786293782369,2466273989577605115771878152037,4341995669355960166,2436492093598800593163777185639,204333111337623063126382444,10705620957041835632202348049236894521218602881,1911606721882599805169040758658,18256080245172092298965035945072516,19554540678966087195728279689271173,4341929690601625486,37634799049756088702863,36454621823983316834192,233350872999499270508746643,1941288268605760148672509810583,2386999877845869433544270583705,4125660133211772826,265987294922175630145361819,1263266402031083842619852549287600587970461,147562076963293369002859221774558762911,7223901358000576417,2179000564984305280661729449890,309521317301597208548677539,2466206281171444539068267665317,268414002115584923433703334,35568673641508608710567,2466253432968172626920232621992,170161387038330474272429762144750540715,2466267943620053148782005458861,280497946928765282983090094,20527967600221025729235321494869939,145086595456465986609485751,165507709839290426558683318435694417854,165507709829402628183751960344133834690,18824354183020596827151089210169285,34481364130358324843543344604256199,2297850062753575552757534988233,2297896003263084653559863842763,547619341637581,1881893743530923385672295716816,29856974738307892275589920243324881,301285513893843,2466253431934848661238861830107,3644650234838872626030714558429,3044796222643247070,367276885055455,2505891696283976492164765718497,2198846293010472850829750507490,6179767396480895256246510622517712949415267827728827783163,30830530399283172401929174635943933,30830530399283615339959730342598654,2416686262338794032953016588287]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 12098072153606480896171595697578264049956996869904367919138991281150197763404791138113680838278271416597679544002176402738841932343447933456571534681480133523936848435340719155870298288725090219287965940687366951268871777443067832637020234522273986183417625584438207018986700290669541440758122293762941847055938293055666051749241740232044920912029018120452402960186724524802650408070426828863081930132964352807010482246021409944121345775987694713359098888509864934276133308057398226139332359043670909524111468153942915809871345184581196935866498416094268546598822171669610914730321319565276868250410083175040490987754956719775148566154873910868738852589925484069973222353372564070089382258518430404766928284519122233757096268999469259450939285375098976580960515598012115166640599561196862028126629278485847854377455729322785092964306533274750487623593192132539564924881485275824869090239532270694170344058306263976118649319773406083018270395280492447558510996307034829315243503625339439852365663514285244514522001740454008770339608479528110273885002815396285766292661371775567090605454471913255914726684875447372577891149837855238216733898533729828067726115647990281978512882692875785754384955837612899042629291130367379556672116898597298159315224404257553345343431809255040161864452512432841836803136814840333907192458691024125565874658346164761320596673000000764284298298994187554750197247742296447843260516219351333902693128959195417900974510825284992452548644937582225976673524261625588404999059607500084332770279597660864447404508178999200216162117702920607286894571970531448664616498861683005692755943917334330925507124887489218375673789495639495753916019075445163576358252885996751360772818452696836134576023470726195456539938037959045296465886011294413890729657525716336982017019314625514880105967929332001605246493679829791962001317686608604229787339390564827309285001332662673340715825167728194456257531454224243920001745774150892995655005932490480048260939861084620734682301652983246524202685500918561445829869053437092312283034886777373810495254920158450844482087167189783072834009516157706811481863291752089525190346277464385452679550327159848788089589117859020295231596022785288677610345023438160992080810755027339757420380914830147825878837804194562389012231420519971015461479464519860210906396949957031561933501904779150782707695101689183296730570820802743721312334454452996633873833997726970475575568625652110288755700020532776554678022499396362522366699483617248542602214064410246279729059180653203783438302141082374213780705429107086508837529418680493380125093021242219377385246156296888472433057311358684583902713530743095849347837158053777464872053725197760038719775515866552881922025775002286109630127825309205737233263517826030576441369236661488348993581473786428930731715431640687864527730651742109041459929759338831862660658203067613039264158619472536724494268027781565039186020135826130707775872140117472985781948606717457886271622715749197715640709978082077909350008517319219464536929595135678979875345019201196027304433853777303660065037574020270640308791338362234337321405100273182819279594966268722672548568806546677938349739841577396227169808313069622150183684262180568081834994800335138600216973313039065913517055502601010964983412207286262162754099114943823592212326088946328678682678634311255757895960867501114978239731811152174958753732496265271468955972224232238184373963234859867064824795930577458390048315736818873357722159639442104911721383969567753267262211536079216291204439478)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [267204928253599370121385984,1911601889721438517565459798018,543221297059843,298631834222995723776169989,530027151366152,2535592585819890379569038268428,2535602257226825638558922709008,2535602257226753558966867564562,4413943300153251859,19960010633063562899277162012743702,28484961778802937337918,301056622720755005002127597,4103772726480983608674720862787210385132230927,2535573237251068091348810635537,1393940147191610822608419433867452965656853,31583672463447323613472,20203548098694688290651427403241796,309518217906306064357267799,301055737168986063921518938,280503998181478780065323356,82218789905788783087254577705106184994738489825774,102282861039,90988513310106285997814421204422595859079011473911,280502669871779275019131388,272036794086806981584329215]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 51490883965009928340147552122196941136953747542476791388790513888097255498721305015957112666234967242584385878269263769654940466381418473644590133904579248202816507429622921781587086227094152568084062603041483909074754215187837544369133567162924448027849883635741680499948249770084378197518867105551192968216003437346131359050281259613828080523138084085641835934450229108692757100836555913704590072384279830921403126426410500017546885983266431803177116492594985870714119216077787567027564213956478960700991132744684113921023831926134959195662128142606694383617476608401211553709471862950661131887887869851879771433313136454390554296555037676798013243711224755094486728513267450008143833985565028178026724209617643415585677924884546900784685712839704179157871671504686645234022230823967404256743184468580626864949152453955867701699510237527273451996469930763801374509146247711746809216304930236046284869933504767941362857445430162066920609083780702254549368207104439493285513462870235207901416146635937429488391961346753887400112733254228189153212007719536074940227148469313897894750636437958318667913413939212817127777702849030731115649642087280648923137350985296048946890954686731278719125544379794794768640808389661656030006891866274826675043639105430845125273233070002122026610354390037667313466879746572159923659139888874384759841071902584179564568324951630813240560762315009586034523094284214594915914629064202517939624492246324485330004822844699684100329912246733537922331340353517008718127649041575396743434916837463100221806715850436600184745825624915976334586705330941582335292644511556774509117215754633865731334934738809201505469472432253919306618194150930055011069603046961530924194814492302619298795632376904669308561434413611970053434546228856995442443032994624309409542079809822710574330244647527679389602898389963590155378650376242310761736772633733873948914837871658108993737199097188095935472124171377609972206317558748311362150965435801276593900984252088174134391247146669654208774391600601352806419212352452427666713462774449732759871047027884261342935225195993104456819822001014768180559535594299272708500495904112819527581169602369286140467796270025872778742764001572400604863654325480945618836609836476274727626767789920556454202093313481909323738777057481419717511214207524471397150784327194307584567782760481972580522617081370033534259158199576586750408472416165495105062783768661223095504375516081745391521751470003335852146444761189694754725010080807750744417335957618174572818392214724222934521054618952861074553116630828862618512990275563687515482068289413250774653694192991757763960663182901487695604785570240088416262697983739172864182443117261530885131998009116743240113708379577814802445724199612935067704993480148052361435048861177642734996671073569094219049747336762704104485661824624058373992096480942926051588593725104903576073912625561044872223858)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4341964877123033734,35274318350070583597703,7278083109981297288,28484961717234582198924,2535573237251068084749056514702,2297896004443676291871341320848,170161143263128368694642690301092895379,279289906697023172662467221,309521907597407567254330006,20771485330147296397661151242787481,1225144806264735519961668440838475264268955,286549070163583255576484509,158861569850488930184861432974976096929,3945564532533762722,4522029688794061476,265991426992848141084924581,2178960665561957210674157230759,2139382857244862179753859488427,19797543375053751790293482618395308,1225136829761490648497395819131617480055472,2139353839188142514327252146868,17769302419521188667083925724994230,18256080250010599698521799664114367,128285755807514557698673485593023224513,301272628992707,14929636314740530396439613251132101,3477198971946867398,18824334375979673022966373621570252,2525698731156419771452791724750,113560689359,261158675986180504375532240,144238601196890820365321671021116660434,101748153044,287757110125100595384097493,2297892380175551157742910839510,309521907705489559727774423,696981373615975817302126250620703192521432,2060165573882382753103329106652,3783443383625320935504954202845,332090902190814,20527977556935994590756864205920993,2535609509748545476823517928162,437644018457315,18012958767296393408820292639660773,1185336293561323934647867929692048628541938670694636267,26936278024266122892668084519574253,2535607087173855147183418677999,2337458098201017983711630760688,136924764105629008151792267788193831667,4629973128034917110,4629977519638977273,4629946733313399548,4629964325499443967,4629977526081428226,4629977523933944581,4629964329794411270,4630107283754326791,309505967592638138383539052,4630243625345489773,3441156982128515950,309513052259431098070604655,309513052259448694551616368,309513052259448690256649073,309512757039468324679850866,252682173903670529875286903,34978125515205183445882,4630190855229021051,4630186457182509948,4630177661089487741,3981659314748136318,30844685631837276969856,4630160060314033025,3333052994590612354,4630116079847349123,4630120477893860228,4630089687273315205,3405110588628540294,3765398553984768903,3188902616772385672,3405128185109552009,4629977527157005196,4629977527155170189,4629977527156218768,4629977527156743057,2900650252535864210,3441143781009333139,3909478559836281748,4017564950893370261,3441082206209907606,3441104198589946775,3441117392730266520,4629973128035965851,4629973125888482206,4629973121592466337,194651372802360576362191782,25680444102081852185513,267203894064795198621129645,267204781075824985025977264,267204781075763407004539827,268409573888082164520524724,268409573888082166668008373,268405146561409287078222774,214005254827404767355509690,214005551038265018326490045,3441128364492659647,214005551038265018327276482,228514431761098032819379141,228512364878953102787386313,228514431761098029598153676,214005549975309946708335568,25680444102081851726803,25680444102068966824918,25680443983321711025113,35274300348855475543004,35274300348855474428895,35273309453579601812450,3405103965520141284,268409573779986977370610661,3981454775249935336,4630186459329993705,4630186444297608170,4017696907860122603,4630190858450246636,3981663689977633774,3981663682459212784,3981650488319679474,3981650495838100468,3981650495835872246,3981663689975405560,4522025277055704057,4522095662174444538,4522095662174510075,4522093447045094397,4522023078300916735]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4645437433396330613628941443121139800561338563596656277002203160667709431589156316695148698083085851551785222437465511695034234553023852609430572041799492633944045278037148824262618026323107794622726057462636121641916659446329628992512745381423139734922572136830927762109620327941175744734743055722370247931856237839681568641440863709166804990363657845605379361041221941480980295765815199895026168061147714661374015366568040028771909525009678889894710842545621192061629303035572349290953295202110483290074113145286170209319113158208205240016355586011759382309079853758560534388377033743231818774850606494545707967577195518218236460364150158494334295736111369501698292012680559652091449967989213886996391217722191462528372085404755756605501172693901215793346286237123715399494353539590975325098539494843051996091857362424836369746805430399876043206073074230968366320918223460279754978556854322108740335145483836074436108554930431674813652148204323901891285158363472525835006046981303076847652409345091831136758118815586730498277026889520112656343627192681665309212152602044032520148091551426510414515593361225538775655000664180870161947211158280024515413211309166715481967194868596308705484113915658967355131945931551935396608634320814116188997569365639743806899548989347087455754604714805273270471227793528666756490362728921250624068454155384664135560793991899366092296816953699742674639699366967235246819999399903931731059417544819916287942056144842395620092753691663423401094236733120720368535374993651149614212063767540009275318536425509152669516732174823390872509590939714855525446131481654710732259438718106857348900963114695265227378538592750508392263023358463412993695335515375747946942032544275665553823385033401118477947326886453612991594302523866144522484815354713086987892016991547384248571723599750236951674723201813503853636528891259993782993667746526848804603329421390016040869232780095547387085468793713624245031531947032893058299623868699374697653268232131008480962976224974249663529593686295555467957813803650047175321089790519900915436795911122545367170696187451302821881199133850036640661775575141164860811597236674265502037233698020201946596539716473443649449834229313053337008343393115644458246004945532699358794807694893060770470435868853947524834975847486883540641492562652436737522125893045801902025726459411781748148504997330684490127701848715290149436539034748953816071124253312363018751511383919389110220563135340343122194367718110025417188538622744502846619072736472070607098449522349077824368471257740601281940592128237683912216370177749779005534600722581103670957706976620979960882530561537532488264175211377161284866855108469919333635925431140214446940668838853760543607906975251402472540957893097519093569491012702891774695831065732785655468870824290764207622410793100513294478278203889389004200468739372784660796851478135612358738706279073797303505029644131598934414035337951126650193912638048371160002481964546017118670216326468583629523547945088575018135903485721830565431126864980868524376935992656482306547611310639602518141467136048521068867182723776910858915262421461423349107486391537673402115850207726217141417374085956258605158310892568030469775415092375436585958760465556129524170903714364971619597297437621625504610895017463240787605718680)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4522093462882786304,4522093462882851841,4630252431102319618,4630252438081707011,4630252435934223364,4630252431639256069,4522139643713362950,4522104459341274119,4522152837315959816,262368487501494530526190603,252682173903670529877122064,262368487501547313528347667,267204781075824979655695382,4630226039601634327,4450082049675435032,4305878887782882329,4630226034770254874,543222907673627,4305900887143357468,309517775130387494726540317,309517775202462680950512670,309517479982482315373714463,309517775202462693835414560,3405132568928984098,3441161349841493028,3405132549600451622,3405132568928590888,3441161347156352042,3441161366483704876,3441161366484491310,3441161366484818991,3945564532533828656,3369033377931729970,3441161349840706612,309521317409670403855227957,309521907741522755330186294,309521907741557948292209719,3909597292329704505,4017683691439856699,4017683691440446525,4017683691438283838,4107755703583054912,3873533306106813506,4017683678553381956,4450057866859715654,4450029254056025160,3873427746546719818,3873427740104072268,3909597285885680718,3909597298770582608,3909597292328131666,3909597298772941908,4017683683385220182,4017683683386793048,269622632751087438439357531,269622632751021462909852766,3927547935001058399,3927547935001123936,3927616088884124770,3927479731994139748,252682173903666130755034217,479441564638314,301285514157164,3909388378676403311,2139382852372975909946002250867,2900458903957937270,3909335602118270072,2416739454630982141209595354236,2900529274312989823,2900529283439795330,2900458905568812165,3909388385118854279,280504588513333295662767241,2436546499540345789793579048076,3332927624225496207,2720464454055369874,2720292930241436821,3909531336394415254,3909456569066855575,3927616082441673881,3909531328072916123,3332804476238830750,3909592887839169696,3909592900724071586,261155133526670053709978787,3909531335857544356,3332804472480734375,3332927621004270762,3332804475701959853,3332927621541141680,3332782482248178867,3909592894281620661,3873427746546523319,2436534410725429974018302942394,3873427767484488892,2297893588805898443058186034366,2297877872327521595109885615296,214005551038159458767772867,214005551038265011884039366,222465965343991384744139975,261155133526670056931204296,261155133346521670568647881,261151591571659518334737610,265991427100947728428833995,227301668694507496554765516,261155133526665655663467725,295005647095979992025799886,3188794843963333841,3765255600024853716,3765255598414240982,3765220414042152153,3765220415652764891,3765255604856691934,3188794837520882913,301276923960547,2540322667446672613,3116801011936140519,2900458905031679210,2900379739120737517,2900529273775856880,2900384138240990451,261151591049059421422886132,3765180831623552247,3765398545663270137,3188689284404616444,3765398553447898365,3765398558816607486,251482546053851139497532671,212794558642941571084328192,251482546378114711788461313,251480184870609704674925826,251482546378114710714719491,2900529283439533318,2900529272702115081,2900529274312727820,2900458905568550159,2900384137167248658,2060101495058054344292986002710,3765398552374156567,3188933382428433689,3188933395313335579,3188933375985982749,3188928997266824479,3188928984381922593,3188928977939471651,3116801040121863460,3765323786657209637,3116801040122256678,25385260044946755853609,3405062204747029802,25385260165905920204076,3188863034353786157,2792559461285109038,3405049010607496495,25385260165905919810865,36454892057532204555572,409066377223477,36159437711865120726328,31288362210945330355515,31288362384674609995069,409066377289022,393639928438080,230930511702116338045525316,230932283436360483549977927,230932283436360486235118922,36454892057533815168333,230932283436224144108133712,31583546320850542107987,31583546149320285527382,36454891866217181322586,31583546320850541911388,415663447055709,33798290661958259875168,33798020300830587264357,31583546320844099460456,25680876447639637630315,2684437861965241709,2684437855522790767,252679812396165522761751924,35274300348851716332919,446422929808761,31584411011985441070460,33798290661958260071807,269622040887958433879268739,61206666628,4107720486730079623,4107720501225594250,543219953933707,501430726401420,525627767889293,4107755703582858639,4107650111542402450,525627766840723,4107650132480368021,302265105187860565846400409,4305942654895005083,2535581704897217967157269241246,4450057841358347681,4450057842968960420,4450057842971123111,4305942651135794602,4305942668048342444,4305942654893890989,4450057866861878703,4197856262227500466,543219952885171,4107650132480826806,4107667734062112184,4107667734061653434,512433628356027,297430878405757004621749692,2297892380175551157725460438461,280502669691635288582135230,239391812262298537112509887,280502669871783671723466176,280502669871783687829593537,309521317409705596817251778,287759176700890805498813891,309520136673969680592412100,309520136673969689182346693,309520136673916904034278854,309521907705524752689798599,309521907705524744099864008,309521907561374371651919305,10348792704959406418842795846642844684052045259,309520136601859309996350924,280501489100014571170831821,280502669871779273676955086,36159726133557371641296,34979134321521714437587,34979134424875807448533,33649960029864125439446,33650410317244331761112,34979134424879028674010,33649960029864125046235,33649833856485584838109,36159726133557369413087,36159726133556295671265,33650680676173249682914,170156599914216450129880011598007541221,297423793991231611942411750,297423793883118828311485927,229723062540984056469462504,222468326815498380091071977,2416685052969892171395458801131,280496766157000580476968428,280497946928769688545795565,295005647204097173703237102,295005056800169633320148463,227305210901750399536602608,295005647204097169408269809,297423793991231607647444466,4629977526082477557,4629977523934993912,2900458905031941627,3909584115639262716,232137519582835218892496383]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 34824355745069911014084825836892611150920659595570398372049041370849963107773301170303784186743146421047067160465454787422624223850267152619597064610658990631174029777245230791955074722403231745893837220138432015026459578577126931708568781418445567749763103642811902501592949670254974684514211614200054781955076145364241663029989052724483873724035547934618853897072427196865124529442334473623407490425054047972215699767106968435770846870503008713831853596398903538134823773296039942171281678404397822803887356059690398207430898701922310214035245409574841147615304791875443938004453220214864917362044898018107492770977207583147743003779940538018261347378273194736586809561221916482854991022031599522476916014026104272295779131515611645052322405587872520762973985812941589291459878335437389592531721404719927810403366381374844001444010608966246570043608536158968808380767069603642487492644441489227588288032980192534613585137968530345456863344400546395657267460619545227410029755425500267082831182658979109280009249549714658966141788415161059730818998453537034382803826820233351621132416460984032159037206814726096412238890783288974524643099968020188525257970511664412417984227769444572088785999372566612985398557016240875833818270981534956286903818749274467123743692706625620667957179959025853930193743554781456802074610945248171936611232411950675909194519322814911676602413715787036933136209631534874104989103534295467474013305963375605929702801246488563869997051416995409125530812268813737297721211929547392168504461878709022407083794636593990188726537103897318064915767323143835309407283583015631117738564943692742228171802897379142286876984569391312568074851212411667657823192099733862823517320346120876340287669512993743082568840419623983463530846628246370779464187266699640442854004903744380346156468194739272099757715711315558704942747966365561606564153037189128586219477578146502354589088926331135177080676868881167195464984261514348228639159083174514113982143312575571667868610412608630466748831439382629644699159504354484940447542840829808615932890319753915960751584364992775017805519555334621202066891453388227022484890109058714117322964011232279201170207390193163880647867014313326240646723826024716624352276464809460847390587461392730776937199910356207264578106060879060730888256698718734751321363852308081410907357908347598761348077274956260838331345064825575972567159281272761956338171616193365325254774521686474264611424284189529830400200721033259840231649418426033954797947576089734006581471918589696601233409768691016976676429355002115295396699717816354543100266334032568020625643192062975594427230495825438978914250650250579812435861520319526334408101804132108748967357777315610490271224952099049075111079150407827709255549779922385914706280807038233345689110907106981037658318009147034037069402179814344274006573283107710124105396308545790235504566162739841146708666412559277038409964746685764093176627943129656249712298859520508943826590592082910006237653586814419416578166172215478621709991319961405972142525966286964458994660857959753365748758027894752302004038441782117231893736290513381349041637999204968813996423292192429987821420561497722070134775905378310184548456122571838020087238010308807649056504167340212342269298842537558563334917688991727000374192708234617138452759680823379147946190504139872463479187352305685264993413593410090414502734727738959235149598856703760255828184727456587756334241453364160492345407588634984074951120790357551740185233738538474555216446915405059025665098227424717320495697107586963905171707571979425405690478808008403271487469009564958352012301691877613366457302489759768743406080455708333862305559107042040151713361533322635991514299507956430743241563940432857344818481194241465547153666987916392652448092322179466566)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [194651372802356177241939457,3441165773926571522,3909478559299411459,3441139385647504900,4630177648204586501,194651372189866627919552010,2900384138241252877,4017564948745887246,2900458905568943633,2900529273776119316,3188902617309257237,2900529283439992344,2900529283439926811,2900529274313121310,310712679785004508343475747,310712384565024142766677544,310712679784986916157431341,309513052187373504032677422,297431763849446150641557039,309521317409705588227317296,229723652944902799149243953,4413943299880656434,4630239228372852275,4630120481115086388,3405101766496886326,3405132552822464056,3404862069740019259,3405101766496099901,3404994014356577856,3405132568927804994,3404994014357364293,3404994011135352392,3765255604858527306,4629964329795460685,4629977526083001936,4629973128036490835,3765255600026689110,3765255604858723929,4630221641555123802,4269872090124394075,3188794843964120670,280501488685529467382144609,4629973125887434340,4305826106662461030,4305718350763728488,4305826102903250538,512402485681771,3188928997267611245,3188933395314908783,3188933395314122353,3188928997268397683,4305962459794513524,4269916056362425974,4269916069515763319,4269792911060115065,287757110233195782534012538,309517775202445088764468859,19311122117241477588002379567242878,287757110233195797566398079,280497946928769681029602944,269622631183768792584920708,230932283436360486234332807,264782796429229480903384712,2576349265979252363,3152834207538486925,2576230518723452560,3152834234919362194,2576349278864613013,4017487970315476632,3441027209422118555,4414031268329299612,3909592900725644958,3909592894283194016,3909592900726431394,4413996060066455204,4413996058990485158,3837394550944308904,3837394572687580841,3837394572688367274,3837394544501726892,3837394572687449773,4017551754606354094,4017630922664779439,3441091004450414256,2792563859868556977,3441091002302930610,4017551756753837747,3945494130235154101,4125677733987753654,3116853794937511608,3188928984382709434,3405101782603407036,3405101763274874558,3116853816680783551,3116853816681176768,3405101782602227394,4269916069516156611,3188933382429220549,3441134961562427079,3152834220423847625,3152834220423388875,3152834234918903501,3441134978205753039,3441134958877286097,3441134961561640659,4305942668047228629,3441027209422905048,4449976485819391705,3440890867295919836,4449976490114359005,3441143785304301278,4630243626956299999,3441027206737764066,265991427100947726281350883,309521907741557939702275812,3765220415654600423,3909584125302152936,3909388385120427753,3909584109196025578,2357306248506007318821295365868,512404633165550,4125765703508958959,3837500125805289200,3927616095328149233,4414031244438544115,4413800345920741110,4630252437544771319,4522152850200862456,4413996060064227066,4414048854073024251,4414031244436315900,4414031268329430781,4630239236962787070,4522095645799882496,4017692487533469441,4017487970317049604,4017692487531306758,4017688111767101191,4630190857376505608,4017487965483638538,4017648511631171339,4017692487532879629,4017692479479815951,4017692474646404881,269622632751087433607520020,4017692479478243094,4017421994785971993,4017542958513331994,36454892057533817331485,4630243633935425310,4450029255668801312,512404632117026,301285514682148,4197858448363495205,512402484633382,4197856249340239656,3332927621004795691,3332804475702484782,3332778084201668401,3332927624226021171,3332927617783045942,3332927621541666617,3333052995663568698,3152886990539857724,3332804476239355711,2139353836087269844580572077891,3008694836650057541,301276924223302,2576349278864154441,367275274280778,314497105534795,4413943290216980300,31288362384668167544654,31288362384674610126672,2684437861965373266,2684259734639091541,4630243641451618134,4630239235888914263,4630243638230392664,4630239227298979673,4449833540986281818,4450095250794094427,4630212839019913052,3332927624226479967,3332927624226414434,4414031243362574180,3332927621542059879,3332782485469405034,3332782485469929325,3332804476239748976,3369086160933101426,4414031268327071603,4125660133212168052,2972668238117478261,2720464460498018168,2720464460497821563,4449950097540325244,4449923709261258621,3873427767485472639,35433717632,332089291579265,367277421764482,437646165942147,3873533320602328965,4107755703584825223,3152887011477823369,3585155595396980619,4107720501225791374,25385692511463705714576,4305900893047824273,3873533320602525587,33797570015649135370134,33797443840071840341915,33797570015649135828894,3765446946993741727,437650460909472,437642407845793,4414040056906129314,4413890513658847139,4413921304279392164,4413921299984424869,512433627307942,4197744124118704039,4197744124655574952,367273663668137,3188911411792453546,3188915809838964651,4125730501957001132,4125660111468502958,3188915817355157423,4449950101835292592,3224944610616483761,3405114987748401074,162184639830039236775259030684470878135,2535562360018068763859588489144,2258183991487427332013947101116,18580034235303738536648818828255167,17688083615570288263451235578552259,2198811229291168951014592618438,276871169469925793505484743,2060103912909333360347936464843,288967511359931376521715660,26123129928854301876174,2297817418804300265453525934032,2297893581426083742737303871443,2297893582901823418170871128022,2297893584083081606820726579160,2258242019926768834209500635100,18580826608815361191197846940164063,1852151749040718283712160997346,228514579551313587380887523,2129450318431083584368109625317,2169097041570789063690657144807,3351067360617832425,3405103965519355883,1584744609229439534304410214383,1584744609229223335134017363955,2416735827854568211610391420917,18824334366297049602509476897497080,275662981484043115597668345,256320168370173864430280698,268409131166215599398264827,2198846292124362406801559003133,2198846292567751008453884059646,2179039251496354979897290792959]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 30734857810706667645031256890156233178940495100277771079171135857190761648008161633954833178573863237355260714243802283978745569844582613143410097762594114919483796487531538413637911822635088754431752546642793649437367884145583949124066522787785092950958479226989029210286057856246956532038182649767917301882710097323463242215971487260258852368489823173701378383302337511362281226473886340832707108687608253969945344264007310750244689769143987395554722806691589492318015591349553301769793453417188391710166976262384190245111436307409052096238131555105805346946239656587628363468770841600048477899552120922372179608102641938997940984915805249071616360325787945693527221023751954658503044700060631012359172020801824840224408996452740187215032055543735343088750641500268733021420244388150890356452729732918276237795938176268484683178761244726150948332651415010244818879170473253460332580156771029426675378095811953307528351577690567327378452661381729310684811567848645201110221164867489577949580899346528866982733820439876744749530613320809785888516219451885438723699420284424033442665539890461906938671307133296535349525279808681362540809775948078405814773374188452385601680760966570189346293077614504179681113861501831909786750537335574034369731050093297700139285998492437436489229048419338298329737539723642445002021507262753377996702673757873030677892227888140718328438861332592668588647150418901793346094088036652272888853455811944867944551368721365932828578806788688496455698146448416609090118483100750491917673588755721960614411156474383751754701707759109219316522016904103068310075727663865007146098839986377912781469667089775496945948764097757633490468313997859503402509410405881947571873509830613461767800834173477992573683484380941650607834813798261518329953930642285945568181620907471171682489514394898467762109994463053638157632042746716824838827021340337626950456860124493411479409358699946602188795582980092251270010555663231885934309371319069511991122100845943325279131200592955247751059791093355589428206150068143440919466219104578225666404602975871548725156226463071653170184957990862236699761845013966171582009867720586985649033908550265490912150317074932723972231161513167437368378058350833182950989266116018167776478050955372556388464591242450245153243765298569014834032738638311101954402787556502213628749222284319725598129701695042909417859728014386886798091168494249034173226091516218550639056995989674602093773164487601800912134227711020980069061800521761610656267215505075147080740941611844346989501995185288009152858383255992111884564232573844033822137407587753256767530454622338616806428572897349750716569538597147075291788467024073102252268622863264270937295410006778620161397802992410763622765098709663993482918618585195192172308707843766329020698782154356398684397554261783444740199381919351255036519381450748415977300566481523831874949600519832801407360842938653801837206698960442334407611536848090360892458705043449215941928735621213233988756283501892690247595735297494702936613607245480093970382203680866521590807744009288863665219338067996646298479725468437216696582695276351819903354971476182447481647544144454371010025963561225522483644551996939910594292766418918878618439907436502883149036102150262093572853686087287704573366459233325668157197490513173642175418833365880398792745871715124007146211838612170979587136096892795366358458184920555279869631122181495255771176249937289899804605114075027256328968240941453393500044508303637686399480843012775813071178084532011736784857076062672898805701331259323930862950405365659823152676534923529331574063050877794942646033923905702141921018971221154465411049870105751850975085766720680968707660049069763487635727035357259487298604723606964701002746337616737138709803229173518576976912303285523976334262392223632964310129813762358168)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2179039251495976439999451897857,2179000561885143965553541259267,158193547952164297417565925396883054597,19229863704042366152765728429973512,2535565987089810747016990302219,2535523668783166168783625265165,2535523668783166168783624478738,15172945989729330489170672057884691,2297893581426083747138572132374,148223850968231016688672966385781710874,3405103981626269724,2416724952687460116190661189663,154209028337630042398362065739267186722,1246933512789299564385219461471410936356903,1852151749040718305702393552938,230930955270648633970597933,15091697489726957678670996009033778,147562076804833413211888418066461663286,2535567196015017806108428083260,1263266401625326686432377734314914529157182,1881884073009107398302498562114,1822429096773475492203684700229,264785452039681386505576521,1393940146948162457223621989436980865015885,2139382853850228698094121001040,2297893588805646221700730200147,571738186592274761924228331880594389835862,2436492093598494273595746558041,2416686262338793955953108197467,19797454231279155550763105305501790,1822456906494599324333757440097,222466851039882109361856612,31583546329640192483430,201914963974001467661230183,280496765616350900683808882,298631834222989118650196083,280497946928769680224297078,2297839181239868557125214543996,3351067379945971839,35274300333463921008770,154209028317853218569318023383730364552,275663129238168282502733962,19960010633063562808932456486183053,2297839180797218930679503659151,2297892372205116227330044600468,28189813871430196994198,230932431190538447146852503,2436546495259548225607981342875,2297892375157298020988570837150,18824344279500281282951445469208738,36454621808572435505316,34978215587197730857128,5370498988808173362348127463480465954826728276657929691308,2297829503930371557500339921069,1881893743530761225267168845999,32025583569914565501105,2297839179469053311192927576244,1941288265506346599003325997239,1822461743231400038855215816889,26122769581506994643131,18580549284860299357327868944457919,286549070091417888993714369,17769114218784408734183412611293379,2297880285898219133994077462731,2297892375157315894646907609295,2416739454630982106018782126291,280502669655386572055912662,2535581702978324116976673956057,2535581701945108272868317208796,2060141393151948773325040787678,2535530923518927575501123756257,2535530923961829577255247814884,170161143233410553016122103604704911590,287755044017583583394177256,20771485326518009316701189696135404,2297868198706238467936451567855,280501489063765854644871412,309517332408529725697302773,2268157628613750237583406539000,158861569840585409870578390774436864250,170161468306615757050550117569463361789,2535581705044882011532850897151,2535603467038070877338474324227,2476177509448409477745232322822,2139353836087359918772142743816,124962523301269400863849349646587273484,14929596695822683947546821835104526,18824334375979671852001866019250448,1862087915369969726475074543891,3441128381135986964,144238601147339367099763378812195971351,2060143811003587850828236988698,17850679627809764824306679188168989,2535565985909219126299578999072,18012958767296393408820288072589601,2535513995014777318243004326181,19148694439457835105177112855617833,116986181899659200952708370648818786605,433245972111663,332090365485360,362879375417649,367274737574194,552002888835379,552002888900916,420061493567797,486038634406198,446443330904375,538824861327672,543221294997817,512417252679994,9635087193502663481855099349133304400081494333,3981652687342936383,309521316905196859665424706,28190029806698471760195,2535523668783165995058102935877,1584708335551892996240158761291,32912828773677520625997,170161468049074655983421979827118711120,16876826864851833863771885559882067,261158675986013361426407765,512404634476888,309520136169443361992221017,20041447309626263087781844717576538,99061637467,4017677086317027678,18094088334376849759065330410201439,7350072527049859425,309521021757150927789498723,170160007794796848911166977560805810533,3351067379946758503,2535528505667036179848013750635,2535562359131760216423640473966,20770772142477223590355262789001584,28190029806692029309297,226095251992297869679305074,2476109802223759500156074860915,33507808469384815586684530635546999,2178967920002462746757592260984,224883816839087837061587322,2545434442947622905736471454076,2060145019929407390690621006207,2139353836087504069148080480640,2198811233275773898064401408387,2179031993956454124032967057797,146232362031185367816627262768359678343,18094088398451246273900098114560394,4522093464225030539,2476148492572930164688172229004,7278065515646722445,2198842661361938591794544386446,2198774960631064857754510827919,2357318339239943043799251165584,4017677081483616658,32174941154674531901843,17525586625236949595584543513649557,36454874051954217853334,2446445185332446406166096781719,166172647929841642617300227154800583067,163514354633365198870747718323588571549,7133829365453169054,1733309503793474187024256213408,2416724952540390760292626866593,18580866234991780882880364147384739,17769272675107666105039996893045157,15416216048221088926908364905816488,1881881654272096656244790403498,2139382853850228869618471805355,2208743767957301670371270730157,36454693894751898050990,32912919032599661191599,170161468068884114758811227460225966514,3981652694861357492,170158709522492461382470101876393910712,696981374102753640534440265445210689380796,2535581703124817205643969307070,2139353837859670661059788415423,2139353836088729186788143014336,261158675950019761666269633,1713502463460056159546954490307,3441128364491874756,30830530401702795054690298668884421,1881897374292896950683301781958,2535562359131760216436525441479,2535562352047057531032146813384,2535527295560624970889706807754,3351067367060283852,170158709284807970444755550816267149783,31435972403438526669272,17526131376888578471317603370148320,20771386238117260482927595959034339,17850620224821766672318369326997990,18824344255314385904755029590843881,2058273008088909758077646042120516733313515,18580410573913156322811114636976622,16949263332922233678495363841782624676524925425,27894611923035451433458,1881891325678581498091963687412,2535530923961829718008843477493,2535523668783400393363750396406,32322604954940544426488,2198789468626416028436063527417,18012899311109460241028002656068092,11419342818669893857445104088346185106301919743]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 140964975729277009715387441453883608094956862989837468626986476243264598010726606459967967735988088140955418758999454154247951097607255787829476477537649025902372753574159341366985881961512094597225669716949182728434863323009837970479926116211139833538224081117592164253457402634926870687460371731162400651652488592725567063433707342489088135322570817076423782426671996625113380660776745655927441220277251730401894056733751224550221514255327074039179283722653628718096219783222029691638702479744245553355586599080596819321213482232111116917980863860428712398445571561592370776062881971194863235887364918195873625950773410120383476724066240238832249716265220552972145323992190763626938547360248238401440896048539368808336384192088033954660667717684772545990168098295926075646209414110049823715780244624410914965496374546720860040206576847787177185077768276515813345971437554097858754101391958049785585244414293799658993046981722160944371722137580807356385422268487463059559986925790933191863541171823179283171087819090207932619081199427250442391199930156555087367910749284638133833410885178256811458787915177430923047617906748964737484797244773350798139356881644869707300299357840880132838130713783157821730944568852096207114107624349083167444508293279389924828453479840411444309994530967900441379668359251473610236792390540268560370192230189630614677310283314499095227176857736056629253890089557223583297297010453520702303278156805675714246382151961051904891172935061348838382110581869752820837813020580276691305069941421765068688490377001341899103513796051611074077834418593899936079185669477995653265609225500341085052482466061389576166097699055875390276261077119054750850912379635945739202473134330571337049444112173110138689435808147876415778342510320005491353895631701929641443151087649712843591630169823653586503188638146579172836407449131184186631305657870182989563694360114838068678722036881964854872754391698563473894478493622118899388753772542133362734892105954400332213506660788998197898560637202130665393105292991177245625465461142514721771042830693885029776230044089045828137702076344449005978331219872842062718201088082272871170696894210511042227238888939785320436026967401012427332619775695034182563620571015555278838254149154932168684934739386330946007566794904821781370566067870601717976947835571042123938298249234861299362730361609238199336213305879401087881561296464002955588825284938358161695659819007362356258662968448145426511630715634484299934779999279486049117554796428084269094155482025581014364213634998226611941000259921913897158887438332294733144695131737159583729214533058129997024209398210298504960614661873963563551345824632633899008746450192892441622123205560024338516128657847330300325840771837982089968225146780224222915931567214866049837661935782913789521221795179644041478970394988924111282616470362135387223014409661931812580710565433006830214004739195603994068920640598299371341893973404971534642563727909210488706383526792447438013377055739896467126342292712405970616822884675855862794517272882440283101028320867483941696191194217805946798997154374397003006876340050129355302148463015084528926895490683751033591539229065776862112844120722243143123838472732170944844349211117019092692343571621038069231551915648521739751478647807147297519739554760781082605699768850400487150067531176211414957999709322930048147613371316436366597497226073315774009318559081024385286132506330715105104166313935478750850379006248691796463329500477284556538797581737435258407725609706216900592112105547703655165)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1361277022214808978816332750224015239946752,18580509657479382758276354280792577,17363327370170320455441873851916803,2139353836088729041652608147975,1862084287706851009642286555656,1862087915370041832429906960905,261151591571659501154869770,4522023085813965323,309520283401124580083900945,3927616095326577171,1393963410709758211952468378280476298453530,20365955964596536908884236561031787,3179184781838709286322231452273,2535596212154843496669681033884,2436541660442866549258208944828,7277944553529025404,2535596210234688609991621616510,309521021757150921346524037,309521316905056100699349895,20852198956626926519534000911688584,2297892379880042806245169832841,2357267558157016917045173232537,2297877872327269378150477341596,2535569614458574141600463332287,166835801851679756025399722451724411871,163512569365338372776879339352762360808,2179001770810963758303599666153,244588337056218253521686683025621394413,2992907901702100079840376770475538001535497682217045623695429507458041,1862084287706580615540538876922,736400993630449018299317285126153030898181771847541759]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 49599535657743764039850974280590201940054819896126160656928319508215906829587592574140294511277542335375724361256446503885596956646721491466742530789700207589795583655033948180708555259583027077053807758804364930709621045356723062638311142245551122014277680895417388601792050175824528064141051777247365948310889291632384624096774756451441117626362835529994990167902670206946736918560212017850087119713656150542836571533133591466588528123506273622744705528118653121961742015176963170293319995682373826317674025541975083435090053982657791621130063270213098876353730468757986018508819318020836856797997710460568636008313178433140521032973986991469916973833259006616926768919435815408869267418304214309937694724873287163899964045862509831447151513786744418543297774724630925183502387568775195863446445090848030559988749516323501106497029717962326883900154895512978249145740366472568245210126228610344773187667780515744756571863510423536480834026938718915837495055352376527608461371524041670699037205163316535724713716420071524741265798822275239864329220027373301854675251467191846511827666905046739830119564148350393230488907123255440501320344289638334706648113049964521100790141668535819621489371068259459255489032732655177501234691424184040318445104955835814415235412500853253649347360995859135266665239284188398660059397005424482157642518569194885696874693053800730800320102785672671906651758424542454781451979553539796627509993062078040483918411799575209917192360864691765542540203297801675864041878192268541423282940176786145836188788776747449056655086149838094072717150882420019769435714463618386250428513237576137049723759949831436301413109363304692805576591750430674555202045267585784275144658926626877749607001162593732234433301610801989152984182460106039002813604658128552381296162271635755203671990338904519543207625792473122848365566431500537392046167503875631766410505043819773380486970572646627904192677173485926505594985254938219363265120939039693680236208684587288410675547832317698424455500935448551114201610694763712517323721808918529599708198781326098819163048946803966419524368590787459716221882290408886715540374409480923585331302033514494996781687038645377485985977409314756331363118006016670543541725500692025774154889778301935140549220574952361193354127703626359368873765025776564255971316016072516943010550226035638712188924289763421640277678543274504744163171883191262345841981844280793146492909348897622338155261368831061912765906419255610335889897677326103707910382117718223620891630668214368704232692890895250597306342813887088323561595121906374602728293413752926268179618253674086761420031215182156477258601798457295567418152293487865213475679667885959048741341366890929015411598899721409772430744569442262845717285486208633455628633040898626722130912603707566909537440344109219237310187197375925203526535890621559790134643771032544275756688757635317523833447027559568750024405086557711986873188903818570970689945551757891103740)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2297893584083135650034777072640,2535562360164129418984276370546,2535562360165480507690056950902,60211920251179382383835,2535598628087372683177331664131,154204565771704307464635237999984551176,166835800920696861491742478195816375608,2198811228405328918709325800762,2179001769925141513897446745403,222468179205455416449574206,268414000385956350146651456,2198774960630740479834084615490,2337511298758914878793863275843,2297893588806078593641962808646,2535569613868134451357761840455,152214130876197793175604761284761658704,89161814620391620165430519163498321063822874289505,2198811228405509181448119068002,4090296559280619463336900371812,1188546970208926486812742690149,226093333062432093990692201,27894611923054779966826,30830530399284353119650681613624683,76006827991640347083188643263810156331533815260535,2268168518243285729620915398018,2476175091302162641105483376004,2535596210826659908964621100421,2416724952687460116190662239622,696981374021574470005396138267178896336265,2060145019929407496243737273740,31288362395663283824013,2337443590648298600994306663822,2535596213187861230768919291286,2476148492572930164730316662173,14279935583298784923650283297088970,2297880289441255039226347791822,2268133457181718414008289732047,18580509659895757378799091212789201,18579806410809277652535381190256086,9168669311049279008099465004590557,32026232147616549610974,3927616088885700063,26122625378351814583777,15254075620882412232902734211491303,121360105716719682952715839111363446346951824710130519555420642437082668148636408928019967]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4273089133615520781851471216924614305583826107721298378740653246226754281998125506388550100091139487643476556251667013234579489460803529789379693811314810674162833480737985164877756895710666570595421365323482702123512700103973513817135571209021615646142435541852992095910787451996131917764391122788768195168779242304474496265732610081266131203793886110779476475610728582561479092021312800546976123228117432173249783213994954495437458695812569493046317694176815870630265884869154600779294566711980165968691465922199263151783241515507632580169478137015987098331303740615893021943993843485964583196526523893931130775689999126656524317424710461005137450068323292148245292068147847906476841196776242697303867340456776675174465526757014366588559444799016317770537526578424794682770485903431259883418147723800494482295202401022560194803907918358329426142875491125019307400081286250149934819965977932204549036387788292316372668113452520508979650465970994928366188664163321080853582907871255986323752706463856335026470930809740738638952220541569792788377004739196033935374790494562351234597160906315988061948644580048166202705046330470493501272607940594371318592656637080902357860272788725916933253060817723138771310047150918714986318753201953237516211027946467444333914438547577894293830100930081937767238217933703904575166066797855624625661260998575821461054032774270249755357840155675495066295073238299059569377460420048403703400174535316258029156956051647564845807515660043557002278543986057224016103671849757575144120048771780056379863245799814747629458269158152623119483515328915076171375460738008720862589963153102748074633470105445723466562517177159924539756170101100517432811344551668771387988286312135814215707712093022008052809676474740608338345690998926851848501841660233757779319224311620107938823729990494872273502105497048688171406883851940447915298514574291288054620493657730294354671664536903111831824117790574802694284262059920488975887235964531377631894173771781114085091135698983820171492832912693729141188298399965577496481664396474325905149702115123558559381539940683550850451769307190174687786658412190288285490853004115661511897380999662023492478707413024752989460827216057252602143463154301874547391872489967365857837721694002426562840282095539271115906975704052966262988709941771321019632004975692322335027934133164432867999934581166601520876083924347415987754682663161490481119102118182642869012029285375715695699015563481059145344674569116064331397630972192133109390881097925613631070494160339953738782098941190914314744177463039325754428501080590468929685466962405958333929967532518087391730919332942572053028596114648186306920483389189632299288231984497942380042272267541950820312162555793005455644854882572741649992461759200371988759754752141049222112968400656374986530437340475295337383272019314095981865619679116431934754672661208565884586996531632659749886998389565847813248768430841504545743168951236120234777689594458813262000897946332138069690)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [17931710258822979959120116566599201,2535567196459216985318495364642,16876549525176013900375458576868909,2535603468218554405067758970414,18824344269816920515179958766151222,226091266919009441020782144,2337511295658600778551918011970,2297893587624910485793096607299,2535581701945162346859298498126,309516889542310443088750164,2198846292567264597671683171925,19392281449289408141992304878822998,17850382527036039863597444331251289,2535562359131760216436525377116,154209028258392201541294779445870536286,2297893587624009765867621918303,170159196409294317756267852102044231265,163513867815898865766997429518829332066,881835709179492,17038466314380889138341080305069305340792481383,2297892377223171205682257471080,18499617684203897657284326775334508,18824334366297049602551259683104368,151548868227483667675792738355736225403,2297892380175406884196972766872,18580747264584161300696019927312037,2198774960630740587595620656834,2258271045068335359589302871747,2297892368072991511623576594116,2436488465050148038217209423558,32026268178613128701639,2436553749258124550668394964681,2535598631334684292848300336842,2060143808052108829830697985740,18499716777429576114423222378178263,146232767907158407192795754181127841624,2357306248948909443720721901401,2357305039727941923912194369370,2179039251495976651135749334875,2258254104756899607338585433951,251482545765576776440293217,148226609910773156847680543449433384809,227305210865712783876401002,2179038038585444126181752186731,26123165959837996066670,2357267556533523228588442134383,2208751016051766908730324428656,2198789467740755968582950332273,154209028337659060454883447413783406462,280502669871783673602516875,170160494612280103285962040764497700750,888432778946447,2258254104756701446755957843858,2198846295222730934419274475411,2198846296405051937384469243797,7221340097143366275375104751019942,2169122424437685959294907328427,170160575781547112901610213100358739887,18824344281917248577350076471715760,1361254430288363056468764535830588060313525,297422908223195297997301688,297423351269347450339141562,2436561009454662725300368582587,309521317301597207743375293,2535588958452387882903489226686,143570579476840439195902227234893342657,2436488465345404064995076679618,1361255759516358838966785764379592435345347,1010279978955216725430718408645,213997728537808299643905990,1584744611001624006477698836423,55785224163615242528712,2357318339239942955818990970826,2476177509448859978445995059147,2258174319195354523096365082574,109799188431,3351067379945187280,4125734904835385298,236973665168668606029375443,261151591571659488269707220,287755043621218446800332757,285337191981989188450920407,7870456437459175141500475417012184,3927616095328937946,2258215426805364097816187906012,420061496715229,7221340097142923337256592677775326,7221340099561955784367311482496991,9168530652092882048633099499317216,75108603101944889742402355498517243873,75108603101947308774849466217321965538,59157218095611541785537020064725968867,543210021169125,420061497239526,8519493544776028595066787458164711,538811437787112,512391747217385,551996445599722,4449994073174419435,4305808516353140716,20957771293069658761197,28189813633912599947246,29221804551702628018159,34241084350805555292144,9168530652092882048633099499317233,297429992619530361175287794,128617853604070995283355125313352220090743621134323,297422907394449414950758388,222468474515516553218893813,181358944152782433531209718,275657225523358782039795703,229723651791840531283453950,2297896004443946538637452388351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 14691853592757558140604075561031208560358793001271619476675042624003485374369633823054526975909506672000235601205355174656560201843765334844465152753716499987555535641890824240588584396247460681681311701207635770040819167872199233998289903295125837818861973647236626879323366950047292182521977982102839371042627464686463959428895173505306720653897864027071802658217197557420565319550992621428277108045568716913246537581508785428977470257642290569426074442369691422589946271315194806652308666106829464811620322224884797197322626885996778324119013831788814323876266950170390597037650861494316934127093102751438612622267299402519434184396207356067463065396544877371526932668427346216499489158110893231647638267040891468393253690374716989715549787935947230402518917049187871343735540508014642150365265687316065745130498842761350052447744214803440961447771723385167237499376008263753772919518335955338310610072391473571655339907950351333944385845783370192853435170153691793936706263217196464393974480499164057654500595634760390107737230814596093428559017983339372468308237599910341260828708804970761125528639712814253069654325933079978550622931106028978594915414117688245202174208793543202859202431713975254948995620613954601034723864503479410862750313539353759951280287113136780223000591869331587107242276958704891248346444767955182994217150755338408822222871241066914471122714399646473306133072503510907950605473255119513522125397997817308985815111195235761373542456417497792826887024186242567890723478937071565619757466006670216370201744183675208428355423223268574379639464741000126442952940756722092906576767614520031392573139263594042675986760422287906918530943488111216049590067163589983084482410088515892938006056032534638223996790720881698234163407428520737968650884466945621948773158790432333471475224130640609740612073463956335556581266094510536259281339716567509041720266304310850433178053791376955105139045532112328625294190172924837158399220772813280094324115717460127157329445370754943477830961872047343559591147118018460792837750251781130131574632914357693622426090249211017436483036884548713593350327839302750541655407669754458861907048381279659743959455579717905122707096056059012261890119252831177250143229711932700505219485549524459227491856042803526635688528610675207450408768781679812320183062774923705476487038031032276224494213317417119067591127757001581907174522656889040765023255110994582774477248947705655089661067133655581804529488678629994730251244701845961339410043536380932765949327236633434839886079253011001393564762682168616377511715389017989672499314979708026723091744944294606864099842679752649604370471400515307701433636816648015269452226230524165651325403835097660932477302216045680570103782745426724677951125813318435580044216437040644894848162574398949166353767711522094996926420101155521271899376964173506290902842585578169774113073140928904410635730310783613102129193224323410347153862654496462466121654876005355193888210593290704423798985890755081790595169951618790784060243859680500054803130253905251897004023953492471887318891937525809466536921317083210039502876289763057378805126801830542654153774481257411192648869914619166504872229719702940015038403661132624726132354066697859657205084810115841936020908961854340771429068778614893882921213717691637023864290636967984776)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [275664457637941943414827010,280502226717422004498081795,297428516916059655077898244,222466555387520980153018373,209168666519559682246584326,280504587576241516951906311,251477233211172003428968456,251477527998863979382843401,251482545945522826891503627,276869988157627958096570380,261155132878085730229430288,295005055863324144140232725,295005055755184965788117014,224884848595580947124201505,280502226969638963906357282,275662243650104434133051427,251482398371645004005779492,297422908421408657182992423,145085266606244369279756328,261151589806010940902877225,193450268168065810355202090,309516741806289863638788139,309516740455201157858207788,2258266191653714351612882331693,264786634216569163624622126,275664309505415469482911791,297430877594884751455430704,295010222068570687764703281,264785452201865961825380402,261150114859171358335313973,275655159307759789387229238,1584744609230466383614537771065,2416669333982199522539629979706,2268167310646406386597693237307,2297893576998793136044839315518,2297892378698298134264671905855,2159189890936947955105211885632,2268116524692927152296712480833,1644148805711968277586314012740,121310211672832992001201393684242868752952561215557,2297892379880331027809120561222,2119539541461856821783172753479,2268133457623395194751883159624,2208751025201261655404619245641,2169098248725540931716552337485,2268128620592743820654185195598,2297893576555422790719820539983,2188914958988983899335938680912,2268041565831136246520802191441,19797969284462789032509318819883091,83084619955287239817952531591211657300,9023716914180536771523136609571067347125587513346355341402,20771326846004871656469514645416027,19311151835042987279450313831786604,18824344281917247208115043940739183,14280529863433350536740922158753904,15254214255666195613974737263011953,17850630130759047078766117237827698,18824344279498510323381411185436787,18499300771550298392649263879825524,8141586134879060668821605784914492902137089590622138116213,170158709344229096757095881373169494134,3138925054501085143042100505098607667794043600441740339319,166163722996113785054973795786318948472,152213563572912544480545383120309332089,152210886057139821111062645255376742526,9322403029841545545564072332421867567403640961,10884010573778273787500945073830075203004049538,30698913224662671173764,25513206734062890175163744873897546549672096432920421734787211,897228871968908,4090301392622498481249457088654,4129915469156687636049093798032,116241508497,104432248978,7007798955369703574,864243523135640,7079856549407631514,7151914143445559451,108727216284,109799385245,109800171678,109800368287,109800499360,24500230755135368472738,30698949253459690137764,1053637092597998325306842736618019673162116985994324133,226093628246491415492995239,226093628246366070362482858,275664457403508466818230448,276863494633392485066123442,259946206553870008415168692,145087627789481406593116342,2268065748036625119270987638967,2268167307104631524445459327161,2535523660517871746117360429243,2535576866242027990325796808897,2258215426215320489033393252551,2446445184594072259837774014668,2268164881725711774842800842958,2258196079417169542672468945109,2367207351115846742409824184535,2535565982809553601575895705817,2179031993956075597363895871707,3114393152129290150788418435683435863525830992896110864605,10710310684947288397645192165337316,19797899905412286034345323716684010,10710063087266844082980470058133746,154201482459189126266524051197957548281,80025110017000737302157393108360931854915136104699,290398985252157878014898959130812527614828008883888486069076296966988561099012,151132405272265033749309702,17525824338741074683794522920200476,3114405118904027528524695206286976405792112276369479805224,128617853604070995039847358152582883782316968356137,156751760122690876215268291182371331910693669808426,226181603547500436107530748633947604430999995619169273519619109221225600362824,2258263778230122456928893020490,32174941049121414064459,263569442958625602351671633,297429992673714312448747858,1143474506891508360771457766886522039139461754078079317,2297892375157316035383859095948,275661062338013328921864590,275661062338013329458735505,3073792675404248662904554969369244493888161712367332371354090916260245,353021097965838544831424918,124345744295994593477489495736689903365025382109605792786067678909075605959832281165310412,10005184528229247006065620081364802070875456729873486424528,2416720103258651132116517792209,4745161263514762255060932721577335395765467620390755497434714359441880,10714304159021502993159608403420399153623154403176602482581140700950159400410907246872895559018989,25714123098302818345639285410006051432093799814253739549010423,18824344240809047244911170866915832,276869987869252443187980795,280504588477018625620322813,17039114212671796084537284260789321541455161855]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 645410327158196734244572272842965871506956703514718310913927824981135896710922289959370272874717101513571368763605616952175888590541454861357674493043379306152225730439333800688441141055824086551852340571357143077584511194072217580585866125760872465669843789557878244150175690421559031573086588270422773262286018936936142019219621019763626867286970050925523672088966809396971707504993200653712106809230983167288009991753055766093584817202114114746170768229585696419673355390139937390585956150882452799373559238158545058859531381278598296505086642658888754330571318889852270015127716870025884410604813778170218160354138905513045781328928502923338980170554258806612202530847674591678225347308758559375904909248881853757526812422471001283326022669066397016854832694449842963419496050997336282509887164972041136399100918529927951039186451569285740337225195556197670572491149821624990469927617971740295693594915004118665835456516074219911733696619694499329613397769340426383046342224316246393392019567230951828600991586739345559321159758261131394650579030631536302506912895153857271914812606459965160065329429644566488795826496144627620026247069209916772430801664762780359707938279202780628062747918453255274095511908481548310974220756091693154130003724338885372634614175504205523162083505754669700832040108553548067224867208028161711198235529888156519280920383134129630732609864223170120940410486470516909229148631787461940948895408679240160643653964055370335869031518625947235793271708690474965799666526458993794331256909908297677792330071160959710803727585754947880215544667800176181967801866713370433571627850729797972850709772770624197110970199621945559192223490078980266339921428098785165560204274530775200097810424327977628311051893136614364242837654311107474094171613047623455801510375301853194749913214941611063794598087804867488978637735082128669961746641268525750537671874898310507995391834118302789556583476977762998183224888468368624340463843667192545742645717785580470097747802358824640729593068690416080875199054679593148746923352103283449379900736888678129569715758472013126959387847492851544202266612769300643783455634344284284793004160621199617241986182627300953974850820857320768571887499079770422108168110736122641632109136223232042501668561554667392627341480983870285751511511769736823096256929476444657092912733155951286631347883295515543712634354567432377779884722970205761321446945878128354915402391682239008014519565822153481774087668512598780985584560559945026859105595806722186352294790678135392268190978746818789061453380156815884292808026924323443930353663669489217065004965145726288738286590025568606602621933918197273214214158933752059557130659740229417957347235636158957721573896324795426657160593909247525312948321649937035858393165451163564936403903525049112670886377488368679063114681414566766560896033139970352249749243630737100647606023294753248448765501783363260773928962876935283512733240304899558652819309303284377529414271734704130631661099210741475007222982176954384432389743243908799307656412641559233818857940979623437146924062628317912267537185570117039337280886088733249937269557931133963484558691885701995838107404498872002601179469316335324851584046959074748668759909583608785948192284427047717159951602013689197754015950934746016138449)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2436541660442866448103138667102,263559996748329644185889383,18499696931712767098420957117426286,32173842166392814316144,158193547902646696731702516327349103217,32174941049100476099186,2297892373976003654004893297286,2139353836088494854466079304334,136624705014923359799421594,25975465877877088856731,263577412222345188289030812,17688083615570287614787753970772640,180151051134614770391984801,201912601367470813420989090,14280401088642942663076837547846311,27098388731365660535821866190973608,2198811229290952725455920966313,2297893582901823273035336264363,25975177497964133755564,212788654297546750071155374,263571802862706198630116026,2535603464676202948021192436412,2535569614311000329764383763133,2169132100419179521796351240897,36455180094395117218499,2139353836088494850068032793286,2416739459354501576377692334791,252563705030931376864950110967860996808,212791016471573509872036553,59769198393410353146570,2139382854588530986927174462157,128617853604070995039847358152582883782316968356558,2297892379880258979012788103887,280502668574483079068396241,7350140704019229395,2139353836087305873378127915736,212781570549626678335253212,154872587630445086990535644708579060446,7278065515645676259,18824334355425720029849077750704869,17769272634000940386219734009293547,7350123109683604205,7871552645682660625639271604126237477850542723490942003964,38873763002752178472122699021197135169098207739844082819095623773974670082,212791016471597703692036867,449738115878857365987666778,11171294807660537577142625137621840155211132510807982782150347563520046098982023441259,14929200492135638351860252258347885,25975195540954508962676,526836633563872151017107191673636879731461552190237585,494460253664336322680040338,2139382852374489345926636514196,1615647034381149257201483644573511622069407433415815467101148264333180559505468368,2727251091059384733267765100656915537460799286205964881879941070809146604048853993,1347023846975866089772046363627,33800562005147566309853143092632163310304285701002951799140226554027304369337034510195001037389873138563443259077050727902207]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 114928992811817836207528949394158118215263395028740200184161061061344065339735466715742339170293489428766734022434790732163870683202982262122253024821279927032337567399336618965496730407135268622838996722967469424421613604785392797084368024152232736331795263842894989171152281756866747492380900817968278018803506893389223995200752873444852252152673563586963389165851543034617696060756300009781045024850036192413783021094753037200771490918287439342037204295200162846444976666852201914092783498722009624489585237301807712945364149348821382098440951029063896532558563590948049710979183438623878617341157004716220239983943430484324812945406840817733758556718509227859389056572201103974450236028956020905978141860777431544232779508039420353966139115996887128771862754822810124539102298717211409967499561767619247074245378107223149489845802045429049020153673080442437971949491576241385863198112767900535940889184016517342409124509780764220354138608931336447001131032952681706475697097950843648590256738358247735181754857979784301738722490353064861476866613998476946431975755970321336515109997143040482889267938710826339877012912470036386523986608140133141551421146751412102577578908404915478892258752522776925834858327637646975968476855605084218691229458509419069047358539191577286603901189217333897470189242383011284830563335844306332087378730613981074880810454597142492457162695630891043062961801657391083416427663194570651915900904433445787388329941762575253979338729654956895347851566335991990210044454762112479406253069591484020673032191949657666431894576716510291971191932242161149522988688032187241610162770652104621355006687184988694392351552447192986753023896923789659832494053944162044750764580261289536583243057844173221820540155188281048303863702723215385575308403681317578159861593745034607501017136493122324189544605588268613840702794998987941818075540730415766572734332014827617463355186875748705406881469101587570343159657406899873056976209537822594347739954370299981738330863916392502072029070697666508424912020511261284343090129368890418696028101860988925981698840080500236869260150530041558354902459653848322071265038737222576192817021480850101652402698725645973064194219620028978503969780705641070820606956397609997834307208013052060464029947812707284755755430786150960122629611099038260760137786517584652389769111477808808878111521370939207018613699543151639349866343774890830534712182044462263745647684797393481354562401379238013335743136509438404368367766828217080316294714687093648239794091641225685689280424826823972313477437234841420021129691229095563251110478073385003274678978007028246535656274295112583559053729535282508293587960234216367552146735828020601000161715287434581033477412452737143881597287594371967873856845174756351845377086641801804575941526421664072139039756263222239199219879520667564033219407210613387796797877235904461485070760157109069339399249926658006224267564670299269952884383976876488496113859013064862586150031520425035707690087595323491225107296635153361673142646867368)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [263559996946499027469872168,145085266624265368348666925,210648690178796616195403256140893924618455129914562633697386015790,2378948487185677325176908680745562779620297986604365388047376937678138282701204546,298640836990807376744164420,263564425228064768018623561,22341640942481939720279581319741502052922632547771671513351619998672329462753729424526,22403772201271412878594964594071825709811219028312750522713994217765068686131592408219,2436546501902105632736447966364,7846936936058082230435011119369387040349989554578355170472,10928552167830913257177009021249975707100785939,36159545993970054868244,280502964587184952880147737,11017896744642722770367578050797572625647545632,2297877868046543875938709024046,2938844835409598534234900047741280637350978064295082596079568991530391,2159228583647229838663002893722,263563538270941838775430558,163514922124847559339096253880312540575,36455180081182184975777,78929429842003533258354764588991176122617423506861,1328606596951110627428372357547547452812721,197227949453592326152313415311896048961957271317327135421906647905608791207423]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 707556925802453654214671076955960868110388003871194835301063052074545479237311591645865750355037144593813123132922208084149156082878387087855319408280218208962460240738030676230964353504450264568052258066050032773090717369054191852396087536312967245108323206554779221024658846531284474428251972860519246743008495008151432355033877744965856578321146874091089983597777740949681305426074079493451179734232370223322151113217761416984509765193283336019500531157546975939370714380871077881554734142525341296886315488021697344678712592699901177178588718230673706765933515760966398573551516299235713449121816139039775407178628929077456739883981674844116442750882052072139007104673454285234875901694958753413038677020341911220981554235844101085023937187211411349196088740229829640660141779388004093554581146906480776892666316149705896329338957248519671770112420009216231957299819482461067632023135350946762410002868053621089538988699169030847979353185575292018552452613225781180755966266390810689708064211191153847155530672547830354112058645372163750771127768888849448451382276780156514052745008943768433286912321325948621959781996288029933197481615570579342249105093449973215501799974502691943646832634410829885159228723415647156634926793338756102354579850449826482853417769998014362894041480626352369665175773794477970161311672035471987391265994498854698915560779880992594253022574175968264246227844180193980143156900960638171179361308781779506264824144374000770945524251201740873210155006424923494976184719633045839553706025633453674390598235993297613530254156002950760510752017177213754755279688913240181201902914209851186597826260031354730887228115553990102195021808944483960958386481240224769829791270135733469559139500392718186965544690292376040061144314512909275895083327801906853170656241558486464090261872979418243855172969637534805555472766800560295066827554058555936941515641077050262734873238429606209543205057690837236320030859490879790431025942381365639192857187260741671073752718208180358901494379519023813510716787815106394530634459183114836882781443141258847709017363885386901658746077011297660878822183408183189335902423398348038349618000274188246717401721774156566320627988495744179236544509964866672024220315769349372455011678085963807173667322340634399182975751639606063152135036134126203513112294245073257627493888441629334245601059288277562841631826989160785579191558080772425836671501296889442133335379288649777081508583008856932060347439892195158047875470429818373518835121199717620848382833119215413585995445661852916512949163070841064183193471272609292967577797751270408098795635761564883485880365388322188931932213514430629620931723579240539221077486173811459031793801623699064562783993863122263930492651011298705981326736975467274116897013050281171103815007928204045757922792871315856210301639302880556894713119082730403385746028)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [29856974738307892275642698680512004,29856974740725743914876355076435461,29856974740725743896811377153027590,138848365223298938699882212664916669829037145140771,264782353094816179506851424,2535581703125898082766932291340,2169097043636355977206369496872,2139324819506415830054249967433,2476109802223759447385959968600,19148892559431260051878436451004295,25713951437841383812915436540636465396645485751395343420075970,25713779726501789842742735645401262109705087854700371915288515,27599517931312745066437,25713779726501789842742735645401143267461316458193981599363014,579260994643172594512591390549126292340140714912712911075263360971,227304324647140608954871772,59609791968522799936891169013966020271903047422917701093272023247153123311825620977382092280034471935]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1058950359418421310676814631104705968691492367084882792119501908465527509900003544720983160543920063806128239588000490145645679252747269491627258965231971812817249198936658245850124981372377884524001386472562031781680939351419780782231468100424389405171796443396069536704434925884212930805424755204807323504687399340382520254794612801054163383958295371504280036866507298302948778080071292640447253267443863788521732888405812341377192937389097203148784475615162648087019336583122159516054143187779360667257599161774182307654565033878867115798994986492178698372876405740079232133832970925896593484034061064253224714759348174237068080218468106379179587032754056233950481307313673772104988405957534074884667397974206454945126108913818798713636639237174721071064569621710620350855240090807517663963382142424870732558013686712822045769752112821147873672739504433208860017661759752366227655384611447383143896885065257294494395100003204183272664272025525294509251673830436190053466787280448009338260562531824396685665728623578564495983460833807812576799674247213968237973203286128985919888620943292185076812348704689924041050516089656491015655566094886319849391047106242662554902594439831050908445331463699619862752517793990542259327209786492495215526792365265429167239903330662498972897366488811820586977168318661037771766535795955837006414903657785331199758339726595169546418384044846245396899571224794129670274417136380795356887845615025428125267191853133509618218598285904489715104873183805879803465608021672214660470888651525613130761602961605776599985526038767740219137777065038172517167608980213902065592903624612455967521914207966933784155116265633119561743182034228244219485590567709895966905080989350076944255263985035095529951264617603955114647033236175982686576000474023573901711636261831769759707791044720022449647356327576443583963816933861326442009485289968453404006763188864312765194899973545318810696726123050685282293845996343734702463987373970755075686684454555653494993992882864611785894535706003652349987300968827342662917712996443598007009775565685780767760926001869103102892655335226797970636226463350354031100165166920773987459189884954759998451074770172119093256165401972323281358975636414550807229881668159484375755309626475754617830381732267951233265328951880226788486869973271720900193895943800030596211708041041227799994843396859052304730211336135378514411226912822370623844890812029639422887065084302836189663652178304515810326301285563214359160459206736219043247025601000999116324504829571663365555224779764269534041356878499325513117361770273151558288989731975870842594152712837404337163268025335317203347924057843999427478825687624516657467217683939700208136255105422635914806064377349841380044836302084125922088435836368578179165956470696405531239395167646192380825433350948295779783038700529806264181305183775992996940656197)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [261158675301479426166894686,2139417916241204910383535239269,32172851205146780643430,36455072113554222461031,2139382853850228693696611364997,30830530399283615339926741771530379,264785452760323313691013261,2535598631334684303856571986075,338259076897635995036885735162657689871756065539076270,309516888065182547775336624,215207392371276868773228724,25962752096817538832985286270431414,60358917679233536798904,2357289312327723226158059499719,26418872397139224965320,2535530923518675409106363101387,145087627789485804639629519,280502669871783670918164690,170160981390135984272519399351586107603,18499518590963607757288073004036311,275666965007868950862311641,280502669871662724370673882,4017677094368522463,2535562359131760282412054884578,2535562355589372917520654872803,34978846249480337404136,280502669871779272603218167,20771326755330859672213338763178238,170161143778111425037234726665425989888,228496425667041535820869889,303467832270960257594700034,212789540732175166659113222,79762767029255504627144702654845006087,2535446288084824789132768063753,2535581703124853234444210417930,1263279695933832558277571339812298038325516,2337507665930563710554114765070,2169100668348319982772458303760,2535603467923532602876460806450,2535603465709184582951714304307,18824334375979671852001867363266883,2535552680641041085547726909831,377178500525762022590638109470228475179201717403365774,22068054023492532535399601993429391,4995895101861214387916819402228087375981162896,102823276945,2139382853850228645317562872212,2139420330550853104701094506901,374185345529385594128409131759915490074470285570191806,2297892380175406884190528745919,4522093454558212575,10169815011173316321599761430622977307512910327,18580747279093632193194613430563326,288961460863798414431728127]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 60505936125843271126633291576962892614217876919964753967404557631803276366603038714530090256079003635662095810584510975843714834402850975455074150607168182878453061904984521622666805773667943772839678412251504559742197838088371078754978996267619532692560122043711619592121830121254173894216245851540881140898904154348883365617737047262768798943183969471630295332127176565019424566356238911586483926324090926351353754224325805585769319919466560655478577141544658271690857824610494249498363385941122649832375542164278719748713234522590810141704134423983262123473247978849527244318414090028850194326687564433725094746389378626046500728138152117684965497323511117525582931404720822240990094929037614103496080853705753303044718724615224567675521151293691310768561463410636183988417917314914618406052013560744908076958692717183605324991479126677737687061109215194934267372686456763949109106390132017189117315296818892758583472121108323568857581632734411766770472967037929345373332395218131684451492867454174337629184252753799156885172315335406773377428605988083331881488017073430142555092739276004528132728318405846643016785836711223060109344933881630130625197275803406398372399076730958981916947192641269549572733677452212357709729071198392594764592486497147776821391351993383619980565977747527903091859708374723086862959781939786446302300469924231398336030287763544515121075904337032000241585979747244287408687153656867410774134057055133146008373224688458007051854280186068746662060276726304956007407108603844440043805694035627639506042200939212540076565893575395391923077384084042720109638197066216678054831863232687226492737071242348822397313466845763475537011720246201608211110451650166674377862348358927404879513126458038779068346265826492268210896653063047067206766822856216434637476251970145281321917638347121404648095892481740094318553144501819639182934216513427696734710613736536274690959346000978563061282549201723353288923896079276946898588646972712776636489638761035596345906951882920915389178660831376669093115090683048300064678781759297077655556876243810748461464431097210460939274926084927296729334006788531867287358487555577337658482500025359677899620154271315607656860250351200547175216511871613347042929236949093517393351802935437410586824054232040125555431463249005767351945425429558635064006966032825870301860047247362232869919175801985348130129716950050391712624047596232728406151651091942785330125320604852379864531874060187140295752437602489940943586184619607067985846425479478698357687020006582724861057787828223078301245129017963057180553273825731504882767926207249917517331098078207112646984868630241682707897938459981885309011591456032428225038666314312844709421995509918445433045643928020374805598449028984173125144675983860170022508154498517507409139526739926183814473337384182310788246324266868222145541240791438971314027990874402102121170508691718397114068572642189831546204697821545315020677814962253943799270915674912369163981380532918268217663949221341352163950736286881664938975902209188233069603365803315707704733938714892535774988)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2535581701944874050501709935154,28189813739472159453774,1393950783855292709808898192336341848437330,1822459324346490755171776901717,170160494612304286820103011941371359832,280502669871675918778643034,280504440939380705986359908,20771623975804474702173866771034726,1723420494426201489292322812519,261138603514386617817903722,267204781165896977573393003,20852674390893157138916559892198019,34979134409485865890437,295005056547932844850819724,494469403285436675290182285,2297868198706760920693974774414,2258183990601695342114439967379,138252693690434865391514238755942183586,269622632805064658438304419,154208947208020642010288139588409504436,1852151747859946519009654878922,280496765616474048134165195,154208946415648339315236762591897596623,4209092854719988327434386944720,2436553755899961236700545102580,2436553755899961236700544643830,2486081022679034797191039988471,2169064399097487403710185091835,145081724651185455393157907,128617853604070995202225486898745538394954615993108,276876482348299440700797719,2297893588805646221700731777817,2297893584083135650013570675484,145081724615156658374193958,275651616758278506076975948,280501487694631985505645395,36454693894750285280087,154209028060273435712885059613958747005,3405103962298135434,4995895101861214387922864031398224712962388890,2297892378699090875561968415644,2297893589101226498826147476412,2169122429012568559368400679876,2297868195459431349392733844444,609845158415829450094348230775359993525239,18012899311109460241197327446750203,261137422490367559620899836,30992789678531418158304714381046781,1208809258080914822818541679784918526768127]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4835736173852336204347657213629411104942220066817979008834012172121243297923697361935639048382196136898715374126621909641965025230421586757373902823773559541827875150294944709431516294500542935839307056288381960828330304815077785350925587271501183301207424528354342661849792516331661874711160393331846885063177651004683843916168075575912689643932462626286346431235416765168978361535373146642021060294234545543022062000683107880039005223034169213251545655756283726979643694207942779614343315424053347296974500466145887793957253761144037726615886985638774290181889972313323108920155928953168806253533912500857106309748902552371547792353467897751543156048007068046590614341487001243813772890958040043439001563013430933719903498749266048209609790840016089328813245871301116188697518857280682899364534687148242236376130020795115032535032983256358692336684733406801739178875630679942599939768992457972106074026000726742236986075277498263876718149364091390133602568959705983542775957733085290492385531495313443835022380701673982835451635979645550495972279132538660336298552897521864257048344508246066297989157601410580509228118744778857541153867991671341133483373239535876388539576177872895550422508598647941111006384449960413786400654147870100099130054696966226328342064349023758603626250686629065200413441323792555718170740448048643868551506370047674372193262551088823673206207796983341001492976145124791438221378238098350366683646676261525082243725680689855860970419219580628085349480491328487353116490882436290868824969322104026441980377484212710646064383502189352922311865370356972837256547637733267588582332957672777395009656753584017230035316459007467289477188489804688930234649870180597527947029361687457844380323297040896205259359150750901580813971062480817533921265136567954231157814340157953477889036920017401804222646905068599723395905022204730890457055393502158476834584766679228608273835440047534496376614092884695186696624522005880398296562604000150407255628407325938175295546530131497371726706304298878323118864392419484404698706105527915065880720543026570128804535566083308593876826750856647880886794332192542879225553592154578242122620992883469212915715620268076556699316696338426790320688229019819751867963829942521371725133711696122308547449930420718478796773684078086904980453015726246060350235621423020096036375675637813535896523915735047831703780217210818262796781648254610190962367133224102872574449579316952246559886955037126937488109246268617121732170201458351469348666041139238835474250782372287341566657685605543970762396028000464343179723787364493120146657518071039804623488584529462077193281311499612242256452936609213918560238493872416387114095045106196260298634452544362883016989345553801216695904989620805131042834482620171070543024672003902268435989580004277859574561304646942954252753961581819857062408359349265755635473918609535595210689353987634634455337120666989761964092826159543851131971114877746507358583613729312823120355658819545125084631287727797209918123278225673054645233923470689901852546428139277571583983702709459986747492085966475786474510490982944395692508490164238097)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [30830530399284353119650682955805697,1584628539954112118428080550914,226090084742046887447376902,2535513995013696432335760405514,2139353838153521380006434714636,20770891033078027771451217602688014,2535565985909219060311164597266,2179000561885036072677336298518,2198811229290952896979734901804,20852169217041432381647216192533551,30992789678532008598223667851113520,170825595298883461491772286302579274808,30830530401702795198805495066276921,1862084287706580615540539012186,124962361220259551393463485839036003419,19392281474675079844751019187909724,2337458098201017963896796099728,158196955396977710896467572760920732824,170160007794812565093314950853181715614,280497946928703688320234664,280496765616326706864075945,60360034580741781599406,44215420380798885384160616079280385384064309507257,34240327649302544135360,2297893584083135735797489349827,17931720104314854900554550446142662,18824344231137345540262684980950216,2297839181240643418157439268041,222465964911566636352156874,25975033382776058164427,2258232354718245855154334872780,4450095237373801681,2535562353081318285018697315539,1053637457973407659361962661452889887791287199858930900,1053637457973407657367958309463483722241763039498187989,298640837170960157395137750,2446465736774700727990983767256,152342364163507415249859802,20771485273313171468969200352769245,1753068183255887950663216018670,263572984445239798059906312,33832317117095778331386185794794761,20771633884159165142953989901071626,37043854606663710291211,264782796248966718487934221,275657225126870485916988688,20771485312007357057997928320939282,1822355340195955721191293728080,1188557845375692178904192922969,2535581703125898069555076019551,1241472377783369015316158082738214755317096,1393950783855055015648473246973828361631116,11419244812035365125890659283752766417679463832,46407672836795239761466143328354809913548208321976,3089870229954038189230318493873986422604252733306860451278,10223522998086260361775671677859290,40926015808078712825035895708254657462681523697130,122299199135210349814301116181425042935,47812096122671371338683985343792202820013088424594911938786815]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 551921140416021000298370873800912734378339134714799120508827950295868673674364874221482727647738208758909872732663253228911031977293810709387411574466903155001230918506209651334548602843950651373505794978002116218535462000775701320845963533650941556549089025739852594131035235466589560380978823559973929364626717553447657774117202221812136838652648847443392063358879249798974595622018721349629322077958938417526120986444747784623080273407430855144616845171992315665119760257999849445438323591060735202931433556666877155264298958529209136437782778729095708367644842920713198505348154240014531353271325469584249172240934023086339524486866887707132154564031973377079710473649916499795442235425467119224481218788884564486862379922695725084783483656701799705434618202218578223645559648014769554201686004862233898613237237522341027508096462568476439154554330464371513144120557070683981464051491982978854308441483205469992290971678156924149492946612234336533637477458794189134613689613137929760693594491458548838408740000537379354416893796194974511039918897888155751107024311728303249789114829100337575836401486030478597571460663146498636368025800104246432869946789421070508588663246915493409699960991853480064977388185886402021030906277880450526537299043458297320066106057814944070966045192491813143444221352030350526769083158941585290889327918402583543486657295406003749085374769667242676771663494021276932991297903455252037189570489065154000820338612333333021868013624212062628717471540568684938312384097788312489288804864368714136798789810742618007611148508480298408556595950224976325847479896170171812825288632556250699651846966560021646722538412643820988867592625353654586291165264046283004444791993467052486307357206423397238242977239214383202955598927148105226764273918151505718585160126233212633957375671646343497591395944265739148563651482837040980183521922482698161020473673292962815514437465579581505913304577837283819325894801746357877582321411348495518133327852321081677846232027031052600105849243124297610157732373084181975434855644052310408390979848561289274812307773461467907830149800207588909701915949664560353884617419502279214999516422331575984295467140537039751379926377760766438139433613671753720430840742018930617868502460473303124046533491077536162316643230035603387544828702179690795335076931445573035513079363698494176122753392067906454843047680409521703325757076070052948906121897646226375874211699970702122902507426708912533198300466714194473660156181327513456065850237783288835461554608238960439892375019776390842352882636357866658630832202168114776029417888918932415205914450307735119526144431571204895810694044871984590919550563814669864029868516162001404605226811906710166033671257444733159617973219155126468518974143531749540700378874031983881591198415026617777343953230181874401670759427161888206676584097416100281530638748157722527142396191302411257026897441058639902363702965826124058630683042533931354602576222106661323553357301887345399118846315649249785418700315731116170722806462929266250775003087916105879946573659828018682999517211551970409685216981)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [309520136547816114467911184,3405103981625488914,280496765616348700855252523,65289668645218172986209843,212787473507756657965807158,2535603465709184582953863755346,36455180180157561058899,1881862310573683023905181677140,20770930647161056799879397255165563,1366698278433358437849443164694081499018880,145085266390014411487590060,25975177502362180269790,478753072482536918619666143,182568607661963248361027296,2139353836088494854465542436586,145085266426043208506554093,609845158578138244525133009377933968783099,280497946928523364654659327,25975033387174104676096,1247958420835731862951499347714,309510983990036713106585355,309520136421651539803485966,2198811229290772634247384282895,2258138042860251802144152499998,1861997230288930114176432748332,5397390188520712218019978513422467549588862765,2060145019928362577567303612211,1053637458062763088650307728128038162061720668462102339,1366657736979486997915319598578742948509508,4995895101861214358197795683565817385934108544,1188530040081841020442942125953,15416473554253122071282240843429762,20771554655995912864747060287977358,124297747212375321557896672179949287317,17850679632647386924436831870007190,2258271045068335095680741619608,2436553755899961311483442706349,64311067937661589615320340106901723504459716474820,2746522377822784563116377805227908735861467727568218339327]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 145828254006910236029637851766819590400382136651206310599677545866692730457068551324560917761904646179427090563513860635155510938097835732197195603441574685841399897186974435912015428920338573259886029891417044934620163137209235797338671466283860609217419474176892852058583337542661559459321277836190359953033008747354805701001430364869564202200304184749642819408859328154155231405072618746100437716874544190877860986672986591852509181991631949041956607774563303680495202630573873289709689858430864266705097916077976185137912773422785478596509660284361406179851676435548468304784407161353735012937053630724591934667525856745552847137691806925106235984187154227139000533014816294497514071890287000351144964140939581622728188396300488101464802221743610454043650647036209461703791543851987950641962779168174451802616591879577452913333153598181312670124769008616293394712838368152040654697574225809201767943652137987320173995677764218167889200042192351319857897745191346748600574535729153081780510137649715207860184547158470375535845771822657236249967485616346528524032080136796278158498995959220411654740894379252838819654194049496976031013270061440936532582403197463964018072597230775963815600462556135958803705508016390345136768340504947792175911660434195843270178107614343356796523256817081882651144464342119071362670762699976735714660314309686441563700504238531691073184746754482323721917435648404237734609500804421242744580891598173556515276786117752483049931026246207099041969750490750869480450548341685959806330118402689446791856642716742985137913527118130983824999755976137626004635614787756402062225536277542907100648428828403151562941578348201962739500490651072103866726923762477030834831791672518486418836176373662756675873738821923519727270635635532614825766274943997256656437939504658814114535042440619141326464683710839046377821733025770766501042074364432765228364744309379569500615334711635826925351408145130305134718674713180736654852271115122693259930112310594273361454858410960409132846746180268899109767195362145468655309595699637233244467024251519556915324888435912648252609455679923465499192083241675854347280379431520870173478638749385396521040085714420829966607275232860968767316100896613848960604541059110136818598546953023020876240881223062008902946255169916783816104637990861836512089965066663025727644783354858150418129679159961134510600206044776700334005965586443145216842721778933748671018690650880988683799295641484515653591461351731204946118096194619048636051337164292061471133243811374688398113538776241849990173579956211601681775714234545317553612284798277940508911304570183348416653293183274617346432985095362196838110475450418691544402830391504413934131383232980539535607842437040132380132015143277126612990627547005962633525664868264988044506049196551641420361769862041804661426374726322404012435363560049309161435479972688749890319684888621994065750585606487120470944383824990140365367692803682189059865533050841524416808460716913067302811280015597414497178851183608473725922574915549)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [170161143649411605002785029671404353585,4995895101861214358197792289292837035199150135,276869987977466392628115520,1393960089262559605286019512403570612156495,151549517581503632224796103845151127639,212789540822247164038559834,2198807602513493881568396982363,2535552680640932999158280632431,609845158415799725022606125387682230286455,23041728506160582814375937237727352,18824215524059180173303751910111413,1822441188097761244452267768023,362212724116370838752118239114565879081836689353849048,116982287072823180995541943036831873256,2535562359131760332989589829866,251475167031865695418202347,32174977073498911684852,280502965019552500897036542,2535513995015119591814684489987,2535513995014813347040560167178,2535523668783166127002182695181,2535513996786313267665999509775,309510985719445365276162323,28190029943040598751516,30830530401702795198803287720507677,20771326787964772495437494045391135,2535513995013696427938250766627,2535530922042935777653261351214,374188634577091945945527517420039789805730473244342587,3405103981626669372,20771009894671696912401886962530628,2535528505667252458183244593484,2535523668783166131416336447838,44215420380798885384200244671336773811742242486623,526839557593030093946065951198998062146237047479974255,2139353836087486043751501805938,2535530923518963775821957446012,2535523668783165995058103007618,2535581701943721076218397473173,3496039392091609289092491393447,34241084597096160180677,44215420380799550160497028039743721275647164922333,212787473705926036686649826,1600876307764849940503553518583574868183221720795679665528422512754410475185486320,1685180982693641262015156268490660958619712395432132640375730570770943]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 174450071061932941789139423311035364203611343835875871959874465185649062454646213972804539709856059116693663579848404955080664645495156956531922835594675966641129505407069998381758405909467952672674520065399152131220451839497469580609532454021954654135597130274949114144622155972318922919207066550687635400058686844595578060852859118157945598394951646803425918065588172488419046310364258968322066927189304603482251020107127974022508854196497664767950625981942665886226381597425599123104422149757126988574972110313482657403955833523488426579282635013006269023882242157747236723445440425232459209161544038463155329638856397946980379774174342828003049850427317332326456587287027118938913691379114546866966144769062462081971206291609739876316430008393180377246967042948456694685393800231463695947505984788664677297455374492081644296646802334523419987297908333747095405660715937207788608849121247660087687288601088209766877356078776345769707379785789358156657213474701180444605901840039183222055841918624812950473194411527379810363666357060199082037504490198355049893501554671417664492735735400295524199857186932757557983138652579241611224601323562992679528086951473596090206375450266725286481878297007545688657936298142434645528889945790205026748412509908116811008778934486844301109600676326973820558528452886545213814774660382827441411394119424158969813354123644270690456606079370940409340258369863922612705940564886479546987613926339173107010927196839854047003686230606793675421143730567565302548227630079911674624230369858278693404952123968119967984135834153740935763022815315799908371641092834936164164127328141840041105942962734556329344581655382424707559174098509825021493415150945792924446033638014029762083831902177321795887267215255192185973782692838085395873579028110458747971101026029774974490572082363919312907467634974002181075558899851440291164026230581291339109931400053709527915725462462439673850175648610688387347188884997284622700214504574669925337563131938031795072658375911818893554940991246776411172050980188089609089484716109234722536916680878059371858351307369166105091918010244323443941356778360061544729901012833128487563641750784682965592041220640646795293285559911701986706847383523990891215078699033425950533801498735012792417767273935667187719030695708388829690081265725035828153995126989867699524770456397804133696216517160651458785569121746637568566362855298090610330128505890805740830438651560884947405301140203133011255935592305178638042261165579753730286093787203200055502515789846873471397420504457251679217795035108646113391480154637685946377139441984048968680661269370854170141445506024127650411574621347280715916488262010422935817216645378717921948292415569584040828266900159782045729454909563190074833362002894456841782108100031908195549431094348869693334787835344274726784071734911478525277756349524484244649093869607508662597163513508271424672078485964580842118001032134484438265329173572551693125951981409035552856267669817461561697830035258867798446288398086052886869651125416228422514301413809670)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [261155132914114527248464423,152379788392855878636179293241993402556068674845227,18824215485364109212669879029086793,3065326350576726803438134572371674873683574615239460895321,3763492480381030438515372866139,3351067367061076573,20771663582627454856447592990489184,1101527943714756785911692859659959748904081029230475875,32174868870564991482469,32172851218349510900326,2003667657326799209678870634708671380535913,2535581701945162342461251992182,280502669871647316712372855,280502668574522663099447928,2169132107503738193154838379130,422918978719829325498431434190814756911171456751785190507250170500,44215420380798885384160616079280277297673252616844,2535523668783292317977473465003,280502668574557847471536815,4995851537742231416740056495715144410629126924,2139382854883768964110349515538,30992789678530237440583206598064953,222466998631849079831018300,1654087378380739288419927866190,2436488465933754073991940422482,14118181422278687966806866882476884,8207621690172621702235581067750762138577943384,20770772147305843192993086184373156,2535528502124648722591462472616,5615563553756619390978203952070282623065677764547620092918,170161143619690159743116802439270415351,406488843432798714830736275874703638104477497340982952800580844543]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 7206149307404825121546303509772448217359835849307898007764454152477057683133269786885354630944687161936300393908696689611364196620265786687947556541548443376041453759668843044829464894273424355294549699606001175816290930705713877839235942054100283030512191092336360869628915964000415115912478174661092990812604073366221865535281639309524185901081750344191954048303494897069080956178356024246406949912351120479323704239964259354209050116487463183331034305273934928827807974867434390959833194045744724188761839339640329003598894711210786960511654526975742127262759630326052331971013856649118220410024329911997902713449886654433976676723633085174876364828987728629143135607930004098442030376990812661328460883018038119516201613025946092661634964024161742262925686073508811422359167032905384644037240397947063005930939417511881650351970555163212095721916403884137574362622066767933929680553494789364973610891055426456276177852747692699724913996606624449949049036084088523702404088902722459739841996117983775125361839418610503330205731739048178556425491502773982021586104953053509421160006974136195841993532873423326380222787112547790674553430914699061166283230240482563193481146127516584906004403598733891614703352261504758870864934158554153782560268045972732934240455758149032068157246521091011982780632835032364161637037999061896291763046790000209824372686030839912809971036102387906178766824211633747636962839805984911258576385026048270940789986720792107484023844058298805900836297440042464261394979013042209751116917455781845250814442800589364349827847924479215183352945446246058517151321639475186963686097663177740521616506048579570186196004331110022333650661159234694672169892516845298795028913472527095834731209883304164383836709611162412738087169669344530585280717151303419223673142589551200501877556382818512054989148565198964424772222751035302655630880777574675027075784363915762462529986561183453219315897045256261383226782195445684046706588555833149767475066502512333945604931901230853274921598522632918072323262625319511601346309866397960504995636131649502676224774836764516428306792826672256304693717378956876693668239788271275270376062037406422590525965013531417607761926300091133885744711571138247860031959160249140584501340703168265711648842984587040230387938325673529260234727319131493562541232764902322160150359070480183894985793346910512118576918218527146686284199290618213297236239169346772730988778736911069997120095846959719440666729002648824514331807625159882052037898264576951927354113625092328197150979316767927137990762850806024730873111063710289380789742450636272801406384568292050567849333334005461585678305665082101920809845989953152433244787338085406576433820460423107159659568172005255281206379954825074738667839119767786661538241051498952008804951269584708856509801182098907508340418085146098080685911427376004028994510266086596812860805277257101935731000821271007226821182524230718583994643936134)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [22068053988431322078893378101296144,125626975178548822573772612637974871170,154207973474067284493222021660926557349,144236166980873851218538396358454033575,2357306248506007318821295537363,2436546495259548190415019326706,61021663310484274891235209262747390576335085878534,32322605007723546590475,180151051603037511761018124,36159437799826050956557,170161468286759143526953591742732352783,1852137239420720591059731889424,2159189892855481396365043186961,4413905911119789334,605571391217317092108140496118377252190535264038722827499056905565,374176941002832234496790758947337924831531866454736278,222468326707328422930038167,526827864018770382497329232354888253668554708703493556,3653828580588515602114913697752597416933784322402922249659,1600879931900070291894114084958327564818065479729891426681345943565069675340742143]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 53109657030714586737536930365422487601850870142571896321249431324314049713323101031336405678503892014032963532970256010678956041312415131582018157852697335654567479563974418471129485136166659795433891149322845948557713926222755280289757061759104189143375216373119757037637147683664698168977603960334470627369707481587222425361720256366005214651730227691626581483120340947949445526982191981423628878391582943273376614025489807933154011658649696232005181951493180326964805806194772021238526362155239966790397252651461019384219174428387445423009794888571362132017286908294837537582929437576648471835343868759261142091784673114321273595204027809078882468497130482398555821288643773190730855910303883144949452879217614322996325495856716398884636286065077159211420984294789764176319404238534556736583885407563198778634603408670627488235745038325623821593531586632840111610062215718508614104948437547323153902631685348193109001260313394223921558669258402757622917222734727282488818903692462375260353733086057329427828252378008631547449199305363072151561048821144778050583633743284508533790846479913886925162989084336599430983221775118631759615486003376719974175193869541834556606522140731568500464988928059205289590472708167204703368313805290103003679229229427917627990637400156311742654572375851116949005462864885757179107445334379961519841860382509874388001075712557988559827519397942639727848052670357753729546131035737586314275962050297457044060218263847883684134458355442451166816136923427637554681294284285510978813766494412228448385706215365871010713989017154478840347904140919433247242355030220012045897589975351956636839809943973676791090260886922010496816718521554619505240780338660260367465277202266651577106709441521719329913534574179603111818746936709824346132831592864880730477611923634416720176759959529694637955524486972475729417166744351766525461934091757797029771076977763741334089895999984871671428374428422281685181076183556014472284352403928500026883812484615210509756334133047143423765422147107939798844994549202967896564999452759261089799793244154010216319272267992758082039536525363058302252316060833530488919259256556391396459745793660830165184029092244255223569607634806494146129421316937813581158862834101156918534941309804122325422294474445497488437992520400925789527493175897556710031921988369710647156946501624483381539363696330669621838959868812250774272108706854616020148706960728533203199774072866232554234737778215225886579904791354932043520561171532567139541966560267424395489265972919477355796437299385380006579900294478058748365571104696064378451771930724801333530407766655105089199052172158049169380194335470868154148905314524628590063082897497725651903163401232753935357466193596472686011265332565711814714788902738010445950746448396401183754471687794286498272870671450722777851844092573870923022016872019174101127538829237727990773942437106234851661)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2535603466300201114390092267052,309521907417263582159519278,2139382854588098483033272499895,3969951919078056231367496842574505699902209733,20771386281640804102818834073665267,20771485312007357057997915436039925,18580549284860299429385462982393603,20771673512750926437658230798565125,36159726144552487927571,1263280357870265151950742955930551355064086,2003667656758891745615278674422440425439000,1881897373850283179281707876210,2703772275829688746175302614912,35274372406449513480065,1654053524768315156677711380356,20771346553910187660252892045262732,2268128614394079486478650720191,1743213023516740873710152990673,280490861937724155444346848,31879288795743271534561,64311469307511044183595420338941075679778768666597,280490862370085112834703336,309512609465515735003447274,20771623980641064469211637412970478,9023713921025183517833959966086011654118583617558048653296,79657504304456472675219171420811720028183952244721,164179536538728979562266101030691291122,3969951919078056231367496842700606489468583929,289636123002462452333743567548439662978007370058378239129753468927]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4123945432872816439008038380323193490672862079359788032349961415562152257524373179739439344477964929260190252520939376758645200849923100469728395812472548376432027319326508873172690205811246996819802473364121848589172101831552449689712223906365475014174020224512255046070471216841826676580353345349412398976236911389626133613981995208547087025441406138710037574667979008892753600007826646133951027239721440499861680171553555787751131648805312523072822615724151153482534671074980453001091714221052870765042190387762764554268103105782573746627875569354020800467046514404846780178581290816562205761471636930763980471924784787861251241057137918164925844060449159885142662899503500920056902046988708682838282837891963575512253266780132656743991407641464953782583783059904467537545969336253149885143573721574059013351509805331774989436276074355873114794653041722365198611050747017099984739979716189426432580108854405311636110436019848567406672761161977992486691233122367415883449648153909654639053177592124758568083575510528230168566534782078795022907262545307368547842855179813666919164047643817080259556329431183066960544744212469257816181682473686778723745921552809460047083332013723618041958892864284117548409336738358793320577383964807266987769096519401392487202432747719071451275967122767667909477071021799070441947473493677037653528335387611051215169450735110809765124127154392072505054786253361385222843367253407443186093052964818799978546423823451002489534627897713679713225851522286215202078830871580707742284065943388649874208575372805313398557925585809192936778719977055305177476805607278851068571614853882151756628674000236941700993912286816544792978791319446235033360280832558889696444130059842185530790742093767952146295348835835190090380812211065908943594147663952366489614426098251922720497033664862250385861806549581251355800208915988209217667205453130908595594802081030222508629907705324778028548323391347198043505693219767995321734290089230505277038714241888508456518458670011653717118323664102313764878752814243125870321669859912097936849980005496091783466918645867784687586318122913376624043329274693170355176923243799917923665026906430738796792961834209635335129816259148903443383099164905057195091610287508402121049198978694812358789270409341922794493100879435420353254401384827560341212876748117496513985666497750523416590928231399581754129755999112840296644075091831317479506107569478816225349537494755271764771181610869169461730388516188207693142084350253019683569453308326164661111461970319670498810686282743517111642278443405144471502534529943861698278628430492018742454944406296830602992938851575686932400502824675922872084672561598880378423247182364877578078828276987150877281808279406948340273451594486981435836308199916932507286866660814050451398383585445641735731789082820846398781255087245450374669054736635162386720265925547230499423482910367612723361679570688196015252555917760567344212443535532979842949224062154575713979162063882116193369066177010105624)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [15416453759309870286544940993626118,19960188889166218649798850577743997,23041778044314926180703755565580443,1881893743530527016096313032861,2535581703421045974745703203059,3921864166433573262236674408750,15416493386684441025493285850726707,8276213540443287325741754072940852,484613271371833036055602641911433289515465,3138931044100304127992488096503906110620678239048641528268,67095352623818101601070449117231270295892023318896132493951453,699364949774040416418909394696029428495429994334322912347616952802,128617853604070995202225486898745538394954615996899,2938925466539149701557428361063912132504261932227053024517246163337706,4961011971134077363629135929418122125814857364547359598478642014044656,887026415875548870809262808924320211260529158013212359148165420110221424014097919185822983526169968886271]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 940504474395860620787899542747878024390533816755140372403736982867663550023731959052689353197250072981936953255433558269624126874631425895114665800237501045273143898309244814240837854926029713762626012389014968168500418940984609018755133978242538261306105716099848909047084303113206562225763984449184888073828462394718446584876922456853395963839536585671593798339394655786990925529817894415452556466607664873647269287998734858253326505245362036423199146301079440874124451912425782845609030482849106749751995128384921859229932983394098189038758082256909301472261362619737611898775675456190663238312391729914941869647714461074687529693600740904026716254945086699332803498481824384326763488016548221420320576455070610640434359543700244820088576092713932327582311344152025181871653615115325414691544661279097356211619762221359488057729090321271380258591186872008299514210313450149062242425544868995465160517986192316695108195445218772145743811209836590606856497356645700538805614253430001720093545829415100395407461930281423470795521994124451996151774621671685919427092703836863758503605265694984342840970762407959882283257334165601448245404573909004725471781304326295793716455735201910672465045809785180055088240781849151410054831119117697136230707040231999783977065664439856730845457974652241244116882891731938889289143798840897862700225641948057924520334399064042863491677519530713591744671501835484668394894318440716058562692122970009634334844506402274056247564811474247031172300192057334352755342341430322827374909940518564889152393134628458289099688922226911461431840099948346649266080478592154384635095865201093788875873424816730463868077289735413715839173584390358417282921458128496603692022653479570470485296836519743334442667782461772724641362151986452389176463003710502125308067741173893533542845270660013791008766635995144943683401450479322025155708823660921200822630979776065165583216278670485917056619908474345345936776335571080251169995510045706564749473076307658496940565494549774313279720194147148464260139610385806375655220273065968475106452593048656407590915530399320252829794482897937508332494587573226994760078025151602904161756644683855961239326360573077909916303294013076110831139921212973816815242746499514381155179497674728387675967223205298420753183566956085065986508114428364007017936336901303439160229512768785172444139884180238014869873816037396134561238167885973168240626276575959626743428445899518889754465276918245047930780657256036569203898379153177165257746645468600082645935702132007916884782330154266623929157431931726530264292460626159435781277435152735879342012325686660204834621009814904056126356223788605677328576980540529863835502248109034662692599218979942122812452543116717089314707263292715373029193803927946466277946627363514930048414527097597377550589238439076602987678113273404533157318777860049566364942772195495502903061193359072860064871308)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2139324819506199657273210192475,19148892559428307762150109808837212,261135651602932084383433367,17850630094489647879814261896659739,696981374102704108421774247894175198495516,128617853767408525166269626734974705672793778013014,2297880277043673839437556269915,2535581703419893000453263475548,380172021968125125395106088470499513452859546608583591,694490971429370191517140471431513163170090866373968843,25513084182314856748711200775431897227782795779411785302655964,154209028060335094471460267854102676445,264768922135545932574901219,25976006309829151572966,3441134959682601965,1862077027510600874049428931566,314316883532460822948153904290230436095838873724107813296560915447,314326927066969734415168203747870078466979488731655961666692301822,17525824310935189311815811550954495]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 750058640365411577261587303444037616534560102014163981305803384454541213375048235172865613833453964104946647625965596847542734828827495268590540771550290219264346560671713462817587184214230904394216367595025074974584621524032025755182778959217180185519218853612431155560138077589820108642153017182357650013597850725472615491481510823583268676034613400749030143675537294334166133665311596500940033231292616336488038038523861871258484825492059851347212544129779076337048474351286468111495190558137592976137644904833860977339790621270487743419514833863433389115135597215716532179766063777930062325518758419377862025280272193394931284505913282220551875920877273296763766099179536517692502001776868301979494517760245309450917097620737720267331381285586561561709535779981966984228469453360176162299214472973918420063199839530139204937043206331277980172671079059285204270822381772076112781559254859968363363086611218884741253344622819886641618330364634439898553495491111557317856278038756899722608633219620297408007069862572570454205985903675668179241989982572092769065710336751773180843225745959839868477261306088353583462426304502599862034288232962051087609103815188507022659793347698201236782707513505389922162546530133010671999554519456152674063541658701142603661934392009275572944333282266697384844246384852969332361122979255204227555150600251731097859002008459300056142881761101116056084601629889871240917586215545452293826043990159309685102337806427759196010745087988443142370789738268823524929257633055702090118326393388651794048227572306837769892126488191436000526063912467164905547018167529089451654619658723188957657747392007653769131795233148329296010685241236816917179311816011615957908924826873593483926477580797726330194213306148764352886586416584716410721442897861243215395648205348592877304265103339406457471863569039819653879101485698520968464403818113749908504554002962643692970263291380735692867787345223454467862992590998821648987549948878669794239222880909658688053793211912981799000401423890950942448038872960346827594365514782835663427252321839068329281065414812674079278922570064346096428031579082536942438794284559298383908498394578944420281744171197569036282420626537594158059174802860677599975340044175391433480260406315037105968367688170013932625893671850761280708361160715901206778355119148260256195665588009263022741644316929707652792228725226651340521029058660210921676369105858624025599365242927632334178291117746193814235456649492128205433733126235889011783354855719496327521079539535285230971211590109503760685101697182653547147763802534782492917193292112943405847381569072750707332741626419003746165328826290835668798877743814231424839601234547902379123610895613657761438481261373496718753496920098691531484563753218992901596354691092311810760085905977904378210826466059713993014915332620968866025228841698295518800739400904901065)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [25975177502362180535315,2169132100419125493993984378016,2436541665165809574269789095156,2198842669332445329072797402435,27450917023860897891671,1584727682054373666044980905316,3441165778225153381,244588337076025294150252763025960879463,2060068843581678920363030365552,571756251762630448057144722161458138196014275143910801,8519369279110069803747833161510340914053367196,34388550439121631757725,12982089170181536396394771558188447,29369937032005395727776,1842265155163649341431315187106,59769198393410351580580,210650096249642218975657265364699595857161367815129910654135420328,2703815804982019656899515401641,5040453028139292593688813144950453008270083499,11521527831257072723691870269719985,2208743761315320609622276457908,16957510796485818056986097747510717,1197910915228257328709239792328885819426242,1138007261755949036979135807488909057213900,146895109750281426225659370243745138128,4316031277787008541825772399193519477630604840475111441885,5370343331938185502894327814218335459137697090120546764256,289643957340487415040418028307903322300609508789370869540748248547,57148267113592284353317453138328836664414764399937073325920591150153711340162958772744586041456051706,266418963423953725533794781394744933137379007767234047]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 77831294173436489424505471126007677875879975069898988454435327817182164711209701988793816147477909011930915957535963460683908049999665004523860283657297076782570431055972212087763939680376395666262993172541225213555550275851442250241355315139026468229465563471185270760448469486670174167391644862706015256782014070650903278948022809517489649151335781929633890929769256342828046226016276391978096572338572796028803579061462094776934121601542662680680167241184178956987662054103914878882873161532325138910208152230584178755975799698144166983395909093240725350553439287584336151048418483271988065978738285337364806505860918353980939060997622643250725435438678301374247650368730443775190041347756077417271175432338937386807633467985482307001178601372779441317902189872131423558917829299767236459446800469558603530957599896988692482210479335809906284904687971412360890731336110769923868234548392377379930322934653848560545195437654049358498803015569112379816494773854739166088272298358310395577818476360856576300545178371172732296983383412543983359819947856531371373946825484142696115828364889250065656037380102764184659405544469319082260062850690279396344430513978029283479580749744378735516967487449325856980691711420268651444106484640247350917063041598583193516823345003774370510256404906835193065799902657874521447521406937069808317411066980842120112225136852193772225593776694845862716943756082541823989815804196969020687817669120414603450812145275087788928363868962411180926209640851190701671525691653283661654939223797052349453878368357361749918808965655149915709957073850062891523364740202355215662117882914972338603347832677169410807091830337736870707383461169657421052993229131590099959477326076543134040260657346705718655180238440925957527924081308302866591627999055686839438681929097583638330932489148511264365686060833387087702263360291026345819157004854508888318721437972572133344857016566136012337607974784123695463311622585018490907047786887514400270010892755904400000565996085789779102289138515568524560562469917504098729367745301908537689003478095525117271185507211333525905662697474535898500131557993137439371046109069869345882647805558294870089190814079734055874473302893935278889254326444216573225808975722655611359166258793235777000190948013977217956187775055539055358035153936127259684506341968348371377877672036593761134535545434203267907803189768144769962492970884303770740777434925528957031794771498231592202916048897199617721175723478744172122337059198025185371810815804762860091189437575865429315709539412846014246207388527740959012833888192397538077625375848344685736622199276396834745744633721639941313582753696546906126811569690183083763960741174151318472747270099494620660179393979553268278759192276175873480747867039276975565483494486714892057313619372574261156898654432853295078185796731446928436623090614344743841756904663362802608740300723996263679621992516737344445168066359837784529514557409409074100992)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [287375435758475249043451348786695503123356422303368913,17688360950410404732038243670574804,123631185756612667564517031160054302538,3969951919077488076298496890198581555430147970,481939303577326248804646403131603366943523449843468164,17526121487871389527038796692473747,115806115271088669298088152617781563065114929824012487823123076682967389816736,5370510945349589025493679435973926861624990360567042787321,4197513199833892859,148226771635205474144743844515164997628,1652779213103657047897435857822204996907633101596559960515599956610186163918194687]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1204353190793302578334303980853888251824311537029100288007278117437989101878324229828135045796460014370184912000841274262479450798809891427414035296156535988282682938397816818188768726001604839542942809718585183667698532411512720763479918056380116944533613476062722546713871200772025794675339579167113623548627649501058373901558978560030383614710490720898627414833728256943589487851845690652973274027077684725311243348427090507383899373062454461006264971124220587965059736606171701074656079740919886468592516645986547475734474711051610379620318813093469493841781113495781152934794828762692755764322347831963886027762072602860740832952674848943947419201162576946150035881764744061049149556337559838113008636435027547220530835660824908425343210239523745564951770600643787102937129996518419061089513635497815698504755354183694443220613301298266686414066466561192737690418279556411406134622580043226961253723570082630288631720959791928555755204026548061866505755058529230877798318432596933782137976277009255775445414287690384216122029491263345730562166100144031361379337209786951428966519966991025371213137329590027021296351137973139127068312022547567782205475596711932357383383341716636173070208957650279740400488971675461036661678898158436002691433750513458689375121579189425412307824741728748676918547995453738748501218220488032324937146028472943979506227873765480559268268473851367394351608764298006882724439304863458370714312602276671271883333411586553749014654533586312066467694315427071166586222078558049173804891800266395773324142145091328629900726038282129008600407389722176538259361671013692318239960371695119990053480559152955577261039755238604749240695272102097214066751885545872588512773095969741769049015926854336988785346065746756787236086890414116400368196449996132716522203698196780184070603072673712872795275712672010434160055283459913951712611354622766772928500148943438041678521102436315334393336318052101857330880751754910778011177353959311744019104953239792642039426952433328947830196323849963307560794190654194685982987848283311872498885436185372730792044644492020349592510185356786485857490924624073632362659338821159962012974276998075153098433554058603788515781768689091585051691310977903369841217618435500833761248858800833343721706503545524228218174046449345370493829133973874201292612006943886207579627185231379161856444488629625362326355412148897942321527262053665396834890420876133137752987583767675925655501388341522134716187941061150891858048735766774715397226530985986531846081127154331995940357846356500521325209986731058366122922704346048447922363926616864968170316931842153874098306636036541518275052062608222444227921181248351627550320109191552023571418399167126314022164600913942709640013219868516411191871390526344892945646444211469778605366751056996772881155674337362339225394598274665230918988952879694694393998550562563783102822734583614293680920553)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [170160413482667082321327764167962413400,2535596213187753078406358518106,2198842669332445188317055306077,5709671410667501408052590069709535310758070632,2535581703125898082766932363627,2535581703124853234441525152108,22068054023492532301205824300403053,210649694515137137615256329364431913402065100531459194070046591354,29856964829951874714095803031898491,27599517931306301835645,2436527157022632009709248268670,2139382853850228693696074500479,2139420330550636773595748780417,2139417912698997544337399368066,2535565987089810742618943867271,2535562359131760337401865587095,522732872484069203447724331259633191864734,17688400557238106838472456219150751,43391839340814117531503432589422370811134966095751008389155239,5296711702575974777013998759948788948422203806919048808873,17525190414299597024380994978040236,30992789678532008454115071475304878,1725645590887598708913465663761544658769587314785332583791499116005810,1725645590887598708913465663761544658769587309948301121745276819982785,3464708612676737174838150927816551795548644025551543506816257178716617,1743213025435922833328136800717,2139420334092844139634905336272,280502668394431450804013532,28272465023375222145835754897302107507494754651513719079626210723953363425,14280549670473979084806523451886052,20041160013229276589337020874377703,17525249886196367740996334322436590,122356330726587089437137306993802676855299354128987036990795002838670193514478513753934321,7410097320252326671211509390580956995618541114418707218351386326256343171003905810982885356980735]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 101985045360776920104867847628400372768604368122309201825743798618292045543589402957640199485848856695080636338066065562258295939705652754857854681662442578829780503846498177270631097366251554315282266330754017452721433254198501848765352152626532165556463027973408033888586304825685188962758546785403449826382014140841566793882816273329430171822710850283235523281351128070777064058456756478318661749579031852355838968343823767610511148231684346508032287451510895265751772599660655112133957937816099518243494279550383823791871503842079175161101259250969302864024753006452254347255914165366729807166884221393007441309900813242554875714817575069866186671806881705964268631634466679769599810941307071281750968378768353062063993902784786557966641851307471978757116846298417697404361074657395592444722964020125000525858701576747087380223181697111652774080106748398364113147125628690704136907666470823842818906088776423279542310812484782612330106684224541540406050860512532010890796432855595249987155448275997148994799496032775210308203010158231133884254408697730313342418135357376580080603141207951128003308712660394920196878880240344601513520554195394994805600459850949618097703658522054124066859240681824282867542681327295064409409174488283720851721548527319924929392276950285049594068289248564241232556783491461539720494911170858655269990323918893302326447044462478938364669042363778162504620762005890001328452536576497492075730781953801389914162759829657381698633174078137179278637385070002737393113523627722699903245246705144544592972790124673113417731698065491888836291206048515221658850286737557562065792034295311014830974177333614398683361444981022155143694980354678649273629910951356614792965200413673043713861123839197285252693484362564102626312938901088444622341228765414179497982575981399454035245807103630991009912457984318631122313758606796846057325504118267891531021741290110426635718096913891374825028473323701264401003872597948542973530806659999031927665699743872492742230661207118193412083748231704639034358489508153832170720745287036295836442334744495990325237840439380785876334746179282454363333186159343793812929068556053484799649004420445625320590407814594985131308514901471040047355247610561581637809388578437213298865114448687722441473108739128595570807115372098748960981867545011377910695662897281339796610696635047096659792950916226867545276774489599294901263286905387716018101536768085747210003984096088305506872769802148295610743438952372561283378130074225509401717736740903625689368900892786352866785093410446786600968391261186469636276405139554463884655255163305743455170330805413336020538973616571134146158822674075028356099521154695641966735702134257512128806620964882465827721095951031432488930118873768094266182137833318851397364228732273193906230716949926174488858897260421900315420665883302975506955211645084655227344170341222935923089704362099292358597077381646901913338129796263480856581597982869265349713)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2139310312397661395389395553019,1185428378958052798485876149386495562411640518312119100,5352663460918964825437472198766038661059562301,2268167291459918823783469173584,17858466018935720921942,3969951921072303952485657938500439533703908191,3969951921072303873227271245728068083057412961,2139353836087486048149548321635,3969951921072303873227271983597831031439477611,3114297358734017782617924015397756340349388489022146595749,2060143811003587881624226253739,5296726672736220063281766685871255730129723746411339828177,46407940445736292495299864768067661319290893880315,46407360626361130699098184839392572461891738389501,122301957701354639649198975553345702911]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 56569312710878863859991612469671010647147998307595586340655386763405282167154282760173015422488789178677326745503410551428105237756529794778200342925870270539561346245391217089579706418515072139945784002312046901339557688661630318333153349973034239250303712767248731842157414438191507897840070934328215237415172869284992338503789206589049188538673012075430151459314973608808510903183114471711543286919740987657389329941658434689225427537460877932075587344392932506843688222541258827684190007963009561483197176401045824432696304745059122447927301064262984801229001500751149570601013090919997374901734494474466758995467044742196368174205702612913519448248050440827449510220322910176509129874588601093105120202058185644690136577019297501225351573092014279035933662985387140022102771684254082756542146170086991550329488096771921057219285802041079873288839870661529745087112597460523190872759337203551146659029920808023588659762718797717424867986580364704956546758738649999846153528623057197147361046421306404431090184432125430285716716209352635568101375328856544602273923057989482170606732077735040663122632917577871466126379074689976859616465988775195451017774153684040077534999511514617364043526931144228137018436912951442438843742511977127507511208272855001052845889461846803784636992691553153666400468938988488415711127111145517232393527871512139142649935672799085021615488204891404421959634271810016611720921813786971791963334903739215066333367431356793591072126972538072136087297297704435417480426683021362125452624555548954047344832921547523866562980690316619087113593022866252572465270477259984889875763050223643216321819053471647601296112714170330094141605792855238214188227345962437672025999372124379300854663429733084074115987864552563160520095856294644329423320841491439344162162898762811807778335477039524106924191353075978317257341200883589888579412036538128346369784581861395824508095129343136961134526144099383990400046778988436508186097667923696186024825372974744858421917024292181784332775145108788131684100263468830783439116486144016050029466816436526440693452546854317880207780851217943183887668577143021175076659822687964505040592708746496914381836906709262030226789384118827946681942879009801186665187745463954776946140902417307851171608363870739256305585005989179623790333344648683969233200654228614278429496537950172401244178533111063476124846306948364498544994756711445434356851359217566185008064799779532496078178214996266991500244042068875395734689772497345608940730639703350935939197642743587365584759503199714253473304905850337506565175729971562741474325266979563372766569024520209948969080507670484449945862993737335463125296072261444410068941066052216199775602774707635762676424559614129128325709743501971397690651114551640662110232947169750321552396122117254943098943948482542260871844273683209224209601)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1584744609230682554196286000182,484613271615271468899813330431899624262883,646571252755856296021973207065087210673489519178927342,25714123113266767922596183723696207297676734773643782117379346,14136488680551208868627380375979875782141014411435944370680390377516813596,9931624742269022565250738881284002801848836610984463551773,2831000803789177432739256996849731598525716112219490328180841279038211474474650920,5397264951315782633287698243905093410759101842,280488501042688905905458625,1272132316524024419084230405730929586426094639036747206,1192475705280006138946928413672129566625230,143571552982966875693131358337877429711,280496765616471846157569499,2416739459353456728051210145244,93909330932002411485042761109073085505907611389410,2139353836088494850067495931363,7850346923154394617289473826074433046375026150,6302103605902453800992431480876120722514728492843428728303,143569686605072410503736750260785237488,769305237210904139003020447682672649033595174823120378,29856974740725743896811370441919995,268533912123291314218808593890212630013,24589734168035672731257179015232010892695004156707962534559011338086721488314949684735]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 4346614827626314805437114100877024557081412512252491583335472400434163341804991016234546068570202924862925532930526989714064082685344992484096364986822016010235648256650501778192130647133647906774001604272939894489968692676043455979719433392330567678484404250092400503124205179156008506709393711111953399619925449016542183873843932608035587894473384468585690666067806779199481744938112082437504696388502595031958994542731443007287818872927721856060720550570387109610435700787553096520150123714209427331519356278238366945595586872861860753490395720992606402993753629531241207888181796422170613775535820567213265796708485109241591418516521849924242631993764697458920752759932822280608408828836381903922225640293676507250161640159709364520788120789228015106492738192170754788867931897889589055650592803363074761097187433432504713643018791340608743916161190152472605143288534614975553323826585290708117723688248657916284495404643345098505510868223744822999994719140108361917316956043502653450635577946975354198170559975487596283163582431952915880943035427255607248084661388071590391044704660115377383461518169646511410090102172884125870238959660921679371220907539061320796376739294606372739722794179781066456590122938354292963764071714429925599859948606024947275834323434505207015050822243427511469706509829204625178623057233358559833498499738751201035837531664944241440672664492497176245393940886834920585774147106994358522598097677415019337276228296726674671770984862733910825603196780900234193847894615471318944321880707876671117340946556511434796152974486120518673329386525106242910195827813611408567307531473335249248524322089362159920336226771903337833231124439751145330669675027552906216727473227989198928235313485347317475775182348606898928660585319015359969919247703744267359732009320192733139313169559804061317945211593573608757216018851459546759633171978311445097078670572256348381097890953852270016896403773588386651368718203199316599397569422331653559194067096043084576000241942100408853359999163157262192167801825197086358366781138552927643521499646460351924415435216439968979810582937915434582501326388929100119898465272128952751802601996267170467690627720384342786647481766276646286333320709391927272984399976723760076910657868305912090527126109180271373969023402893888315225775164779347974524999756525872219897202216325404992725327221633174202195441057338438705584790160772890000695961220288038314732584726357244302866826551266690167066721393518597443321593073017135240024084199331793379574477639985836748021989446393496573755703257765766062255157400151459759974155920258924846307067660099866528799898026733661361966506411208015491191444496779433937356406994841510914391102835272513713277708305856864733132775544704191553095258571154261999999854951331725899732420229669454555716744787895228758249409047784180805240418742077033811281223259886843228827416097101733208013)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [484613271615271468899813492574680349134365,22068054023492532301205824300404325,484613271615271468899813492574680349134444,309519250869719848988593801,1277699208170896428847047790233,17710892094937373626010,20771485311998502548767345941958299,2179039255186082156373206847177,2535530922338336007560271384266,23042055361016580382436644197125835,14996791341713554237181227846571238507105373261863623027615329067348909154072730521319,261148048247347959598698276,309510983990036713643462437,1053637458062610638162080782212912788871557417814708016,958294302142870436680843828772296502529887,18823928234918109577607757657853794,36963866364682365062848656986590040928214088546840492829298539,10972979440304441739476696746684342045512814445,280502668358402653785116526,2535581703125898078368885854065,154207972859976473814144139059008393081,20771495230035667701008304808054652,156866672785219255378139800830378659725,214004222350274154463809423,288959394576229796187525008,45803030925190389146489626336529756710960506898716810010677148,264782353094798582489304992,280502668394431450804080546,20771356515466616103215033063853987,59622128894561846775728,163509973107957072800364333908932218803,374185710547917666139886444525761334840524054890532807,18824334279245829895827907175993288,5397390183202826629701738170211665650301259724,45311546608795732939169412390007263163165415034841,20771485314429932144582765125324789,149924512524333142146437110,682484732088449927970640579930590068740655538659119097,421298183973887605194714384023750960693759729242940339870794764287]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1663932097158455056888005410111293472954329370122177952774429018237716023713386182297933258399970578914986066713565388866715911588754648333420281445696802821584037963946925044330259081006231622332337745663523029241348817094675582370932079681939567490071810399901577866281968465794229083240431514020354597150677053997085724749084455426308282655259505979513105376629076901851890779283637824076272050199670156906703464546918069495168718840216912810251693601706144770263443819351554390379137296607743093269912171168710402471979835673121050853705983787664938734090539109326441890690351200546879331251736464607571756067520806969438097484109310813886790148824787344365642531614882318606659102231511246186368100365870218806533002906100177401771802264896250161590726637254339334462030671938876343300167478989996173325650001207862971283209797936315057412172386662257433061473209561746978851282591650704823774795480620045125082950192689385134682255021203575204777716441449451023116521035683500914516139707776516457457604356221333949165078195070184109415283583209469329558803065622231723560509985532799434046726722955241394140790762190820833493946675336387687457304355312593323056042091616582505801047133216308768534975114491299998012148932839551249525011461259567172011617762590069891912589524240835001254081472702232729321115182408528839984474820541373919846390099975707103457887652356723341257283986527769116274604105664728619801530145776464140715541265665344764133027125487180556294963180079404084577805306246024718534445995733423824957590820068972413645627351602992496980526858430049414952657344012587518276769889333045578569244070686331011182501014727357196984223247325218713909075665755988279600886555112793805842017437144871003487642435403731786686602888048471568999935012091198557692376083210693617996591302950174754874820171516775946187317694110417366268716636108280772010383027138998361215691867740993709135924330041667272318534362489691008792568016012255778112595452268424650666914588231784472707834064725459839916711052923050688149566816057176278841424373742753574145436000099141484105493297930016835846725559371971203819222374603772966472464691477658296361579316869317885468179712933810374569425640565887742491765017264132261294889822365789260334524830407010819861937930757838166016724578857447256864484726952498964041633481184663603676059507581980164192446646155960388531541111663909942403310546262790864823743496419906127794614204067578242628965129375665642811802877456558619905262741956766534236481339971399107885612111003518751597295661257577071979820618410588045606445341561573697018111815922067205428828863865820867623197102591450964065450908379692741186997676166897618128576076411519837437957810648378602634209967983309451965066200845006429276451507965941147354605416105098917165072251384312949645186661987127886547159455026868279475443584549950572917533523442523727050538948709337633642399133258481696879682830933518384764571227182790762571553550928152502140)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [376857506144303837969095820283039752830761122519605767473241247777,383158234474901411880468416608417964579522935821422646,12132090001272274260464330553651138359049048179,3040830364242160058771574886951885193670354162105926799550,10883787348545979557589989234375800714422702289,6277664515826137726541580172357558300345676095489547948282,68330241998247850962123721902957525861001144291583,170156437585566607514939896596062294341,27599517931312744288599,675179372864649635079316155389065350599009,41291391206519079743127323796071055225713015902638,32521846137424313897632871418622080763024373961160,45675896118511788497738378294072330332091137118719]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1632315261435234671821532123363271927246949092152884516274615249372407751654045689479935037953929923296330857748187624207306967814738892182241916802680890386236905141592502625072676190353839786773814907315881472583196107186979895749242019759226496573247863840211845657196168272540806757671646999798210047742874786660000608904335715511424112222358246558364996810553007546425346118701249552324900174609613274613041486115170350903940243776218600496165422666834868302324096786766481484669495438202015706467900216384955875827306480750398432739103440594512396962781701419435922962045901006726576753796101820007011458565741597982610444354602728592292622590956579781889997842536874521992416693507551877476969325965847519097746877103747049154202159261553304087938287461300969539318887661312986222141703806011842869438794542488938874280349017892027258575858624062535055107083590148944705462284126239938300582089521524657462012950563404370076932258625156855096599784941980298405658972048336513146298169813178613626765206245116605035171605007353954417654422828995585839890263369789573178955625145225347617070587442308997718887528345599537170654196615277209364916752445339140693595281624334484755905285863691190192208551077222140485396507141360553996593658915383109200242664919567981567283976954370301150068909156162175021356713103747631164220994964671543124835398471925028205316901195349006818681088863794452669626983110901770588957921396676981489096026093319115916538308280960314700225796566097044363324127283951988149374097765060603405187340539972226724736573476969333652577899017591360652000976070454544087513381411512188005201512717798677412749081676142432780262371359220703470440427858232358833126033690275296493804971138803263716371229616234994649712364518042127265438158818777528114420400444568441368971047678117823314375628737181324547195036777438222887400482470588677069730817976472703204565004538333764936581944357174562091755129033164955537465588672387310807737270757494074913366597943664913187447411823269272993458460425126561792789733181882977693973312049821369966410702520748124790517936781750706251526306310068861091848541961163715446594642159223715599803710670115063497012725068246757754960501363200400287432123899997548925333199409227846062899865031523809682995044224998340859576754491252319868513530467871525793347535456846363036302155276728261526708186040188126891535224106115689896926636940733136916579678983198778319615720548593761266832856909636451625952708840945848219378863476830240246794103348663290371592239815914322493892797602534170950657577463510008184938639208058791413182746122007666409921624445433994728619864768738471249149853550846168914548675516098340866591548673251316676550409770675072529412228472481151026524053799773777376098090961397213866365567757062281345445818290929335365393674851841270863357201957653954906412259425721)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [59156893507723567980934244437219070702,27894665860693970932463,18093375251891883880708441935467451,40926015797184359198007268078949106816563332502493,149924512524333139462083574,20771485203194588073258623361045496,5125000354576942876626179608701909798374875709044435440639]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 60938195160123842306433953434207790528588589911598786052753801245843151544318004127878179464355247309805986870087865665442240336922832606230357915978728554143336433476720812019903068037934247077973888558403653255763015102909287146400417717322922418933837344919707767789836775404470714562807255944665363614106465876114037280998246388937125169692744462887733643162655806350723415687479856554041611622149628802290501789358046559118052101063292451639891522404010983103839772734764973584886963395182151277365133174315247658479756075986630438336141385734595232510099166869975363548817541822014739961312256112609945174971652221687520805995383222683256297039847141740082183823433820380588416997338204482697165646508609299855495504777346518053457559890261190333247544804810302887320887623608431558419722372765752944497984429036198061442983594613281448865239940380410992143866096327485931129445266446402646203068760440378330688746492018020029009137246401471933442119874162495942358575182052990862324714674073997947952878734256103878647985364590488276513245755744155047578439521408117157780196662520632377292623739081140191795379249917328505301636077254644424993172592035410358052622298450468777694549447326969627613463654349316848746965642625717644823714174418958995755904345985423871038608831903257349997159570064372260610569458163627549741009120984284676317096835062581700388516416885456844094271238199309089531086175480844173069938179872153460483616192499420591258869230511098617339641034093666150575769508360270482059139654314482315640387011571733844483749275523307710382313123960740340956204544928808206391166982720315622504438910851588507529846620264609045597789228617023547945533043592044238224672864303438640601609682546139512854984088770086860784481985249366778795379230035169314977380246359580661261967901390204948701449057935761311811670116249816803262660927797474124078792772112195142864116564869658695911028833009261738047094415905485633468036579600191739028041674796568037415611089697290825335252724502505268078956873730612602096982787669007050658820483183323970637475270953961685490564017220672081617703520469067188769656327603434604721943799721031127143284079091152264850688421880919258788405424938293398932769927598813650160343918076920729809268423726623048823923835198773342079887449726949923076840924390538869257183531158682767672311718879322674873582845455530066938776113487491124520772191527053113920043758730617208702993098147559507618425895947367863255616772228027141577084688691987408158329175487313235420409948038077159933833517821411137878826884296163212115957413436944556916955195067682631194660128860099710519267222447850390042543172788882137332498288145248712522190321242335966841569799822625865138414160920303847335976435805168145388782853416712751723905307599354804114894093981513134517880802792162412841302140001186309797186579023237)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [99386081290420475926085325864625095701000507085882,2535581689843089362203032966203,2436495720818999309192262210687,20771485311998502548663992654255272,2297877859192034610175716644016,2535581689843089362199274869944,609845158415799725022606179430877758739646,67133235087611640069952647262927836351,658851137138032907073417385021045624526016,2258242021107468541314210747587,481939303265066813369889914354205824895206474580743365,20771009875323570055388682961573101,2535603466300201184758838613286,2535598630596940727462078993703,170161143609783015897947722376153847080,41291391206517085576615092763834936689975416313223,4282227691389251406856045804155337104662189477,646562847694003379205504267171799783906082594205455789,14929438187507056359215326539830707,1192490324840650377037907055258590115288505,5296702720185885841664004245879121536235435644112922203586,43390368025365749144777177716378399148279110368472117188744683,7413160960595819827200287695722512698778435701129627828524793913441325135947488072884423432111911293121975807]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 110326175022847147751516652881682444280305937093730501164952545100911967665084705340174665144166335399443920372876765102988758681491941526192103919012498428182825520442927589962452502305340071919410288272764051224416298853107349806907560012605703942257471519244227099312071386206499271417147130970318732523381790212399207804468263152083186410378234719870735130742191484614470020484178598714984876856365078796484003849041268169869318634808279921266095985793339831847832154916552716141756379655297406439341213531472038818047489755291697822109229513658097720032295365530794265206701239667469168424237214503125303584028241996979048416071520260170927467074011351329358837023613517673914321541774107967321470818643541062360234675131755996167051958483642182546510970523984977962706544580604132856303533997515186459950382284082987951661159554597067165400564922787475147546015122099318112367297888382466629541045236691243576573195594964045675842335671703162160210189433659049307665399111610060870490751057049909873675972935009857072516269537485048496654758445762365415534655375686347411355609909304962329493594201806873660380538430095521747851000722672351512932496783712474698285557986466382567187214710780538219494155089595303987454799751764401246209725159678639532446645959310321863725788230926985680392954743954145731405505599867419524644418423740810281380819337338847702598144655185964573980718514949865055981629828404624260081798870294840993058190034461732966519839839537537326416398673277405558572458243330267060432760843233171951801706143157447102230401011566366411484918195535199441474720718794794492296701022097460095714953437780400939962036147694064861377767699005310552110902731089747785364341706073487706817251399487389394121183179514953936233484369331494815444329879535959300893190921739220277955326228187137170479910942004167512958619320623139921046626710241546909646925156577028638165633155303695646003181482720058887081746248669707976973615523666701664552980054677272247799728678995953301067952362448178056024590181758123005056337341374893460631664148054158255145182557911519807844079871518897218761195516927975557889057194453520096743936375764351351967001661647209320577402158728180555786144741242922965058532439768484125607983481485410504197176067135629997267134807094191542130471242367978116758552236949998555403243255200521358718021061167178938486038432126340141776633905156965453517954284850666154939567862098225746523415380801918208054269317809808012825002610162364736994664785874535107454534126775228708432024698962977599926561794575273064800072472712876614662163949313427243467710498089991320296073611432556209235497148881975476464409101991906753180026615639518915140949348334390664799618724888416023847823049219442400785404629784918117469928984717928227250620234215912302383824185359497459785862329629741882787903190312408289459457795912590338474591344487024983262080488366230793754514055810930668028665601019764)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [484613271371763681187895806851695513949844,18596479965237336626838,2436488464163983535623411357339,268533912093566244542414263503539197596,484614601248915445888719678759896088827553,30133570518936079202461763356550162991410928846183122411443879,170160088934389560043892429938769024686,658851137138032907073417385021045624526511,658845819252414863761332014814661324297904,5040540148401241484604188366025515925667829425,78199214017972355175481038015020533061285719561906,528177390354774493791396165560862331098803,528177391003890843781563193755849489372854,528177391166150120610776557147427499660983,484613271371763681187600568872322979845816,3969951919077488076292451375566718678316865209,3969951919077488165432596684851400875276752570,1240304012665799701538328458391329726811822118011981152553329244755644,9023716914180536771523136447232547846811934465590598817469,83680514539686620333153771921849059997004096329407,84777309839027457383160178739994905208632903980736,47812022544925381352276452071197881472245599035510109755397825,76368501047131935751747013373151517813394513319618,10214824860347236649125563246170836089660757699,18197936260056930890783044036853505524530140868,18064131788865747151933829727217615355494258373,73922288966953267894223423726121228390634953791047932592772806,80026893826134234200128078166364209736101526755016,6032596928124521383069850483616801362328563126940041729738,8475154398005143753184376756631374738253338318,2354179569733429196605818263999386615964657425210581178065,43850045009584430889733727358363717650210846136045,6277652534437276130534772692656776214024439571149255595827,93541502179360989591635805960270147491552322377531,4995851537742231347410577411719654594092193597,658845819252414863764431193919834095343423,11418466154919050812172864274242382707814553508,532827695533396057774288817406313069934214442184333224,164431622071401341149534121,287375435758475249043857244594582277790879168036329441,10421352847450227410345948935993629822272224545022044002294,28381706620301672441735521394791760018007766911578477568666782476261382143]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 11969239486264180990385090101108604240232128043819146934848776679043389944166670483238162613829973187559372988463423275043132728636798136148222816305407139061370105463894989802025013378118900583690849926890818023534277287749762175896814236476245198496912417386905842545997624610780579887917382134862390289338117320076483300561947595796302921153666870777767081900389768091215604501984923165543659822047274478553987780007657580110713023194637508041940671747618706882819254275008211148515225886251944121084675746910869382179732006287569529133281690280849187866788589000160305980549873206697041327379028634526998274338964249062797402644685262173882787126468669444492945450453993077282694946277660941719770633528681075747347905070077657258389059766017825429914045838585493134843751377895864406147434024879678710102753593733726519524511061221317948930227724509926397492933717572319139176103065743717996570908011021118265338798951942893820169136381636521476947178564508136445479811033277728713537335243983190949593076246174388728770565937555265951257522294478989458420751288346101460443190683693166256545275466818730873428163061381760162636120954703039889590914952598290782989263942751316930176396746092517657204572804024071385972835445234693605855007887012747343039692579508684345222614259261603509071558372586614217240655360252645826024348157877075320344409426920961708389667010366523493591437611728507161075526691964856426166123207784169705330552639622502633964159727955388076724673477454873390526530759422347190283841817601064309442214424079827826209907301406059305773892760323326968793607050391707606367927245691635049537649715893941249669824550216890047420361108909799837729984781256733577032503595161399646746839324735830204587432590012143918674314725595505910578936151853573115122919176373557421131086703119180359338635763002784004299933703258062642229371745334208952513470644785711932978560911038790276774790099125805911754234132658893543042191504184864751269487009671546859202806191296930286050265982910543929829057042040564820983862951066387982537624803127745923094197907102555372736173571097707156361481766858618026229819167347461020718540988585169065347106579385959634213940511394169079293998844764942169117244933225123450690090718274637501990622747161011648275623693175358626577287178646821111646027380147907018707398823536765944193518675266638074734888776482695850169263138930649824075915344140520330257799376373753080579545119402817475820668599102054877948372263825523121445441966232229146701832499295293211866329352003931049780157061533220843664809473663792461972906219724430153428765254658955698445762203859624257538049506182163078110871720062287163540177239736605419395084846685246740262554456991208810078292879942714270440623382553641819291015813389849942673439385419261365078918149463770667972572197481875584325086560721374768572786232497131143171331845954928377347306510016423500801185081313782659371572418914453612906281032352721434091719013132461172402426792494829323305804918431222114500290)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [484613271371763706576518646421616752580784,25714074010546254770892867307873189339882785202098747530795395,484613271371833036054421906175527802362245,484613271371763681188928860561814407338378,44597876719198925688496110261859801420938660803899469320149400,43792151576279034877020701404692224272113402151769961190906279,70711576215626845928291946680383918293262768431309282961775045,10421352847450227328670204857837720190025604655643940346313,93907100596151018513036185837717332950864175028682,290398985279091494198406574296307551947994623612574982147105024011837894810077,51625949998170639328572630149657156299794063719438004215077361,87758853209120220450171099815705903024634653006529900133459837703829403720185,343787803049029278585099677100469478523004142135574653268251105808405976340991]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 3452708076104094477089089928976804621619868156799869445108531596174153934252744626142631579082121953393199703294297800456936289108799123511197017598592047189008001632786478130186560828753991756753033155822785694203742042400802482527468981865517817522375940958856199372886450675199358151805437508722253023721832156431442068777655299154115638355603519345719700559181096331624447034754605478360951096142660739417929899448490028726510176000329474321850643210335227824337707644309376685089993221710818453665577163372036852566378546586402952982050994859167430364099816001212984122574286231532360247156931711304510250479068349931916484307093074861877349264048376019397211698827961008237206931548694149743836538665995616440535625188694132526059183440439962807586972496434129178392609248464415934722198384015974723404546918254116397359173333894768081020158604933678338415656120202933102589419413004167283528925235482608274019253754481546996318917809861029321431133460271584770737043441690138441577333603880361384933877575156384673460538731604872175015660840391502514987257175619235910520898400123137010030071579922047331565095206964446048248438643395286738988342325026257928292496370553366241584435694190846586983247214788474291368413371486795235040996249870895442136845672787665707870489974244286765169846964414405517828762687972561041144411369608325474296747563372374805665482911516393775671272378442720461343308811012294517854962108043388555864964373136204674858663043416776452377550466308249226539452719619130619362666225463156973431768421238217622674720073148521467723114212967456419337668037580061803766285333837166773692599942129068040238830497531363370052957161137074857351072096209702339848901299739714734246444000705043433696821597196661630251597041824077293370465766221791647646144609635357845836833751862151630591157878079151116131602862194633917481429259329255208746611147190696603166139669750118223156451395259993851320080375474585551505202565297466180107902880712774071207343521988673150174517934776170127486849070765573584570010583133234697845264955735321974536464278590506679566292335266480641260098979573043060530593997821482040669260821443884887989009854296322351297715072384997264128623898109992107223124636033393563534069135926477917200258861179635581986977941409667752693602430490895049764384517923656056603444953563167419067577630246650048081609566147517785103238971948369753485839867948379008635150657862544404440001741082302581282869962002001268165623302116744722341281486957087974660402314872088828764210054047450438144192731558009491380325139045026176628306382624275162700716019208336855582237683136885161862911935802620821815617387875120512882573574459783839398778147407381494476301508043107715002478690160499170276533065897226293314847595874318873685072507456014955535015438597676)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [528177390354774493791396147546463821618170,388385883214062900492818104221485956943077120523990256307527015423]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 885006106354225979555569101781364499998432342839182573744392655347013795109060839512860251504709345299060624049097747848533559471105010096227110027065880097504163730980294874056158021726954060731831555121928401466430792522246157052920431500657637690138814115163971469016071496774123095961310019183225957759507141923324876935820619900620181916740986471613470132886061267791271676308359343791923009058601846423795136648660164071795825301527119471117805713529894106036751147354853655406860845304002658936089302152732297043757681609738264901591191933147082864073534036948159631788665723324340948952916258401679953879894606589355864386188756400348708191847610368652216965685552642864883912924965424741409248201751508152350406235500101360626715134721444930149585108642194488642001987175419363359958506877067887488670598646700409421400088890956607382863938051894396914081122347914286249849156457487602902115600489997624813310807159322835533716472257958501822505387584203553195825045599759545285127142685493740914055373165719293380681247450469613969020946420092701018825910760797531486844875321273476568735531444481866357340482401701535410967962772328881691036059777723034156529165736375758201907677088721274000608580341816522306019718979960801954975123733606066720996944630880723076908840069532430503773337062658669911211639418208853758983199961132368146294800658530604339146747161295939423445551454479701760288404534626929991475281162144258686484156736786977454824616606798194641755130110797270775202109890408145766194993955071932554809206165030844164191942045628338792851228561668832997559934981445688471188568616711756871062966473907721947017545846192664144919224609481446466754340096626913324774037791237484586607576328714757563970430608195112490145539250111334792630109415998238692543945104729379855309771028732114338057971348498488668545751940668320346480920851518430890144944390793904036868475720736529444210319691055543729817575850396241792046404250712037659731914852347690980835456375864377707185643695630246270116690785104858119265831609712914271851696623246595862506789769581638060127259597441582901890584289997067322235081502047191059272093544692825280244079727624052616610412318562104479941146977691490562804609010863963812323888332346542660269657025802043311638312060834541667417807346004536080404471531126682330788838142793454800987805886741495506515501884347926000813581687846197716816354023500150156160551832403202881259277107057958583290503039184930335461128408215484318506184190852887869549720068267932725976220631781634555964789552703753329281198889811623314733489349043735893616261660640214941396816476753876295783357791260722324219939126358012093432624997196920320467346518522184415585696567960567594384276974601298506688436408899911717908917188360699354411811713067705903543461106703311483180217672592284710847348232451897664700700428)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [59156893477998496238756812359557438650,5444046795933461713165727961625799630662574660370978561262,59156893477998499337953931930837966066,664538952770039925350057239425051715552873272695840020,484613271371842939576064498906222158929176,551996445678876,420064181935389,16529255581923217530142,655552909952910868092218729358853647466271630237621535,25975465877877625740576,550799050595366698983269449109797922084126685221084449,261146278368819962942086434,2178999355025467951698219523364,18824344244429920268466395510889765,80425515045460798798990717865731284266,134828566496803933496883594078007295965283913817389,7850602823470092785915566554610543042777832752,47138468256949758404741762505412706203492128382266,35080009253310583281486140962270751638918009183548,99386081290420475926085325864625185777392980057405,374176941002832229844168255136802093626609404890832191,3138925050115509615587508216293113933091160302990569758016,40926015797184359197997364558634661631583414639943,2535523666420253349375600254285,49016220647272755829078059746796085040559884336067947838823767,484613271371763708995698595339370265566552,1399300249672376960258963452260285606518107,64474779096041808324145033142367149404,89890825463639242478084092854403895189872817986919,25513206781952279165733324635391039502864697611452125855079786,736385645365099842723511483447533302539089792465100168,2436553755899961311488544759197,49418004177259530947154546086041302659973389207622314176536026,70000234167392881525257010310987196598952943075947355434209001887587279970948428165396659251475373567]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 149333260217205000361842826041549141599585141438370793141893150458344546068837975768489708494928190154228138132300798315507233287013578641453689485275177075127483106477565698747901832061342764838941069462479240803938828777670469005717896351182913283295698309927886972580332346297901693929289413499742394769724593691931260038571628663755115819806419567825847460315656399085343207232626982516563057491428835791864617092003999491141512513414750671076392838809529159635387089669038131229104971544238103985249893182655457897489705464256142443837020270191380892713578261356839495730446239559384713486012583469237187460449115693637303793181896995469548352643793534522819971129605123467283478178476231127839702799914472913690666103710983979039877634069123328127736885586012811728739184462226680553635898998755615448509845315142660830321155779657158019021650937519308123322619659344791894310942852460986320742051820196969146411379855356301215136323479989847317505086595735234928390773338180788618830697001746727797909854013686460642684802209884462777630204615332014077119480126904849952874346993088825255953642656250840833773086280452847486890593706638605844295543433195933626895814499278438925852356297054751698022188858188429289456563375449808103502281507401951804170891393605484483528272579179625087528177043001487083907897231226719296603033140781314275541994069916842212875657375676606725680091972069271931461362477406926641484236081618701008127185568573434686524797415485086833508663739424271773587931664054282240967903831167766645280705039063853540852607607879630234144592849960774682266786667996867436519590485955447445500969882320106703015298476744250854724085131354321654997892926239685186698382215162206171024906079791781624650615954297669465796058019337031956188734300483209087502237989997764220943449657391519529635205744441552370720480355168423083924549133752032088792417384533815348932401690840754786981414216481074414519145350623329542745969219193801540479091148450153273708206779660685057013290812547589451809992395678058544821724903837184697319366665423555103995834477091492910989384088641210360602111358372600516353857615090155492728410924101085910612680670838716130635677263917892829755822038598380510366068041524551847986752277714289110560768650008983942630248764873317713880768435035650857626431864648530701299357441287734514712350719125353242104872391080673529307157107394449320399164680169372803510447822499563051192169319642197268261987127760812811914233469306015742937848322111408478940680500531052564002060371028302348049159491871428628811329206258600118146524918144118622609168746848458693106314158832637604751910894024713125645417905874894803786960021615358092688177652219745216700225311311634727162628867942236910259436518269695716073230420846524042099710847156021373735618648380022648188118137950924005343173654248923583578458338889014139152545448651270965636584115025618637389402793195734078434771122302316818414979767364092340772893)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [59156893477998497567066500854721011596,59156893478006962408987044693766561677,64675417420150403116580789655455788172592353107856,68333096624309667553149110011774759698092311961489,64474779096041808324145033142367149970,7850608267987963520930983739491693027186171828,3087139354230628751671230818046452696311836431332584756598771376447487]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 42257184357816300890084557651165441704329336258195390143899254836185906264743600295967492846531897234033563472858912518815053121512117479368580928614292034741297724233450057541741593920151117956014658398574962356051152563869656844388219040968116119754913739720952007078738732694301945229446637673734964281705065591719465940603801416468104813784952521713308951648107117394668136602100401832858198970903278650630335492878690447657858513363741536081852951884138640622485031720343546038263888375323611195105684511431465072174834576604896276185279979203282005278105071672739149486280377877422224736268795129474720525294774201878730827038550786296671386638241304907756426853927620116846202479186289705418113876468395851462252669662576191868467088281688255567200817836565204879515265428456465378774306888774299706267186293391944554349711458564913656593516629882220368895297869390682780453262290874395429472142734314334245850683612595769086537961196723974105192720701889487764078389718579346589477148341257594536500469653464480761195516365233230783126394328836171290070905221496644824236581937218005638837566773329439816735258372484776020078544236511764709833049110674783662584089286515109901839628951901907790930567049315711681574285036633993217858206976742149710940949979556068985327422946659319288819725465369880434796207226391465954308578690023584624831685467133459427154194581972313098050692252557425188147039235141875369796190678709310395716052423817038471229047513862387670150304583591321441762138785503008068224525840750989854065675782486319427529315939519196769588994568395224845529681146891095341089516153476571520767899171956779232580112796390850448224639230038701006658904378704520169384175695527749056166835450957140193191914580171532859944258429491498465096237244187516123063304148685361113224887319061995085576671383491499486782557594964181016975543469917363531200158901803502446674013502665184844763845296887136718808075295642441111893840665931474295908269887987350347026030209104081689549686930967593678282310765916046569325925510855082672360185916307192985741789792594363225059477161835209829011030701022003873473637545790503067252809527809647482951141178248974928983856090425406088385857745654410011040259140447438718916047392826812613309225588788892311584488830899058722090661377617232998460902195899246004500484356475387267330962094026358900812378783634587771791706052220235397303129963807987879334679876041681751078498067597207617510572510410868256266056831007030291126166424493278606209375822346382503991451365054480165893511627251621063389188411765513665072852385066562224615183618504022172910863443805208178028364872394935354159585639592881312463711763956113995491335052426300179513115021280310590094163838177115495983189313388946425069473096098808458456702322772283670691196)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [7221300473388488310390718770438542]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 399 s40 24576 (Replay.Compact.unpack 399 24576 6778257800570840351864046069695675232178145492629486749619828211835290961524523473252002456793969116397170644630863873746996438243578625577467918372685083838991375839990810009180299141884875620389498429920612290975447320999543589605938955748617668436817656238483714957889872759643447081373410966106868886855533494208249796476415670567222839383460100386601237908274595939525891584469164775030736460521762345453793777702488685568307710457627254363207609805683723290603963395270976422426763309001283954305339831784601405216382171594998243060195766637761406774752313561681833775688308633710243059250361517830925059815127340140948727636173500267090984009728523289445994415613946475634130740194184415853177963032854018471214430224143627300065364521217993109511305378250857390889681158582505368154375919819316597051940339951183694164860254515220049686631456587686963613537586658613532288944823172008992905830383650885677195628101849990731228568825214493490243641397250682734849848115492949473819116999239293043281172588087880095000554601617479490997402002836544595542425782483901988129753780806661559482277761202685009471212805061099156655282139811282610086731745004725256707604517836567814755498994287166916091632389030564853147101292576586798674814848171636133657708476087931794972882710447251846414372871930300629042844575615060364328602788251149965299053118428040589343839561728032435182742267197075258010454350025126849906112945050571417331740193667150284918847546362217448628059518913952102681407614366298945195101853583567495535301554900966063455908957814517048119858912086366770634289502739057639235219983757613985180450634927871474531466342027183890008178736877071769321543050882076232615051709990749662346728740539642593703276962312998039067635339489499720176075146088089197797381830995205109352876035466686880417458345585677046613947429124560548438501335340655386324850000096842313685552113100867604587956494357655771201982241030765006598741280143220895230879796525234078118674679080663827543953277413453522896044150501541806218380377871303933847944672122745902186048822052053497961572254681651576714977651226144775686161813783367806410630964415239136194592747168808078344880251898502149099683226464187277)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert001256.Roots f) : Sat f 619121725810067517177102464 := by
  have h := step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))) 24974
  rw [show get s41 24974 = 619121725810067517177102464 by decide +kernel] at h
  exact h
end Packed001256
open Q7.Orbit001256
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed001256.last (assign z) (Cert001256.linkRoots (h.model cut))
  have bit0 : assign z 34 = true := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 38 = true := by
    have eq : assign z 38 = true ↔ Seen z 37 0 := cell (x:=37) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 7 = true := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 3 = true := by
    have eq : assign z 3 = true ↔ Seen z 2 0 := cell (x:=2) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 11 = false := by
    have eq : assign z 11 = true ↔ Seen z 10 0 := cell (x:=10) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 44 = true := by
    have eq : assign z 44 = true ↔ Seen z 43 0 := cell (x:=43) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (619121725810067517177102464 : Nat).testBit i → i=7 ∨ i=15 ∨ i=22 ∨ i=32 ∨ i=57 ∨ i=69 ∨ i=77 ∨ i=89 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (619121725810067517177102464 : Nat) < 2^k := lt_of_lt_of_le (show (619121725810067517177102464 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (619121725810067517177102464 : Nat).testBit i.val → i.val=7 ∨ i.val=15 ∨ i.val=22 ∨ i.val=32 ∨ i.val=57 ∨ i.val=69 ∨ i.val=77 ∨ i.val=89 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
