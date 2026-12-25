import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
def a0 : List Nat := [36243148800,28589718409218,46181904453635,81366276542468,46182978195461,310099059052550,327691245096967,362875617185800,433244361363465,327692318838794,362876690927627,433245435105292,362878838411277,433247582588942,433251877556239,314497105629200,332089291673617,367273663762450,437642407940115,332090902286356,367275274375189,437644018552854,367277421858839,437646166036504,437650461003801,15839236122,46981877788,50203103261,50203168798,107764219547680,239706689671201,239705615667234,389273560977443,415662914048036,389273560191013,521216030314534,415661840044071,380475319685160,521214956310569,415661839257642,521219251540011,521214955524140,107764756484141,244104736247854,138551082061871,389274097913904,420060960624689,389274097127474,525614076891187,420060423491636,384873903132725,525613539758134,420060422705207,525617834987576,525613538971705,129756063174714,420064182243387,415665597812796,552005577576509,420063645110334,420063644323903,552006114447424,552005040443457,552005039657026,23356674115,24430415940,24430481477,57720606791,58794348616,58794414153,257309614444619,195735887450188,257308538605645,486042396954702,477245229666383,538818955087952,477245228093521,486041322688594,538820028829779,486041321115732,538817880821845,468444840104022,538817879248983,261707661021272,195736424386649,490440443531354,477245766602843,543217001664604,477245765029981,490439906136158,543218612277343,490439904563296,543216464269409,472843423551586,543216462696547,208932176760932,204533591281765,270505364787302,270504290521191,490441517404264,486042933497961,552014168559722,486042931925099,490440980009068,552014705430637,490440978436206,552013629591663,62016098419,257313909936247,230924555030648,257312834097273,521231064535162,538823250579579,512433896722556,512433895673981,538824324321406,521229989744767,521229988696192,538822175789185,538822174740610,503629212717187,244119770468484,261711956512901,230925091967110,261711417544839,525629111111816,543221297156233,512434433659018,512434432610443,543222907768972,525628573192333,525628572143758,543220759236751,543220758188176,508027796164753,2297893588805952629207409528986,2297893588805952629211972931739,9634978269912601745896220514407216175240122525,49881743569902033473698,2169118808286200185017733255350,2357306248506169578171998113976,2060182503271364172575288856766,2466253432968172721482796110016,4486064674187808965,547619342684361,442042602000591,336489485734101,3927616117072990422,567349610680539,35974680799,323998613415072910710804704,25385530408289024741601,30108185121534821667042,30108185147923100733667,326421482892980178091446500,25680714342265933467877,30403369055511730393318,30403369086298324701415,30403369086298055971048,31288488529470414786793,31288920875034642354410,31288920883830735376619,31584104822205959606508,31584104822205690613998,41617476053705467728112,41617476053706004599026,3351025610319040756,3927486362622464246,3927547935273619704,3927547935810490618,353021097515452191935172859,26566410312165588340988,33650104160455031427325,33650104151658132017406,33650104160454225039615,355439244338615427193311488,26861594246142497067265,33945288098829449793794,33945288098829180276995,5368418311523930374,409065038942473,400270556762380,409066649784591,409067186655506,33650680691584670011667,31289353326164871090452,33650536567599693697301,33650680682787769553174,33650680691583862575383,33945864629959088378136,31584537260141779816729,33945864616764678279450,33945864629958817812763,5944949441162481950,453053558133025,479441837199652,479442374070567,6089064631386116394,479444521849133,778481616163119,61747630385,440067299527698492910080306,37192960029470452224307,35422018535401155072308,37192905966477272027445,442485446296803133034533174,35422054568596757483832,37488107939041946046777,37488089904852227264826,449738706228748306570940731,36602754271308789977404,452156853015887142856626494,36602790304504392388927,37488234020042450866496,55785224165821783019842,55785224165821781971268,4576211442653270342,4576211442652221768,4540180437751632202,4576209234770596172,442044749484366,3927616117074071888,442049044451666,280504588513333330295165274,38075394909390076318043,2387028893689015838901541572957,2387028900330726487929758716254,4053699316060524895,19311132020761791871055607166669154,4053719109958668644,2297896006953010001630434955626,371673857823084,2297854898456781947083126116717,114094018930,4341995662913507699,115167760756,114632462709,780654866469240,500948818095706527394396294813466606440826,4630230413755814268,371676005306750,371671706636671,3477198974901162369,34480888700924993363350522652004740,106041807237,4665856769654133127,8560118009291302113672,70124486461922560908136842,873013843202443,268409573888073368427499916,229719520333741153487622541,2466271571725965886513528738191,264782796429249274263835025,2535592585820268684136760643987,1480962034665750025339997110860145909502362,4017696909206098331,308311653504102454416347548,22068054025910383940439480696312221,114095853982,251482546378110312668205471,111946928544,94767059361,296220476486251540264096163,2535592585820304712933779673509,3477194576317845927,308312981975993114133729706,4594091680336908715,164844312776090016863052362226432971181,3405130384136409518,2535590162212542693958233362865,1393966071681135048841261553443993367253434,31584104809011551048123,4305850309610443196,33207904783977671004608,552014167577027,3477194574438240709,2198831785457429241946085822918,4522135252916670920,288967511359931377867952586,6377345590172619212,2297893583640287757452250976718,133602343212679440582643708109284053457,111947715026,133602099714832726417626925769450295766,37634799043159018934743,17688380770749217584264499580637659,4594162044787691996,2297893585411445419903467917790,1822466577016091023937175294431,1792741508963406521789499838944,309521022045592442388615649,2297893587477859120108072604131,2268149175135870799064900702692,133602830030124009922587909410726875622,1094468400863780945421155937801550654345710,2822581878899608025295053918704,353934872533978294441132592318209526731249,233961734380473725975683413768701645301,17688400593505881805339077237805558,2505856630793136678133263897079,4017683700299796984,2287956211631825748207247528442,115170382331,3909566521306518012,84046246815436891864746487083987652524477033943551]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 22349792373277036098605796334232530310320346425489836567999898744896650740123942103235057045214034373296103615824294484528534323357931267630995351280171219951905654427798306416844384956299186223865221434170234332453740362475373983954909906483050130854407462141448833913205483334763032544327921516710390079471396358935596758370116615319290086861109912820478021475638893896332864730863198683465676475649457637327191883784412452611729772764797025469955525022568342974532074285935400804915913280000016381248590612601926070575831131121858967160495352050649327789560207269886954583117359244566164066543897053955887857799474508102326023377412204378255994524810540628309751023002686578834407303499475406584685323513083469364985562446682272837444410578839946933419225458822476470303128048435483715127655256250422843492248505728687186274980893509999244617940773906233507985562726916312289470327927672002005385136203977741903548346581013611833739487994055341373915977506030760047837225825356714186906893990789092798238254140565384384042747922177345625959297067533749106155648457895327592057892703887562408546115054966370741606649081295567442516766089070530036002376326033719985306939934453878513529014307866518936292842556867975332946487120394757953542002993610066484060840129566337263784237045027051962020322905181690198149606210407795823000937584112676838026300633988192070836417918777606198544506724271204862763622575791595794250966971172175813752575393165990416277669533294159960590156057310936819413838484372833008265919676429438379873593758432776500675471179719235161657211657809623529844332792164459442881472245443649926493770925800042225326662310773805054025616894645604047010716528650901198162588421805469552363905801273508205801613252442039450194110568655843044397429307193750962157279399104431953945861933225412863469214657742241506610482467950932653180028464986022292525353682451498866084572641468190243473507754566701508473499536103167821078407109626326927143322336683140840731375082272714944382587295235080699956383399454685620219627201321455588483082333017493738790958186836094190101948017075934213695600366116978990245582472166737231521591145134473483542161007238778691717145085410528475637760033917206013528884763059448965991862416005715735947411370874233506099361843404370287840194434354423452417836315485277015158066905670341665286477183684870917951879136717279613410779556354089639209168025742629422642704286117024940698988236110787259750308099793716927059227877586692496629434647336544051953204553300876728588461584241955185712609927356787326631255591896621600803370589462513662080175686327641817082762006299398078115096343200522182488758363398608754246231323661952636879923568128791405025575164322331810528071514075919422856052823232762568974408603981547152016542490213505986847075599205287914571493943417937489793736241713779086641111523822054297827294524363796255095058140034736719571898650257703253930661590100647089949803268402822054269639776122625742142286977792644034192656619440150449377349270941436869060231781491156452577413947348318867017523827797188266669266732222557375905861779406904691327559006258123683288762155932764989066533062785038504922121877478263306790770318237245776603618566438418159327854206262238600846283691109792414496305465806232528898905258993507249283169045184679805552551627356319557928806905501938634801938055441491765156674840985355624512643816702218256353201819974374636682667797662586953979320349644310969062866538779580350094874554726623444330871905882731159652576011800141265103071762947280501465656607405290173655159847266594836948458618261717900611400947079278438817699116904940059130634620681153912343185113152829707406030211179494715067844381651588234959580898972673871490071096845549627621384183703451233865617600831793030796912118590667520301892180499864278555487866865209291578577131258368582273643429875650636564781419175405017842576360435760887273539255616375293542377005760056563495318587348682786804759305499066504961225637308693399524267136163504427681842505577283781090349058)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [116241895944,110874038819,376865543188716688065150202437502136275049816334076533324507779637,8965983141198415801987883427760902011215614534,873039616152136,15054344801933123523148,30108275193527369077325,2297893588805952629215194255959,154209028337650597384787243925669941848,111948501594,85744942047380434174795942172318405432,2297850060539840127940866347834,113558721343,99063206720,84777309800961031719728926661828986851384169108298,73447995760851954154861740909285446006221154980689,16308879761315557936569172119786323,697488877242829928797280034497655727422149034957345632,1990830049136289521016113992545,113021064034,86177518435,133601612917186735668233370831490913133,381803061368633391983725246399266719228438463813815698622238987127,114094805880,843943474904422259786439672499181772477305,10393394190711228978600604706369543475814470526,33650536560989739029375,154208947208012177022162898000879424392,5689308960296255164071682189671958018509962870924865835933,10393394190711228988485988919478854815917937587,133603073409135733428349954578549314485,84045310124232238891718353208019515986890161623991,10170234264308021875920394807469244367568114621,330780165619618516813583646233972483650177676603068303748194538460,10170234264308021875920394807469244367568114658,5640269096411387770399592065765026580737501245194520433648,84045310124222933565521688316047973158946151863286,1990801033883547054194611196919,10928802124232813145282172381500610356607384143415048724448684332472031127014130193407]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 213521614109663025154936840080157723523946180963779984793945161141575986796212487424636291486299995013539785408983600410794057614646906683350123996081393015861632255021611868940504951340726222875541959825138074682123436365295360101360250318325136919961402981229925879600897152582086236396557343092060509730527907787657734587625394984888649380280292981675036112291393323312667808622748178829674237789840554233686079663465107069556395075535297616906904757315093039193111533504845463199891598191071251080722101669571288930537852349547730574857488654137869049932788390448044975932964004899024229552389395661207746810292770589828535182830114043347357397465218339262233068916503610413019589198772667749702734923585238188834011869973849662504261663399134797516604306896184370070299058469048624945070376029986784470545388854932018029019300440699146207920913834706922268035838058122629934318706875452034147688942516058394567321310663935355510903361348462769938836826329577577556169246797291395934426916915094737040283873305869854911873614855760099085185093976301032078081658571886701389398797298022367132268196867352156628933577048231176077604808610017863149113009633186853141767240359063593604262887814063963214420777568207794166061675599582161041940834846610251172761757689337664714850140066897591005879431330719570768801146299883377888723064156135401620873915595810714925058405302451488355157958706333098690044268387359307357908057402971537645987423445166144427962617789681605395141755997583703689400357057656916450984813753936066262202543092443465510434234442476803954198119515240334347732414884943169895650091949549077689771272364570645658854003381033640287185677250128670667584988984703781399015346642585280688896515434889492083271574503643850047657261067202272805236696103372752566237829936300276239613201040111484515863203444033024575412343380763812035160439679378208734189344243214230256597510854126494884988466122822109004078911396449320762628154799192278817962281707716429319155194146561583208132342876577331305877117664602510492190513379411148896030306529747834071602189448474829418685199031915785758520473235974573198518165600372297187961177495295695844939589579401112017251660398333722816979195903279099708649840489630373979154844394058304941902474556755424055927932586044620723331589595003888951133059749983969319426868168368003607449447531863925748798518019948739625001588772456815900082202400288549023598012692353883765291419912673187443020277156047691442018216914443347415507368779227338889149437380945637591008192849210818374541564780133862555529586402391567209440533844357316717279915178474475351902914704795376092956599926094935111601719675805604943755652813786486448200024168691161967696702178909021300179289694603145621534589014821321449893812972034101737641827908768190276637371281977309661514471810948304077151684521780815108217474981018446840868025049385264764289395838304272105)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [601680134195886892706130980922374133425151807024436583,114097165704,272040779574428810958902665,113021457820,107654256029,2476149701350653378426719245726,4017696909204034979,2535573240645701392648641353125,6958333440790440237555640062819326143370761643,252695161276299506387817901,305894244658812746778711511,168167139436061812125861219015487526363,103893210600,4630124862252127722,2139393733149839963348201641453,376860921696916295265803955365088372776476543983522399801340761588,3909566521305732597,2466257053989616840056364078582,2525703575124848489069705795064,18824304647282775979573135098222074,165508683404889987938864171556597962238,162184639839942757090857383485910029823]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 12562492500822449715426177363620518862029273172977617719293431720284622244275475110569474928334292801359740844847879826311465582666803320194218320749503870480762425829580080879468055596266430265948685687416798677017297102213609460059191842425469621595521638164232306683339370991311647330323070580837164286670398050502699639578084085052169304557776878689590028304993041951724483168318294900017034493646913987341103395406801783399381650708392119760633710933565998305673621758231215511890117377045653803008330055926895419488894683477686147687433387712021574519934803778053645831590114017685673513400371000861675433449554644637052852308266035780078873699105641154382909654106371654570744709361844828191114078107838172128759540849304121110412867549979299524504153907660403975718407480329852084655823295734192160126342140492989810504318665058046640900770587846720934095193084386942016238713595651531451562886300260887606585265780652657443790855050024804851255067159530062358589850110874591296255744128853442910142990669806758888086001971604688414024194929487988125956481549523268629167578534735570851676299524599230226686575898698902399302899461179091005345418982210941973325885253841026916010541836163725971611515541185192904954805246819589888918375348530406993561628142517436504649378952005419030203382187966160582407569463241828835313234833688235524363622980132446557161653082052314963358778148381943583080549052025114795799412409492220112926304430215947514864958583535863226362564372579540390742203675801582093004090928646297930848992605446738389587191243482458357877599677414728522073085100195049335092376154594025347895291914373413346818394368082941180969035423518235452380435062249756122643216162563799458006691093132848834136215585001853937155337618449427722398023416911521054687383585238304469797899288141415918103779756515287982587331176502932878995789791710016878912435038564290593503766732030174207526921933876233998502046418715332537521331722815249764277573949005611035994305751336711100949793063050785112324855507715483258504872918770773302124438547383450386182036645913871727761706276951677664868193430682134997214970292161995266499763401500584503202422418903975469880355982414402595679892317388567579254356056169676502472305516538518345779590067445462817917476218838809125352591215400625640582902750325596849564585649393276327562243984480442465614547359349708219855368046759312749188009298734478084699309276488249457292302358638376869029249927535897679808016122844081735144877124538358413618438545384322082232593490566668803627332646674352412309478025332971686598503901948011072920954367823429129078524016130913162446387402145875882400639717731444909598151670024586749068662519284979799287599300069836971020817881962421121678477762922600297783034038963466003715710330255534341501508576958426884585834139161294005150013277329924831825913908667062982002172515864541)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1911598259844638403729912239689,113021523530,6395239026564404812,15054344731553640617549,116242749042,7368016546076431993,2466257059745631569768366741114,18824334366307085874446214998660736,2525703575272458474847198975637,287755044179849541635741336,4594096082683041440,2386999880797222384549843179170,4197858482991666868,280497946748621297888270005,73447282006333849207291379506978174723548340459268,113020540679,86176995080,265991427100934532141815562,2505867515110748608025777313550,268412230975930273119016719,116243076884,94766929685,3496049064678757844438171129622,3621331742275082025,3351067395250231093,2535607094258323722372988278582,154209028258383741421884860053093127992,25290708367403287997427770042308484371326611252314263558202560502074578781,1911605513399592129098072659806,15659763437926481558545287989696355,152213482473004036433966112525468309356,5615665333097579810673635558913225178012437613842031351723,2535581705044791921949191706558,18580826608819051260669910273202115,309519841453954130643523529,5615686311492305087712760024929635036436813555152940341240,4035647513220913146,14853690264304986581043494139675439778774390783]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 304003745139476633409332331435019163617810203240362873872263388464710940727505913315928666536977198239218314490827122529587138054621486263712156454182130396954604070849008667621680181861854349653890540852428311501442600128093087452804348489344700712700643132593549281430194403796591617598607378734649551767782271746801938325077407785540723676386225104393705346320480829378604392948794980313262958118890792674150191996610432615401623118872752859338730404797510641658743622018648854964490362865771182864222128226572181058076755738307742387427935330121228676444184692152306493161593521539522215237084548108737116064556914882238309404620887169884041930425389402587795895867812385029153946301374556561254508889283655668419411562967555253566075865167501060257426728651915885341529532494887454254584450550482170176307804876661546002597233803802154871440356211345473359705052318821032178443621933502119813991951670306809835123537974471184502817916698521672705103799474652165763237781725471493688030359934973702375194835915409236358715101289607619530049390268634176962724541603045205524423966848875363182453192051650069045161446909690010737695569441679862298643051469054319403049172000963581981876656099557324606102651292802525291637434771836208338531424465445316754348734182004242746123982567940830836947566802019109107264241165766019223883468406680382131423483088025930453221239396030174239666158671202533448449913880855712293286377598854133479737672460037451420382744399181344380966817987773507933460923033441453260303674604431171005243953845234967071586497518220661079313295565305668668062987740059578100404753884527044719545389809419310786668445843504366454050892320675494921820415032156718598720457924617170209122499009358068899708107212520039361684248645309069774693602619281361602733736795116674308864020418283971680050617426487177321544698740852625669730713697577313491573803537158256385682403182938976660082097273346715911633534413365670925911632335744968613304267329498150658140974886602313933139792158690100352662436188915416209917933157148720190346972383581783162870179233943782636494649949913421579555760446067806283353556156195217284297783957699522800435172816532275243894672205492401083572003959405750934525137993518334482790620981155915053565954441252037728384431847564646031310914900171853894669367593189154244714153533211785199457077795123375609600484241238396471172913956388648443587106497094984038421984092519629501047637559842024693629193242139220480952700507447770478546248935882964411419956915222874212556467527379689003473596406359472235926509692746746982459924481614589103412984482535335202372407250646127772211925516560676922347680756081999021118948073220588126507538776103716934848162242834803109512758154808677735409366659973286465026844062110577571715881172679922649934223583715495646985383200429817097433313440709431169166519649626554273392385917796052277496038827097748038038643456197772166167339132310543426010226510539245797002684077942468532976957993467920900)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [114095986725,110874826790,2228543557539653198032910161988,3909566512447363162,4090267537976101792898070812806,18256327833180982554855119660488846,2535609509748563515426315704463,2228552013379598682492070467728,276871169469932398631458969,7296029331521411227,91008899229,420062302935198,2357300203434349653864634325153,2387027684763196224272366868642,2179039251496354979897295018149,113022113958,7205957338974001319,2387020428994507071883145648297,2535609513290554576748943251626,61755268994810876144003203411785781987715624343818,4209092854719988327434923940125,86176733470,154209028337650595318607792474071210308,20528215263190991043059651409484101,110873254214,20528215269238129474915125757286729,168165110878133179377579019500530047309,3909566521306519886,11107034388563778191900870941201756224388733271,2198846292567751008456303909215,309521022117658833593440608,2297821045877411490272208755041,295012731384345206474021219,52619813211373701854667663219335446941457107294624,18824215515596848235089192433195426,27098388734992437994665753713252772,4630230415368395174,152877284986326119371625554912179624369,2535609513881066535701312313845,209898452653255262035476124736501877644392330990108972322124249209673949026815]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4135305757032027476570484358171797767613036593064288340247320178370770282098363746116703068526535438775907998663754453837536050253440469271575947299468765359488843177148576516721602920414589176035453340180491860210115466555491345481505662911827662790212331605227524702416262959521537315349540491992449367699808102486804111236397328792860111969983427572698478345352996925665640636036389898154744353429711082147079719634368601102482570484618379003612263610702449432296062600958875370143164340384595909297995728764632694096307028260438346606624854449068808995681264060635385639090936046780196814079901385771274253692402256381759187497485899750843732409546362942533033526712168101496147075244472747890395255564716502542305548281937270295419389752155765933874372410037039934756721249267689703369849460610305197595013899624224589351836795447061378072927797140875811247328975554769726844175752656260607523127089920871056945317236192743656721174257832577684518500059032459132472090868049277555591878556349968704783754473550610491210881895806404697878245277873730459160807262498115644190382844609153166265352036671456032697768254458765233020736481542573892633236179808624976794678317354170273185625535531900912608241115666700347422166425263865629881557808671805184117131772343051127046156894994683376463090781438049003993341716284098265841644076902517661717277461625148740940684854353735633818242468963164616693342825835771609688189140406490111313274807849810519463096541272910775739795638387305262511015668577929518881331522027458985388331158830520257527537923932898043317025381500875257403374503676268899367810613334501140452713679783694840015893674946543741454255020676518306420329981678517575399624369722108607069062499867488270278468531311688715825909371521556384742248340630258918223204902520569463946940068606633182753990016309087017785851057595639574967442724955139164545445104117114144016698576180433891880461789627274092739760887914550724619978125381017772442593165245437975219750818402792170724669538965406684056139888293348360408537850088227308349331429494551238087182211934855793112529518636192185506207083092038274051902529534297401400280920629429717958396625465782183244382137561089732397860898276787480838622082075931217348967459680855006386139214850879992918508169613624140563561246472497161816562026769041707898198850925732288799766081561798186800309044166557186145090543843022109935473057948270027252003565523584423906043362534392120316714934147426131028482551276406250391581855057600728487591170647032751846625620543446882442698847585134854320015118973645923717043043993133203049778885408056477964739072828489335998651254670989467809809967630592202850853473455250821393835179301529930304638254975432135253601962436552580603518476048739514579542785580376270660361639741894639045378008851176253773109220881700199584264748777780013931276062215421265296595710154857569945810602481861547664823951024661156780589611024023102163828)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1252378030660084130047924690936283323931138,10705571969010531196424606109792999240211241518,2525703574386546343166452046383,153543359505896266798851978897342372440,27098230271412231216805506701531737,4053730105610934923,77050190485,62480855853868059805890217213904231066,2505891698054990032833519491762,3477185777001831091,2846395917488855732,2535609509748563515424168221408,2535598631334684396218769939177,309521317193497621741443818,268409131166235392758717166,4558194827937651453,33208120994192310049561,1388520222635203751348614873352581465643806,4486062457981246239,275663572050089252015446817,5754267461196799335009241549258233843535747936,170826001026302486637922090089217989477,256320758936255180925180775,769333741176685567333833934463582015359928985056451441,1225162753683315402727134243387868684688248,2535609509748545494415703972729,20609424108003167591463987463396218,116241963899,2188942772253486040034348702588,1900888535032496929876587675111356699974324526747450417195601669299070,79734283137,566283032220008169602302832807207791500163,512426377747332,525629111016325,4197856283972639622,4161697735453580167,3163441991459481876958622759914046393913552540528189578123,2810389112850193292,170161873994442466179797893304043379599,114096053136,308312391481975981499980690,899402122271636,3163441991459481887848988378466489478809701406013353302935,4305949251963657113,2466271570397674159642733452187,3477198975973399452,164178481843523649295872594431279537055,2387028895017451634786293783456,2466273989577605115771878153122,4341995669355961251,1911606721882599805169040759716,32174977082321046510501,4341929690601626534,37634799049756088703911,20852793185983213562067036737969064,36454621823983316835241,1837688551903468458,233350872999499270508747692,1941288268605760148672509811630,2386999877845869433544270584752,4125660133211773873,280496618637091188211194803,265987294922175630145362868,38223545452491609250743,15496580163169585142713,309521317301597208548678586,268414002115584923433704379,2387028900625261846389479185341,35568673641508608711614,170161387038330474272429762144750541761,165508440015974743823581124602083089350,280497946928765282983091143,20527967600221025729235321494870988,18824354183020596827151089210170319,2297850062753575552757534989265,2297896003263084653559863843795,547619341638613,1611625811265484401656843336525623905754074,82955770843,24015373314535170297297300772625373,479160777565176226953702093323530156645343,15053498017437882457058,111410453475,123318993718694878373944303,1881893743530923385672295717873,301285513894899,22717170333585195676965467746212852,22717170332376269857350838571506677,20203548114410280232868759018707964,180795939665834246753675198585660185598,367276885056511]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4615955379666225160234765258814024120445014549867626065005141530507209804369491966851024227648690931614756810537903341827456608357181479834795926015119302869139009873945843157064932098833431100374348004850122420773614001356496524441160425839830865854001873858581796106928416762755170096571244897776701723886202129041712833821954738472594454413280374221932971825458501003187333179747545491462507405154508675944609209539895028272009919210631056476797581414291327305221131818485577800946623672614661240228986721430068100024669473926481247698425995216328194157502347578301786297985892841311842504522195337441874012868169071607248958993367055240909734397232138879020103648200108802834904060799896341241104768175734109548208377542929019842314371839245201786386287775619983284781231444090176787811739428436060475440878865899445573027040625681621238477198557467921342887040735403410686677119131841307439395574532015501174097060695177535177308123380665636999034342109418261715259018925204549532347329909167134629185535261741622770448100035887095380638902302549544772335708094229898780101570209300251717347959038922551093304320858731165977888943180525185634456441710673667109694704732615194307472561719720413318789542175535225519560709743184448697173221917689361396999344330147111816947979806395364134731363404247184756856089864418263873270983197173689783986626175817974730026915622307668400013780609831391738927564086412207885532473208642869437722072176109152871438688762674479058687244997751973517752675926071639203453378834133407859356996546003840744662835427245351979487475187312799252220856826879100509562267852394286745972461553487798975745088758346226039049307102907573964948409981506307099017665022128993723296034982421288175586088089717979808525236370970450049211903999112699835085753718012493105532278844692705937626651125606632148560011298524368782035261225471168716430759767427958209308881710459093268366597516372158075306605365600901218543502838046344686190891859368074604369778215815811192945203211156070918168619522001600913454859281637514312506859047086490976089524057459672785046981781128752766429277966490760913641942875944292123110428650310818140388180008702656807271368583040344809798832148663618061117770254232781710725138083974256926690356388108438205044906576932705492832797792763408331582561781084665229621320652815906004178789319452544931390407222787143252360576635314979392509896735846787325225238780672484010559271369754168316649908484266054406820813918192537624420832707815305142089599553014561801011458243064303970174368001787946596339034107603938996751446342340843069045822263762655439943660215487670974935181490638712397712440045461108373937238670695248615014921381423982512782701013412035454748679293720834919953013775644129421265962074639697377558014206351271261998086840300012468622628070481406895177245869210942271743469766188410530063956763736090977658699132472308191795631454680406335044397255476424924310076627526776163764309079579080261339383444342698203773909541758155763912351718383678128521207357487112559682179577809866323805594708329287934772513649325133749527517952374760098068869287572015165408025610891790856100716469102801004976842874496)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2505891696283976492164765719553,267204928253599370121387010,543221297060867,530027151367174,2535592585819890379569038269450,437649924201484,2535602257226825638558922710030,180795939665799185543669089709242653712,500948819150510694418300832518710623607827,309518217906306064357268501,301055737168986063921519640,280503998181478780065324058,1393965406418208999880958475570239835151388,4341964877123034141,309521907597407567254330398,631603954388920033909855431492778370276385,20771485330147296397661151242787876,511843170911498202880738763196863418211366,116241767463,286549070163583255576484905,158861569850488930184861432974976097325,3945564532533763118,4522029688794061872,2535607094701117617936524581938,22068054023492532301205824300588083,265991426992848141084924980,2139382857244862179753859488824,17769302419521188667083925724994622,301272628993131,6827584590791974024,127566470176655072047848797941404687563329258944715253073449520886590331886731,196746675852932890249005413443678968974,25151356595260045214190716010339472,3477198971946867857,18824334375979673022966373621570716,2525698731156419771452791725231,745470494383298,261158675986180504375532772,287757110125100595384098036,2297892380175551157742910840053,309521907705489559727775032,2218573535089076424258043747687,1176158769289576379190102701093027735281019,10036549613053152000307881861977860473943694722,17850620249006924757491903201680773,490437490351494,136260880066474500577177455726630510044,1208819225587012219949004648674970114694627,92085308707481677450177143566154282240082207514089,2060180083648783469045294046699,2060180083648819497842313010671,1208829199015801051883664195522099523067380,3397323563184254604721170429687606035335289366407959850322359293844991]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4866361940814686035349259305151833311138458095054968551947515150552441275692375963323783485824501261260397297263840227097535145116896649781440816928213595752578314435792424087276406891612257511689369842476257250026445066504843584235735444253787229799325285502790407381605505920492401392405295103189369838593407752467295077950300129957783690835075283711784718627974067985954461443337656563648363042173061082311592760350078842226656679085708304232041238558441049345631899867389823124822405893043604728079464416899665562636628866099906220621264273850489390941692083644908127414052875148027552635737580550914319237773691805060846173819104160843909567935852234153320208762668941360988822364218442381175813998592060270649195216700694281283639098382079479682585055581341037844970773686966329037461090873795801719729890534369016640570635456842178279146307189461845484677142537853260558426814027808968355585657730582912926818297615233526781242697326467972113358021719350528560883658274288344875448380886869936760913967553041184793720129651000533825692100456740680334134503369348776803688081711400315383822097043906964153455115351867713003870211039728730085264334151413181589679336681439285732680763228151057882721666014579110604047974178319851296384559660916409239678593874452269246961027092518810390647673048754507355575241041709516213819329070256948170791907549085739851853679095157019418653555018280546644252616636726680596849825532285464225698986787276530673239872963625664411828391198216966562165913278302482480835563076119962443655072880680262743519268376085675047927103424277787675532538365195245024927700038464355272540354350498250041866533305663807900885925578041412165760558885411105141304291701464452263862415697257878033174865472271817530070589375374702344774429908285853324114000557900909286122363170876418928258186114311999940692628780941720379688583878814282474932489132788220865147653458717538670706432925530509984998831747054059334321062338623797727581574204722270367352829299100773353149939652013608534857123748241798289328782713552807249820129746416184282187414942819111046627176310042243830636083889687999957958475782452506818294736440050976410069808677927325199841061655843089642109027213204086256571604639045722319291396412165581550538389746673427986272843645786302714476998386264573384525735823618000462124493110317439792598268896201450605823266017961627795320532600394661976782153557699612579581843020519798164221759565528935467393696259792860021781587067257190818858422966661339750846527207029160224728634986807042451318046984882740033925067131835747844720116414872611644125200288778658211547337654333615876210377221039914104175273597371071322207117651962039335025359924295262231764588942668761339215235400902735453280136215494887106801770302381178761351420435070699485663820406215565706526208923053543625301654975656565174626882126213072982667914853326170867468585004107300024220482866535895420763329321984675681368934976354488608207658158188167157869695095929105055622582295206542)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522350535433715787931339,890606029250253,59768405625717261541070,115169795798,59768765940072509021947,332090902191880,20527977556935994590756864205922062,11374605215997980515201507989823323524869398289,2535609509748545476823517929234,437644018458387,16876480204159558216235195013504861,4100197654363700845708936093534,26936109645077966967116631443382111,136924764105629008151792267788193832802,143574068516793991600354333629519994723,4629973128034918246,4629977519638978409,4629946733313400684,4629964325499445103,4629977526081429362,4629977523933945717,4629964329794412406,4630107283754327927,309505967592638138383540188,3441156982128517085,3441156977833549790,20041229397111498062895845806448610,309513052259431098070605795,309513052259448694551617508,309513052259448690256650213,309512757039468324679852006,252682173903670529875288043,4017670506696155116,3981641709677191149,3981659314748137454,30844685631837276970992,3333052994590613489,4630120477893861362,4630089687273316339,3405110588628541428,3765398553984770037,4630226031011700726,3405128185109553143,4629977527157006330,4629977527155171323,4629977527156219902,4629977527156744191]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1775335294272479082640912403670585659289804281936003321359276114209463598168563701459749131536158951561382318466985818047090654838517438698277711543764499220556982909926239747191723930165058927905958145151932171080028177464170793809409957556178491767376251460507985372571315522968500806607012310031263883125440256634124398334021589948813902264019620678452645345972032174726149493259647887069715130121967693893347619058411913344209566403076116099201391082577354435230996727011316480075402940698643883646107153116851354653194272279305205428912173256730755572558673192457410600463359789586185742130260777940278667544189823395353705331829320679419716186801974823684008321502261794156563475622788964197916086681153747508373018033027048974348463300986089855307983542679226795604443444159604390612962423058347342141218758060515747176679819074192210880395294262616938561335866036458615819628099929308686591223567271453785921070311233574709864038853889241816701216668406420200918697185050001159686210072660738101774586630022457542308691238218727895811086990937256842931321437896909701643615873599483748593027144994638235976706047417320615220535629206212341667640789645861576797328169426181190748489164849730596138217491119037233749781713577927008646376375030281807543445597517742029606675873974037976280020447665413333638070999884107554236824701140691006097241775077019325097330600117139993771094120645470996907489141970246000696182323022563335840123863230078163471822232173443324217759197431545668967497727408750111748777856466949591618246781851665973273403616415725879252675132636935764564443196183693438472882667290235362714912263294207996497083373726490490250362928848414473074767269889815723562161563946144031545949190159815646125602147163116879226583895172759342513232195361318088910964587515467224393188681216679454441849458680259515941972706255074899778637303793365061337272234206846565020949444816921617790343039051075194620184405411572203134712555580999424250671842322227429418671469008517891943343663396052944161018766215996451268521117913360484398977857771192637955706540529449239622850305899017734916904774148134501335868350740892687478334840618431119374465033489187750059817095281247829238935979927349298461526856077683507295319199758132035606471296979309680229250767670700678503575614849487477908100160990898202536268382410934520127296928590075384486318350049065167288746979812589372534144516077209885856409841219127037346494549162747783566585391452033282435539888978554145933472322587061132334346562633609212694396004567405344843269507090809209530597591923667424480965662321445732869120689526741915346984748179204975565912394869678680735332617501876476986639347909444534264969687748394278000695177017280593807627614086339649856270908461931620337563832724344880702202209190509787170710333651345178997540797728317917864848622844672611136482482712568801437298441179662182955675093756467229718578118598311840372177332979988407326791845768946593106870770731002757978528376128587218527734338065)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3333017807532859392,4017564950893371393,3441082206209908738,4629973128035966981,4629973125888483336,4629973121592467467,25680444102081852186638,267204781075763407004540945,268409573888082164520525842,268409573888082166668009491,268405146561409287078223892,214005254827404767355510808,214005551038265018327277595,228514431760966088202821662,214005549975309946708336674,25680444102081851727909,25680444102068966826024,25680443983321711026219,35274300348855474429998,268409573779986977370611759,3981454775249936434,4017696907860123699,3981663689977634869,3981663682459213879,3981650488319680569,3981522959197937722,3981650495838101564,3981650495835873342,3981663689975406656,4522025277055705153,4522095662174445634,4522095662174511171,4522093462882852932,4630252431102320709,4522157244489343046,4522157235899408455,4522139652303298632,4522104459341275209,4522152837315960906,4522135253719851083,262368487501494530526191694,252682173903670529877123155,4450082049675436116,4522157248784310357,4305878887782883414,4305931679373402199,543222907674712,4305900887143358553,309517775130387494726541402,309517775202462680950513755,309517479982482315373715548,309517775202462693835415645,3405132552821678175,3405132568928985185,3441161366483705955,3441161366484820068,3945564532533829733,3369033377931731047,3441161349840707689,309521317409670403855229034,309521907741522755330187371,309521907741557948292210796,3909597292329705582,4017683691439857776,4017683691440447602,4017683691438284915,4107755703583055989,3873533306106814583,4017683678553383033,3909597298772156539,3873427740104073341,3873427767484686463,3909597298770583681,3909597292328132739,3909597298772942981,4017683683385221255,4017683683386794121,269622632751021462909853836,3927547935001059469,3927547935001125006,3927616088884125840,3927479731994140818,252682173903666130755035287,479441564639384,301285514158234,3909388378676404381,2900458903957938336,3909335602118271138,2416739454630982141209595355302,2900529274312990889,2900529283439796396,2900458905568813231,3909388385118855345,280504588513333295662768307,3332927624225497270,2720464454055370937,3909456569066856634,3927616082441674940,3909531328072917182,3332995816763433151,3909592900724072641,261155133526670053709979842,3332804472480735429,3909592894281621703,3873427767484489929,223660869926533203548217550,214005551038159458767773905,214005551038265011884040404,222465965343991384744141013,261155133526670056931205334,261155133346521670568648919,261151591571659518334738648,265991427100947728428835033,227301668694507496554766554,261155133526665655663468763,3188794843963334878,3765255600024854753,3765255598414242019,3765220414042153190,3765220415652765928,3765255604856692971,3188794837520883950,301276923961584,2540322667446673650,3116801011936141556,2900458905031680247,2900379739120738554,2900529273775857917,2900384138240991488,3765180831623553283,3765398545663271173,3188689284404617480,3765398553447899401,251482546053851139497533706,212794558642941571084329227,251482546378114711788462348,251480184870609704674926861,251482546378114710714720526,2900529283439534353,2900529272702116116,2900529274312728855,2900458905568551194,2900384137167249693,3765398552374157598,3188933382428434720,3188933395313336610,3188933375985983780,3188928997266825510,3188928984381923624,3116801040121864489,3765319387536957738,3765323786657210667,3765363369075810604,3405075398886564141,3116801040122257710,25385260165905920205104,3405049010607497521,25385260165905919811891,31288362384674609996085,409066377290038,393639928439096,230930511702116338045526332,230932283436360483549978943,230932283436360486235119938,36454892057533815169349,230932283436224144108134728,31583546320850542109003,31583546149320285528398,31583546320850541912400,22286062876997500838229,33798290661958259876184,33798020300830587265373,25680876447639637631328,2684437855522791778,33798290661943764361573,252679812396165522761752938,35274300348851716333933,252682173579406957584359794,446422929809780,31584411011985441071479,33798290661958260072826,269622040887958433879269758,61206667647,4107720486730080642,4107720501225595269,543219953934726,501430726402439,525627767890312,4107755703582859658,525627766841739,4107650132480369037,302265105187860565846401425,4305942654895006099,2535581704897217967157269242262,4450057842971124121,4305942651135795612,4305942668048343454,4305942654893891999,4305942668048802209,4450057866861879715,4197856262227501478,543219952886183,4450057866862076329,4107667734061654443,512433628357036,297430878405757004621750701,2297892380175551157725460439470,280502669691635288582136239,239391812262298537112510896,280502669871783671723467185,280502669871783687829594546,309521317409705596817252787,287759176700890805498814900,309520136673969680592413109,309520136673969689182347702,309520136673916904034279863,309521907705524752689799608,309521907705524744099865017,309521907561374371651920314,309520136601859309996351931,280501489100014571170832828,280502669871779273676956093,34979134424875807449535,33649960029864125440448,33650410317244331762114,296220476486242743630176707,33649833856485584839109,33649960029842918646215,33650680676158485602761,33650680676173249683914,280496766157000580476969419,280497946928769688545796556,4629977526082478543,4629977523934994898,2900458905031942613,3909584115639263702,3333017806995988951,194651372802360575288451548,194651372802356177241940449,3441165773926572514,3909478559299412451,194646649823383758274339304,3441139385647505897,4630177648204587498,194651372189866627919553007,2900384138241253874,2900458905568944629,2900529273776120312,2900529283439993339,4017688098882200060,2900529283439927807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 184045364007171046847811184509808193772257574843006663131611998430232988771770464475517949258144807773535585819327806942900196138639013307204784806135292759610332251778817429874605057257642108877759876396272302291542160141945138799102100584085982286911254293646116573310608559486515901479261624509528112630219303596902149648915309561310522188341310873210038547617201969985148083286642344200078384139246233547447432982764182018554691775220244159941926504642125691980512218273291833441577792399208120686312045023312161130741745239931026335140199157359999921615392065491021190722520652635040506963031631949475504345142743706661286167558475598925776068491990001792758698156390656321060388759694792520518150025789511449037335322632682622258227991466651900075520372627224533102114924839527606896118164362381476279244752917109566646774800813821214714841315079748566104635849967894983627014779283715912506589800568716364259288735597468936062957828185436573026094902726229374008297979351047851612319114979231093223003421552399317655330607806693989605036429751710521090074699244439870400728312852182828033394501955959166709317088647726898659767346025046136014862719112123911727649518651323564662125198728265473028996786835712570309390033184304646123009480411505403893872426451895977224804731759638934012787496476133684693166992206202694342976964737141461841905827995055208308139085707087117654868209347296151530634667746064998663029437246236165916744508100345758265829503760240924292573409888796575181168874282978969987200271708435658013110878191905126401060248451321905808041247029235081896765061955179844706769718255037477412694107231882393156533815319250072264032519619064793738426720545717858734729907958456455948261920626919292128972659701502094743471155863319421765698754643341186381324454360986601941629760467032579718830245448878515875218625717017446775101754139876038921626958274828356715665465860390158650777909215269844205494323056158840805880213368618758431604748344911927781157955437403216007520664521737333301949053322284352727593053372060656798174967130339964110498705508182769209483883154094991760908780301954889179242210213598695641831787565310610421140846139879461423782981003490646491815393526626552737582780833212189972765145214157746972247015973831514315436385649270478690374333860187574326588815325357096255365301844994988984308318189540359054362142029618811991400742523623496102858111459802951336164134196461396780447554608387558667572241514282403644518729308486609434414345702248044738248339819730651033740460392794478930873145991967042942426318708411902348221551921535343747945977099742342356517523630606477852927289863709075063971483882372100422826200899287610215711287912316360343866301002204263909351461654595151715215490096363604318245559290519217028991143746882351320462588384300721187558018150086228208694807705129677756361851508571283169119956245706072916758255947594358857886190847467728352071836795761573408300535420387982278251566360528201474245166115336622671282187699846500922371534816815852387249890472038978505581101568431669163654036440716775383383564757713320279622789727446166415149200595899275411887597293038104843826911186028044629558504261882153416965296793408158737340279383429823134245945962634685974304688442970407689190376257088009018266799913161967700988785810695106359077097402478956873106930417907629655763768401841040535966908997962031681702400843103252669686367721470312473009309143446915748874904465236547751669478948572206927488416918441633051115693049991444124852551791547478717892642250978992276129342537071693901034304641140051089465265644055191313832588071853435864097470284531472414730612390204684929310083382364840149284237460463960506172741099157102453269995527412647872715186902508021195408084568830)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2900529274313122306,309513052187373504032678403,297431763849446150641558020,309521317409705588227318277,3441165780369023494,4630239228372853255,4522135245129916936,3405075401034048009,3405075402644660746,3405101766496100876,3404994014356578831,3405132568927805969,3765255604858528275,4629964329795461654,4629977526083002905,4629973128036491804,3765255600026690079,3765255604858724898,4269872090124395043,3188794843964121638,280501488685529467382145577,4629973125887435308,4305962468384449069,4305826106662461999,4305718350763729457,4305826102903251507,512402485682740,3188928997267612214,3188933395314909752,3188933395314123322,3188928997268398652,4305962459794514493,4269916056362426943,4269916069515764288,4269792911060116034,287757110233195782534013507,309517775202445088764469828,19311122117241477588002379567243847,287757110233195797566399048,280497946928769681029603913,269622632751087438440931916,264782796429229480903385677,2576349265979253328,3152834207538487890,2576230518723453525,3152834234919363159,2576349278864613978,4017487970315477597,3441027209422119520,4414031268329300577,3909592900725645923,3909592894283194981,3909592900726432359,4413996060066456169,3837394572687581802,3837394544501727852,3837394572687450733,4017551754606355054,4017630922664780399,3351018979690717809,3441091004450415218,2792563859868557939,3441091002302931572,3945494130235155063,4125677733987754616,3188928984382710394,3405101782603407996,3116853816680784509,3405101782602228351,4269916069516157568,3441134978204639873,3188933382429221507,3152834220423848581,3152834220423389831,3152834234918904457,3441134978205753995,3441134961561641613,4305826106661347983,4450046865303347856,265991427100947726281351825,309521907741557939702276754,3765220415654601365,3909584125839024790,3909584125302153879,3909388385120428696,3909562135069598361,512404633166491,4125765703508959900,3837500125805290141,3927616095328150174,2357306248504818227780569211554,4414031244438545060,4522152850200863397,4414048854073025190,4414031268329431719,4522152845905896104,4414013669700936361,4630221644776743594,4414048862662959787,4522095645799883437,4017692487533470382,4017487970317050545,4017692487531307699,4450082058265371316,4017487965483639478,4017692487532880568,4017692479479816890,4017692474646405820,269622632751087433607520959,4017692479478244033,4017421994785972932,4017542958513332933,4450029255668802247,4450033669553005256,512404632117962,301285514683084,4197858448363496141,512402484634318,4197856249340240592,3332927624226022098,3332927617783046869,3333052996200440534,301276924224215,3765455728591446744,3765446932498424537,2576349278864155356,367275274281693,314497105535710,21990896953021055148770,31288362384674610127588,4450095250794095333,4450095242204160742,4414004872534041319,332089291580136,367277421765353,437646165943018,4107667734064669420,3873533320602329838,4107755703584826096,3152887011477824242,3585155595396981492,31289227075809509155574,25385692511463705715448,33797570015649135829755,3765446946993742588,437650460910333,437642407846654,4414040056906130175,512433627308800,3585298547746284289,367273663668994,4125730501957001987,3188915817355158276,2535562360018068763859588489989,2258183991487427332013947101961,17688083615570288263451235578553101,2198811229291168951014592619280,22718130971425804566158526311047954,276871169469925793505485587,2060103912909333360347936465687,288967511359931376521716504,26123129928854301877018,2297817418804300265453525934876,2297893584083081606820726579998,2416744295648706349200928678688,18580826608815361191197846940164899,2129450318431083584368109626149,3351067360617833255,3405103965519356713,18824334366297049602509476897497900,3909388378676405038,275662981484043115597669167,2357300203434187387906392761137,19797969269954055955730466092884787,268409131166215599398265652,2198846292567751008453884060469,1584734937823747405159711908665,145564583799131371315399235901510427453,2535565987089810747016990303040,2416724952687460116190661190467,154209028337630042398362065739267187526,1246933512789299564385219461471410936357707,1852151749040718305702393553742,230930955270648633970598737,2535567196015017806108428084055,264785452039681386505577307,2297893588805646221700730200926,222466851039882109361857377,280497946928769680224297828,3351067379945972583,32322605042907917591405,2297839180797218930679503659887,28189813871430196994929,230932429028570899455648627,297430878171479644713198453,2436546495259548225607981343609,2297892375157298020988570837884,280496618546973014293226365,18824344279500281282951445469209473,36454621808572435506051,1393953442636010837451178461258227297297287,1881893743530761225267168846729,2297839179469053311192927576972,1941288265506346599003325997967,286549070091417888993715089,1862048015504899726149629518740,17769114218784408734183412611294102,2416739454630982106018782127002,280502669655386572055913373,2535581701945108272868317209504,2060141393151948773325040788386,287755044017583583394177956,20771485326518009316701189696136104,2297868198706238467936451568555,280501489063765854644872112,309517332408529725697303473,158861569840585409870578390774436864947,170161468306615757050550117569463362486,2535581705044882011532850897848,2535596213187861140621582279609,2476177509448409477745232323516,18824334375979671852001866019251134,1862087915369969726475074544577,3441128381135987650,309521907273040628790731715,17850679627809764824306679188169670,2535565985909219126299578999753,16876242494283243406235914776093643,116986181899659200952708370648818787279,143574068516769809541754613398512608211,327692855845844,433245972112341,332090365486038,433248119595991,367274737574872,486038634406873,155969732062349418665321436,3981652687342937054,28190030033200551437279,309521316905196859665425378,170161468049074655983421979827118711781,16876826864851833863771885559882728,261158675986013361426408426,512404634477549,309520136169443361992221678,2139382853850228871816958190575,4017677086317028337,18094088334376849759065330410202098,28189976001000139334643,24989077512599571844205938400175092,25151356598887265412911173145928693,7350072527049860086,18012364477489683332847107039601657,26123165959850880967674,209164239247061944949285884,170160981429753694373722316795796792318,2535596212597493147294982480895]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1175831375950092266365900855152609907277919950928833830775375160990636771603700240681076143346745808701233680481840590628928494979330643689463281055900824755095281707073094407022213260693485132962031222871777249965278482522353354954746271788645180385268632653090490786698782080785780436625207426917099857011697924384843508297815076464166110564585108389165947357109709591998351051782972236021579229248378959173206677887175044311869268495623001190287937006012912420166453399580112019452416889192619953359874364648702104581461269353159825054208322719128968807791260598328709827410917690609495836093348342485086869504538370777020403628638414245288724216491647625884374292832943789788680730639275687922286415390066133709691100017676546476119481507533416565647266941361211848165721152144009228893449301169268632685052016634321629625350188292475558487166415635396782747052330011049375352598628541367737590402464373782879417323511989342099170172399689578948910833255271793109036443446665331643730687554851806738918181582721403194991004678427897513963689162493023842660225226058497598644618730451394499036627651209400881314680103167642111560962159593960634571077229400666349904263338960707352504726148229736367144357352299466292110232898565097094816348639800813572804004280171607462873599981670634545714039532767386135200258136456884636890967708395772921007644849978267205124913742486299539994575228261778518405889486699644805046572611191230248061433322926214877876127886882925442014482914817052013383842075636269152449423721604319785470048199913592961015274181807557487437476921965751190036765848182262373268841284259988954372939031761477063292754566784184090385077499354218146266743808877306995733019313904197601659629097304668190572249837730229776009274058864825513179172122169844408369052258811259695574349170111986324432666940697697455208902131743435644814457557315904960203518480104564002028508690805178592084707303380403685732037589484138670172860486290970249205612726542820876980536714838095055132312307784811228799370116944298216662777545910019093027458315392853153877762728044953589020717156041399796317757690934606816010582957551019671004586637858744753509931684083345480180485487578753373773345422103361531586734372633571330467380800294693449072322726792113086207522094573666525075421237175357345029497496385578168729075349126305676900896383904269714041105718175273149611782527612396517429003832674439109059412461424280122750259325834289333393408074175216643620287997188290938902602864193042306260782704950953226447404334234057716040918048984610580717662656852143046291573246620063512234093834486531304747616046538034692775026388450035382952004024058401661285410528370901818132181315508091807540611687020772390910464085286094828787110465609293049094305341960816689151466273529363280687641160142778989830400483231308431565942256875507619930947334972701567067554091796895654680829355768778164476423749856197257285583850652299226834273790664096597156109446827012617415380168831177752037974721374325686504438851699678358235934277071754127464461606091738415688462777578934438835561682190754150960997720159969301060675001125865995380316436170914219630527988600598978565372537799973935003162231233832773460812628482805045277724600177986781681448649956174053226986536973952678153012019314212586159988731878515396537932795515435811507194113207717422036973862628963643175327371959917718061804178980975752886284836716393222148521850540596765910670992185832933863761365980766762705552644316659258593560609912278976704625463456504776422148580470792067638716713656698094771862713031077180411704928056919281952118060628905278917916489562497577512030142483757743661347316658225304203221624791561584028106446683212114129249587530619491038728115923238995248462736098108639117084718190515981917694)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [309521021757150927789499392,25680966568003985351681,1393944134632189426052498697740070991832070,3351067379946759176,2535528505667036179848013751308,2535562359131760216423640474639,28190029806692029309968,2535523668635592042464668492818,123318993844806664131355668,2476109802223759500156074861589,147561752286267665527343790987393147928,24015492193046716318271363348702234,2535530921895361825057142219804,224883816839087837061587999,35274030187840528491552,170160007804748732014357350663449191458,2060145019929407390690621006885,25150801998122445363827561202394152,2179031993956454124032967058474,2198841456863986099572565353516,18824334327616736109313106874999855,4522093464225031216,2139417912699249666743641580594,2476148492572930164688172229683,115169600564,7278065515646723125,2198842661361938591794544387126,2198774960631064857754510828599,108155670911995672913531947708480839913834293765179,24015095995413450630851536298910781,2357318339239943043799251166270,4017677081483617344,32174941154674531902529,17525586625236949595584543513650243,227301668694489874303722564,107651114053,13283205156062256833607,163514354633365198870747718323588572233,7133829365453169738,1743231160946602716378310386763,1733309503793474187024256214092,18580866234991780882880364147385422,17769272675107666105039996893045840,15416216048221088926908364905817171,1881881654272096656244790404181,2208743767957301670371270730839,36454693894751898051672,120900699267531452079809625,32912919032599661192282,170161468068884114758811227460225967198,3981652694861358176,170158709522492461382470101876393911396,2535596212597493356218837378149,4665927149137044582,1713502463460056159546954490984,3441128364491875433,1584734937381025547397125121133,1881862310573863403214756324462,2535562359131760216436525442159,2535562352047057531032146814064,2535527295560624970889706808434,1611652399557363469464798315694119446586484,3351067367060284534,116242293879,20771396180328070934007425956521083,2535562359131760278014008435836,170158709284807970444755550816267150471,2198848714698548452060713395336,31435972403438526669961,147561995922750363989575823342781244555,17526131376888578471317603370149009,20771386238117260482927595959035028,17850620224821766672318369326998679,664560880558245502565590139285172037752211815959143581,1743213024402905286134869795998,2337511298758914878794939245727,5923038072524373760306327108920481,18580410573913156322811114636977316,1881891325678581498091963688102,32322604954940544427176,262368339495334933072585898,144238438729606213890925008972388639921,4129908222390964493297386661043,2476148492572930059148210906292,18012899311109460241028002656068791,2476148492572930059148210906296,1361277022214808978816332750224015239947452,18580509657479382758276354280793277,1743228743094999515916443067582,2198846288139865858404109919423,17363327370170320455441873851917505,7761595892513158220335538539336166607967265988,3927554532070827205,261151591571659501154870470,2535567187750335989548845638856,4522023085813966025,309520283401124580083901647,1611646417706863883684205525842885911651536,3927616095326577874,1393963410709758211952468378280476298454233,10883950686736257193891028496970528487029024033,13202656457175300755614615019673262685658752292,170160494651923198763845927932567790887,2535569613866404833786033874217,32688409819026813042423117540893651183737267617098037337312561589997741356,91719085858939042335443665684770183139513268905303,5688932193526660389315943574622057596556560946802053276788827904746932,413065438196979668343182424486709795048188992986765932837833221557,7277944553529025974,309521021757150921346524600,146232767936933040023474814410901956031,309521316905056100699350465,2297892379880042806245169833410,876631186542139242251008960698322686584275,435604634599296103630390143554669492053461,435612610210679540246960335904796458624471,3451286244056174903222707663944936697067337832677889152993036348433919]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 399534850235472638320177648774717545594185513857763615584758357491363615461444186014574598076706338604394097029891543721652254048902182776410740067577834680472131039780153906543232334803232883575698167155964216470878323372730717613641014510589121675810052393996690684800456350068208237841213029998954047604007349963194563763486052106788020436654718868082535221666784477785900074866798232124341118844403816831488942203024728711778151893289673448718750482361200084543330870632916742047045861277723825797040716331493801683712927634316879397665451320418261845940186312537935298468892506709360012068082218288704698243748329659476692174855634847401341813685312030476132266519303350234647521353972533066741925450026707421312576452223903818434071669305972936938899306696280802864315874819696087716665199666765959368582284394470224283595953309941197471488765552083873438256514382453148015748175449863889212468167175015740945056314420084013693656876590603389767009195768783534635266035906031983702180119143726031557548366423328768492208978017936769612594948686136994491050226682227885587905932158550964715132468737243393990991851924353552964950619881997406293812341958736792970376109364541438343258423191875762084521747330704810328893439588442879306653240450809352336897518577398533830146032384577085696754734923004128859330519420705714832221764208383465742191528171520321589560319542584619548989082181389340075675510083303240558319550933098773308947525080653433710191012087591479934435034285725519607425060205813373242534137161503139644731286094899140075978043200225958747922671923574412860709516073285788609393195862755945485670358057309076877272129284268625597036490950933205724569435023236794582706479378479188401159597657924846662185133898102428792949309737961123911002575818352863827498408386342054870904736296837893270228738953613884959768226760493573233864519562306171041245929319351042484590969649788335754468323342200061294347923463218525057989454020711830028142981803669217661742839308894981130740890018999636636400171930411655362339064491213356375171692469618961054840020019504300668754770479575950494584329995444713237147020726186635655067139385210363491269269802024664972935926426966982154429573789163705465377248727498029760272065853127120228656715687465546219460612248780869195377904870082658107442615650020168362301803188928886041942846822756760660364398166820812586604898845797389991300092792830262766099441750528153622513357231304588304545239596542562432571368706498023247073822046609959639287334287700585477472725761430370191451028371355756289364347779868390672244785370441547681524760990350622824260510045522239026608449924110187757648505543919749759658561114783827336593826307414678554175636912869076959274200439370171072810260905790006762047171082165731016526790070695016198137594898116978625400807747200073303759686550009928018407445764017514259727654633422063915136374355353115866292167293955426798840314644602529586562978163746506899443509637303371020936793831682303547704483109172011592921458923807449163030409313788822600243390369215028550585937060331295147144817652836928106693295298919637273064132823749953681678023815638027394543446806344685526630839441701792739191977333787432)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2297877872327269378150477342291,2535569614458574141600463333085,280486011504856788995866545610941474528,6155154678180510824072097474212943315865343766396166940444,2179001770810963758303599666973,6277766296267327744031455034552481811388250876937241372448,435613939438655513286353821220750024255267,36455180290108186961700,2535562360164129418984276371238,2535598630449366774856296441639,2535562360165480507690056951594,51428050025205977589041090731897947953345934083027983695914800,6155154647123378001531774865655595837504787908718321936229,196734019322310529682141183726347036518,17525745110580626851283667375368068,170160494612304287854057567343219582857,50423370414649346664278875486754510109629150195870786031658958,1557217856297206239008610956339396813039569,1611646415516353740551659197785125230356435,24989077512599571844205938400700372,573443287200157483406796926488531333900813240115390426113422681150455440559832896167717035328383190509567]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 20973412371160498960044088140273426999721081455363450691764790547418915368845142515085514986722695759103152900609549913918290221743942419995192743440655025979888971667060665671699228298036101760561223616592587592444036062834149505201907070078688198801310167701510593900516669179783755043410403136860269007211252755202080348539101213062431809732772773170893867220327999409966173195476905306643589840599827148508421851401990825816711089090287211673736050394290611898892671745994168622198549188172244101088227876595116662964312980383037656637253520148121099094437666946007224641120362649164782932647329253925059185574246492553654295679293974898387848359003931475106000345684324723553835581617059332617702130792558548574619209183465593002424929085230332680254918839050804681523360490745384302875519192268688329867958639216380251216995904029689232035468191226920840848801889450877173945153237809202673544376537094559025724916227697434773089067266008380952223195734630945253649083613595400864981113022974295188250685928090241635233515720690268967532549456339074294235734869521569774310496868385042666471573884088961483755604992350024932439465043506860142449824080051066346266969047477988248766375424707331710738052696626887188687045995219052518249245723391019302886531352760741285520568432245212807771479086785906754140505691909296729992722135620790772040941712764432704423285398808806422861270100883750246170118105749063236974382456021752369411793432671681997953973846760790290983400792082016300818218983666315902370861941334969367456086420283087341884733778129001306171889576145062499657002946241296318424988245111765255477061131010420855138287271365221025916826444986318356267630867565290286647424031059201537432575000131880431837316141768918119963683766369657066106395863878945067145011321465015683238663540886528768165595737206819311203038265808186425662465735128138434685754370983728755050221630833305875753608149136424161022243157372904005803625195547277427740338084032681834968430319817104475334682845208205743340502332580321669920712813300900718882050433442050538433157717964312990829686124331931770304178663686683724229858956523805792211081063363410600667905116845242228461922319248952758685993403919818552725184703340529119995722746858254289387864556144202129832748264073659389611644357808375736142277432360345257938253129479784122798589956668893272479747618251444102497100795993113817898508167123514006712286413775413297126596123615054719496282519687285275143616124716172438594900078141691054895401606438560964952126630119601034309749272488634993418781846134466357202677853578039974518069150248308232132674775261381886973856860720054642743296931254560706160693218909256436576299879972301846877056484510154004228083849465524848646301242884665157686333882651073774385606953242049410498583853757851807473043049536300193684203857527989)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1611646415516363646490563115992889025570901,60211920251179382384756,25732797650200784552581203930532672167970494083187989879619067967598438696,2535569613866422815212348320044,2535530924108250537962446268752,170160332353028661811075490644600301919,170160007804700369077065417038373071200,1611646417869142968762973365078052334414262,751361651260177978702609216720764440370897907737635266,222468179205455416449575365,268414000385956350146652615,3248617015336826597620270246344,2297893588806078593641962809803,2535569613868134451357761841612,19148892559436278214923382068881892,3451250037331042041832714123325087020740022184521569552188070093695487]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 537607112867743366848322400545000384702450118293968839730263347377208602191602577363818490435690741246489168100380444420645158090649932769258595433548581387526482144594156553747993896303532274686085672799573598404978653707013544242470714774443285927629338045513046614401551244780860353792278851354240484806774379146617426278851108970783765693343078326980117728744721398023361912286716668857341246730388528489632478332379475365658135309805705776732986153203376956172668639636936880213371608553247939745227775388011155692826263832246471330123932499089745527015673258907105164367445054067072952867450562065893516928002973216546730530183728173171211045607779691832437776452929291320361868547145735909223823438484046777473895124635391907589840927917576153309007419696965866610572679223722060892712586280817364019815323932594296635126316749490491469466780798042338383964811438153272162990559195942129846569570701348934404967952505965814107134849779035923890353422268637034725261297680752009473228076750488334898206825623452631548509264359876913285620852239995876082435896420272436495070730983158165998651381737474142979600090571010046608178386924768712795409599591808450407895691964969020928951736941193765788699125369530203935011538819446882251696285649658093455018902734999582269856783141734285497770023962309003121427276821065260734221035467733390341658255588287934293706598250669288127252156926059002013444770472452782123916865605399745290504382769052087963933329429076029258433548950856940973935386603051336499604613005338638395291908512417953899146990133873199815286804726843760400465426959822330232097695648327388112212535292842876633720068559374091773860358500577513969064935625250669919332387311966705580155317140210103588472721940913956573148999385741073724220672507813274563471170187682490787374601027000031195524080061222339329948307217758975123933035860324425861329006596580245269704356142573421626091534062500024738387499133561840562168376631947609856259888934229729400655590527160835027279342756494895421491301973730850571240780298140865369991746586815942283940510198501588836573927077788559058744838289548493730184258669928298220647877730289394581252795482948806269504196046987570636169084700572138918698378369891320131644498903421585046112526366726214653443141925383763870109203781886133486236622519124944540702410030013349035676778369636769897204904404362895205024075223197741527270714439321396369469694170514762123597401429369302345065943610288031527887390813045615241184603097257065435920502722757018143973779643061287589242842002423798604851648178211559138110004719284844049706872198345944124275909226179592069898006167198899811168736787100759038184755466292680704454515550024860344226264145122240238510569426624920833663183539999384533987320072593663011022270076333342682005361042012144421)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4090296559280619463336900373045,33507709413626834643655892332227126,27894611923054779968098,115168029283,4129908215306549972306515077732,2535596210826659908964621101669,2060145019929407496243737274985,4248677919396140413903840750186,2941413237910778843610365569643,5098272713364613740,2535596213187861230768919292527,2297880289441255039226347793011,2535596213187266553307159603829,26122625378351814584952,2535567196459216985318495365753,16876549525176013900375458576870012,16876242494283243982701067005078145,226091266919009441020783235,2337511295658600778551918013061,2297893587624910485793096608390,2535569614311000435317500029577,309516889542310443088751242,2198846292567264597671683173003,17850382527036039863597444331252366,2535562359131760216436525378193,2297893587624009765867621919378,170159196409294317756267852102044232340,881835709180565,18499726655565990572953897099831961,631635859755516906531218174412509161990813,23204334447304569099051456342207135,79734549152,2297892380175406884196972767935,309521907435273584501467841,17688360914141154404113054084016835,2169064399097775726445313534660,75439319749,2436553755899961381853530827462,2060145022143088970239691991753,2297868198706328575129747204810,147558669181723992191463021828406520526,146232767907158407192795754181127842524,251482545765576776440294112,4209126706414113260082641119972,2179038038585444126181752187621,2198832996153631706350212819688,2208751016051766908730324429546,280502669871783673602517754,170160494612280103285962040764497701629,2198847504148550549048449247999,888432778947328,4169488446050004713983294319361,2357318339387697048011286784771,236973665295006919366978308,2198846296405051998979134335750,170160575781547112901610213100358740746,2535603467038070947707220667151,10348787267760078502129858996873142476963588889,213998909399748359527869210,18824344281917248577350076471716653,5370486998646510369183800300362154382266731553795004902245,702425227196914541368698471587496448961398,1361254430288363056468764535830588060314487,309521317301597207743376249,2535588958452387882903489227642,2535598630449132581085314296699,881809936231292,126947984912928400610634621,1176130187074276877892831045508253965101951,32912919032599662766976,511843170911498230686180296378912239528833,511843171154887145930000341466279254961026,3351067379945188227,309520136169302603025886085,236973665168668606029376390,261151591571659488269708167,143573824612859419529076184762859137928,287755043621218446800333705,285337191981989188450921355,702425227197073002530168148484148617751436,3927616095328938894,298638327476898666365856656,702425227196914541366927494080020074408849,702425227196914543787287980579703180438418,702425227197231458855196677159335705652115,5754267461199720110941771179289278103563742100,5754267461199720110944191539775777786669771669,5754267461197123942705463136908928457013144470,512391747218327,551996445600664,4449994073174420377,20957771293069658762138,28189813633912599948187,34241084350805555293084,8631401048509159240464328980578788057773508674720563932061,53032118902538138574772598035636832372711508208007800766540702,6375567612354570732054532058575158523970327207349187685279,287756372489401665143090080,297422907394449414950759329,309513051988968794388704162,275657225523358782039796643,229723651791840531283454890,280502226717422004498082731,222466555387520980153019308,309516887524658227607776173,251477527998863979382844334,251482545945522826891504559,171687095738795526246116272,193449088657432152036092849,295005055755220156601346994,18580509600652933044415714432396212,295005055755184965788117941,309517477820468586313427894,275662243632230788681182138,309516741806289863638789051,309516740455201157858208700,6277766294801945766162925540848892608333512471657704532925,275664309505415469482912702,297430877594884751455431615,295010222068570687764704192,261150114859171358335314883,2268167310646406386597693238212,2297892378698298134264671906757,2159189890936947955105211886534,2268116524692927152296712481735,2297892379880331027809120562120,2159226162253635462529299524556,2119539541461856821783172754381,2169098248725540931716552338385,2258266194015221854421242883026,2535576867865395525214792002515,2812710994711901584896890678228,579264209892401072218189967250308862061029733355903376313005845465,7627057599348980387962358770117594,17526131347870817674273274819521499,17607231290234395427485394813201372,20771326846004871656469514645416925,14280529863433350536740922158754782,18824344279498510323381411185437663,19148892438529822464230660657130464,18824344231137345378113322488966113,20771485326519042640787829428071394,166163722996113785054973795786318949347,25914916794036806599057802326572638297784807337303182403644388,25914916794036075313004918556766376012264968635047156400729061,107010642888444731277335971908454984678,152213563572912544480545383120309332967,4159557121327818722186108087272,58491305855124050699087473197808102379,4159609104842698049086676151276,4159611522989485187922961837037,4238839685503749525516505787374,4238854192613801100240216730607,4278463442890525758126220323824,4199240116079611945440580021233,897228871969778,4080390620819549282301421693939,4238846945848077957488509594612,4278461027105210126285281569781,4238849363994865096324795280374,4278463445251997265121567255543,4090286880789503892528610880505,4090301392622498481249457089531,10225196411009683544250699790776735193220599882274396351485,4129915469156687636049093798911]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 31618700655056356811969449623235993482436571119849720884958748164833624491095216235196676536891870549170228619227003515346350089583428283149610193353752237452189696884352527047608149330921207142466245127130144791644940320049951913177033500621544982218684888474892967978794998245064805942397709900530068151787141173583734153321937878299956213793879726989600105542318315963912195791676744776823907536851197396705999832222478134834428358289809966074412737713314865464729962260923971748620516845904745213492578160268338576327027623533933409883072730426824628422097984926066115729015047176853948764772455176518735828547304326815830251215528235337594084819096521072705252741238487142250158439217445102739931605329465554646423730212053839551461951991510896501947131063727257371500319248373878594117664517100439807386582063436404753611539980713648396499042418094240001352576428595408476987342953179673496623859753646179914658786186634912448794315383884727296469155497085206438499356619996305538721908027147291865376719472163917447965074148436294438872434981322042029752406458358158520881351014045271292312556507765378730867561917110198935697601408238879574082031869242898070503420873984813451030647096981877455498037405356114260387636145737418825954773662962186122967980735699472921841002541671331381395422797698563020854984700275915690152475311186631225034171672455691159977906508743413861253864599553346578026663434290019603772955872898769830601359721646404366585518450480966495093750545467771429885797265272166397163158753461349397477153707568289424582163065577843135875964369816696941863007048233542427488634438932148042736076207222293244307787314196444089861701766990815158679033079512701045071181849061048622118393960092223259949236728161980932836410841760627803315937246958395402345881754448309292496081412297237333434245867670464850779013225867790300571550841227626566236487734947520634884542998783760769978859663770320861626137036297705099437121825927544553957922304113425526977448558228840107101857717367121380265213717511751254566720248923735438705317982920051161809482493843514739585040422255118087155532858419981778427118549478257240467940966253964971108699766977855670553012248689286182524602887615530005678157006751159958579760419286965966747881317507488484686538716318316592176318033699814869190643205773145271379429134745341837320607997196649130263563920516359721457862671965984082450722980844485876543480974303181080869015009123967711146426592404984241218168164065517438475243088509600841354180937554118707471205072747018742402317289893718593542510059180587276871822080506444381867200194076045738003046805258859225645228915630791138769212529193896599565320004271245241709627148937424257899159687148247182901248605961086038523832163760549308482487796390237432408046748998150225462759665499729521034744296580590087993809977806214748097678233942716944957364359695789142393169192680985896519449165521921527763853920623612779996751999255126177048134097207680141627600701657589719905673196668275536373691978223996200087682941329321123767473157914385398236241206282608164336194650080979480637418825144931010283358356521069087861448927994686593475249739114690212746349457410547270728067391434972285020101098202709711467217667834224015491709833438215827883277926114710071947941868124396118639224580504669789993602355565487105844000377789988654899800816568698264360059993425715915112163630693824853079991790063601297248420601847282175524467668804331895690860839659199100963309406349558566036909398094418134456704696964)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4129915473879630650046229064705,10323276125625100431185634000514354980972199186094146890755,4169522301286625155098811706373,4169524719433412293935097392135,4169522303648096662094158638089,4169524721794883800930444323851,10421355840240517318120568210251974768723798489913897430029,4209129124560900398918926806031,4209136384905228830890930613265,4209138803052015969727216299027,115169733652,10519435554855934205055502419989594556475397793733647969302,116241509399,10617515269471351091990436629727214344226997097553398508569,855421657164827,855447430114333,7007728575886797855,7007798955369704481,864243523136549,108725644326,108727217191,109799386152,109799779369,24500230755135368473643,30698949253459690138669,259946206553870008415169583,2268167307104631524445459328049,2535523660517871746117360430131,2535576866242027990325796809785,2446445184594072259837774015550,2367207351115846742409824185408,2535565982809553601575895706690,2179031993956075597363895872580,655548161321600077093609839382435290536478511991041093,1393962746907353845517359227390474683067467,15178797964786767936863456114528243270979124593908061770755960929836084203158155504903,2378949391701040877061066166295340620848044282866487550101073004335237897467931952,23041778061239887655312964473990453,147982795047215117267458098554072913974006705761651,13738848918616455793332811163908955436991032694,25914916794036075625258912796397481810406712734819955377319288,136624705014923359799422340,1043072838877772581445593742625309257963111286305742562531516625773911676473051969285253180813,23041728526713354765492759600213394,2416739461125965468206112714176,149444296684546020185661783386789196993662638304708,263577412222345188289031621,17688083615570287614787753970773449,4169680673225614088093981421002,1743213023516740873710689856972,151550004438628785106695077357950348752,27098388731365660535821866190974417,3496049064678757844438170742226,642526224725002531737284984939945615633876,149444296684546020185661783386789196993662638304725,2938923821436425063931353415906196891238887985852748895104020221472217,2535603465562223124311555124698,2535569614311000329764383763931,17769530166633918840751484599053790,2372687601707633153218735481300154879502285175410644285266756462915042,2436553754424059568037016907237,2416724952687460116190663028198,28189976001016782335463,3441128381134876136,59769198393410353147369,59621912616212924771819,2139382854588530986927174462958,2972685837014052335,2297892379880258979012788104688,280502668574483079068397042,264786633351944031102316021,154872587630445086990535644708579061239,35449108357743037895278128479351724937174801245982590360413455092124167674,26611640604183784937482479762976252,212294998376791428584842661971107489097218153913819530635117800959]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3594765173072910270421964579281607103157925618058690174409948394815425439256817544768864637095183172254735458055892561232301078225925884796308443679728140288570000034867169449892967175894814887666007312591198426140120973751665203702112788866149981556595543861733215649583038696909358232607212596683410796374166482746621734552775035762937419731398224909279052688958399185794033324851868909120756851367658192249130625423330352994854726829620607698954112778777256299152172246555842693835646639112533001048567462205203219399425721158027827834138888730555318663805387039465992380294716676838879629589738123315155418995477052895578660431401095960633649818183408576087931988575048764798634418561423637859017935778413573196938090705900599675054538475241662584636464024571366551496269300361156685188882886416309263848165027679050607389573994415101194825212320781845660110186078145737543372825141283363921131843807617907147273555366671914640221220957610899114973922553229965827986457806828296184816554289805321153986337686836083529923198169014225293654816573650988131365545036924245762948017121843668558473660337471180193323305526413510380678586400720887301429720742809250343234212747626579297312257674394716524504438198674284215530145382590181626157507546024594677933956616304423568335249635905432502460746646902181014204755203673400407510118610089625781337558449858526242246957421824040082898115457686523122636789949340834754929986287756760677958891061045404524047299650068868190335023668814464475243091001111437533967128513044877318822855185438215447955804042723196385675079560426857663454834171797746716999685755898749096665138469651686410748942811260790375088283294708915874611277975001785178995919810021543686272040243566840504232721374413176057678085518446473118752818975853576004976772187491879325341194972517187561272908539910719976260129453489638957339652243561477547367796754835529421425017399138667906298856173999109205616411809324064754226355608344319054890792533077036400819274096280439744412129550944818265174730048015613157353781809992868616677419646795849694489383068337743765676078186687078048108297503921938270479820855288916057730444981720224783489504704809548987777119077588705789480834715042756907367699500493151158521669075325324851488844415203023089860093036445671426584510108999363038929221040590703118133402705026895693068454867662271348578948238985431167107658975291707955337587965324630091953607849556193863966255707702927926558750250995141419193193380615238455608072386032429536277860150923620726058241068533837262733131653309780362789689504217976843560462576587366207359379573852011478894983771109833931811829671688228841857793228207289293888319552705188120959677840109526108253480793369998477229730026543335248308585206486216597501766503439190244275433988931830399200628277401572546607507092053846123227246181230429356383304304869635344922085855152565596986122888702286808665519801120310844329801312295820925688174293179635392741544584398441043070183746624287290824711306973414335101806897835688540703573217758850090700032959566209339260948248313510892198)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [34724693545892258613178857729895963,88324484647,7278065515645677183,212791016039280719518248576,18824334355425720029849077750705794,60211920251179380813444,7350123109683605126,297428073743828743133081225,2179039255776485918980942343834,298640836990807376744165020,263564425228064768018624161,36159545993970054868642,280502964587184952880148134,2159228583647229838663002893993,9168728747886905213406866775191219,27599517931312745066165,261158675301479426166894265,36455072113554222460602,264786634216635159557451453,264785452760323313691012799,2535598631334684303856571985617,152342954603503342586441429,25914916794049229496844927054123562282283474984607777349119781,147982795047215117267458098554072913974006705762088,30038139221859236499008315078375463902294370530964686403643660836725272363,3070169886313872143913547673389,24989077518644348570274869479092014,1188557848770253429213498191676,20771009894673763812565613013774142,1393950780285271648883575980398115495489346,2357289312327723226158059499331,1862069772922665650094483976004,2535530923518675409106363100999,280502669871783670918164297,170160981390135984272519399351586107210,280502669871662724370673530,2535598630449366774875892232059,871206610418002814501073846661105784237976,1181586667591088047131155902517018905849756,4017677094368522141,11419228479808303757477643257464132479273021352,11419016115697476050737864047340315598492577714,22717170332374498969924160501067700,598961439829800800020629538996465592184758,2535562359131760282412054884281,10169825902203549169044539731664449381149323206,2268066956815717491036518625225,265991427100916909890777034,34978846249480337403851,1188557848770253429213497929688,186099221948921823206868130566185889758,280502669871779272603217889,1393950783936105366658772419968366552559587,10421260048306568290222375896852197907341545349726156828649,20771326755330859672213338763177968,14246876173949120304376745529011595256652885556739775146743911421915115508,2535576861518508568360970891254,1246938165898571264408871764083326316163070,691533532350386122828328445900237550006271]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 100257424964233529688321445430322461223679349237310495301189087501492045353742126359600643660895881191963844645203372150208967701618611755540249463360236687163773977912109078742795204492279241732139772534760761190730030877812857007775104942986113716290564467599334110802503966052969433424080627198221842085690785456388200432853801818219501353324773451289683780693991052490768718812776160301196823822880753337109528436229403346652655997519412811165847161385075468493710938127203783016557502406282097026366629435796811959843465508570997887237191374699367585110033712574076346226897855794384012157319226560602814051903714061723027965264734301122557091816105443493408356953615712571111983061327975238893662792384562724503752878073584953298244573411952232040608648155284351274485287120766004558491698082348212786643786508741516054659388164936828876050588169412427714827614367594532381980605097099562111831544587927656103509359235952813776675883970281002951649680357874774509908373956291966248509462718924929590531015594721704830122232322022593187615822983278726779363067042972889131968549400639268685597293598758817463411200146202547738997692759124617161954744160453959773944468526111514146370491996960151643786721354817712054116427959901871579803841539242663776336066420968087617954866484042893458218688996566571898894256704017944967980514494375744499282901063523809647115840218523047500681475541080284483786040493181018686658176827588570454788429377674287735372804709318698996376157964746436194642535791545378720702255659325617654605386576396573495220288000143375094280316414199760394525987941719144953736571665386985536185693073715555428971927726964731599887208191550634166042609100359412672409000709496890520655268725225627234218822543884818467090710293509405091000071441750967193419941955190549054487318736553422621464295754255934536368699679954010259863086889961292116947873043506776847074838333468706733919123809881294933190189829069150675692901618554277611115435544960932673489481159856420312400638054436948752143290076219331919119753163138536174253733045589200099078555997117529602851321447930914104423550167762833632616631620842395943213074718854172709500458253245840537210667369201744720246483806697822397467775429053798213182522615770747704292126436240523322999913354341491301109895993234967150171161008045564951213812101473165265428874980228411708609457419404674531919172473319039415346355786110702908417476230717193658947846598873748546525830775649332528522141770165186745700537548953021491626664944058633589132677039326534442839845259006201187573217551449797209494411837882116521095532453946799536823490625551112749153396527045863882184690535246862865659121745991492269084265531122284254946848356691379565113501823167555957495346498666980194608481122773207953743598940927553081924489730019742708652924315978283283518829700846782305830056688993173745483783414832319121143293059783393335155036652449416130912442183396054776874645483533229617426860609750614069003299989382600220351121)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [212789540732175166659112960,19148456740462739520754849065873418,579273850172055582958567158381705860136311322772397096350383288347,14897496752064930893028689671617187354759016490,993772888826904396344744087708212000894084683238092847,447615408980144742539654073112422955493757530345016063233353855059,2535446288084824789132768063702,435598650639079254752151511279778729832686,3568538496863630368589196846057516924074635504,2941476106185883858585937916145,25914916794048864121435595657784296138217766214481141114810765,1739120626702773474659749350784822884782196412879309483679802833711502,2337507665930563710554114765200,1361275700532800546938957571114303847641489,1056652537412583809509415638820419483310230019961532824,2535603467923532602876460806553,5098202333881708954,281389490918053481498782160608711427317909255113421224,2535528504486660837482476614057,18824334375979671852001867363266986,32617771131817817944491,11419244822005549204650499494646997537633808816,2139420330550853104701094506929,8165522404085928918617081386286719650437014502059635028402,212294998376788431775735336734075072463942586522847429344813560243,18824344277081544200006649061323189,59769072222235666526646,2169081321550168807686808547774,10348787267760727846189478995002439224311689668,4522093454558212549,2268167311383339268870375223753,2535581701944874050501709935052,280502669871675918778642894,18824334375979673149038560045969871,280504440939380705986359760,2179038044045896529388730462674,22068053988432650514704654406201811,960753913279552555348337504724,18824334377188007375806137832321495,18824334366298082692356146293125592,3008719032616006106,93095848228276366005711324,18012958767296392309862784629092829,2198846294337539482023873098206,2476155739781375090471112028639,5591166356531198364787401866435433900040837838420161638911]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1544854917441514378336292513116779277079337585759143436098367620646875142607793667705366950323357218462248633704777103619052113186581708350168633948663666534824709809711139450926408100253101466014046755221377140417057007356968072580179811841737000448866228909501758707944918433106306033720958901801393750358097494760006330322728332983579454895878097484544528282879189499077365616629163281576754744450414896192568341198222037821564323364782758906606629994439631999114110118834957672641520584113674042061248465219203731623144923015428745905674143278467851582561490041758794865491751626974376414423053421253703721931112705809945977560865233005500653403110440063954048641678561571786969764938453746134770610802517043413315174472864388552034556762101420550858246176079127360146749490031513476966763768569107105091599895681906413762238748651922781309480648892150021526814722096829029466463342968067643874260943119786211623875486736069880126705934038682731219246998658393558165272123604528566755991017470622904904450821719420765401037215748341067722384875814278986154273667558224924046347053126425222501508241461465297749709188866828990036171104882505271983812173532183135712601803910374354896242394821504719412655661671694894104123129980850345575319026935635007866287602201779191347566908033909287511511321248085527516950640833597839962383459750758011165333204654155546987368903039277838629423084766208694826750855181877691794378861215456761594397914828077554114094338696643980514130528448215244957419838353936391150861088180646591945860769821423415396624181464877625634727111706329258094667942373150543544275294567404357281643493833269257429915876746195808502550813224557843599348721653658004851999229883125490088896177176783918111598689980974030869117768129746621776821475291364802068287888554343422445197373985995979075460222445953014937600928240481946401934483661568066435511864966529493708628439139924448716376291694271377351918526504714188217940723564721101780605694379999558976250727075499199860062400181066566857059678390014392100191425593565856864739143821024694388203193438883582989533825127533267791898993166023706315600651354322841914812731738677992482452075236183287446472682817069064771707445190115361954999628473370947786516166536926227033256393250918986139679677974651731126492917968906235782882492242827381196047949582727755518776952446821512615733629470886237020203227751284392648545570746498428044987984064482644462576740462712420544959098059055915398103836098542817010699202091879089078785087886722820418427997597868779557293195155562711752019941163119652561936349521296936234568597428294365190953854199310008650679872802836710994792403610566537087436468371899211177147118941149451053059952153261143194067192233690184854708119453807294981977578901204646626877451295365433363701005034403833852353298549992863504997275137246657059452781448651340373898038018071708970970881157642943362724523069533535288230691698822118976908077954)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [22068054008984389448153350376206864,84777265281157009233853843412322180385081335001656,2436553749701116624415068009028,269622632805064658438304325,154208947208020642010288139588409504374,2693930413683973338828353450652,2198842669479839115695202513565,259948420667759946201576094,488415624566263179759727280,2416744295499457053150747177649,25914916794043383936375846279972304793247654605957371833561782,2337458098201018016666910995144,2357267556681259363546629616346,2535598631334684292848299225820,163514922600280599819348522870340793056,2436553753979662366807482643169,19960317700226171206725755173024483,28189633641664136655603,23204007596075348989834636906935029,170159682266021246167301556459682083585,84777309898959695018077462053407485301013972202375,22717170333585195676956667089695624,212294998376752512815057821359246262185099058371305542868000748428,276876482348299440700797839,2297893588805646221700731777937,280501487694631985505645481,93546721207158687424930400792063280379757894841267,25914916794048864879677269284669956547673656933134300988257211,1241459748007988892662158776925459568964542,2297892378699090875561968415680,6277784255199447734469493657595400292426802277080273662933,2297893589101226498826147476438,2169122429012568559368400679895,18824136200383262360339000144180196,1393950782231828344677003293027035704603623,25180509519573694493147902973031473618854025903879441722834305402519368696,449269350967689008756289613300862550939579777737106076692283601919]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 236295455172568352411626497646022364408472427985134887628317302569741219291252421981941626693054363023214495404968577402047500893952657770829600921241509101858996988312161044550416136878112147666557868023611735967421669073332426423326025464519015432052940664786842085749113348594792927868541694750841029908180496758713312024905427193803908498398582719066293252028091024330018755989591798865168146312806620449500016796980524435698128788731809316660064096748032696275437234310218164530217097633532738446582638077659188413505693151154029637041816749263458486858781698634179921050768921655812517934312572888098869553652803410124399211165657894782151611827571717878284932365775264676488514430107899627399411203703914383508058455885807977751015266763547867745151214469278938384610980860654415377251617172728921243250757918904577631605840194500228002347694051736363362135918585432810842181145051354910286247759702044914247913832958337405546636295027911378683630357934241468810693296030462312023549762858796695740662853353990401543789233139098250003459089441648906679597949330679227198034362158893559015982094085691053978460199558866112567717233663455759836729157835917899301712418775788960945881205060434464958049939182899964891234835980806925364186606840598828042055347366433269043092486227366688006417903643100675127404038122856306683009954754256749499100105182894989612938051887583511611186126690119324468948674756778403364215163758977947068060754627283793077942796899316484506589464435267897418973863471179878598672882102158525587714747107285743215710050761557479495856328924244843769077287785736226139559813453505705995345694816363032826353769760169045159652973176520309628558391679007682547970099489238516845740857690392137480884267141292349365804146862641060941508907646654537577061499919755566183966372663306268363346743243170584310794972406817079479959340085797606470346983863904083045646687981230028773801316358425818427629453590839149933510396012184879300065930543932561154232170381516629183239061015297692802726975777366775726679356135549971444151046244728163085549572872392521245856294235024095247860118546054144209672284949375918141842092905385791828515695108730948898187120556922395060791957668411049854835562673257499541183000493153557228101862998585102924884876363814739528456408236743449891001689081413741838979595245869530101635931870399707589577326901698008962685311870941489986176050468257488317532318626505868091696223002432476991529082735160669939409387227426346913448630534377319336564456047497477102184334429850392721677830302978375952636571385144433345040002374992034056014277690127067807784904322869930402127499520085230511449395595148502966147086224571402726876972705592074177428869891494392547037762693403532945736472457481907991973354216622991170355414084166072057532117274230302442953335288849184324603693818964799700491541462822438280104999805107088072911379600624650666701601809423503352607832151173268672665667125)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3163441991461042983573681110569372086594400028097643754548,230930954406063058631734325,1611646417869142968764006418774977088271418,1611646414299419070270724894687917953463355,196734181433034554476406847487762183228,2535567196459216985310440141888,2535565985909219060311164597313,265991427100670617406846027,5664868450508939385056144709519617514554012749,35274300355452544201806,17850669742423338087529365291971664,2535596213186131580214257267796,2535598631332954743448978535510,2535523668782301303923205354590,20771524930929336136079934960317535,282471253737114418612813674617482032225,2535586541190485993473948791906,2832560355123374241553274418277,642526224725002531736399397078429933515883,13828062789775710030798570874968179313672926331,20770930661673479405766517818537084,574468258086050565728871068798,1214272387983128154638759668982710325228673,2535603465562223320026236597384,7832303006370954096047428264208229913475642062117921179699178697903424945806993732754,1393953442635604753223297474895780242535573,226095398701583517203969176,2297893584083135735797489349787,2357267556681259288755142866076,2446437930891688765259745539229,20771188097585749859658853314737313,3169357414995507803311850927266,17931720104314854900554550446142629,18824344231137345540262684980950183,11418994338957655035251823470449303207359558830,1393950783368326702758862869333069542601915,222465964911566636352156860,1743169499826339705214867354816,4450095237373801680,2535562353081318285018697315538,2535581701945162346862520841450,20284747100435496822867385610941705,93546453293268801648534385942926845358608015209743,261155132914123325490869550,298640837170960157395137894,117646738890686314750626437530959525234,5665031801997176757168628690078893024087389555,212294998376836326646026128558352321363490992385301620804089460085,152342364163507415249859959,13202596546874471781296691431643816422652720505,20771485273313171468969200352769420,1739120626703141231680631847583354307316156365305266738718869953918407,18957854840534812465245932398622913926036469195,1181583341275615874945423192259776907883986,2535565987089810681028575901140,12489615230069124533828344569762885571268851157,421287335989445649672922207964219164663059783053684880003492787676,6341932687788171889844963006464076649482207203313059987774830308546585354442254978505783170512383]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3354680010979006085359172418569491155685962019077680832653123645786307753377721478431660174667237093811089094610966632668446403367250520094626256034728657940500178561945182583898304268361320201513320576279347471564292788338062809117714944302217859033791848351226173946455419203478010972929282881945254980254644904908165555352084801491570747810497379353819219442128362060115304321425658955948943760490860968187831893342334244584454737018956875791619846469688382224095019455738944156070916956431605119270911215649542397144472375571110546505711242099983754129057415090207410878036193579247444305018662821704479185248339087383000223319727365259010407370128720566246461241609381953903795313882575550175635984089696732228174560868238630060521151039066620024827826789299385424227027471293157332213452812156929261286444087326406457212513946231433363749925071527879444903454354524535625450333257537955186759981997233295299541336867176637096114615388001757894217394515217031888194268524071478699763334935718332580546824997317902054789668491434955924018479396265070001853791317688188736136559016607076519805830634126102499240254987307434382707654021033339550622450105564769951183991451844884457819920413844122015626005868426202789450019225224406777902849156127383646892961333007622037185125765415263991113997600014753846566925145041293971449941992898572085362364154632892088930242201803700855254758685850536579887969680025780151785112703159330432068126064788443751000860847575062810096225804509810735042770838547425252551224717642413016450254491366103129787315492260235306433066959879775622944547559558015355738027368383388091457358720553389145323552511961098732051034670164745040924080543761879687727065599911075632344676819505299437914029224542433387041121485503096363087080717993962283229497945246384198056688680180812960663321060537990225673363089469462549700660750911914098935290525758381135837916644477098434815737713637438261130188889983532749647432861560215829413769088261717389515146850791167351096857817763322127688367316428753538573742545408015286995359985463720307737605146932232596593525957318405252090298088748533192497535908896524082933409755054743716407227366221809066139839449669030663986586467742785353236591469505321781242895529326452158878981953440067108035615111235062897777890281629685303794004472093522700359567809556537195162026442126314913551393564313988207037896954364684484166302183795492939131785112402473947085224725902188449901959757852714608634293901020504236701951289968335991388545319800939960903460311235326585717174259922404969667242550963194655993910763362110507493498021870290830207198132579912988636672371253764686249192231231306052544103357222272867101219663240089168081864814882209019848062366393127641858682073111233833438154766241091503473541931226249618266112209177008856791534098337656240033125966439099863122666470644249127044905299413465885433441446929112155262134193343085345019117418682517539458282427724738564026147546374692527492904199535003259742399621997440150508489789585863857571039249297945315393)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [7278047914869700158,59621768577994689132198,153826972657719500940803899313982566587464736257709,2535603466742940982159049766574,2367207346540135477808020862639,1393942807513286926839014270212448726169322,4159557121327818722186108090091,2198847505773485450960738072524,4001178176997631411264768980941,264782796248966718487934939,2436553753979662366807484807132,2535598632220308253524913829853,2832589371556780384488813705186,4090307435037320600850784630755,25914916794048864121446488016595755626501835277131367764408292,309520136547816114467911654,27894611923054778791911,3405103981625489384,666485591710079503192379019074904301059777853589252249091181852652,1743228743831031577120392886255,14280529819908477580305305308772339,6277658526596130320143894896664897203486092615934129223670,124961712133604420154361887989042788346,2297868195459431375785308469243,2535596210826083311872335820797,1881862310573863392192259438590,34978377824539409659903]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 35525031896999228715185987600722692256592982347795272290809638239359725124420683578132951106095308571879540860027024564273208333512514364574955096474884633122452395776433227285958866236214215864076124985460017119837654837777295455812572147171692548816324810062222154673935729961284073404778684632548543086455324599893770981626263765709489334004041031745152744480633786927426021578783754862613811905235141045158153187108697391916657983715235231433566082213251718989279461768634864456287729755056487350833303346390350726630685544074763281512566710122398421151385678477582505556358646685190375735973619439845370919842293929487719793729403821777528400684244783338803378007169543578606246440865456978466706661042300358865432766288880306795190706470024074600515446121672271747051548212087600463131788356959636370348949590341956260555617824529627412503288509135802833420596969192493292309532411430037928300643014423737351290375030009392581882591438176194822372613205386911271305934180557487612524598104108266621709098752068529842953762605236983343174192975302730618622196886261658614039386453560104296176496084928368697647444648622027692940326709784788002784068682076654547987297210343962470389943389725709253941056039354690748010389289163898211502666632050502711602798047579506853119686514158887519859924403864043243582507539805177553549033126064608613140166500965052057187738989522515388193769048227174943379810342631927798193694191138281892526974139421262674686711374716880354983820239543562083379413214739024449561631285877959110624647031687953571675638768006156909943064811410827776482287604986578525355865957865769511542823741939705503176815497323235353540899872927969587417939211904684584123612845744579887480578132147317748829671855480182296990772187199044633958692585386508318850868587012305585650390831585485939719680263875432572179392458581206669947394180577680624666925804039058574258004307347150534547304204911429040834121364099284355450938699239127420839904387572929583313515165715017570689722124263162157070667036295509012127520404535461644665727282454395196840894165174853757482130844821244283106430672096544261373448957421861866668059453044732612024692883536584080442402912793687112284207786937061148373236077641653982192325268925158245945710326598048993071450086500640101905439004959314542807835404078954956029600526582796309143959900044253835294682068364923127212292341594286841441025096162384912841445968713867154950015293885558850000568071093123377860491786404572373524530157627155955100358839997074269239166149982744249673487642074238412195210037222040852530958983583354972769200274450742475854098697533001067556153784673869525818809633802024399818422122200763913379136130322149796982709827500547228645429717956234137651707029962372920634348690851529836966111559067424587555459207225376244258673859451704548145554495183614734371747542509035154381443323376460587450264870510076853520768)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3001631319684257828509268237232316281872655068060039022107421932482800190291654664,2535528504486444589916928030729,20771604173600434858289926452820018,2535603465709184582953863755827,145087628528181715435534516,32912576585292528793781,170160007675954599383557646827228248423,1881862310573683023905181677928,14246876173952937125573717316364214538546338623616754308653520923062876531,212295400209463031181517373584727890807321643403854554130951649761,20770930598802252119004061060577768,20770930647161056799879397255166442,17525745081562569861402293193947632,34481354197818772744836051713178098,46003211649662873704346453387485126797324199360227406617197046,751350324622488664204993138163310889177495574260431351,2372687601707633150231791643858599874375566744901676861486285512194556,86237116510875456670931162495859466366801225988607]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 9409016050192652567026653400603954264792496641030319937037588026121978007872370407385150504059265053302556991901774302393610155247192552797278564583645761531281293744806374369113312989245896170334165251812759145436210526455903022538021291880133376108305789385766857915327900754671579443914170901310145047132989046718361712673208422746358911215444512984988701558002900784720936743823836341370315695568746301463473444711773015617313478321334089042200739657879921544881069775692551756718176875070138417697572673942198612632117446855536126070076508971267769356376894134086656867814426842488760265333204520465852213413072144243819745178482351789511669970896949722210041678308785831603123998264387040979656847826635411621542744309616560151468135995730970234840121166751676150352610176027278141079041615230557554103187572182475202771352297593555801113489368582970313944073996883475225767017539992659213680071154367343124002612965573432424143226438815410458861564508959787057985606349746303892092751336052417074742063855821538923357635471207751526838536446916423619960241506254559325410976810547855193197219223272320340421220307938786821296018420246147661306841050367526921899453049367687229201175643961173058042660683438050700576625284359478317403831460148677358195377809796474693796812898474039656369126421874537043029980251953514177324628448454431774586146493776620006225562096261894789152671089624371425920398255839007111875507346023898651212667320335087869782440795230922898227554735698122871507847626054651721738237196726147978239677287650408983559026709257644607957511899534821909388340836851352223998720010190167256207839877530574667395076368635583375535876535540208103332440800613150233683403121535202042056849544155534783993062649997601700038732714057963455896324362803656851803962237557284172221300207257589546927786322675095631512826684459241339834443999819570670190223684552844897762433294640527587879227924430462521315241539267746553206183281250831825986861761753375244376470690527787833969195347306150531128199302953620940916324852257895534526133054255909799913872726482486034617031820649219392967780430539090759575676870021185210959190892140789202438160489920840893687938688858937755596362517893680320033923684010218723488993005688377034117264536513028565245588820254421186879988459727494207545811190637877386123925173028608647934745440613079753066026843735322449807625438506107568364710255832730829935490159492047889581104152767251494370577310653905429533724164101773978981365893798927245701264718754960852334739524319089922856504358931204670789234784178310916474000796056977353440548130356323073057353500446453309296427818147426091168942386045429274382976627960872625922681010519618105876813229443373905677873209462455156300231023372441448985519962973419069668459682824779600728913541610985970554189634263760041173614)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [116982124892793859618349904158968527432,2535552680640932999145395731018,3163441991461042983575010744213349075500712314102949821019,2773165830933891100104580151900,2941442254491758925938220612203,1480962036207312209763627617317582427863666,494459220340333252008131190,2199781951443340663279073203112771408050838,751329132714942894921495445884022193437820394202675865,14361649598330299140438137288276646,226092742658603507505674920,478744218009339546338572976,32688409819026812870753689795064896445018077984629932637329778356347157205,47608703009151820521045058335971145073841179644135014530235185,25914916794048864879677269284507677460177037544814437067864928,287755042612394525196827489,622325192080227,66695971759503066060515785787399809742273831466848452174166887,1010279973198949717154709289832,25914965845881717673525070017504650254425184632708743699839899,36454892064130884942748,1743169499826339705214867356574,289634717005326312284154253399378196554415644169660986881843870706,155288117483128556678182555991976916706840017058811,212294998376848301094316189978686893704247854292426198951993228286,12489108829421998289011853679463647291914796031]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 17752872315755653454935186163810173957200941552013499621160703739329194705641131111265379974053358456592134913877959845778084103434685433880714570692007783618860795144277002482120085749041442740485245443872492827793035060920577637504129707787097263329440782336945265201325427936181313857414525976272309070872742564034330066054615082824509966210529670410446557151473293649938460696643473862198886928483185333917314270103924934188303573994739030652239626619932357896110604090675769480548144196775696428792555945475883397988566040711515071227341814978258126154804216212897601543392684255748804963993606746826464055688034069551708104658616860538003510377857409268221562425097396111874831331635520091911734509048669531642528594794759500896873113826730702597026935747245206975851343353185091606505326485641089122476734296277474672779120767556379470430912464016741798794433704319356957149796113895981372684762081123297706251375309687857094897179735632576730682166815113872923801602520949602648906061685156350120556833805357511024589632355250995630813430107222256150791882568861506997422396357899466256822512328035690281339829110325376326825625231464725365599959864294817185816404986531480569541415956647298171124329370585421427837707196870051246694003356976383311355408918104049344103812088270912647332565852662258837884350625485275685190965146157001953392112323037673725544037624607786080873163772178274805264521899762970847509767262280446446826770653765938126886231826658424540086236940589645455117505918724953468008979082993488653909049621526914127341535562962210341490168700718386979210074547325687808828470850137559664000185672001599531629418705648711947290892728369792194690594325762592314506982966816545237144687714281419945709307460261312414716298311956149956208556599555219560959404305962368294762079717905138007733868900128390930165714819853458127992001999728441572810777691717554461573132126347999457389676859458490270722156027195839597522827222811393160568654191917213534493654474864644156422409671997859678381794450773682992346391281751219913226328555956634268768788135280876648726301161409646333366488845391423971082125122276004214836622044104576808723676503409403148292902904696509881626911559005947016820585341991796268357438038809846785081236177424251228864795911555686475303037701488760536353017387258278332813255963040127997588548952763130300838626438156848045281215731785486460276785322898015919425230713976411985071697379082426457393181231913358145152410986300647952453279792510249585043178711254074129042132022438221699891278260819034730156469628952138922952444809141076033284359000218074324309974457785255449871725323885846001891440770561917786928896313837039684476718426314588577841634482137429853061861487188296656097241874840966828106130718042928753341181537669144326386089857914803413754721062064481441707600549660665712177687901577754963186368945157271925508105944730929706707036375991883763189525)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3163441991461043076132479160706503595475057439074043509806,296218853208590713466174513,309515706933037509659868218,2297868195459395320595714882621,276869987977466392628116544,1393960089262559605286019512403570612157517,20771247538046316276917785787776084,1753073018959742927106822650977,20771247482433072225380476436102242,2535552680640932999158280633445,386162352473271848580771600133090642652344700727671966,23041728506160582814375937237728415,108811883595058157478624416,280501488703543869114432677,2436541660442920478123320949926,251485496992374203538488487,1584713173616931104166351748271,35273309541544290139327,766326700799428642019045949415117733924332080229530816,251475167031865695418203329,271849842308348878105398452915687079112,280502965019552500897037513,170160575741942701427883726789561302219,1611646414867395865025130611241779862912205,2297868188080697655921077927118,26936109643867417816004706387246287,116986019511614846988894348359062011088,2535523668783166127002182696147,19797998999851022399842955099651286,7552994110205871209387905511993074316239480990675646201049,1480962036369571486592840944680363419188450,23204007588821794072146862932442341,3405103981626670310,271849923358726488167452351024326720747,2535523668783166131416336448750,70708437389387032497872893308545983673584924029340539141962991,116982124813525799748007107998765300998,2616091590459064469972514145845439784885688231646909870247504016256515530045996304,1236319316677969692905402642438699635161650032383278355,10127107716927047339176315728450062014253182504709430328596,1393962747556390950425805846715672229231893,2535581701943721076218397474070,146521293409884214349254413721356630954350773222679,4090452510711349750500437474584,18824215485364109212669879029087513,3351067367061077275,960756331721487599363439082780,35274300280681995418909,25151356595260045214190714131004704,246072436505470867608925520423062567850183813443408653081914038075218465078564,19878940413349447979050687999556902,146232849076444754749005105380132175143,25150772283934577445842702176042281,20771663582627454856447592990489901,32174868870564991483183,154186716928709453347878862519171040548738090735136927702186833635628360179600602070990134,2535581701945162342461251992887,2297868195459395320590882585912,280502668574522663099448634,435612609480423625351395984278367959792957,212294998376752513546120861351830209142004567332731131434306288961,2297892379880042874415964503362,83315138945239621573268515458467892446606867873091,1023686345880003329135824865883230699011399,493255017607856600916868424,3258364577135964831657002024268,1188557851574266614815655214425,1584708337913652720420739038567,2703814591037694692963765501288,5664824894365405359750416355064337946896514409,2535523668783292317977473465710,11419321047247877657169244535457256336100965750,170160007804746309733950298845922180472,212294998376848301094673001901863383714131342745199226437838781851,6890486114085509497369246757736036825182621031919991864732,212295601076718563555301859884802603409704587539658307751207190001,20771445589113921651281926131301882,766332547742690950351126314485449143200940507785903615]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3901236428200755683026234319769431341552169408071496754189945105964601394039541216755011962802956027382993058867906843126988862810026410974424423228746363556831807077123924967097042643650935024540896707401173904267219111142242394499076207184325535641895279620703513228345903121044637054151450982246713264079936803971517972893381128619324547419081556446446932467613336459704727407865082333534215563917140642877050953815153025307220284957625041743840428598986379551903124580028214681536847477917720642439798117255509521430774604132718178355427063448121339757661039744388366502419375059093177285994794783972562877645228518186997273420446174822441476828761353264519775032061808661976952229053596389016591006434237461257628140468252636927692634440257924347304188883111748844702349075944389895722185809808189515446675640376024192289669925903748870357290741037028918225762742005514397111963500002966083922142773659397419357830540669463846655316982559899005755721071221500648327846049675996569513540731034176724176462980323179779921704619608277133015032799471077685243423028005579538665202296419396361190940649581059864511051683768694746582448273322437293123386789449872440471654761823357592128286289648331236307593537084296305224574869930675292012790953927262605569599015394047231519023830057992943564114059154637862154750475935098577221418180446870673438611671014615817692545921182626840868391800829089818507524457179690337256289109126694334294120260094306482503062178985780313479844931994663016101625312014784663579744222681421003990998245896803603821759203188928467941918005227483766822093693989838803633852544060306655101622120000253562704872875035494719656383698720503668798130532388077559023839119267098104294495685343614510134955291300454954673038164498643118880997199693025164555945109258493602026814600921996111554856462216662185683090515599232950730432441543498725212027622979878909779209847768973925242899715184108099381308079908675136900470732973562960949040592594849905077765819779361996650328741033376246071435972827795244088345723921247571962975753914486624907041490373262107511377541940391046981330994080242723591203642273493163203860908977479370145266219495824040361861038431578651405369715624141737332848538405638396336128970657960794334476027671296627782404935406797665113630632194077497375367196401537640157263674220708132627727434900123743839715188040031043543768542055179310285942609856441870857186364282641103665559129755360277733508623492822896698982086625308585871770083055466389059713582473925301917757646390653396772582456621017030907327937399402336175339602120579168602333909747317878955840467606112879930031183710111297521255015884917829714339451363268959221112653460040446006574633614729792509604565227129669668918061414487835548116944648579028006326313409944112072209016765333883000215260478922768652137282442154779045698957023401224690999214653236131957612866984495764188497605324503172730977142653332159822328076533857792122265229047422851165050717046569642792988317786318442615813975628096981227968714341665769473752742961629582852950219804)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3568549399856509391258069347603391109130370587,22717170332376269857350838571974193,386162352473271846586361679174938254680220675407560340,2139382854883768964110349516442,163508593765405176047733093227321114268,2535528502124648845738643832502,154207973474067284493222021660926557924,144236166980873851218538396358454034150,170160007804746309734634852586352262960,1034583356258954466455254209264689781948220,2159189892855481396365043187517,2535581704897362102140314337089,222468326707328422930038594,309521907417263582159519570,386162352473081283808425669492446298056894945748533090,309521907705419173803245411,20771386281640804102818834073665383,1529962695502365164078723054330320531963755,699365351778306617146429243177806839858865190560261067305545580397,9168689098743699700872922152517489,22716843513784947770672631221862277,291286649633610569571226286105064514462290184342726565292597788565,28272464975647957248594683504416665824540353355516278487131957708206587830,17780745557974592344720891126377818410899677812304451284788367999344263153,27436949982962598170623511445578945840096076162247374490074378175574703822753428048238309212334134520914449437824068454924287]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 955772358981980272374757000897249532368205031075447251540618931674639948207499067909120756564529438431401419947999390348324141983935216685738388100569935038690617066404263419639704397386123561344082437736159509660490000011794138278352461314990770470653719889602545884244161139301024731745051264417668037339909248705682009776609982087551685819007592958294356863458063593113390307707514306039106479792734119519346106930158052319876859955725534593648849946144917094048550653166973130920394709571088095723996527199494041853500513551011077589971752794515658294656900812560261199351762610085690677699620136036452805277989558161717931759332184142741094016752059942074227789984954734986817674305110591846246343246924865318794431980494512148090915962505732650021486261339531096616333427459857436149764480463225691194892943797826745222171472852446478312171914982546012651683123776685837581983165359287361623184761899121272131812378158808543220551131774216777591137207155558723533180493432286860390403372898438267951604059894164189514798951107941513375898310002487887989127978938164167295272037886454538002475103857042468432779531937823998225797392976148949129745128421868521565681737873673203456105209611413259614059234791194232023697837236034446226596616867423053345561461059147423155006732130541645149881473548672055365972312943359187059190485662547797377507729408881513442891932238710579478042721120639784603199645438710854217131650200344476322697263353434253188088087399790537746985739999541841763120463215415514917453735666561913276248225108753627478833293628317972850100928648287439300966866347424503529248872324783716023807166156489707723737115314405920332823814428742649555122670844662170083006981706817793251357974902539804847006133606465213339466242154098669590725072179535367989079086045651627899315009351900903635238402418448197332289890958461492691535409924199502838822113620909574020513176931429286312436472834701265303561506338293972820743896403828650806329867364336898818120077442190138082649422648577815470467310546744664489738720581966051507829766548131778375314791938702926319280286129808966230545130340701793549422736583739043098129206748718387145208376381600613301672521851475942368698409913377707461952336003491443173717355904219858503740908996890204059585915980228315934483737171164864143085292400306640088293508136429129190461716514751512485486445571721740756118271657301943852700213118741668314702496819740221121151907945799442621152121366160476877127912797106326970312261093791825148181836380500702263692250252224854756795014000028911010854719382237000512681687376460275841803012123106447967370488189007711682716859054299340618130564155982331366910937025821352673871219413903952514487353758611263217595141713529753986261107458006326108483143621012283756070290901651914553804207330328943283963463981198324689369859204076876840489836043931506857766830595866930857)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [20771485312007357094035523580739615,2535564764881614704620713820362,149444296684546020185661783386789196993662638309594,2268128614394079486478650720586,1743213023516740873710152991087,31879288795743271534966,2226988590628993588842963567373172275888508,280490862370085112834703741,309512609465515735003447694,2535596212597511370632916124051,22148936044882700998802108185854381,3568435050359472563867425660333107011414868400,164179536538728979562266101030691291633,386162352473081283808425669492446298056894947627581941,69429624652340016484627040102694587063431835697663]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 21628360091144420124512582555861154591835857999959870755364844267858486625678690984657306105030282109077001804157949883534920689724581713790310888486413604212643883762317072693492916926970374145360517624322183131338431226603378515405895782727424580400866396897292490087744040300232905695331326547578985878038408875010779203973064272480322441956502372376255143206814565781279399059762792188762821174831394674687069564471801213463472638975067882769454994363330756024583406809636741037855824166084579549222398453567266101019776073899336576040957777375330869320439819196565926710431464345471275182895037530422592209018441454957370832569651923358842231910089194615835052867622799999211412402783605338766077729760129120043045757559432018124178208510877213167727798567237937230115278884299538010701763759824005032723465213898348671905206262941710328521526906322453841573369749060794504286947741498264911391422790526094635041433136030640013417674864511432001515565493946130909092482732898064553968215147922739505092655076191153953169240795137127556968240206732776381595986312335518026160363564818472431515783356747020413460025742100584842716956096368759371616891120082954255474565835943310097524826277256713353329170494129078760840748186147609041397566426938986760449032509129954853605790342814873151880616283106967615380491525113826291619291847923168069768252206110401428419513278633879903501835105835017771596897927776978939674895580842224620294553075169507690989120253957019058905409570327768026697823307910887477214392630566820247931947688980181401223606275261219362694690087947479093439549212001742651518193195925676860029710377006770992630489612433451330274590881368137966463534462711178687684343928272539829142393798434430919170610145070864960315763794773326097245058701153048351960489934821744218576761396727425454001825562096596601278270951058183867696682177879906557218675967642087082395290919253651137660886631998536408495707135214962509229625334597271844457064973217631842214572895765101622305048696387743031348020506086223505763043740607687290975852268397818906597323499711885972134698253084778176346046117045472906623957147283051273782330453691093626648708123212149114128151078487300157576002682087378114114991431288967732934050007715444751757073613205251362466680220769902017418454170294008644401798799736629773665045294905654313796827593491353034992050263708529259664583687598146909978813802546676896924538758969669028635055571969387551961952901542609752489562325779636780086569220972793041653508015349442905231577413807393059371673524919205726268561059108416399364297600154862239172232926601683046110949323004845076542815586604488335840291166078459814580393018209552845010743643203894463363943371111352584057882664277810181648597505251665849805137450747508597570152873010677226196031055574626639827955490892283802998380645494352)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [23041778044314926180703755565580861,2535603465561646663552807682641,1393962743823853109048822445057242869580380,15416493386684441025493285850727009,47138959042124180152395711607964635993273308234381,2535569614458574141591336665742,264768922135545932574900884,166171349855635470210466703238920323733,1611652395663130913579111470275217248633516,84776729899882874480719795624499021170569707930292,25976006309829151572663,386162352473271846586361679170101813495915431552303800,2169132100419125493993984377582,947439165934568975361512317952897275806454,25975970281032132608761,28189813633909915140911,144236491499417837795752307691109630787,2198847505330006926880047907671,17850233953678701024757182666130266,3441165778225152936,24075205637633388898475920403604311440408338912202958195782982009975161776,2060068843581678920363030365107,1862070985980790018852441047994,2292217129505007846551522890952019827377085,29369937032005395727294,1723405985545298670633683403712,152342364289698384099099587,2773168248785530329362929959876,25914916794049230611882188310045004131375417733322499336389575,59769198393410351580107,2198842661361938539009396327373,28188949050551585162191,571739811430496756888051384350734519684464251423114208,264784566704113803028480993,386162352473277291104232414185517227489680519332053987,19216376197973295656495068620365610358795331294077161347012358860666258411,366990707867754363918146687288705367804835934282414963353717720051,110418751385628907623838547006603768604926386430119166767135997093172381008405536742523903]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 64921394727421174597797104528022507923820440934311154884923336320552605647145433252858580794134035657073838160462854231033933222040542677574441876793056234856583455188823140501458379216277819219046998924668752039779898512818514625950755324228693586341647717020701749852868171980511851393220030320344130736049781734881588290585423172080278442968930903908942316036719162258832661718128472389645393414913847549348864975132412390798558769587704181164688050646277549085495544952774134825880957949657728117881342364568346055617501984924188510889075492038415243231381256443029768886503083667547573982386580540468337148878076547089818126878229982272385989248041330402491487464685436735956807506545302159561311657533492600841566090708433914913231689981632548936035248430179978556991011330510310058422468390934148596313975399261991375631978517870110219906968046863994907595228159886110777146715698285189890433276485701716036018916196947210316304615280308764909304895931949628621613333146021078529925900978517494370624763699725808339945227688958882358512450662805455071316556712323494177615213161965459426121488463404062915369930255313013270516701781044654000403240650533273021727714110345029203601602609774643387485683733029930994920169680142351144631967885797131853914452804683636869620340749748203294728353564065589699190790029331799270319902873480313799344695175216442773544990485145847343536074141582800590333300513245698841338486730129606653751015599566974158134020982006008726898367650530957786511696283812225574438934381614150509102460721770060605331052964073391992680882420315749101592587290406346024865491782027909822822862585182577395017871078130520611978661134725836044886880362233069878107633657666054168817014752830968387116361090331444951988555216199277847434387677899998591969129806719819987007494999240632832187601884651046639429864722367359015395556352868573421042513537020866734494152012112816719513468596361639851375865497198420396184942220891563939223326072487603574075409595799456068086322378786372619049913515482044235153431893041249871789776969502901210558547092164757958573844645176625151124253342137040346241736055123582173845188323301824140913515398477736174917168299697822743015058025441677451452198217304273629298765193735147051264274533707961824654438937292658600228981076368962948652844075596251778237503347954870320241041089246691578162303251582834547244493302546066196511567760516000083216350762469440172464206788694664483151857838913731437275551574460684686684139513780795896353048648437916765471138972091454705313836870197499497751916125355533990565421654421431050466117732398668349166560999372297896921884597476779954754852763921606057646521204452745420492081127046674701989037968534823555195439496265594820315965279719576502816786647771183292601172614689383020240054358729899957236089979869186362400494856751104637875701221551886847646403135292050354131361774829847408409721729231557257659943994799415780765852491324582198435163562661170803908277148092980)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [360397640296445334237221761146371459447695519005001348831085020187,2198847504887285069111018669085,25914916794036075536045040972691525536062891902136207519466591,25914916794043017981043686570970878440816034165434599331808447,268524826534798369910125298565777966276,386162352473081283808425629872320116264390267605566736,32342791582703640382954165466717115147010832858895591353304338,386162352473184734300592198016997175988652629398078804,2446450020297783202459045610838,2436527157022632128467778356654,3163441991461043070687296675993405181785498827407063467518,1285060426521821093257568723460497166583295]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1103185668877703882287925498912309619936747265844085539608445420326527431634605584674907056825517416099095079274577106401397059537695788149698909224554698507594292468429373407502787695669529328581980698007290679594107079763524794497744707406192734500996248621389430620353048397922343421218531671567642058033009811719000186300090784934707708739512104889385480091105845998696744586617883479095114312056702242153176239101135224269092930714743026307197327713903208076722787101386201848108364380021157234141365585767624976396051681839811908965408134095717252364997811628217302732827609131516320289642461323803551030859216001067180178801297198121686201155614733131878108813723242221819233130504116634423967003416186719999237557900312267380568609280616068162683383595511601960631712354939387633173081569887214867983166986059216242440406783970242055428770503781616836903940980544620899021687921455784814811544456278908839654482310713126555749803039492277820705969945444364075856651351806666870725881129187391006862465774933946895067479283292323278058463138520574192325117224809345841578984904452898426742632979231245045534966785778518533217432665244981839949153441196923958013143044782464727825737677149425716221702280677963842154074030277335713628563986428478852821147782754487057801803791108664092527852411451089469345216621508611761078163867643048034818428132579221815282379867871405558991323761228987564442548208429760335327508169596966766887046095117359251004772229639562828957287511881162800825842165030630772798180237020961314151551989497182532940227799563507972346786784472294960478561221029532886031470960709308459404704956774764913528562008687738484455267039556373029955058300991442204268888485564563046915109713762450102233295889758541059756598797880637163020619762755277828972288832744723547674217454739210323426005008705123708122686933406851443804104789767762718230951936356964723744387611600724958583691321198407938854428245695813384847296053622620870137701313074525529088693311127835109297353501169118772127042942652060265531812165770399785680228048745925493071389984740033144395711789796516973696919499373815311312881129298172935574451082030283983904790178557583918143455252278387093282134672106775884913649600641953909380513155661185631018478337042575669389573036272510217572810132965028547752677729082918407943188697600896875932301180319470404559968682730938348429681647694165063058256988134253101362009533323716822474682982689919997599929566760543717399904512474968060141451986236073723748119394439590564139203715457603294476759513626788965471290257810773152004765506628181985371189180714771390107430987795881401959456811640843221410754540211201398052482899440217035644489842312107188694533614807586298217758131639053315912473079967280178311643331589763520195496192658546001789683943572033583946771644879468649591269618812720714739186320552422581974565058106250635710132713715148514852356785088)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [19311151820547979895308999792543247,386162352473271859214595586221877286769811954421941784,269609053821613815522641480,269190737200433895585316000263957595723,80753496570066517967732474759290579150749013952325,2179035615715858066552885495686,386162352473184734300592198016997913948491978306176905,22068054023492532301205824300402570,435613938627289794823138348901514170615738,2535562359131760278014008444861,226095251956269072660350967,28272074003762526235004855261957524339699541324580554205848018076597176316,386162352473184734300592198016997175988652631813998589,196734181868789448009712799072901089278,23204572171690206128542518325233663]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 157230024628299640401491361849132141185310139891731409875884073817227782538613410285019647614929778885246814744668292547193099239361859868548954460314636249891104969471727251056731762648215674191018907240320160154219485849315918818593085579421415203863196943466151081305880379465946027949514335172213589913780250840734182863352300788846195345839167830935752188923928726771383336043532826871085002342865764068924229079896693914068437520333873760529088446871951377937752879621978980173353339355377613617585297145055887738791531838681931632283468911633467594033357370645105435455716617455278060493688017042608710499622766700670041940312045830765221572449383766677458468291558346691681579967142831310295421105166552461669906872902686589342412087593322217297397040076328587270926586681232450854203983365568167832994614971863071204875211472774939164153707224596472049976804238388046861728057170639318346978543013412630652159035499537234249266613325686615082890206573508720065952549116182816943030670677481624263191107896102989664371119104477572223471058351692253173630839380167845843304663764550316818351485401371000255720557517628782076527709172004382832592191790344758528294140332615596210063378575847968181295650195374894551865976841881591363252984976426295157045470135013157514474252009430774966848392113536441738372736619695929795984328768063689533600171833658175477627992916885389967235815995806699418825717000376520867325014292518682843728520679917796752635607471348709453210594662668895577850916364240337091627781269343367392141488851319432318766424825004791698430926153015678837932661273290391575358283529262926119150246287462160856482001802602083721234879346727968046363077028881925955842172338394568898614353744545676104916206487681631602998171295399620161998286559685979234443159464866867141964840995664880406414355560979743836615426084568820714417376799056668946355755861266652459818394466939829728233049025814537930149547478665363026549146736328518339306441444381170098112615739111824131903031960174366210663642077984963886196111569297626307464404069710670441018097010770121281693945143458628815469858248203598777124202835287695351592918708764386390388376621774025479506211652687941568644100130692124317492677319974391953644611857818159420633688134523970660007536152482215065267569413941185198664151603162013999495372061653133038538214940495427379835693251912793305903101008144263893326656122498912873230689163535890134841397455720286462532535550145773519153536977746168428871735056309132895138221737531824968068005670376089880613240695676796061833462189325959906298880982897788734396350849281771632585869165720279217804967963242417971434312422506319977799803176876256222788371712795102860018130022377709314454767074944748766824169013820197760367826169846966338479808491683395461741670343685487673654448223110145352037828597723793424557064938511172594979848224)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [32912972882273091667983,2535562359131760278014010017809,2535565987089810742618943866902,2535562359131760337401865586735,17688400557238106838472456219150423,47138959042136808386302758546996725584552322615384,14280549670473979084806523451885790,20041160013229276589337020874377441,736405744045917447768723544512428948840316305062512878,15497593252881559639974497621657842,7832303006373052483089260444247234315174945707523929227250900452882266178121097169145,2911893118073358664109360352636186767092424161939211983119590084528516,170159683157352583333750468155447462282,3302948921625300601233530933840123671952076323142897871224250367691150,3774604828399466374654588367859476107722893492863092233102145295174036,212294998376803402668426434421975449792608269291527014420731611541,2911996784860469900090016115694687880174238074298746898650981046897132,2911886535452478560842429892353347023062068278704064850007043174779389,10421355840240517318120568210251974768723888581699801631231]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 121979361781791486039091943680568877309838680066958312503482340102693729956274911113035441824091743494871025596420635398153498343290779069057777522612839564643256919340273725033044803352689969254340902035347864821873647015869711959596469190138023413452983378240342873893883454041210926955605960399109983866798268363728988591888245976181243295222779547629915525380597970444889863146330729478559737324673088101714655594031996959816141022817665562236335874805246676073897748786646154493686736080927023482374102672383604999701659785121945339510325552184846595437072409171670593898513233275280550815528625489259217955834927848132865372373360095383150399131955139661817240350908561511785583319405526349883571021127564059549613621015816546265045479106717343792149779684390152817724896661111075447210761356647377694854122677485039934671203540483713730871543870118698084542650612840232160933684913930829744665056695289606355467758911921225542826205343001391482903505507616746403519233459172690315472293794484126679806539775068998147194923530505606317314663631024976199737406882498862719572604147016143230347265227429883505988059011564473072872254896303667040471844232196297531757307460888792247500403577806879679917257081459452995406156650245451413289762810998018011121794229716316749826790834877432484036919177155113813198396159947006611824204687318750526166843236838908933393564340799629641302402564520335417554813479845363541918377605049984996047846674318649161141105884343666837553448813140923057854774830675380392110764773262139548047628393036735497425317595782031011074252472184722172759869825508026729197409519890493405641534758703013215108521779564913264597222667400602481483233797845057308888284614028423759048436023242262045066097588702698133057041152622086848091051362742355977576932511791957624599380198142377786978344711578539038070525314743281158716854127246455819083059483441729078806346142651496503902656910356680105682154545076820366765965443287577801512165659435376097704485092742117103534095319520748348298945923004972038057685846790496700709385512992378851109813603482244714158410875362828035378753408555024211617229473224992067037276160387816858453134648348668809550401449633141774850142634226402192252331241607689857576364231517172618356541420341334585625808467059598371786297265407567721933819338190655172580232290428041664653150301287055588487345979517562930599064015115805233766402168254683882211321597258958880343491867522439534443000875201952609173225426593857467219100160547119136847487529655767408135628253191060253089610130091020706472428524459340413459938398858005463444212361412977309179801381381594667173761565551867874163914775947273409072807163933734326068210775599613851564255392573904196367740576467980406622360466768625439233716284913748402015417635525546103418788586857891361409081024)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [56245994991056119125845631854700615040611102862728383535696689,1248192921265830510772790501803800682766197506598685498,2535603468218662498069041335203,170161468049074656721291742775500786597,309521907741423795257166759,646568695261838986300242326879350196683083327132093358,4315893605430816296983691752413534304870257523231083940791,957899239696008679033249757145089479871421024067144637,10348738259782078639028768099255639541813889984,292449179634197217008859187620065666456443793937450760298986079589306457675154993501588272166708910390321123249869003109859281873,26289110096100347956899616585128612618297984268319610353061963668347200730132828605439]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 403801692505503958818357342593049219520204348048954637123299452629609169720500175377760238176566454967673632090422569598126326240201873845147652020797528471407877586162559441917549384942843519652920804020950591527899762954892449801259480551242382120409415077961181513320455339263497723381492738728707793102582409129413771023017122394425595007829138539797366399629086411096313362140385464719020729333637352023084894863990817460007202701558051192285206952382515427461763301051057180107362208662347838374833691661229713967294843094747836617764238017071981719646703849275152054269571075027292849580303360025934776373204113700933465827167844846169376635692672315767433139164931930962872932909035740287541162014978153984185179697086885211510573877802733958657366481356678524529631357334010086515518859996926768289334419774365952348226024303889436644920956497924185805551156900365749935346877590924270238844489058286997998504409671841037955110284398835286293248510117924418246600537476641064246539624725960592840750714451009893173289594473259824746538475854607822518524377835346235827818714715588320480992971308958715483777794897517185891487434953492246928032895592962117294481036926005914616147543135913760215591185896891161887858864908737041781536360568669677891236607942245621370861119932272286348634738985486063822095089940061911348509781545067646201610004211871153122197708606967365176717595892244029407194717904893901463436145758039443124332229876798867905405434112210066393159252362138251523691677490497494742965804846722177852711969561012583339682604311163922954940114861441579648113867361065783480962954449272978239382893531782694320327457172797763726027314859375922608029228729302987430843951472058304154520242202349325314483863552730734194163394078311953208471374380935982440678699970610048340215118340236682753704540196173746838596582201695544004135230593542906999148571497530009744893374923849343520252734808793925146630721592198491380873076471513605028996943136268702355749201003094259031551711168925083366773114663994154467594202643096754697132292505527070155161420775260346529008921996015294767501953054592233480746926088463723450273980650219183629657686405549659698891717003996176795652740429258035703767283546905636591945267782414216008692670966123273403033569578362694548276235146560252840261839205435926360052772502029006234289247587305708400201002257905933409789402017175666273769732785894151680162643565402927994119892260113239098962578121696956068282310622833187470529568667704636239378634954563077560260270229547402633796347187807295743365164510885812203268369038571527948529649085760752290134519686985952614839996407978625513362131282307005239952310195533120275104542027037275697285970037267365590922070458632050231556031190080684880334427245146096547870724582072016827451979847854142418513)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [309521907309078231029599307,20771663582627306976245821210643547,47138959042124180314674800313509843927759960886544,14280401094698198382825908826819858,4169678255078826949257695743251,25975177541944599137558,365345804710651408652137600476839065838308847387151197670155177242,99387151878643816611683017543377010181814280736027,11419244813360536679435418180392394746711821599,25151356602514042871755060670057760,2535603466742941052527793949985,386162352473277291104394693279059951841713419259694370,3981597727599283491,1524524826205577481648829719964630221278616,4315893605430816106422243044419444979078829523928680189364,1739120626703141258618299053040439459286829750312545263858498786250196,17710892094937373625813,116710409616978027488298648484796466418484740272404552582295311293277662301680,127329927341113103801672393426439487594489673439541242478247659026379106036619725592808959]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1295770931013369050393238637852026988219410269418765555860674848845336279349080965527895136840706697664724117698046533816121785875720345987753399427488749864341015923336623599587630417873957045155352086007380812047061414281353070809463725554447313302002165262929885662713762346479431359815185158597536652664757933417596421098120026100856725829620415327625394423355108448629128423280877345241802387889656481290527128354260246663416668648111507055625618756308498489101807732316230798515530184949975671006412931042198742534611848042036035221604531565711547526252123595593192968288573052566259796375804109226281552135604796704052370689828761788876335175410869509808228634968408437297527662823978335387979705325470618981065985744996396141352918910063208292124257395323112290552710884429755847709356923573991181779271997341604210918174868117875885603396786748647612135806850207981634728697330628036322950776020515952584139070074138359212742434080239597267697739885371980688349783250882985098221025807065842336586215168717375994724871139917671023720571329053514982513255309745248824179726090545306313073122204372739561649417148136379396921458313325661261409179310901767734787029799852965012537497571066122317377651475873452942147897464294535212507438308090510157206734997503699430423407271081393339468275448935354875310663914972456496599849233826091496787785222224937904420921636733151504104678996932910763661948611655561788652922709341472874418515906634183137749546468606492169256430029617447311141470029053807948184650765539468120442910124282512344326206465191490484999194309566253383976279294936709305069328832798910647687372160241664913417868352460729831319453678890337191573454762255104168131652391370263818858437764585945680864725412347341988097196513635903047507933585534752217016652961901486131948783702012698134246278901756475648483762458471882601021942034694122897750773911561015551491944479092489526108573824930593107335825141516703099797532909095585439438849124198697432892600134700135689707004236267584543810487460756592636329917738847162878666004736514663111630184685625444282176302785215712423668124639786983999423489671875040127028986236354299924683904198528574727532699547435771099617295456754316135239912506044896201311783453529922017420433958110622399409268536025934863956463085274543763482898860869484225355728154848505045660750539649972647987658397184372018088982227670254384305456625616159075751848508426905361148859472071490020941663494683001087529738498453595177440793880968029366596921645747276632674370619265244996419094670077253483687197738837634606221755748226354425974559386736559098605828207876665137757327902524785402809422203512918446173614848892411611062056596341653554936538568726603967044187483655247208696360642561230345453746651029769127763121208005415342041192588428959833641074174522143441785)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [449248659065483292892332160222042707746650477112457202696481623563,23041728506160582814375937237733010,1263271719835512810675128654471308254138094,64311826310020925200316951340726598109481119469479,20771356515466616103215033063853992,25914916794048864478247518834274266403998184396469553579904983,28271292157080852414615323553765766206110878352059439456041481927856967657,7832303006370954069089127101614947247830856603931131621219750194704191651122975559679]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 32754764581527068775076698546160935242132603151877134205417071266537713023290154745724451668287808898980791492091635910762031239987830220285170934363828788591394864651740137667922431667625437902982287898909446527959787960253487290564594356685421407571970502194781284675720356673985428229269029659358260680690365002216204072319246265828348354974402861122590456524716308130416396552362958237490060882824829001771579583521826524097515673998770680691915268437872693766499772117339550743663646829399812802691300534339375580892864322379770855925522351489660663723356872029694876164118254611829280695687177599433066111313723580872183246588407531428551082893590599025905534652121573511892052389874001483233225195003852992061257096675443435461403577081252997177192741906765861975860132432655306025345615390369514061791938498448475631668834961443510797391410372773227219338556043697192149089455831771913323618594890353608914480593987473692213357008647884739826628487165093360572637517747940913360538963157546894310785093041229179055647984783924637358210126458944512866055116115969909937002883343961297255664920609940622506534307664312118027046119520691486735908306724858783542380070265858280864471743290490935887004667047230068091487154800983350493568183883541485165240318636269601477082669193031813611071139767104367188410969656355579620986677209205779613605778054185045903270445675463262669586350465986219870804630110269479880737603222514214650505192356637502821276451762355676088338894528363065426715136198518577137643978675084129481187060045272494657820687851860599095994851606603506706277710019048623201796264044285762141113127592651743317193418606226704195071342962849817951461519121585048428122754816531251313482273255676182749789621639384516320796040064594649731476247100229666903625340313620120003179572126036639708658409120035446523889750268540249934835582283721756167391645204481593940450212495865430008851137122002061968062899395348225801840409960249213113507114125305989974984377564202622525321736756209461002755003966762109194822332946678401024362261939369732201519342901643948365394785813272759151997728351649739003224437433597959329836492229743076473054368240165189116365674728638264752714205820736507825414454739079654610492600331597562589038072500734663224648972342650817883454735246858484813042714197266699358482301344361471706667913752240177956126682735743042644410247034708294047156701168682885528364066844713938451325673142211316252553519902007647677774959576605606698672914257529860139256168895973658913777888824381601129524283293708596018017444326916937477595151970702582937000395084033988940773775497961842307825746906991924336232195354613391114280607547230620542512712341750270239660046791795897456180136046074197773405933537539907473920127043758012943291516358571861)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20771485314429932144582765125324843,421286934230321867724797227134633820196742336244175189313988022588,296219737067098568934773186,5754267461196799354818701210145244620087579134,8631401048509159240464328655951275123412829140751755727359]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 79655660673415326970620158950452809465367942446650332985797039662137379031085880687122246301431654475242692486439874151987982124123689560277598139274689322734565388240882812050611483019553229036268237688496305961235545872998717473880568757882044854626498722633903744337207685213835756410151460624599419997720384085704201231219420934561164350531021495603054667346867753914565020946719051627079442616697057827705859820885618026832283156819099575437998221555186982902530905695232332842074084433948144797888157424898021676871714609072216196259248845078268881637018042035558648560430480748447328595696441565839567615754701248538822200929987179800143191591370530996711926088282164599643350422069130909832279731204278525640294363411274388898980150542469200685288481694918457992752654861369826560518066150068113367128928802289177512997020245362391304463683904808970859266633573978967402839632761893842838543430905139125230934733181580206433226562646605459742195265475124118907850114711192329381251010927357595401368345394451599153135081651557784465121508457367234235182025905407759598823496241177483002321604026971963647903532380603724217516539239957253905536297916339288479117786359031460544160420789724625268125258189486399492450017605932126905507276990083996103342536231454289298039445567431972667149191622937734095146994782734974777717489391616167848344150894261724080365822101570044985032983592383633430307081646951855012931870390145150161004556970894315556575012222941959413747324541493848800063710022418801758701799010886671984684421997276775276781603663863457090824055117828698337934730250041612072920527475140293875119668261743253774900270388249294376997664716364821181689078243785677865570527231125416094711202049790998456885594812725100639170301348976217432818666684974577952367577557236835265081493913256100481729587859886202961197116312881512581902674961408742970782222831755135892325371269950044575444450713865135530944284305559762075863250515707204239497966482050250794626559850110679551554063926731136415494775136816838612677818311999804642326685130505524866166256632277265880963270004230573890185714732282551591025584217615764797494251496118515898425504359165150272007902986575930895657184583275013522603088053271637415173234006858892057357576409925346905764180522824767621427828997473722755636225695408008622741469081401454118192709257337571273620572928698202657633989182852499716600194282901377869018690999723061323456945500777100012067676781322513727774339794765875712639678934123299961699877808646727936470801990912519174370436773852803186569586996521295536391430223072094449221637891840585536611553406466040205828627395857821064741693597576622886788969403614757643802501228507454160946657330647132345077083962899464319394306929715715629507152068275863523762997695102982096)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [25914916794048864879660931078435148649643221306539451726647870,27894665860693970932287,20771455562752376265905585595863684,1434200655930471058897279766858859284672160325651547422714003158977580829333923203195223626411,4745162909019589322424949957115445452125138190306477866410980218721021,20770435427623422701717239460549376,127329138131864786781442914110292694261696361583982439839681452080636549692008428210443032,26947599393380146121147760069556264491450326301558119350038505197901402909,579243519093858575703428813191265812902572667924326651345873621975,45058051418341175303113245958833277326235485002901595341526559568557134817,318456517328343593673559306495782478307718388875285716819470595731371579364350,3127566108789683679212555267456971520495322973296389570389797761143807]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 24341000802869861689144443015289476683092756594699321977314478021436024468605193878217555691083420415352986418861733285665510491474903188681077233090779259660154483337178060865530227258262526324316080756171548201510944801535979083862087038244720656187715109780734500688005430383270506953687690633636629196853301238190558361547453933498477221961617372751907251047514877381959287858996757735057278953736822421200959231347199173627223767048079209932395621557206469509592673383536576039821543353855312175280020355774537989559475809560961711752076709031024432476037619157658310890665403191608220036187025910272477508659695479589266472482675615255045339586253409539217925139511095365705721020287611197562074806748774369247612121720305149338085300903741628344410280985214578435932112751262886038946964134778301662444228236806184133007275357199132538969035304509123492862094725761839686971330844040135766699554876940796122292035654072344479937610127474013889303323126034327476691497507247828107258479465906563298892375891395561987729696755342536580363927636522584540843891619208521841682363400757930818424627031520874979252602464149438339685126582789923049970167171557516145631459093204906604713048094770100573727282863658702922882593686636427118363133262772982124565394990834579182897109400202588143733515099694747926721050819348805999266306613069502877851827167202146377901309396490841297018324018577379840363794368311761792364395310907496691671571993633677701582510034477257907353920447464862743886617310748427894578061903247047830987676325582332146948544452160908916582566448186366477629679514482772926235559229493086422564231117582565387150470516634212081559277925012826993346094269295971698673911720270330909427633940449889122368472442948317604487922279541985675689997753280526600070524285930313920308247374549666686781930556837574042697846632724775518179922396098861226441775606258374729701872247456241824863202721194903794085180024147496958951482163886995462532687309926636057265488371464057892752368040255001720640399084375574889819342079016466171947292476279997780152822638530200834084496082139859576886322919265824330156725090810553307462703620354602639778276516675583630882119620419331850757422932829501340478935918912602442815533474736670196617345806320461958355823146382817976107771213393191994034645739422132118278614852292911181263449365036286024487895353038043273036198199285842467949434146932716940962654128294778914584472482185791663237066622280825785347843966011274438831314679151002980296822544073934720511001264222512732004823820775614370096487915457705307028159510196827426876134066335241569146972562718533688995271042025545441870810799673606660093490627749341172248022060489908164319135380627947545249547879048440511225720375774435215411831976491162966121404523261826)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [25914916794048864879666380248766207423300842553447954314908737,3288255273339463636720512554151,3163441991461043076130484750785540606645901038395928564957,1743171918268274815214090114290,2347386998577932534333515519230,3163447979233608114430685182277796047959700726160023573829,386162352473271847916157602240632706200441170587505990,956091675582674963198152915376025228530338324061206920856615426527035627636151635,65887623256610061983435652433411866840706750340236160725636437,3163441991461042967235474875801094182340367775144337429965,8560118009291302131150,705947370007591428160017824354752825914390629910615360756257084882,25962128096456822802563102191670739,84412387617578275952234495687659541983,57452596160183633084334664879733446137685018720199996521403880,212878448613014907215124718761753063899796082755984822578576918586415063284565334512850431]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 725271363672775681940745786124947421837268331574724237575878542054523730307068958597711699217647407822976655329066963395966298500105826364304692398695660941747767421294555944170867751740439631070336821408736233690674912526907849346279740228743459634356795116803408053455473743110935342069089425156178538171238276870711292801135047226072748544243027238774253928499026907114047107616458031404363824279338997389471969613699096679500752361706919621965673780986471180947139888304519295997624411421295111676603822932736598999632540742905627460904681937746417031417324176351416266380363341471220470067140144401151846629283924471254325244256483732333969888142024519706649531423526038918576337152374555807754324947014463250113527835362350216785427772869406499976009727406741208800640459471240383111059881624314116813873362628609059421264773118983750691230725325219999406776481352876750290182667526916301836062809615696804111884488775511308541960905058363617578905369401291129518393888992668678791034453264972141186172105913484007636204677060875001894671836106356560004443385131693166103238055999779752661116237169219379895240026930519721719737798029025091398598171166095100544833735369025598899367674677193061466416472069129349219014672933711811127714618588467867236190731100598720952458247118757511462530731627312842635818920834310937909702229433314088507274285081345278599633780589659379182866844429345482935464596262152894555536198916678828031400331977150714818050130766023889159591715646069699453093505252677895395436568168621713483919152620945812228695622602112708025664604004216743557246468825582117933119667127057357132012643040370575755181944075000198887836185713387964730561911064063794257638528440031174844790529853200714122234286820958758543191671549389595333904948606400979465441315174216360342178887536067769175682458478375979277722328196710123446246311870168075511897701333216405338724024046402874007597932877781689812834783646579495825037954403276847679865232078834771983412013037897463995060384292394268780818178468642800231016181532933951089279055184246789394272237775466434974156875353028268616367439231286985213328329769300707650992839497700527263832409447717098612973689725644238746196977856920635653740520558356681353326004425193673621239130606815957463129028699441746760500909450534391338442452351927884783779175740725292619854097744199407488033000840558921903985646715640585652908385527324894289559785255824832494759930423534413998496507159402841111218563754235757011298735671852224226736386951516800324603043587264537784381842355489474249817595014971779577858513809769839222653777951476336323284955189449027218131616069405565133062187541119675590207765848284350574485596855459595710095961172954112002306872439283735661445303446378356199310044545186166070617184295284386633644030892074648902129456211539689784675043022)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [27599517825753185572438,59459871079574100881207909715008857026452673058406890582791770,116710409616958278621199461422346788932947114391716533942103249843242672543340,3774604828399466374649838175316823540832025905562697191486144200791686,6669806756200821392852687493054460810193846328680482297479,70125519785888246304822920,65887623256610061983435654427821787803695579496689616204027529,280496765400281483133277834,309516888965902470027695756,170160006784570065347948156450287408868,381792413098941478799622887950687186936224330208807069516038362899,3127643448106528594326510698195475274925515005963413394134646575552278,11419342829312075186717590380732059131204622104,2535603465709761043706167187225,47138959042147442210249228414319069030263919171456,26936159173560018332807480807151489,1743213021746285757411938293634,5675281068433586501125950211727534397471990378603878773186465179588485,3666765041730863848405014590281892131272711156754115046565735427168163,32342791582703640382867051186375433937375379802954996375574437,25914990365810370814014060393792238720816003118085813318146042,127327863084929358499930770362673821387533754237005501942215520897310541043631973795583999]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 27565682897997760817264651856027086037287627789686931916911975097903372677414321761750818593205686636189426028203239382575107985933859074903146364912594720623121547634637276894286955562217175856964230391651332612662156293938630320287307775201354469529461478676107122906485345349764423392559074503953192812291002854710517691814427456548847304502322354006802412779483156353599299374824902049966156118389862565364469780923434220162466460551429089100948450583147663215347564647271907515621409432652384941333662191957573443278103205950814441332826859619319677633595888145797321326133617883516967603140571417659472986999487702529271786086379839957327314344896748884850089179047867556725649527380048547855670565447829732157148141222281927600515607625846989326514362305091247840417665043517019961201420469579542704147410655932416875110329868748226174042602810403029829010685012590719774541964927405033041651145665964168751949629832986304023465584290580164179393373780136928117467420468624239038278358230606510032418591466472392725527628572860405522682504153866168016857851889720127721687909694237287207137561264502674225602777655303913716260731777700545196860219774771570051769196856333951141179360885030080590250387899779279706355987779592002782247050263948425483986034722598870148288766027460465944487462853480068899985633414176008079029228197384040589776790636938982218638316586490555608570394121500006248222267218571839176737582496991150280789838914953461532002854937891972816584719415655252920825178811342139140710476278609821273769439470241444211686926093515751866280342227820288840871801030735443076596763967760076926926511108815339721887080116705164261047118041018610337802733100615644538127829029079268295185467769470929404316040741571840182767170932245071332522469363965747354759864490246744064704637727264571786145589402653587133962609764842453898993044838154306511618388778162316709019534966116158704483442022338785193007817539323302043447466616994507199815982323139153639729319872908000083131918954155126398974385689792494184283811402949966469042308521219120716544885690700825363601276319997863093188038258314670376681780182093117866110873329308531136604958921892680403674298638644571461401453614000674946179647178944367936091243531564257763082595362795640040296491125690622841564675702431479665867085540322531248151057042775567827086790233975063495870443810511214958820651340649577587858892112950802683363834493922725692259323268660830582865417750015595443956924221308046777724017214730254596082983547482220188744186117978332761264807928023587376153685007228895634871519707520678640629038689462847995452608222364360401949977045278693177599846267982322065193878797179583294724384194671106009554221908455306320121540569066414208764140993995530110025091253184692495540286902664784499814818788247091491048984267897115706909343418989426076253277224562290229739789972181289)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3163441991461087568725871937057280774091196087674236786737,5567900378540984535474309415260662840432718305188778620519603446634562,386162352473184734300429918923455189596404102528718936,1723405984659854955095624931418,26936159173558247391326610479536219,14929576874268747151698191035422816,122301957632062642431276384615351736421,2535596210826101460411803916395,386162352473271859880507707846570501544059104609392763,646568695261838986300080047785808210290834800262732157,276872940141091724239329663,1452630772083477034336638297411947460597508371712520972647136150623511027562797461,32798837760575462406331014746886673184536291116219586367253349938269215131,140913096991397053834706485942074235293,166171998991730842394933623974400416159,9768728278642923382105986936576256969211337122,2642287068379139548171884903507329284027959161024923531240310848051699,267783453237467651037165151023441833289841537968186609283429803063350615300599,525616957261495131025161151706990261976331443295434675146452975292025050261067903721296583167]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 65057481018731572708541672895510262084557095841145116223878984329556811873067402542524376302600040619684995955092316017151761307784322879238490731168541455452357674121049947135527502534632851857783652921420301200072698479005407056639933648231724407758372236022512609817983129932892102071188211976952026368782392048685083279375230002987094959893418539711906951989196766493003957372837600522397406374662467556377205669337136332264851221494769374927029892053389744956065699587354071141481373112271044737694030651425383523355535984487376972102564601498125555536660655358056222533314558968937784925402709050015224262252875232219884162164361010879091324217165389139408282800520832046710281994731044874475608711851583606246017734922530224192002249260977283595625905071351200182647334097913862267613448256966404407113661063774856522796669217086908951299594832937459284069266605180424158517794868868687125425226409976483858359901349823184542862392422293795987221315132656192641726317773079164871318817689149762868261880577049217113617670205328186751301697020218519858657484631535690373584056408295303962389309340419484648488533910581817830088385181560221685100256454304649957981564217696185005203256395952472920648078558779557044891636327231912020646056607456053957749871356456212311228803805811028819143646509042013796129424165545679592133599800184507223573609729045693502058746360640270469408722985650843818006430832344169151130735760598660282637454477426127438710868944005992043500259935162438523343637681302570496122880741000889341560130222525611795667818951266755687919716792076144711901383627217345776523167091651713587043747078266148328017514063579162787893702609401879900988503497872027909693357198940304779621140239683946207603161663880605854457874929028597183685594224311441955289651846047485044352837181400258736603326865448657060174143615281263799741996345202551153898770158849229510989309857530907438826990635862197417124103940787978802303164498190889315794788298772117351325576992086115409357335785744573842405192305998500340033065400086597057734760125615574478898885939888975535401591347453822552638882545247898175939438345124265234700772785646597012338507453080889643785843410971356322869166483766257007480410612018253080259673569308025931955933381942117466231543788971237616474342271007975189088873530020569005733180558562428893825802380147857335170795185004028365333392134517462300768028661600084188791303444198317473788785270843108349564338481974785263640560949122463177696613452266571593109374157124655780640231364291364812418211389945479511173667577911087574476744094131851635947935188800728678820457864400647076260764118232285370178655536479003646886470186416689777562855591902449371811790366234294102451429910390332911314067281987480150046645492885709976856923271402437127373616787422452507229928996453782129408155837)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [47138959042124180152395706771523451679233091525212,2416724947964841431741883243102,269623073887671523579157090,54639056946797128939544760187735086528826957749794403965426276,1247988644866107429685209881190,5459836803252512720500343305824161043911692117903713927096222104115842,59459871079574100881207909715008807502806177307145574428138158,386162352473081283808425629872320116462542052261059420,386162352473277309713992282459954467943651866013031261,65887623256610061983435654427821787803695579496689616204028766,8042922760816657869844757072444585716337946004115909991263,65887623256610061983435654427821787803695579496689616204028768,386162352473190186794236555933980860813692846813174625,634620919733519810022005981691690167566325596784122722,386162352473233750912570410766799410186286479121275747,386162352473233752241798406551715283090093539401620324,386162352473146627992814684240825803056327459921419109,386162352473146629322042680025741675960134520201763686,8042922760816657956962360159646214331505808044029494123367,8042922760816657956957043004204832362961845506648572124008,386162352473081283808425629872320116174294083923303273,386162352473081283808425629872320116462524460075015018,1739120626702650833106823700108687052320511360855776357118135352122219,487095263883871033322728968387174962420130518866842488736963582828,65887623256610061983435654427821787803695579496689616204028781,5125051251008005619642746487127889958141257784657891777391,65889781025298840136564958404671652586663177709920156742015856,65887623256610061983435654427821787803695579496689616204028785,539751409718149631056683565067247651646165060848518202741928188786,14246916620455759795045636560822442121996112414570509999138841891564641139,85371747052231247349485856686246995524235108130719356088966004,664843301028846815130284479309208986953270945225104824318810086261,65887623256610061983435654427821787803695579496689616204028790,386162352473277292434028337256048120194160077805149070,3163441991459571118052371854683656345248656043074442714007,4315893605430816117314601855878938099589076479395695385534,231611788452864913377624425600042701429014442800029533307720733238044326583256,5296690751584984986663943953255135977105069517593200778219,1043070349771901201669938427970711947229696849020857906533132275807590858701721803134555347967]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 123739865162693921139773737096427337994417192598387470836147740766603845437839234356199224998748095688250705369977255673158890537367264034698544143472040587541467959610617370900370132559970435048956093473453737793552477538582935516840323231244430883711024618967939088531134815553195810367904351984530114386884695061746478550155371862597681339403623080856368304974129743764625351599927540273602929794526462090477068036557024526885308445010236381099796967988597742595392919623879891955097839659396364394320637569961420611335233401230837676752228051506140290314010954057399887778634880945771539357589898974057879048335346661493323665332960296123459428849372584964550934681213002322728132731181402209905276682572437590079695606687733971240111509732627641342261852572171759478848078993020177431592852447460414072434316765489114681944216155909715610928798922543400554501529802099980165025055522388737342352184414226673928389511674546287160178970698599647859476440053402929138506261373854704014844171589695659877710633665291313753686638589956432061547672876073630964279296794866756516064547757217030879925676165155638710722169915002795221849831135267228349497393304728012739358501170213670449098533166607372744019062144561753880776038988192748106710945563266568889675753635366263425642309782175059491799765196995602299632343408492173554881128517941822687465215961299088140400821491540825585746175459033032140710168443788793262835120950616465958513911488068371057320308079220748868163865608208083450442506809642648541268962882407452642784308961431186023838781200062573209065227635405874892836081540214846585441304867932668216819375388684536645302531199094274123027597284509279882993805899498913819256756521816095828871318855003052921240732842661886627505210577780094113585951370859246179054087163472586616856432150461253540483803973408759421451763482162492478916942267410905705662626587841148732049253121367867022149754189329116536188777700536033112318962487600886721668464406033862029282942031801314202069820194600772066664604626323299274549434680093443160370451897665804145936578386837637522342170971776682897090078252237429689114034888460560092405503893541426339088801409741689095291048895048203713231600492185623011941029094668149610147051980439049428996881150507223598398934361418114069310680952117731798080645568955288819698768277911054903986835273971452376745414504138906849610404752869778398083320520447765845379792602981735099854152179233652201500892251819582433244069244363617442910520841759635353788756855985474322608905339572826074952424765728658496836188392919986126712675922983112365274097681164510077949185383080352642259645023670765274975497053635174852818064324073760669746010620426402262306042973381316635055780516870968226949501577081657404222399405893733339030700927142075471543915072354597810447272913162987744072470650652725526818464896852399680518185633005570265544744316149700616951287114521965445797091467694440840)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [386162352473271859879209564304875562334704713110608976,2535562352047345801003602500720,51426529562111993473774209607758829003833598704798074061151429,18596047549301680233690,5754267461196799335009241549258233847562329443,2060125672541212941116662242660,2198845079213577821052893814155,5754267461196799335009241549294267050412432784,365334153649634912624243346607870862237936377025825992900237024659,2198774956203305768959934881172,1043072838938273435147112602475775888892641425307125352182512169630939539998789670906682891675,526587373259579969565126183459324853159629248815096795851101789598,12489598851316567204651534927809428067459489196,386162352473277291104232414191562594493554213142093286,386162352473277303732790899220534313244172503398702569,309502720425209618135277035,32617752919506143960556,386162352473271859214595566412417625882801179749211640,44394826914646065977566245569840497310446047153284153446981115,377243162594618116219770835491961006527805893374305170375178299303508062723583]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 17022041886003119339014103274867839810868574127603709834946349510318081591872255113036764525447371597551975595638662928418072330229519727725202215546053011955709949839429222127387040708764248926371442837397980361932850961660723851886791806886666945982724807764772595883201755208110915135316686717022386993458283960599188968688949798338381827949107622945007576975691983861041859852494821658261254927590579659435878178331580432571990356233076406846746220573348416236274938334831979158986496724976129947879571721907644480495473156196268030934170908452805515018225956958364232174265292483801721250900699305120088093753727244001234841830239461342718140535366873736923998548038894170018707380063348862267771111475653569182812217613782931782217345201017123279726615865682198419350474683807401247667490044034321561693392423213259882078178243524341788341084023571380019313859952412303321607107492555725445989963947624950133005323050182480987919207529064376811701905356586378550096103412843520391787151457265616048797600037081468800580872025872955171546791220117049158071593479349660064790931384682887618477128249523793077238807470590909476949800832443795670358106992505591355923857262150016388833148678063730196161147837139588323558129475969362349518112429012176691824938184187863987602849599668023239338559765157869703542201888336846909843193640711402659980727216586524730861171850467236966345208057772180680126322375465401035933907186963562890320864411323758260833835669112646015063708500203549548533794666271269673712119058074513513182882707654905828991011469636774145023672038450431429832197310132551091689361510899164877244607346967413845790660329349345644643646363714060214625715930758275973856707960017222669877102430777450370555827507248516421542028449821172632232318158960054694821815735834155735275921281885230791840900816755927150637250005869622839519814769605623670780649400524707859159636834083839614277857162819283470571615874070795604872317260732928695853771796051974793040518372473844173510655499529997362496304889662700393636577354996278303217050474139967997864643103665132695591834888515990424062254364974679653338787872805354660834171569213178961743659167225211710774319375634828753204637489926349172628880649721451417315314307976716944511456582192108728920390176958716383522116399438938898261880877269536329377302135750957448729195487485676957487488975773043173074409883638286140567217635742285205091993269204226008612171282601678463894242885157163977582697223517394576570007391584053579016097339263865949326494889681465914463350745455390865535918231915068202077193672603879599337317674186578208040317846546456636775881026284220434182539545512016003665346999366783655456640493351117546013352315597612744810979300641511505307280714123941148353822749434903468983060369871572753636640620209212700122204739114055996615445424317220583006359226428531024540251594041836127419093434462125)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [47138959042147442210249228414319069030263113866773,2535565977348776849022906818073,3163447979233608114443313416165038363772087583317160058412,3774749633804945067007547721539049809933972107500266295002703511903789,9930957267163432954237257877344829582812287172238515592790,551996445679233,43993411177621058565632136742714930669965678326506854899998338,7552524187739573587614591994415955420342617233569121263236,7552524187739573587614591994415955420342617233564826295941,7552524187739573375273742575426595976989771089951846522502,7552524187739573587614591994415955420342617202778500718215,59459871079574100747403438523825068653591867671255405392256648,362053791259680446307796785085346228940466917715546839144925978249,365346207622056185945131954961064696000378104052416243032370929290,65887623256610061983435653763207789911237643044786086063857291,309515707365422656843046541,302265252725779960457354894,297430876495940455572135567,212791016039280718981389968,8141002475432074892906596161527240622140684371900449906322,81157629520122902237583554603174925163984986123191725653712531,7552524187739573587614591994415955420932949079317620678293,2812717046425161880693453151894,62272012657027334487827208935463339543867230263546445557882519,1739125564020478445700057408870603953024098214617264053155893591891610,44394826914646066691206430128892966644077480986334428263571099,447603154508162080638126112018558229721293547427070401265390542493,447603154508162080638126112018558229721293547427070401265927413409,487095263883871034418855196385352151072894143403928646099793043107,47138959042124180152395712816890455607900603899559,47138959042137473000280841545272290477312353459883,47138959042124180152395706771523451663838049689260,47138959042124180152395706771818635676987580178093,8631401048509159240464328980469840873016339605238860439216,3163441991460329348838292226879718570795295607380139794098,5754267461199720110941771179289278106516545204,64280685212351070503555442316812135672462109172698148147257013,447603154508162080272750702685832905868084432442620589662949039798,54639056946797128850303669762359442532149996076919979526807223,25914916794036075536045040972853834332912118940039771012161209,447603154508162079541687662693248796632101099301075032614310731451,3666765041730863761594373756402339841639098931451052265650439365811901,59459871079574101282621323288560024050449106214816081535786687,212294998376749519659704567673393256705935043334111398757205761728,14246876173948115624811099751290364332609629068134147285320473242878828225,116710409616999422261689637884655012094891897641303855658578599742684897959618,2535581697221859084471705820867,47138959042124180152395712816890455607902751383292,2938897497581842902432977435314976443130924495657525202253171875077885,447603154508162080638126112018558229721293545065833116635576360702,1186988647245162187535229114956638329528079,56245994991056119616500139177346541768618786306575656135384851,421292557924998486498260492967758006936017884611867451953210679081,3923574746969148558681176815134663830180434708038569648058,6277652534437499203341575481652951108665797448925496696796,7552524187739573375273742575426600812988251496843426619357,481945150832886081593616988228646090956827942017261548,6866061968230014971534299620525716441023679724251307532274,54639056946797130411393946614475289959811060688151191224541171,481945150832886094221850875470961903343685109891162111]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 281552486413839862794220126186274803033899835479037264742095455609849268798460298477293075515837031482906068619290010719307374834684625051128840355690860049482289185663392660878288331584443408438412162353362204556736460054801664362809311748790793911412212288349577284164440354909509591092162894393394016578608000674647571818527630156015549096805176883255797759182201578400486270991232883753910775810522501002296572122561383007199622046072219456963986020660857469612351508793374529875042948242227107097107114778215777230076791337570008348078147470113544859192390626566974089426101541522487121979192195633421879381299609917060892026208417352019076162883443887529946771989259531826428502038596788766238507390067881319884058165726827629103036040580834404721847130101478548607807090169928095647435094153868925530078766754580753034948053144527947596887330984626362064311107997080008879843541544329378646803388001253474616527199780906747266307994797617959519653156155493533632796115971833456113703502183082391549483457564285482627844991707108116827501680380241099305234094720685724282303942090277438363770330410606191771609610335474339061618695901996458474878770727530900169677788121965433073575802585176197341175799935262975805296761824930457187096314941458895549010186382589263681204545380219238155733699162959092062375713320314635724120350520974359730148349748026047523922277148405892681261277978161384850650132825051040154243208524603272337901196957930240600106474043423852474664493017810735798423495370905681318626815812764661185548874196578544446518553295757490445333871705777358149274951070227125878591145642030279084753642409824098979569667043033153545752507216268806723069336828353142029648308075693282206946086535866565112536687281636633131855536407544491981971407159621192373622374572753288827315370528644902618591029439105155706587741312217424399415529539079257392545437545647966979339455811783395930161692725829775743838224111674888717742687218267245226959090156855381676935040794842520651241757431674000375527313257055492743997882467118787033197962759421530048839171952575856085822783268293356173362425244494810653173571260309776324786859295469728047171256489734748545512431154240800074152312052861448127287868682713978124169143102654402692337978838928271976731329229430424795452242232359676380054718584361938172609083685987315367619830464907111642514119524432690756082397858478692804078419313962765778065868583909184928022041534992298873130883360542270265617298104507291430912411562734092707730967480587022279035735216228109628727690620118188935430145106670419959224629640351675246683171527920730369100414869092783638171163629705522583033991328591675380087186677544935007567014573600465482214065038255311729884820406264288942642060805461360974311885087728731877278821700519310953757009289973047532903159320938385439873452922341724450696550208773634869149847353338098253003270218818384734553735344768876586124745720797231228774822054779340918517634242255592963093011265791928097959690962591665518384899257384342258507046167642904)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [5729200961767887738814398299503789927676298612565871473916432152223811,31363274520443024746195790396497357331253761710650310537714080964392738887,7552524187739573375273742575426600812988251496845842538575,44725055447829555846302726606070608392298887848751974483134543472724500563,766294909391986553359325909281926115261086177847107828,1212275057026786249296540268230570017433140523954299159,6277487897739154041126893655621851933329845107394133319988,6277487897739154041126893655621851933920176972941626663249,3163441991461087677620881812031823678082446335118403658075,6277487897739154041126893655621851933329845107396549239216,6277487897739154041144174187494341454697395289269767201241,6277487897739154041126893655621851933329845107394938626537,8544473760640901787652215896669456600436169519483153735061309244519171753516024276527652387643897,14246876173952334033345690855374308789840315062223078128228590424749728255]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 3028039620020796372161734737055865819011328152532636683516524884354591606949113255963661618991694320390321849988530856414445899996623289582401967617111571423366515691135309674677323516596705889866533818361390618810277881188396452376673649947174821256969820574264709025622394945540030150567443884188260678074984471714330802704403168974948231047720060730198255806598610861359542375901338377930364071681339294922348438866487294132862001594003743690195164450273938701604983873374731231053765172393880887280588221620827154585004272557999625802636208077096347833473869143486195318217510676460469282709169757840694260657108858984146075454359777637405379560385496809660420982158632389835562080143806961948653747688208925370620242147733576199234661933178717567490048714266962852464237463736184126969958012141895673296701332455877360280692678574691584987220801554776190457779874912453454221171115004255305183263070369355810304773125611636230087225002266206643463448191696564020054482869546910141351790455942256807071238535863026046196595168012955729522826340820045461959134815153880562182700372203004270750029596251378161187256364771978570239112367080397350308967315975659177694581453163382847540722631680943748400903717481038637304873069558333960420383668876987321315758248106545090155730698949284403008515637475056654224483445740839740942141536907270536963516020445969618362997952723280104947912177521849470848258219602833547889190634480078992588970099816974278147576533844863957983948295254785823099044357430988091692702749020397098252757483755948354299355752880713174403151890129047042487729134607307935254062296535150091331030141251861922439165312396371431053103026332276605806089025699020153559837716697534421682432475627036283680681838628388066581674247371029101293481406597080761727093450424133619131812248247632270823867586246308707062171364464442741962023422155939370058423189401230943000555195649534414243504044065391479740472432213040681574547576945511316292052394452567499417604362671407447972096933726528443179582388583835701940505266008608179471616554672604466485792876031598874438271861067338752736986735547857745908524183736514413671511064085800586439864650972166771834448146379047951486192719037006257330955483626222156047308247335586105872503742629462200474154373507336774225504830265517885519815555649833387051210219914850332088612260577543026250656560197783716589853308349108924901628813270086296720873347476079592398885390494812606354954178828955309855361633222910013686533252329064332389286183657142112001057770648818907507910817976428158709466810344394534632418960361913226147655820412738735383146234982462088238185946514452958385996137469965033318791187711001041769818448984716695835899915652119380054838377454606530522164278956088186239885782726827289842796341743814388839785038219904813472541946238294)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [5754267461196799335009241549258233852125733451,2535596213187284699647871705678,5754267461196799335009242139644120604646531663,5754267461196799335009241549258233849978249808,379972830949165625469527275669569645638748763345399861269798861491206074098273,56446862246588492999529470865337970546291133061358376699781736,47138959042137473000280841545272290477316379992847,365332145295853628625842241241428084509390573848159859930086728465,3163441991461087672176363941296808262668452592017366803219,3451274720301013666585118311028709241825956047674620473655586338333505,5370250537546547836980082011471939427520256044215589626822,1212330228936624740876992695222176596057293476843447242,6694326684854675810601693842929806562166846645782221906932,353023606272646216434213877,261146573588782730426868726,28272559429253445031538664291570301854794344141479058582630135516870435834,197232256156799280222384507859318440977105453057522900404432184602564317373439]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 7250448243808146538486110529269528654882245307300772282306008687355054580660473742507111430416082829819889829480333128710935915360945385409752321421558311787998961428634046249039750318289768991349787635187359929810653327211529894773926720168051769952235110165435846842531162678889640181818559265646923765097723965468868375268530739354856373987652871251625077555774940572742987932997435907434925048009329073691841422272909649883233880382504749231970786767129518362225448355252084420212174661256666685300363838632107679970146216103805958182717911767212280942982226332230687657695047165589342721993659596501539311201008843258883948456335916310978068138928129590160520259891961098670810227956231104558443285707334820235809686085425975148994988153763862923138530976981672594728000708967086632031981906885461053672166509691786976581912773595146243663224140265024082671619845169465066031988734099216082559847308104307556575922293107731046795639251612754899154877277381820012412840250460963584961032964266799706539362181192644743267607604525714330663581286954033467736761485388307433564760872313712099608342183777430059577311880450611906338933638700376184105466467833977736211661627013050009297455409299588754106898945455938639746118640012206817888514597520642687302492003174081764914168295695245629711732665628940343399842371007306620241251802017848153310236765395967174725911557613414684703946635384876297544048801629451459617929790769170074021839356693832005405370542699725459984997111478394011378240432660583018503361748083285097104953483713079664421316923462504187642583982733482473489504466756540575116768267838436291427817491802987540767943795765922293226603754247829127579401338920199806622209758181293651802858936412604155901301759572527690848745091404858819992912070314762644498777190878037130010604749197521519835617971942666473083108633837285168731343684579769016455856101657866645389935567632278907326521746458979027925091047673801053681149886099132670277243554238703327450455804204731312329879362233067428118815810754507964493667532797936292708509450300669331557382951150237503029291997784772334473454636415485520366722724570498019728850261950703208617887366532381186942910990818744596791002405250932564608764244212379594752939545078011420402540856406770152692061663091270409750829520605646859154022578208710569390092105698449880339669442390554127590123789269911519587486153964548516787609632097109996751285602335655224111297832148919450730392225127567873908839908713125936668242058994311980496244244716438224292424363294596204711973686783913398680655158394685223296048841332656501337674224026592110776281292847431059916142871953911641686676855808331719955232519984425692364188367179321446642583142213011199829181254157810735877124349148804017617185742528702442343138182554210190096672650697185)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [7895166225507037467022468638823825909865473275,5754267461196799335009241549258233845414847969,5754267461196799335009241549258233843535799778,5754267461199720071319228622101504020237739492,5754267461196799335009241549258233853199476199,5754267461196799335009241549258233853736347114,5754267461196799335009241549258233849441379819,10392849687742467258874469085360442398535280109,119848888528595236984532515146190266721081577661936,46003996457991479364224675123625048278365192319703667871802872,199439975027464236413637616709495189611063117598183753923281869999274223197932900399146495]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1475325799006430519387809776770476811518012938526663185627640090824540149976677180955759912602187790886316786715232003070741033823483211333710115775633996488201862693170905630906876181519838458642499547404739707853316954835171875474507485132426096157446385738055512085481672875565253930243257356193910950868603167735176145712649791264807796803678191826116728622325788909365540980062967003382316055173376087447707651934894759767761177024802871841959383323880933125374316701294188650760188926111905315969755030281420887550906556167801356267190198678512966189013291115617796533925888371769295367975973168816660681380590684761701606804801993274668526404474760572269888412341873240120310462435520738700105478768810682561206792970790537586733210630354246452743418528323088532200602569891705170121030508264552874473278563060588459302029850436990583751750038963596957042864100272227678235288707355262415165771973434253482840458580491846103266257341712581058107562535818660629508295021556297813692065911525727766106629732682661104716201072046168810470060460181351000877556459814312543506988145532347716728949280903395830519236514297615651958280461115476035334496748032135815801438178506525642009635766837367022721047013807996489700533882203588171710515714008714158721396646583974835031918968753640902017517587435556306663838185105284388864701237540852136745813055474510877355262012893927859867859895931581802777342116491883516942150871138788605517923437891628427635055697982244387392951615023400587492794768913785091784697176682464247363340745749455125374363275973878926252488857977888372964341069369052277332017661700388590850697107659773985599311664894036622987231746103312617150511600093531885808262538420961527851034156791884160757438753141120958385239641289403261091273172332260865636426523702446966535344271430190042678718924861259531582216831214362766971075433669950869345971702963314882157093307275739256929746784685489261205520572504788145774586659713983472737774440071931932954293357511887052220365774377672807242071800466620933295874010967965296320653889852981179582980217838412577642859170124005773180993759968114055051322051312253835411739904441509573165319864369285538734961145476077574774358546641555047362494240549827139502735778110694079960900041701419554415786984337236646313505812159727561524310126115335276421007700155945829647836333707339286172186147620846623653723050475917658345139981491143735754119123484384468692886570947630334262465671218723379381827631497695169045229690044470624120866127450609439175175957147459594567066584912058780180950872258073522941152695565987324212927391345764102374449699549913966487596045514920343101378956611444208050290500690202125183897727159625649921621231278878919232040169125777116640370882866517036922044830854013217060998529002593902299869916756)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [702425227196874918824370306305936748406504]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 233 s43 26112 (Replay.Compact.unpack 233 26112 34043367813707117601506275417034414424242778703461545181490541317994082696502294087297642849542461099644271344529352115492874716597436877942126615332222159467557572295236511820058602508542741233821925916491648292635680870571377684559873880149582970756254685207353568452939345451942498325752864707661727509455925810931761519385751296076778593726516852561608365164042394395373037723705667542068947510296972185189644463450511662449666613683886375846935460721680755140728023404767170986458693526068805980049966696350131235130297524423458450097172121927484214044913902892149412253677048618843953540341157028939111517523436328371423620821789232645694088837315288602093829441313155250432789959893284768024390655744919532259157016012174663177471466234661551499259601638661266245279931306018500933977756784154322365668879318381197361128640762291215744529917948329058070424513637415058841193749517519708860015095662051819134613595700161421884115221386193078540296401938032456313265131548194003695948590515386154997336346102781324877635149196269538983251518851565181412309899970611870422841743650788853867425940831749338869704163039917720042015111247988569896512186949898632162400340030814507091350726002518301933688495302562306556270529629315275929184120193831353597677406056)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert001256.Roots f) : Sat f 703161609770220649358778870114593800256 := by
  have h := step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))) 26344
  rw [show get s44 26344 = 703161609770220649358778870114593800256 by decide +kernel] at h
  exact h
end Packed001256
open Q7.Orbit001256
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed001256.last (assign z) (Cert001256.linkRoots (h.model cut))
  have bit0 : assign z 34 = false := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 38 = true := by
    have eq : assign z 38 = true ↔ Seen z 37 0 := cell (x:=37) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 35 = false := by
    have eq : assign z 35 = true ↔ Seen z 34 0 := cell (x:=34) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 3 = false := by
    have eq : assign z 3 = true ↔ Seen z 2 0 := cell (x:=2) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 64 = true := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (703161609770220649358778870114593800256 : Nat).testBit i → i=6 ∨ i=53 ∨ i=55 ∨ i=60 ∨ i=68 ∨ i=70 ∨ i=77 ∨ i=120 ∨ i=124 ∨ i=129 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (703161609770220649358778870114593800256 : Nat) < 2^k := lt_of_lt_of_le (show (703161609770220649358778870114593800256 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (703161609770220649358778870114593800256 : Nat).testBit i.val → i.val=6 ∨ i.val=53 ∨ i.val=55 ∨ i.val=60 ∨ i.val=68 ∨ i.val=70 ∨ i.val=77 ∨ i.val=120 ∨ i.val=124 ∨ i.val=129 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
