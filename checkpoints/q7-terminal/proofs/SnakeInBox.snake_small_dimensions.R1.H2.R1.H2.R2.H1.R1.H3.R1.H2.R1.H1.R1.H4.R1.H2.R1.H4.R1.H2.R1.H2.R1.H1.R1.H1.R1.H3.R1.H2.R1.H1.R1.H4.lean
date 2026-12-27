import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
def a0 : List Nat := [36243148800,327692318838786,362876690927619,433245435105284,362878838411269,433247582588934,433251877556231,332090902286344,367275274375177,437644018552842,367277421858827,437646166036492,437650461003789,12617945102,15839170575,15839236112,46981877778,50203103251,50203168788,107764219547670,98965979041815,239705615667224,134152498614297,239709910896666,239705614880795,389273560977436,415662914048029,389273560191006,521216030314527,415661840044064,380475319685153,521214956310562,415661839257635,521219251540004,138551619981349,107764756484134,103364562489383,244104199114792,138551082061865,389274097913898,420060960624683,389274097127468,525614076891181,420060423491630,384873903132719,525613539758128,420060422705201,525617834987570,525613538971699,270495699013684,420064182243381,415665597812790,552005577576503,420063645110328,420063644323897,552006114447418,411265403818043,552005039657020,57720606782,58794348607,58794414144,204533056311362,257309614444611,195735887450180,257310688186437,204531980472390,486042396954695,477245229666376,538818955087945,477245228093514,486041322688587,538820028829772,486041321115725,538817880821838,468444840104015,538817879248976,208931102888017,195736424386642,261709271634003,208930563919956,490440443531349,477245766602838,543217001664599,477245765029976,490439906136153,543218612277338,490439904563291,543216464269404,472843423551581,543216462696542,208932176760927,270504827916384,204533591281761,208931637792866,200131249803363,490441517404260,552014168559718,486042931925095,490440980009064,552014705430633,490440978436202,552013631164523,481640590446700,552013629591661,62016098417,239721723891829,257313909936246,230924555030647,257312834097272,521231064535161,538823250579578,512433896722555,512433895673980,538824324321405,521229989744766,521229988696191,538822175789184,538822174740609,503629212717186,244119770468483,261711956512900,230925093015685,230925091967110,261711417544839,525629111111816,543221297156233,512434433659018,512434432610443,543222907768972,525628573192333,525628572143758,543220759236751,543220758188176,508027796164753,2436534410725430125772654481557,287757108917948966192582814,2357306248506169578182467326116,2297893588805952629207409528997,25962752079892577304352679485509799,2139379228401367999610865586345,2525676974328895557482817556658,49881743569902033473719,233971550343721389554938456198276452542,2357306248506169578171998113984,2060182503271364172575288856774,18824235340775940004952372886638802,547619342684374,157531205901098790202829356354121240796,3927616117072990442,156867484349034724347402609087121461491,567349610680568,35974680828,324003336069786156507730173,324003336069812544786796798,25385530408289024741631,30108185121534821667072,30108185147923100733697,326421482892949391765868802,326421482892980178091446531,25680714342265933467908,30403369055511730393349,30403369086298324701446,30403369086298055971079,31288920883831541240072,31288920875034642354441,31288920883830735376650,31584104822205959606539,31584104822205690614029,41617476053705467728143,41617476053706004599057,3927486362622464275,3927547935273619733,3927547935810490647,353021097515452191935172888,26566410312165588341017,33650104160455031427354,33650104151658132017435,33650104160454225039644,355439244338615427193311517,26861594246142497067294,33945288098829449793823,33945143970446964887840,33945288098829180277025,5368418311523930404,409065038942503,400270556762410,409066649784621,409067186655536,33650680682787769553201,33650680691583862575410,394124871286929878497300787,31584537260141779816756,33945864616764678279477,33945864629958817812790,5944949440625611065,479442374070588,6089064631386116415,479444521849154,778481616163140,61747630406,440065528586204423612928327,440067299473635499729883464,37192960029470452224329,37192905966477272027466,442483380261466877564752203,442485446296803133034533196,37488107939048388497741,35422054568596757483854,37488107939041946046799,37488089904852227264848,37193050081667495629137,452156853015887142856626514,36602790304504392388947,37488234020042450866516,55785224165821783019862,55785188134816881381720,55785224163613900345690,4576211442653270364,4576211442652221790,4540180437751632224,4576209234770596194,3927616117074071908,2297893589101226641777961996651,2387036154918860017613603901805,2387028893689015834501347283310,2387028893689015838899393794415,4053699316060524912,19311132020761791871055607166669171,4053719109958668661,2297896006953010001630434955643,2297854898456781947083126116732,2357302620252808949037007245695,111409664384,115707253122,75975725452,114094018957,110876397966,102822351247,4341995662913507728,2540322680331964818,285338815872115366722670996,285338815872095560478888341,1822439980205265580131436630423,115167760792,114632462745,94768239002,3496097423040248511840325210523,696962762638935159077171010893705173275036,95303078302,780654866469279,500948818095706527394396294813466606440865,4630230413755814307,3477198974901162405,106041807270,8560118009291302113705,574459793096069618959420363178,873013843202475,595936913002924,110337495469,102821302702,268409573888073368427499951,229719520333741153487622576,2466271571725965886513528738226,696982701302260848059084577031786800845236,264782796429249274263835062,2535592585820268684136760644024,2337495579624405112989105394106,28558890620151509686007466094989756,287755044089764339914314173,12132040987981824207585256332166315290606571971,46408252699727207595874703801637174303264883216841,4017696909206098378,308311653504102454416347595,3981661515922739660,115708236237,4268572016704919780217359110606,2060124467157618645375054483920,251482546378110312668205521,3945608525885346258,111946928595,696962762638974782829096289716454438605270,160190797836352180048578085672730661336,296220476486251540264096218,2535592585820304712933779673564,3477194576317845982,308312981975993114133729761,2169118806368279365270903329251,4594091680336908772,19148892532837991487830687366779371,3765460142207799788,252695160915932365722653166,164844312776090016863052362226432971248,3405130384136409585,2535590162212542693958233362932,1393966071681135048841261553443993367253501,31584104809011551048190,4305850309610443263]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2266638666491604008448583560537156191902560765705109109210656273068484715378715955740577326042328004061053013382714295414408063451403638832384964077269321019735869312150457624365794770324360577439250579583142045954992472236817930224905995473423854760061099462872513681199510468975155891582746299545868020555153988208013260416949819985187677545101924621049078160635716512722350239180548951602794739996735919176157971207929656624726188468653882100754753106472922137767473880188043125158324796249267379547749327821521988573273178851039305300589832601514527935288127913451507000002515003757961424052075806851318608024339737614129582221771921882745669937641341256561836158255469662486562702003410457530732250271180285708981107155041934703614571466212207199589582917476667891873761596863161727592468171523209113903620855964686682780358895671578232463385581541104054188974529859960658666779789642862145909223750323226767629021182946320590152280454061950539316074411194072493836865808415647467519143402286443191626824816221761311168313428167682852221753328235506439478464222308259983454689090460415752095753270758596736362940032305687770241487642317723187806075212528200005379604460245382492824093033605212366582104627670921562601215554117388776111636995297092067064906674822539834427529759786506309698474618237991064552139602148901026211063484280983690906250809443926339171610307615242888156939541284975385426925407783561862726201536740602293527137994187011095952630596226154925995129184889641422934916387116286458684783937599830200068662573380442132203742666789369653281440524141032525688401302589920900974638742039424432657521185796552428268033851433564248565235896368801428205628728677875575328542696795940601896243504661821044409329358260825118061965483024124312569631609354037618923557467455859064968054604804351508156289649914710420803691977381780464845928405171347371952995708949930584377815632012718275669144710566417453767603374287417854068314380351277769200398117523592605198362283569688528717425329511200564770461808339793036528642838754549944594222544479693561694529677836025225516405106506028083929897889233557661518848426266658146647149213150827904782442351052924869911710969338946312106975621753849589176855338353561939345178336815324701021021600746976273036958164343137605183055651702098163341241415068263669679169278503977759853770805729800077875031829614879472644102154927587814359514894399078763182846931272659955137987713861808128990157842888870516632078176718350237252005164629639356195693217685383912854343962862398252639284205831206475259676358682057919186201910373553200738982041805441275980243686373635160656296724356446471630278449256451951797377997118455921442617935877619676847106321901073080009928878690721560112176802745240550777745948464427168602349869789582526534156901681264848630890541075306833199756545936586144172112232496489301635058695709516994660998986800367723133833035555214154677655855573088517727175946725566056353837198449770206605499341557799192953801175061526694880748052106603549712018726467112116158452924259929041580408791499468831576429779892673869378138006739130418376715323401099002019937754576438218332293840659703767202696001846828747933004632431739470779273109511645553159347005584264722697190908821105973718080144393897866310911449150517775593903135238671567159766469783275418171925957957755703419100735633564564002691906978564313749375274392662532842024169548481067619237552676764074983462291307126951748585728000054161258098000488399788745581282769768228386144362988026318190407095481169522418755699284987359467177847688482612287709511039802292041248936495644319948122953862253298723788117448166990646362150709903421408399289954172024207092700429324146924240339364253384416378390578354486811729891625312023983523967220989016894234779603188331527358279450213242916380501165015972621252689159160208610020885566453244270249226547069133376471939191059263001688049038616019800503020329127988401525541003758462308354)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [111950074368,552014167577091,3477194574438240773,2198831785457429241946085822982,4522135252916670984,6377345590172619274,111947715083,4594162044787692047,2297893585411445419903467917841,309521022045592442388615699,2297893587477859120108072604181,4017683700299797017,2287956211631825748207247528475,115170382364,86177976866,285338963446048150155301411,15054344801933123523112,108189291050,3793203032468739769020022002219,113021063728,154208947208012177022162898000879424058,114097164860,696975387951878086046353748763849001669182,696973397761173723444146809317999265190464,30992789678531565786300503344222785,696973397761173723444146809326797506220610,696981372074324493936503423950012146913860,107654255173,4017696909204034118,2535573240645701392648641352264,4630124862252126798,165508683404889987938864171556597961301,1911598259844638403729912238679,113021522520,102820975193,6395239026564403803,7368016546076430941,2466257059745631569768366740062,2525703575272458474847198974559,1197922217073864495548532472894113288819297,4594096082683040356,18824334327616293693719925999407723,4197858482991665772,280497946748621297888268909,113020539502,86176993903,85077731782211629645561195208813187700,265991427100934532141814390,285338963446061359327220343,268412230975930273119015544,116243075705,94766928506,696962762476675882246628941419891997151868,3496097423040248503044232188541,3621331742275080830,3351067395250229888,1911605513399592129098072658567,696962762638935159075842304811470007440008,2535581705044791921949191705226,302267467199971058545201803,309519841453954130643522188,2228543557539653198032910160526,3909566512447361680,99064255121,696973397761173744000165855818933655835283,18256327833180982554855119660487321,2198847505773485527942927553178,2228543550455887294347646210715,355439244230526830670713500,2228552013379598682492070466207,276871169469932398631457442,696962762152078099218090728669362250551972,7296029331521409702,420062302933673,7205957338973999793,94767911603,2387020428994507071883145646773,291378279179200556454646456,85080733895756501515235485167097615036,10036386253591494022327189621334005742448022211,86176731844,2703815797897605127108792685253,696951461847953952723757231786985519452870,4125739315230020295,154209028337650595318607792474071208650,2387028900330492300761214751436,110873252557,94767125198,20528215269238129474915125757285073,11107034388563778191900870941201756224386798302,309521022117658833593438943,696951461847934145683128665702587133465313,2297821045877411490272208753378,295012731384345206474019556,101746316006,18824215515596848235089192433193704,4630230415368393450,696960766443924447134867558467195954991852,17769252868069546728704124511458033,4129922732009773251053701960435,1188531254173361584019180622582,25962752021862809779247376313062136,285337192522608083263165178,1252378030660084130047924690936283323929339,2297893587477859120091429573372,285339406366090708520145662,287757110233186986440987393,145567342533693536998629865288148161290,32321830500753933701899,2525703574386546343166452044556,4268572016704991837811397038861,4053730105610933006,77050188560,62480855853868059805890217213904229141,2505891698054990032833519489814,2842465082297567726695735104280,3477185777001829145,2846395917488853786,2535609509748563515424168219419,30992789678531565732224317902525212,2535598631334684396218769937182,309521317193497621741441823,268409131166235392758715169,7097870947917108002,4558194827937649443,151546272009728555187592467741438776106,33208120994192310047531,696962762638935159076727748540202205254445,20771415992205583838624601183458094,4486062457981244207,15659694093939254601940797874279218,256320758936255180925178676,3116809838364332854,1225162753683315402727134243387868684686137,2535609509748545494415703970618,20609424108003167591463987463394107,2188942772253486040034348700476,2030464684493664496128824185661,1416366628672050859461282075457,19554233698852039129047586783007562,79734281035,512426377745228,85078462206477900102219146852462629709,525629111014222,4197856283972637519,4161697735453578064,18823987714078471519847830606058326,2810389112850191192,4053716893754463065,102284432218,102285480797,696982701302260848059084072591242455094111,114096051040,308312391481975981499978594,899402122269540,16677748315007238673253,87048562258607056607122279,4305949251963655017,2466271570397674159642733450091,3477198975973397356,164178481843523649295872594431279534959,696981373615926283978763255766194467017585,16677748315007238673267,11463938877176831141355326325800052820699747193,2387028895017451634786293781372,8519315252392904914263197226242947,2466273989577605115771878151045,4341995669355959174,696982701302300471811747761677072624718729,1911606721882599805169040757642,2822658050524519784743469716363,32174977082321046508428,3765451313096561550,4341929690601624463,37634799049756088701840,20852793185983213562067036737966993,36454621823983316833170,87048562402722244682978196,2297839179469053311186484335511,1837688551903466392,233350872999499270508745627,1941288268605760148672509809565,2386999877845869433544270582687,19554303015029398306806214995121059,4125660133211771812,265987294922175630145360805,17769242964549232445657527271953318,2169063189876772109670851056558,147562076963293369002859221774558761904,7223901358000575410,15496580163168779768759,309521317301597208548676536,268414002115584923433702329,2387028900625261846389479183291,2169118802088094299418909873085,35568673641508608709566,170161387038330474272429762144750539713,280497946928765282983089091,20527967600221025729235321494868936,145086595456465986609484748,16677748244638494495694,165507709839290426558683318435694416853,1355839158922466330081296059139144865223641,18824354183020596827151089210168284,696975387951878081210207442167602361439198,2297850062753575552757534987232,2297896003263084653559863841762,547619341636580,82955768805,696956778759917285346620280948422051369959,479160777565176226953702093323530156643305,123318255758851133029880810,22717170333585195676965467746210795,22717170332376269857350838571504620,2466253431934848661238861829108,29856974723800044588522996757959669,2505891696283976492164765717495,8631670457704843959343414817533414400841693001123590214655]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11645042978437391952077525235170571886317274696969161687915555295937835754249583592693617940404394968172241978869364914683570792141061239970992485542464765955360461626554621761875614114809245733043695546471479471172563044562044627409887223704268053292249810681013700576577226174286688856981303187349231400131084989917293996769133515184955347423576851812087729035086959957681502949551075946518992108715477695139006093100965732728600619725912532063172000976718415731857612428684998275045992727623367151510781999323962693668077770272134263309419121582010556862325755029532798223955733995379035768223408863877517964219518517733753475232743944080960578244436846017203516658784675081204396301375251401971184363357945613846352665272586153525235033890784221006975252757242955952163465724285953743810930045355211579251497335813780837567644558484932688176590883163479283059064896263663888997462677124900529130349041337545821741693462641362199756335540679627164852584132690264768041633303019368579157284247676900040822585026173905066550317856594058826150694301116496674479349197617124290735243397020735121366544675010381851577880294056387909735916862418921943674730895023628318112314489958039841195834986911625504671112352215463003420180857445285664169434555899170251654717566983787016494628678464557428457692891333685998385648696169972962982132594329861132140212837626991944109717596952938199384455117209917030642559475421798184754982855741386796659193836350961719114822033490826940588946830620377258263283139735534340328752956030162797400447715303387894700307067519215048199180100771274416885961577537280084206127839226929548142278019726750644900470641563029687716256001602145692780217079002154208760894098433059978395634779381783089204639808478195429571627281316033081824978500907629419915298204533175801375817167352266128881747837459793528589191848960906556640091924046067323494346837397268792865843152896449129164096543355266349590801337279843504245748907163672089361976646723544311803660168958185693182933214334227462254424017473211396556004035159355879164778132754152450013195139539911813489903627235431758369122886142397168931337580152238263182672246320204760216741834507091247618538265183510223003538070641501426958475779783894408726155720049876129073061733510889047310414917898884920182109239649627045829509978586407246331855932181110097543150247257758832500141923620837510672747621621503515378461062576216203211689507815801197683135456314828065265752428889225463288325971244986588348507825812068166760403707722323207517286158438619589587124085689485342004954405793125846538952700617033921774291778380504046896019112022167798505244865013035581073348213175061038594826143428363904692312384215410657236480024493095314678519688560208938110263246488832149241909424516956929696514133804593387681754800636257312415043455100061200270727348906008803138594075889650763698031048573653000299305479299362017275477059225435930781307211289786981637099957401266684434642704975999356783000975255081863163331958930364021815357702630194711036346573908592512781617127560491952882039003924850006097242611648377600022941254219344368794583593559444372663752108121773913825818033241173853077796177660588134624023073903169234722600237647618916152414523896161452745039766907120404176133001787078313798552035421959847835881953178160470588408311661595070956348451206641943013082426908966345761482210173490069324341545505507615076737049419477934954243957651133762353139186448768142491906302329881298445217926419389339069770649176063851741055684489754527785156379723510769818112839916388375654184716947383770122297394453851456803892403604297093844542759977812344374996049499434091412492483585106102085268021124240901380972311066267483860712364588095273859034472978976126)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1053670710169048334880787941593434375102745727676093440,30830530399283172401929174635942914,267204928253599370121384963,543221297058820,12667324208290073719675185198228981335254504455,530027151365130,2535592585819890379569038267406,76513317904,500954135007768895220402264457890888946706,2535602257226825638558922707988,2535573237251068091348810634264,2228544764694945669546223375386,309518217906306064357266460,301055737168986063921517599,2297888753102674166295080211488,4053699314451878945,102282859554,280502669871779273676952611,1393965406418208999880958475570239835149349,4341964877123032102,2535573237251068084749056513064,309521907597407567254328361,511843170911498202880738763196863418209323,116241765420,3981661515116876845,286549070163583255576482863,43978208935183190889521,3945564532533761074,4522029688794059828,2535607094701117617936524579894,2416730996874286865272409822263,265991426992848141084922936,2178960665561957210674157229114,25962752021863400147132921242686523,2060165573882382726712634086525,10036386256912860180431959848040365533620868235,82218076216646102794421145655461182703200628905117,170159439768501420551750969110901396640,2287946541258736865861122856175,3477198971946865904,18824334375979673022966373621568763,2525698731156419771452791723268,1192485675220418613649667678595349582451990,745470494381335,261158675986180504375530792,101748151596,2297892380175551157742910838061,10527149663900275443189329334526042411112732008,309521907705489559727773033,9991566950573181934712114126803153624653501871,1225162088906949269325690397336064124786110,1176158769289576379190102701093027735279043,10036549613053152000307881861977860473943692746,17850620249006924757491903201678797,490437490349518,673538884848722189838979038148557745966804836117616101,82219191400923964924459420483580116255518138504687,10036511491460388597533407562470847248148436474,203564858065744026437198646342466265491216275137295084297098095703075454064127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 38906236803905451773664359357597350675887376096741301484161925713074005550599873232372903394073765422550828234349444795516813549393865886170604037890514830685229587147587645562775198272142899621447168823096435373986610511989337803264418114766636883369956931460390702446542797834965578029386446764734060559272356093499087796030386768356033377707474611008548353473183031935520243559313968697302741407867408445565138243867605406692440325897368552038961479378948514167170005937368015957213417696321226854908934561307099337758411236365700096049226180694731412479801946064794318059687545616079289661106531516938327431558640241924032268733038295446433445233413062406662444241693130099024648303834596884515679398932554940845398831554474007468525524409283251860927199549307046845589686091100804563071364793505259937139821397021287023229303282351902880085211294505763128765090233264378473370399266236019292307585494416006400461441001395916335368844739036216983119471925143305399904527903850485885882343316390929972727328331075579376425432683026137248077371237181583317168072815982478012723402039094675690712635605375193677723217991482522874910033334663894388829087069321951259504008728152751117768163501047740933769393772504683366932075405931737660638016241585271006581295422221334701288871165344631380877472237918536006790954589032296361635183680617536833921014638950676108753979184078281065969245804797998066306053862495438627008415425548651932888913907218509169683719218470817672579817839009291804562439951171944816266131746082356127872972048498896705461584988820212110115797067384553795722539095742892873517334037077556396755332532658038492998999215713065994380003767385405247122835583794512258774688929830933224595247639254322096585482529875709480739101672419482156074654924497467020186350952320673215124498681903007492222341678668100075681041885237584101598017326448670686497979050749346607716069666880280936540425367353344426956398004213346704681583335705424265282555687756962975486769954902117786442377905580111564879936449083681770770950969611042053387525842816900303584750199214748502420098679473890523203387962100274267716763498406100978568217497775777023549443697245732054712201184750893120038774582921678170343608623831421065953502900168847199894951160336073139595404277240780920048026101119290140330907742739052096983419943936038081970679630598739421566292088783132332814736670043997797576282369808851895806962231053943577254714796442535093762291155169108979941928177272483293114760326535675820012990869486820249498040395763320290121476250871918840858131628591747094284623407400028352458724181394666129149397577285343325196829904287030789339839414550902331822888742612083958010721303006506948158725599520159778235318985850974367320586555346286674774966810427706568865257057906087061369817698370308396300669393526376998385823620930181512363656869419169451380435677009430929222498646479633856797646209635665737162709073484764683312351254327135617092817859553778715486216284014469429946131517539861)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [20771693327045848313648310503970334,146232848987333626170310382036657247781,490436683077248,2228539926334759583852507666062,2386999882568470136582303913639,74908783730785013425507338395529642092391016044237,890606029248207,332090902189776,2139382853850607218196996167379,2535609509748545476823517927124,437644018456277,6824817576238867568490718820137335024473216726,18012958767296393408820292639659736,93546141300661271055402775792616546570894070519514,136924764105629008151792267788193830621,143574068516793991600354333629519992542,18256357543741925403981720729163489,4629973128034916068,4629946733313398503,4629964325499442922,4629977526081427181,4629977523933943536,4629964329794410225,309505967592638138383538006,4630243625345488727,4630177654647822168,3441156982128514905,309513052259431098070603610,309513052259448694551615323,309513052259448690256648028,309512757039468324679849821,252682173903670528801544034,4630190855229020003,3981659314748135268,4630160060314031973,3333052994590611302,4630116079847348071,4630120477893859176,4630089687273314153,3405110588628539242,3765398553984767851,3188902616772384620,4630226031011698541,3405128185109550958,4629977527157004145,4629977527155169138,4629977527156217717,4629977527156742006,4017630921591035767,3441082206209906552,3441104198589945721,4629973128035964796,4629973125888481151,4629973121592465282,194651372802360576362190727,25680444102081852184458,268409573888082164520523659,268409573888082166668007308,268405146561409287078221709,214005254827404767355508625,214005551038265018326488980,214005551038265018327275415,228512364878953102787385243,228514431761098029598152606,228514431760966088202819489,214005549975309946708334501,25680444102081851725736,25680444102068966823851,25680443983321711024046,35274300348855475541937,35274300348855474427828,35273309453579601811383,268409573779986977370609592,3981454775249934267,4017696907860121532,4630190858450245565,3981663689977632703,3981663682459211713,3981393197230069700,3981650488319678406,4269898486992213959,3981663677090502601,3981522959197935562,267204781075824985024403405,3981597727599237070,3981650495838099408,3981650495837444050,3981650495835871188,3981454769881225175,3981663689975404505,3981650482950969307,4522025277055703004,4522095662174443485,4522095662174509022,4522093447045093344,4522023078300915682,4522093462882785251,4522093462882850788,4630252435397285861,4630252431102318566,4630252438081705959,4630252435934222312,4630252431639255017,4522157244489340906,4522157235899406315,4522139652303296492,4522152837315958765,4522135253719848942,262368487501494530526189553,2258267405007383091863064287220,4450082049675433973,4522157248784308214,4630226034770253815,543222907672568,309517775130387494726539257,309517775202462680950511610,309517479982482315373713403,309517775202462693835413500,3405132552821676030,4558058488493774847]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 18276062165134988201318760828280785635265090830477766518779556456587690165223702531065624900069668240009493018014710390208073483428844466272185779132026926315237126292206111276390747731398233943991027731476472395439131061234185680486516431418285815491305742218336844368354923415909313023516501594908059773479157801933553405549939318972223568261826655301274404124908535069059755446185544118636900390416409938685596863408562478851833935055741533841536968126377242694252343346167982245578631752046295807377664069127951457294138814149102828302976228266413076430644314759289261862313008512627814185973909823542734743594373181872378853580343969115828923244626156989192617805964914652361675553218002154789439151165635155126568462787020910851224977926686720695307396485962957806374037858523234619263381842710974682525678721737362346479178130614534160018088542707539872161599403390291773153745383376968022906407601466754494490184324025849359826098322743331747350307760969308411230352475248050476377871211090438233396933988812751569174320512126454938604448243117197808980090927912560784557688818943880542447844491860094647098141836862306770096430949801604981269936351967621148735114806413019832848395212610410361395647822924340498443398332673203435300751698034897016672915373765688167238613619776896124778181249385331266516530353480868378693913137467581470783604558797141510670149122225430507210387041098457659500367138267685974320724243831975684392928625080646654763233879350841752932263539407946447500577156417091238267652584613550680898772346553821776599502803223169273777509135282484539209134185160854678781131557785474593716043054731976653418616175400092195791746934454287662087951124100902075133866881358547216908223170890479590189134861400739286804073853221417184570721201128719906019554021590621298803219420864305647116169527613152107107203568381931270932424481322197030451343886873881434209929688510320349225027206759609606578352195723651852446850957333150173369679817614251968588125697799219070738446006501531160327306214976625999562064420306479749349627080544488023612615009685865714942846807386162843815830507555228636927698536573605787050448900215483248491310704426544324303972369426396627658816281561485404225814945594691394760115919019469726469497612109539525432532656448965483890015398935389907013110015175813719226447626968515002999421501024757876443591256800527716316353800228129331357389580727128961813669884641888530857928426136446595398254794569721351549831360449610835642465188256049680708100919890650574726102283592745787353968193414188160406032004655377559782082625471306254909665542187681106022959370311487653870724436534621901261219344964990914618979383206051732235673117276047507436066255510008122447671425632163459358730256619205384919385900290040187938296345550711884144985037658013547666609464490070498046255877664566582616034737724063728014946493453724392136290799231134304883627248688285130023862825270793174139406067446327760336471555301005774634888237740399305753656390664276216561708977307227514775901994502362272748079528582247626054329050275794696954144304106141416090130055095633354373916694214418159793809437413097736116667452505907502915006411146649334443858731464530033290539999199661426688425303912781595141665164884205562250316)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3405132568928983040,3441161366483703810,3441161366484817923,3945564532533827588,3369033377931728902,3441161349840705544,309521317409670403855226889,309521907741522755330185226,309521907741557948292208651,3909597292329703437,4017683691439855631,4017683691440445457,4017683691438282770,4107755703583053844,3873533306106812438,4017683678553380888,3909597298772154394,3873427740104071196,3873427767484684318,3909597298770581536,3909597292328130594,3909597298772940836,4017683683385219110,4017683683386791976,269622632751087438439356459,3927547935001057324,3927547935001122861,3927616088884123695,3927479731994138673,3909388378676402228,2900458903957936183,2416739454630982141209595353147,2900529274312988734,2900529283439794241,2900458905568811076,3909388385118853190,2297893589101226498819703445576,3332927624225495115,2720464454055368782,3909456569066854479,3927616082441672785,3909531328072915027,3332995816763430996,3909592900724070486,261155133526670053709977687,3332804472480733274,3909592894281619548,2436534410725429974018302941279,3873427767484487777,2297893588805898449671631935586,223660869926533203548215399,214005551038159458767771754,214005551038265011884038253,222465965343991384744138862,261155133346521670568646767,261151591571659518334736496,265991427100947728428832881,227301668694507496554764402,261155133526665655663466611,3188794843963332726,3765255600024852601,3765255598414239867,3765220414042151038,3765255599487981697,3765220415652763779,3765220415115892870,3765255604856690825,3188794837520881804,2357323175090975480120376563855,3765180832697292946,2540322667446671508,2169122435211935496847382550681,3116801011936139419,2900458905031678110,2900379739120736417,2900529273775855780,2900384138240989351,2540322680331573417,3116801024821041322,2540197323121105069,3765176433577040048,3765180831623551155,3765398545663269045,3188689284404615352,3765398553447897273,3765398558816606394,251482546053851139497531579,212794558642941571084327100,251482546378114711788460221,251480184870609704674924734,251482546378114710714718399,2900529283439532226,2900529272702113989,2900529274312726728,2900458905568549067,2900384137167247566,2060101495058054344292986001618,2060145019929407496256622172373,3188933382428432599,3188933395313334489,3188933375985981659,3188928997266823389,3188928984381921503,3188928977939470561,156867484349025042756026921849924884709,3116801040121862374,3765323786657208551,3405075398886562024,4269858886320003305,4269898468738603242,3116801040122255595,2900632658202073324,3116801024821434606,3405062204747028719,3981597723841140976,25385260165893034907890,3188863034353785075,2792559461285107956,3405049010607495413,228514431761098032820164856,31288362210945330354427,31288362384674609993981,393639928436991,230930511702116338045524227,230932283436360483549976838,230932283436360486235117833,36454892057533815167244,31583546320850542106895,31583546149320285526290,31583546320850541910292,33798290661958259874071,33798020300830587263260,25680876447639637629215,3549128996864399649,2684437855522789667,35274300348851716331814,479441564703015,31584411011985441069354,33798290661958260070701,269622040887958433879267633,61206665522,4107720486730078517,4107720501225593144,543219953932601,501430726400314,525627767888187,4107755703582857533,525627766839614,4107650132480366912,302265105187860565846399300,4305942654895003974,2535581704897217967157269240137,4450057842971121996,4305942651135793487,4305942668048341329,4305942654893889874,4305942668048800084,4450057866861877590,4197856262227499353,543219952884058,4450057866862074204,4107667734061652318,512433628354911,297430878405757004621748576,2297892380175551157725460437345,280502669691635288582134114,239391812262298537112508771,280502669871783671723465060,280502669871783687829592421,309521317409705596817250662,285337192450530682981456231,287759176700890805498812776,309520136673969680592410985,285338963446061344294836586,309520136673969689182345579,309520136673916904034277740,309521907705524752689797485,285338963337961759098411374,309521907705524744099862895,19148892519530213993956032435722610,309521907561374371651918195,154209028258343843180182370427923503476,309520136601859309996349813,280501489100014571170830710,280502669871779273676953975,2337495579624206831443555785080,33649960029864125438329,296220476486242743630174586,34979134424879029852540,33649833856485584836990,36159726133557369411968,33649960029842918644098,33650680676173249550723,280496766157000580476967300,280497946928769688545794437,4629977526082476424,4629977523934992779,4630116075552381324,2900458905031940495,3333017806995986832,194651372802360575288449429,194651372802360576362453402,194646649823383758274337183,3441139385647503776,194651372189866627919550885,2900384138241251752,4017564948745886121,2900458905568942508,2900529273776118191,3188902617309256112,2900529283439991219,2900529283439925686,3405128180814584247,2900529274313120186,309513052187373504032676283,297431763849446150641555900,309521317409705588227316157,229723652944902799149242814,3441165780369021375,4630239228372851136,3405062206894512577,3405101766496098755,3404994014356576710,3405132568927803848,3765255604858526154,3765255604858657229,4629964329795459536,4629977526083000787,3765255599489817046,4629973128036489689,3765255600026687964,3765255604858722783,4269872090124392928,4269916053140019682,3188794843964119525,280501488685529467382143464,4629973125887433195,4305826106662459885,4305718350763727343,4305826102903249393,512402485680626,3188928997267610100,3188933395314907638,3188933395314121208,4630221632965188089,3188928997268396539,4305953663701490172,4269685155698186751]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 47250659127682592618816750144093095434265137909649709478263621002304247268723286802918867063696373800854148174001767877644928079998097017126693621900549879321072432599978433395936112121680766828031027174673359079547431627141271435322156244694792533160377262293967686783004791798735947614244122284332024156660276515567118016042334403382006102017691663953667650773285153595613425675947757814395760511829922664169060205399822536899068981444521043243057903492709262802233332122979072630828361398213614186372909715963110470848749626027517489035391192555459158419189160162827927487882514740952752106484122935218876376343497538798268624724291568514576368290750919137954266652832193147401696428319876937284298676092412085024516562885286705711722604712243637151190339570373959736469805549842518947719599154032533683714273986787959405051779113808711764141150594779163557262088437956948206803155758792383655685722816211695063312735597409232033094400504391004595938093768924324834904042536303590818847721034839957603677062960310788242645656019337989558465870346346316224651259049173813019681278192980150861390270911286607727408133585681059645484371294375628793754258370954773687693079772573016579366204059571027662803912459379114743174713026868883148927320794619810378379667154341126575012480621271575814913274159688816467838876941395328262094750440022889157188095839229984904635010490661098669974304483340833774696848812957728048590255346945614481820528747325981145996605892391368929072472399459754556887025088410156640320920502843242917999879293716577431956535799982481140037847337292973284621881897828370602517984915384205094184321968396876749608627353227091067694059157982691193343033727120969421756070469245800785914171633880717167414628704164516800676262516723513555369595864029544670347386385166221284144444117764748902151044579213542380819939834063680593929422863553271651373959398529475114945092107175855339848046745286179227507821277961609495580543404634561347920500023264707777453236182494135644814308543715659584968079457429860984983067035967330466177526410472870776687955613034505853827800106646141171145159247175277076435693779586721546783883820227217220074541744890198126410826809875675805426280626200079347304317200006083446835798002758808036024644747152135002741837843474152721211287152780501677438024858153409485898884155057173402713317764348032028732044792634500370482762063655461531724817658129050797737694789032993453695869792928871567386301676196339909148238674736712870738788949275164419611142828739075900751442351213409673431916899541645143071133868928206021857631136350153571757463463615814851110895897344913368132494827994441669281169415027123063865236456163014712611025571255509134398677114604358942480868087406589903607529937533059015942751587577360685255074885988815891422697406827689006208327379873268595925466239905003427209249138564899760872021046536892498140338657061497517178955853991085346745931026966672420194350985242175924818974965450706121199412556653015312965214785977328962224854630270991467157841372294858734046689917069048069705743067555003093901160154272679547767550177708670977558691959781011633059073365754874207650045925913935704469344554104824323408378851320311768777615719318718479625748899806738114665745272122868841714102825042217775106196541711107961397449498389186311530252128733792648992626954717400132469976784894458548344349675610400824865255032657427487566904157490433897116004784749689195818382326191258002141811518390204268310992877290257979276278386059947857634936997337791005690427581623297147024112958381183970428383278283394277911984174106237183427282515741459109680261005957199284039468236335713060037627786671411315121703373681105981334999305548885392367071349601805432774610126845)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4269916056362424833,4269916069515762178,4269792911060113924,4269924866682526213,252683944719037413542763014,265994379336696616186157575,287757110233195782534011400,2535581705044791915348899142154,309517775202445088764467723,19311122117241477588002379567241742,287757110233195797566396943,280497946928769681029601808,269622632751087438440929811,264782796429229480903383572,2576349265979251223,3152834207538485785,2576230518723451420,3152834234919361054,2576349278864611873,4017487970315475492,3441027209422117415,4414031268329298472,3909592900725643818,3909592894283192876,3909592900726430254,4413996060066454064,3837394572687579697,3837394544501725747,3837394572687448628,3981650488321251894,4017551754606352951,4017630922664778296,3441091004450413113,2792563859868555834,3441091002302929467,4017551756753836604,3945494130235152958,4125677733987752511,3188928984382708289,3405101782603405891,4269916069514582596,3116853816680782405,4269792907837708871,3405101782602226249,4269916069516155466,4269792911058934348,3441134978204637773,3188933382429219407,3152834220423387729,3152834234918902355,3441134978205751893,3441134961561639511,4305826106661345881,3441104196442462810,265991427100947726281349723,309521907741557939702274652,3765220415117728350,3765220415654599265,3909388385120426594,2357306248506007318821295364708,512404633164390,4125765703508957799,3837500125805288040,3927616095328148073,2357306248504818227780569209453,4414031244438542959,4630252437544770160,4522152850200861297,4630239241257753202,4414048854073023091,4522152845905894004,4414048862662957685,3981663689976978039,4522095645799881337,3981454775251507836,4269916056361245310,287757108863905770664139391,4017692487533468288,4017487970317048451,4017692487531305605,4630190857376504454,4450082058265369223,4017487965483637385,4017630919443552906,4017670516896111243,4017670501863725708,4017648511631170189,4017657322756577934,4017692487532878480,4017692479479814802,4017692474646403732,4305931680447142549,269622632751087433607518872,4017692479478241946,4017421994785970845,4017542958513330846,4630243633935424159,4450029255668800161,4450033669553003170,2169098254481069365040660748964,3981663682460785318,3765180832699128487,3765255600026819242,3765220415654730413,4125730486656178862,4125730501957130927,18824235340775938725650769203436210,3837500125805419187,4125765703509088948,3837500110504467126,4269872080459537079,4269872097102535352,3765455728054508217,3765442533914974906,512404632115900,4197858448363494077,512402484632254,4197856249340238528,3332927624226020034,3332927617783044805,3333052995663567558,3765455728591444679,3765446932498422472,2576349278864153291,367275274279628,4305887683875904205,3657360541441530574,31288362384674610125520,4630212847609846481,4630239235888913106,4630243638230391507,4630239227298978516,4450095250794093269,4450095242204158678,4414004872534039255,4450068853925092056,367277421763289,437646165940954,4107667734064667356,3873533320602327774,4107755703584824032,3152887011477822178,3585155595396979428,4107720501225790183,25385692511463705713385,3945599696237894378,157531205901098788578272613858451659501,3873533320602524399,33797570015628197403378,33797570015649135368949,33797570015649135827704,3765446946993740537,437650460908282,3981628525200677627,4269898485381602044,4269858901352389373,4269898483770989310,4269845692180470527,512433627306752,4125730501956999937,3188915817355156226,162184639830039236775259030684470876935,2535562360018068763859588487944,2258183991487427332013947099916,17688083615570288263451235578551056,2198811229291168951014592617235,18824334327612161316782823416011541,276871169469925793505483542,2297817418804300265453525932824,2297893584083081606820726577946,2416744295648706349200928676636,2060103912909045156361137560351,2297893586148450282791218977570,154208947207933592857931807986249374502,2129450318431083584368109624104,3351067360617831210,3405103965519354668,256320168370173864430279469,19797969269954055955730466092882735,151546271742305698307154429344836229939,268409131166215599398263604,17769252868068218292892819480517430,1584734937823747405159711906618,222466850535426153062603581,14279925672525505928647677949418304,2535565987089810747016990300995,1743213023516380572545823808327,285339406366090706100296520,285337192342321130247691082,2416724952687460116190661188429,154209028337630042398362065739267185488,2297893586148450357558009666387,1246933512789299564385219461471410936355672,1852151749040718305702393551707,230930955270648633970596702,16876807038464850030627327331277665,147562076804833413211888418066461662053,1822429096773475492203684698984,264785452039681386505575276,2297893588805646221700730198895,222466851039882109361855346,2169049890510813577774757354355,3351067379945970550,2169049890511011729560755247994,1263280359979853570148550032583756115090304,2297839180797218930679503657858,28189813871430196992900,230932429028570899455646598,297430878171479644713196424,2436546495259548225607981341580,2297892375157298020988570835855,2357297784549530490520306916242,18824344279500281282951445469207446,36454621808572435504024,2070049741052222173714070379419,1053670709901292369246802045377229216426498623611083677,213996547820104386731318177,1393953442636010837451178461258227297295269,2268070585364207894385597356972,2297839179469053311192927574959,1941288265506346599003325995954,286549070091417888993713076,17769114218784408734183412611292086,20771604182062917289062339876232123,2416739454630982106018782124991,2297877869817647427013937994690,2535581701945108272868317207493,2060141393151948773325040786375,2535530923518927575501123754954,2535530923961829577255247813581,2297868198706238467936451566544,2297868198411090509980540607444,309517332408529725697301461,2297893576998793164637243448281,2535581705044882011532850895835,2535596213187861140621582277596,2476177509448409477745232321503,2416720116098882105694975564769,170158709334357009991501748046717131748,2258215428428605677041485356008,18824334375979671852001866019249130,1862087915369969726475074542573,3441128381135985646,10527149661905297515723439466091696079345327089,17850620249006480918591875821378547,490436680981492,20771663580209160153056197673491448,146232848987299775656831130878224505850,1733280483079468589898279689213,2386999877845869413736951323647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4576157628162396728006082109839173514626905966000626335701007121468840773976115326622981954159849075286617049776239680935227496069204078327014730434786142413749942007666748020144596642777411065461992366780919211039518517158945459052624364004537868105214173612196443925741451145631047461964040735904257698275659320201826125989193946403967393481333298969190760407857294147426713781159861997123539204957238021564868162206239113401869467420081888992473458125293325425347490264096915340478287814857980981925299003183290822976596802404725013184309063630543853051621921308392486450892155452169464525719407954921337122613591796639814897501781971035650696372949052192236665258373380926876896984471252004603386644140301775849585072425343501543564036158397484795853258521672850287946239357802873297558947968181472323547577439016845317715197393230537356767264324027575379814218279897419679857943860765468033158284478373236307495800338196082114169343169146242485364758019102565665690057415225707436053981334999111575475161416404372461005306212812245895635116864906769941449301624008020416156603258091471214840730762489344507637231886723331238755604707495068942710116024960469398721510298391969994966228002336323868868568288932564838701431803732685841575654904250677965135500859884987663703982750885887553057458988117245809789374971614046055141271373392509221447262313104499002587595362898881875080196278518954390997518069709559310826310843325933560903351063327842013678308939312289576004190436913849645614733427126408924984571350652526009646469860178184640111643832350486982976540088247786451437303726469474593410497198339755320745399878040084849915718237741620268475214652266226579887596438029707823687617101146236880000123453888915278875289188274228287083797292649217976759507457069331406211640213933587001044114860240749154344684010103065261065212710072694315499486836458064370697869930633062863124939569774658865904283781171444665189713761459534311139108287521087452684544197168780468033493612484559595631621057805556737113551781756771986423780526407378145439437210394326914587478933603223323937166574640642939632522413603616095155559056897987991408359357033170213518700220227207436639216864046733761788433383533949756312617946884345888419890681398339993907095372175244966918905892762904574183408840742368714564182897308622325109419570596604017866821451330011810716437603925466892874535713887478914313192338473687313455335132955419059270732036702879806945670615674175895938460134187154509590570393251383057241568849978989448817293522554719138442756661618829582902504308067546862643837139184524135915826264780965110683821164346063037953459050183480438541122527213357914653218679509738178117327085506591112424146925538408307292502083122238259952260063353994417230459268168714663238920105184869904101064008569213994495668148196046432442413169676669721974415353711681758937339604128717558192835312786740915643653247096418080416233793753433278550516079562990427722211672648272801125206567987814628147504469901802213684174023151917898541509893931256901874643297060306247829175845088655009337394225097778345610976920378187449788471684903235165835159957351765236110104612329701310666365559352403589756935225690579562180513253428871160380756931121552352197843174800116457238963168960760001197815602490800436599276847669480916641873235636256158556176259464753615289608762142088418127991131913382637405948097357850376459769141875238037218227082813839594592026280512715996483378672552541733524301833134008622842918599010339978545214962934810040585788861299918524027906333796466543957245659216726377667221501189481608632615336793766487181795834323759025230715954990757443209266880929560545924877639521732886195738842306406611712216948378663426202051147736283416216867838)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2060141393151948727135888743424,2139382853850354979203594329093,2535565985909219126299578997768,6066456105935454030764999926033563889348779018,18012958767296393408820288072588299,116986181899659200952708370648818785303,143574068516769809541754613398512606235,552009332136991,446443330968608,512417252678689,9635087193502663481855099349133304400081493028,740534192619281958341705043235318156893223,3981652687342935085,28190030033200551435311,309521316905196859665423410,17850590514263332688694288652442722,261158675986048558685232227,512404634475622,309520136169443361992219751,4522104457999064170,20041447309626263087781844717575276,4017677086317026420,78927154871974693037029772566220137266696364891319,28189976001000139332806,1001897638706946920585455613265792614669517,24989077512599571844205938400173271,170160007794845211847630242257376550105,25151356598887265412911173145926922,7350072527049858315,18012364477489683332847107039599926,209164239247061944949284153,309521021757150927789497659,27451944112876104457532,3351067379946757437,18012968634542734330670965003787584,2535528505667036179848013749572,2535562359131760216423640472903,28190029806692029308232,2535523668635592042464668491084,1584708335551892965454370446674,112548828747243003386045502815134056842929625111894,265987294922175600080100695,2476109802223759500156074859864,147561752286267665527343790987393146203,646571252711216685359347896862475364434757615393840483,2535530921895361825057142218085,2198811231504886493376563125606,147562239064112660275647937652990680424,2178967920002462746757592259945,1842248227545807772321128652139,170160007804748732014357350663449189741,2179001774795568597601805540721,2060145019929407390690621005200,25150801998122445363827561202392473,17688400592293413544204185710894493,18094088398451246273900098114559392,4522093464225029540,2139417912699249904239227182501,7278065515646721446,2198842661361938591794544385447,2198774960631064857754510826920,646571252711216698652033661362452958618359583991799215,108155804874367851720823813606222357868331435040182,2357318339239943043799251164603,4017677081483615679,32174941154674531900864,381800449750942654845736186440688984446441062121092979027975085510,17525586625236949595584543513648584,15497345664865289731621436850183638,5296876331601391768942394645163933564206229579361333419519]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 242325131346264602192003439180391778639293284328799917196368962432026121114463230932377650551195085435875093714937162204236703694875901794318724350122473427180806762472277618489815111295159491838935275087308362317850807045921449793799141144207331080763825328850957136514566921616437990540674694035504784646085027245205771040387314532203202859527249122636476741985390548624636263085510665845139867747862292590016599049284430630824505046063651086756771566654728313342809199298927619394525749784067156027842428084396570114744427349029500450110757733323920477691159880063190303372809011111998835098511059342627858516858852742152589068758845619126130956289995548884392154404881334174353289892269364463156766654358536873664713790750878615706090420746471165412395379445169472956575658710618509298956986847874155260863486772610371334945516259191796679776002882055068756126861803391422713024281506740901341579071815612111464416822155548513108545396822557390156651620561796461481030808102507019120351254743063732742370384264574179985776443288770910056342869744792096608903872505821841235150017607270730203603711918663175034612114719986124277857000021131702577666207248753298032407239010612850128175702361479288017013699989626703010961076264779294966237901385445135490392358405945755345434508351673899372401755977143922393356510970387058902404146990308979324620138468468923778130514835993455179823426534916537740890504401827199969353937832857598720836139446920858182169285069434398599496148966860822111164960142406427856206841557055894302917340974608284444105870961599533678033720722098087775886394235393010229003766956988343516556154783064067326662600403591050292425348058722344581856750198959584715628252592605927059928423136093872262481129204420245835998893777521029387379780831343280224528535530373549342317865494292911346538737107266748579228948192870859739941891550789175120461521314707702193693381482777788104224148300403227573690109822385993561854779212471625707304626079511876061869477767982736280700058147411988619852056676981340160286390439642647756533330277848903002568379689425658366780512227902739684321851329922809730770813105250424285374925744937224464483611095918547012675576080556599479224358303675218460221438687555338731821157916189563340762092577685966654228185214245635549373562296027734762460331133873047699230419865372983061709631123084407851407178358428093091472296156800199443384525191157082327243487839006319841259370387110077996846374518673984731327040493461516115589152327185436548706513728073058567714621329923986687602037541787314873172547260675009810265392484426538802353789506055715447077758667463748217007342707807221348086292614224888010617151652986257477563219828054318760583542305732482859419772628281018512029571703942019825927952998084817345497019927057132692214991085495599859997470264975700324899230918675481450669600912857305729718163011695525208284775561773664709012761675639445779014590922321493110401363680838682852213920696554564114825128730170076760164956562003754301655269411461648891449595905388403260609207672268087053102972765113390145236916383373046796888540736545462154952934293940919747892930776839687285845747667047421)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [107651112452,13283205156062256832005,163514354633365198870747718323588570631,7133829365453168136,1743231160946602716378310385169,1733309503793474187024256212498,19797969284459837823642716340493844,2060125674459962511164720029207,2208749808454220971421008272923,17769272675107666105039996893044253,34979224496871577263646,19148773703892994312700421644754464,15416216048221088926908364905815593,1881881654272096656244790402655,2208743767957301670371270729315,36454693894751898050158,120904241618924725361319684,120900699267531452079808261,32912919032599661190931,78928849946411103852598499610592387324171589787430,78927154871974693037029772566220137260099295125364,5296711706595461178706785263801653945424501656445088046980,170161468068884114758811227460225965979,3981652694861356990,170158709522492461382470101876393910226,20771604173598960740253411202310105,5296711702210287086463778782413613551399305605906929164280,1393918878164177265395812372771307080130554,5444070754333995497926667051936179130998844610986772013054,2535581704897362135141232418815]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1313464324305532161895214475381711806338995401471455114909896977326159329488735760664499544746843734462116210915966948240134718728134620319819499694710234826608335005255488697417647778655633722671802787349325496761748429093386026359396901855484373534488298751875596322838716829134583856398312003921360372875143820257311774324120574293006713538015001315572670492405010442244453242745315450840628425753306280138760808362807369412466612569461618112638475388684242119854339587631109717311088003763411858855247104560752245022776093324122910410520933116534041154266285965082828577818066192091358595963111566126687815392986785832652245593341173533233660471065052900273175071498601024951987503939755905929259525981784949985876345203857837621133001554302220430588486197558706384096937034183779765908688423175314109258436254215910515885510620252014295301567871661747472185446660410718967979696571592527489210741684137554394851800144767154588911958677752345650468767944519732652752862448796055109268951551178451541830482564892781073291310891422104164869099537071161593666018729347294860852649532790556421983768855289192610437776662416702878049175832471648863455165656661492623264734327847299394586436534544404192762983957052012368005946147154247828311119572016823611116000930251206941436093752887891513006528115754925829083169702835007615222509939483193962457401133190906053181266623100509263788778204175097265188623284144931006694491428273952881480351156290255774423445540142750196505184696848742492085416574371224544820267654822589028352287810339188541708822930114074816644053877531723210603213402616831073085878983314920797579526491287742954110708338798453021446341234844042214868939964463709236903627255324335162277943904762588876964893064970498161392407672252549685895749026373313954015364310640056704142645482429790878093272465773743850643463450027599626294298255948825191900581999834066380290953542851051730182853051536459261347733011333698179551943304772240664180143082415993095543429010581267635424937024562226520797595777989472290197525920425985010651077548281902109453143534657895870344994882248597842681951098993189111295354792675942800844298994199409820296541886083461886822485711207034393956980067653957801676372798559446253198121677044656376573171432190698366271315256243107396876507837982245747067409531891263074611205061230574832602742681700421955813828862144482208887263369834717714459423945085851342610038557747945283022491221828296285307498602001747577468826544628843928550928995693188800133426246297820591382265346673463625944569357793154160863798926566364143525866489271174796234541326917659836074248599288915709197176066360404772048591799160847826753998260622385538073429305366124934816783377185252367871523435605129471969158746255700703426619700090081465567603987336894431028688787957430072698001071704272144898399439338875406544002734930630575783685635233595661235892410367002425132515804771726166525202703539635949002213725732406307822701147993)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [147561670859495833541610190992147521608,1713502463460056159546954489930,3441128364491874379,1881897374292896950683301781584,2535562359131760216436525441112,3351067367060283482,20771396180328070934007425956520030,31435972403438526668899,2139420334092844139635442196580,9634662459957848271121798408962419093227577482,17850620224821766672318369326997648,664560880558245502565590139285172037752211815959142550,6066456105935454030791599540854174489681993990,18580410573913156322811114636976439,1881891325678581498091963687225,32322604954940544426300,144238438729606213890925008972388639073,2208747394734760514258794848612,2149293631852220909640843534694,49696765313433459886757754991822467353973075616226,2198793095403874700790646448611,2198789468626416028436063527396,24297032203875277898278744683458481970926426771498589073374981534418870783]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 29415398443879429576456579064145929533653297746389209290427030604107168532374526804603670053880837157004903915335366000400804071585252912974067282869320283917872298816022983205359863689443470525264858376272190940255855661690552593824519009406234767726909648699879241254277427137759782957650390843767369080555988391367577261066599735472469495545645487080483509692687791827525896418408854414404489007210789650663243965143589507565475827301084532996623864152481146253142493878426816176097039988941935368244685791424167254766159251675631431747846370167448530395146032539532157278573604866229768576176627182893706037003704392951704057799076221632458540409655496862005811217448878075175046768797883924765488180263491681718876686663193966223175596154556703386150010797514127118144766078448637760138027027656918448469392059883910493171614724421676278639782296149963058566525889408049646638778624509722536077931077841731952399124048283551521342273324105901628607323140766923025371001179971998377538855430972725083116661716647368396513709580529186227956617640820504775563644415174231656896956321609186494036872021012402050692610770069414374048739381727121872061571317627356698496084033323575967712781099847221208648505496550004077676585030949683211360833810890944063987506696912939519701384282242389779552133524629408394760476072187555575328964761254345171448236281397435131680833620023700054633460738936307197968945718593328135718441966942037419093596670974976747729328626979841188059179858161464378295242250125587172405613737527753579188627635884721273449200548114002829796543631054884670053825509825960833127352174780286298158098288970690621595868538795140041250802568645922811970375638166862256578894481153381458186965781737429718951904522809314933647863517791584774043631715850606289957545441296473493054198137339856732848514191644929939824506662815140779801633423278397457165098482608787153537216970838677546380914341239805170806968200813640302325773709130465850208401682307996275851262543404687367909722781092431941746353327147680094116204145486845651471797978654890181741832183119727510775448817288792528349603900242323523862943239342818315650109069074559067372710172294944218881636278019940167730159133347230849928987534776672126840774169484781565204027234915233203773180111911772664406199367969247103549255053655514125586297340292629637504432743705830667814666468049832044431613354818258717309756963323829887329845454892624257809181822224702444005281914277447907345543821407353915172942493850825418700033119679933589854780025185794471178673847757011238110281294224457553704003941674719860084359929050606367909378876392514841536987843529458975040683386350223277910245567647697446050699469068814699936454045741237089702582133563982610725675694683987276454167924765403405275915039375281744580459539737241966185162438961254085955077336934998221028530516686971987462372670228200158454536302572655703777953298924932822195452991663704)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [18012899311109460241028002656068123,6066499672049982688352760173388929985939645017,18580509657479382758276354280792666,1743228743094999515916443066971,17363327370170320455441873851916893,3981628510168293982,7761595892513158220335538539336166607967265377,32174526768539406180963,2337507668882511064141123691108,228513103631527124539056742,3927616095326577256,1393963410709758211952468378280476298453615,1366736169058097810295343281342668845359768,696981374102704108421774211856582086501036,170160494651923198763845927932567790255,2535569613866404833786033873585,1393963413062993148157313152419612077630138,6155163659111863414488496762299786771411113124110075568895,2198811228404356035635086631692,2535596212154843496669681033997,20365955977899445056677636436665105,37931027908992003744535,2337496790025765971968955786014,7277944553529025311,17526111511813607912019540721410851,309521021757150921346523941,2357289320592044820718416765734,2965903519180533439764630153815766975467002129656386480252473144255297,309521316905056100699349827,50423076169529057474911956847907245004472977441941307018453846,162184964378279273202016862049045586776,27720352318369598787291947591929899878801576936391305288872719533316645772,28272936868523859102421314250707927205167194008741507606014964101820851156,8211096572585336650779456584260515449218948796323210594126280554797021054197152881494433923736554,220752967167799458547766533669973859078968480231676132498164469663007341552639]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1136814130471864720687638400178692978306946683234089441661240818751622059980343299069670259965514263077562444901875470508617013835404315999782031354238908058870090475280047394599013315767468290758309243636992936441036257479665949310258297349091519871604504905384464363487234128495032789073694780892150943714077865964170193914531070050553200633052094140626886518093571955212499507568519129599212966583814173059999579679390304596621212282743824890218938166658356617490515060887913301652688113402920329974449569525916559320328099391264429158397194677394075759597997494894895024061679248078920914909580559540569622699549215731384535943958843355538263388528418798265555324972192509599515745219930858724155022197381714672272725190257967475480640734228877040496869957816127248763448718066584370335968964387622999727086048875107662755898117423616532869689448575624501987215403195703402991084062522901299395603961221208445128855072464709884126057842023110750657538355179511844863078995022087637173317492826869482395046400047321323231390049224165768444788089519382041114458139786177567234186914405734409275424976434753182890932039359512422637186313910140912724813102810639287473730334261139089913715354631067935720472249700319471953786250819637704140580388310041145185811908795400417645682373934878046523127498605316972603347781046289464912156542572991936607348720398206184166566068891155837964799010647080788063256093955641626852933210697957670168129089197695874677337716600207604164719962038906973829110482542780731249278440939449950679243043554800261881379206503851257764298551946673019890352414550146862737650065311686447766185712198914079310885983597158135244184199048894825428971371481693779834402494434958426777859449266709283426830275936624962924950472572730550317361140050888837329978059527826255265693346728547926847792946944020292585037638876678861180974990077257347854871647711934189622569196418268626068661836172682466076365296550245369331917496838842766011694634137928818534346651231085373772891338967682176737912296287080018995200074009745935402947482577973148752563535098862295288951533967804875095535977697408875789015132995014653072372379433621051048330190138963004948525343091082917678928433699565195777030332222391695677549773685278034875219079528659233865017077731767425636360766701823036184726613170786045055707301422698987182224572879765161743263894043497652721055186968266171431223736339590493069555082951656847193661049829584365179305302369220828547322821685793099645888964415902349131313839828060237301794202352312701747071044844862648487529492092113482507173311462941790432496960238453661210183094440018229389956120032062537192654427906204266335408714010968385530684468403625249805953883803368147366962793325398308100124583541848683664567727839053492011325488324536315246186533206741669649272576876845572783226188510263399278278244374090758730726001866486126366737244644691701940)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [170160981390135984568207736486223389775,3179126742034551938718852457567,2297877872327269378150477341803,2535569614458574141600463332517,751361655051369996669535660267178426984469916169675969,2179001770810963758303599666379,2198841456863877788879525782746,435613939438655513286353821220750024254686,19148902452075374569645160089822434,2179001770810963632959273837795,751361651572393856002180365018036822520417530031514964,30992789678531565786307100413994325,51629039826488378288746265457890892381942216109681389269558661,36455180290108186961288,2535562360164129418984276370826,2535598630449366774856296441227,2535562360165480507690056951182,8544970858099362363560196996183957753100570572486064573608012672723705626411912442459895571293594,751366770485942240992555054300000421945394898282489268,20771485312011931850528195403851191,573443286732849205235686215846142889866513821685583181169718814727549471226773477428628962757436076336639]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 13464767510503696465543592365378320184094819123449928020585777489952559706805958792924152572860192643295975544851323745584966121750228929392380357063232752362665942334676462176271710956776966421186973876820096839582821791800900024647382995248771660832706172028985928098308144273953033302129963389284474288422470063947353059942379395809998486121040520062128411409336571157987868680988521458258652083531241338877266359173189242156303802778025251517991912969615209602374107972960977432822613079732820162673389977400761871756728330186606300220977564562734693548768043673651963953878577594868582771970680297025482661884536692027929853104059238086946203550135171385375646859121571282471236120065870559285407850799959335804802357832246290311098979141503128655583337543389737006645942636791337469031446110703465520397757719948797096984583319018072145338011241188636148089466761254009751661152155413663246120847497770648904845080373228330036287782591190976815360287505917988886493073942453919241750325087034681617750547178281332486150635078455568023144360526108184743225334990620851951155021807594113211813913555402858216291983301560088546625903419263681152966630931617369153181344850172781314496047615095958334589133160498635588225088648432872366992467086446790518816408370975157369612985102845500477089456437845364200521143158610661133529619407871798010603198514351789517136965082274195561697546866636353080787144213718667487855419942940227764853609326947570364880917061279081133209131658131328616126178654902036578788371799036375725891741200479297086121087872498591455180179322481718352951117517780265966593118599457344813806703396552886003745228175147935915645527339221011160139572560110318187875958939021147388333762454800242358466850955105739701588495511536100550489018663061947023953521253584829900549088201745377658293401545970619435231957067102290680836110710273770402846629052295348115978703844797314914090646859187731625175607416202132907245634851811281101764782031166972459205974318454169794256115800295347967922112544721230372285048882063050578687633258919980245985872474461954004682360783841610827952776934302078079298867697056990600037338653821767981447586808993071727722337545204023888370938834035736483874567234803710248448467532290391480918226343216209606707997779094465308387857365475264666410852136491472217208152405548871814871607815253215347795087083402359177275305620696307828964865506452227634900826681023524538000690562669916042296339737630355954887300873863138457535729815746369798306585488168044523845263941790171876100483856386258366746671875842264754106224915312629040166400144690702660015340471469469074005312691775540472103142302516008643041166006019621856141954140967731574559667612184777294669266691023053282714666819369830651613198349169146291050783523474205323126124741251875297049077612516860343650134671463480635545818583262240181119158323547398)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [7013106707980082722165320542824912989976996676819172337184,60211920251179382384161,383166273313660766146995762821500718822312924248417826,25962752021862366931273424554599972,170160332353028661811075490644600301269,91718951607954910088044911194228812476157809272789,2179001769925141513897446746070,25962752021863695222973909487757272,222468179205455416449574875,268414000385956350146652125,264783681512538284338063328,2198774960630740479834084616162,288968250022352034619336676,696956778759917281719842822113331962456038,2297893588806078593641962809321,2139324819507334676542380058605,2112263938852033251526780064171223968809313753779152271241016017854021961798690815]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9851713727763723469918108292372954308261859240863169414875992182613398744099996709017337357927095219032949917661513450660558738525194370148978311564212965433307097304337163755167309389451500292566476617455320154026902476496065097256746638422247130944424284508321996087997768668401377512954935423149851326619644272282678617134231966337226245252756208384852708148952156392826008650870793817108839153986692287876402846090737596306887207761982821019949103530767302122904229210669279526235848838660013274106738162154627400242580636731968268123191466037623992868860048520701557624402252045034496779662151400525586624720802492913358756908439541744443855923432748190113995194600651033730763143807820944430017260559792683713102087753836621917479011981376365590129362477296728926713519241941063460087878805035384271323681565583544614716896142095159859100914646627286379357427030831718980630516279119577091299216908545020821188630136145251118365784608199939137612993016004089494803573165992225132154519018658492934970682408848531979017104299978756102634870375170235941874013397871748717562424619377545918791086268328580533301021387175383778640763225150387458746253810017672660112073206052998099080551232732069949431403419199478188781536589116742112594406187664415204181373148108253657676073135615964999680936373704720311339360445150112169418615156567820725572386483038424986165428447733216542265648230213538256054069922856407827979484742312043727336189763834915169900092647902867160512607767072869614056294161248376855089928807846243363503009585012478048367510217882252852546971330962223204053620705278312406298846784917784331343837196538817491493192590526235195035275886139177909801889519020222898856615514364065560339240822915991594393978617198951638573101765653716574490296624397102766132726437531140442559397802738357676973951370173652074946379664315009614977673982702270711370389704266812430029331712098993368107014612239563706896006177482718456259129851606764222014495773419670327346717637530266324386198498461834037903879905578661987150641375450731136191897258363423406563237207787342456312369527540839297355260593275458786718624401889565990685733115442379104008991367815320987812664545432559335048942043282454885093095150302229265794943879932921406149369870889783428549336982352809222349599296456387758308265160287935688282273905263507727740709630319767322806613828382020356563147480476503853826322455475713343797866792701803099939343790144895319214078845329981327342172629169209756330966772855232858144872595707846016055916817781356472117653798543239247275386163279121100272206154274751585284252478679577561579717346284483631572854072703584865974288330708112357278570163598269295563672171223495384097433464757623357552519829761659558752054819628550360894307287848962589738556682819599361504662048343534005217592234753116892011419347206224)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [83680648327826254262046680837742790610898674821146,170160332323306011757604163750027733025,3496097423040212474247213230114,83084620242520763512660317099741063206,84413848218498638756998039761635485750,11034819371355536955410412098725984,2535586539419544543378406254689,27894611923054779967586,2476175091302162852228628490340,115168028773,2337495579624206734686532544615,2535596210826659908964621101160,2060145019929407496243737274475,18580747368557685051915688032348274,2535569613868134277634924619891,1743213023516470653335001114745,2535596213187861230768919292028,2060145017273076470588725799037,85077731782208001834796448419355568254,2297880289441255039226347792514,2169107917917695957169596803203,3138814291674355602105781083775577271999560457878178506884,2149323856473270617703759095941,2535596213187266553307159603335,18580747293598380953441519851284621,3927616088885700750,26122625378351814584464,19311013166427875645492960547842195,2357306248653761415396066732188,1246939495613661879507461722693051414227101,17931710258822979959120116566599841,18824344281917247478462971300292773,2268172146350153175496248273063,6066456105935454030803685847535237991858579624,152214293927869900726313203302484158635,27451944108478056376492,226091266919009441020782765,2337511295658600778551918012591,153463381602052485346956357060891366967208393582773,2297893587624910485793096607926,295011697375720221089999033,2535569614311000435317500029115,309516889542310443088750780,2198846292567264597671683172541,2535562359131760216436525377728,170159196409294317756267852102044231874,2060096656992944227163077880008,2297892379880258979012251232459,115168225484,696956778759917285347653298629745267976400,3981652687344511186,1347023850518163477247155251413,881835709180118,10142165556948335389729042614626519,18499726655565990572953897099831515,206277630122831139800318702362308374794044408324090493695978551755043361663256,3496097423040248511842472700185,696981372074324493936503964441344281061660,149924954849867552266201374,2297892377223171205682257471777,44194572705223449211160168911010635034442381594963470172236070,2535581701945162342461251922215,2297868195459395338192195823912,25180374772498915177477297639116440715033474567982063709380941875490466228,4278475532591551859578001959349,25714123113262748659267271152987179286666778393772140951710146,2060176449049022326806313576900,23204334447304569099051456342206918,1743184000442200590878822115783,407115901447603336615773120943759144504853481767709183]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 114648803445504998788903269152276047090645543260179172568946579300207087330711559329839334105370056923092603785623480707843722874092071341611474431083578939762457790125297163115968952302895865103954816328449428790803468595317980714813407800256398309637613737980988504653369246657141118450112773712588319517888136367957247027409828835918641681150842307331133408820208324043777129624019209154437661718248918956133474746672004297817458536307789424442978205454389932580037046161165199111902786409979714542251628814128631091484963723952789736335587017967700298877863577114336308875467391873748214271365073523237128830132306643267280223326796700665739903669951719037197893489910922452135306631977391980292185301565477964538490947210753119726358277241730016219571803732171992911538325169367256836191893099443548078740442277977247728316192459900322789670059835629418283633282237238315110241407184539470950711391198751852699499489860546551365633350730481314566966169679756132833916232822139732975002127200904732213920477495306016584918004796257565390728861815407884387406901662172619165073713843297201110794575898974253995882939716913087830546208785361206522976924572789635533304201943690470304415857249501506887773387537113488276685934341423570705565033757789392724871752103712381832080846417493394102272681168427757691615622123300684412966049896725395960150196809810657476136287930268826980926203987324675972599043233369382659260681024593664442479695991727943345733421980274676241333725527551916109992922670618613826171678471202581743575298851941333869352964824071258741508879614906901137267887377562817667264459876647748770948327645767112403213984201418795957352132998164157069222756375795598249509532852607031180748015876511689679056117768417725260157531462036635497287164494606869719554775290980415438363716759224296608515732615862742579759435541159659075048476654349185762443658967378613167530589249197216823844210435509904639401472264703941123353015366447043714441749730527250366201545681134654595664991653007726903271127131667765129172143698560725978353729335450129747545273315163161826834236700929704817910961457473481579685350709283148113964355104644584837292998744092237909769786804767424938848869104431864394510391736732178639673728796168021626229690657529917926737951227848806970154087921041434086195286054462977558063139974124393014896875026015776648468142061908019554201259391711136326960949731841113579871029767344324259496254782632643479509562877475418412021205847206864373505811297337475047893988975031282757529864436433603372208800288534196344486443619191716897943805689933070891676388092934397083256300338724889452244041741421298383276962944134355485611630754935485973982985663297390925382490700949752995623462202060547379421323097397425427218845214557268900449624222772828638968818588884060295130012130325432483210936574819162853498235552553726188734636221109295052151233350881758593760254293870004301667437306708890037243868750914867609366079709296666747186638354150339568277030883533128352541538044396393687813777)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2297892380175406884196972767744,309521907435273584501467650,2297868195459395320595714812419,12489615211459445161338004798264032366422141446,26123129928841416976903,75439319560,696982703574088807372541269061189688535563,2258271045068335359589305035276,18580806714725727500436680504257043,19311023065111011883288682832603686,631622563580861022732666434645176529594920,2436553749258124550668394965564,4268572012277268817378808965694,2357289320591756484776263428671,2060145022143088970239691991616,251485792572677730121034329,25962752021862809653144387723438682,2268157628613515997627837327964,27451853972704707750493,238179490944592499979070049,2179039251495976651135749335662,20771544747641518814887614634994288,151549760970389864186353729936581732981,251482545765576776440294007,4209126706414113260082641119897,2179038038585444126181752187546,25962752096817538778942090742049448,2198832996153631706350212819626,18499617655189235120485497317894852,269622632805130633967807173,9724257456673704952217608582269566419097234128,2258271043887509362555941563157,2198789467740755968582950333206,170160494612280103285962040764497701691,888432778947388,4169488446050004713983294319421,2198847505330871552013643950910,280502669871647316175498058,154208216961951234632628198100215278426,20771485326518008704273223764028253,2268172146350153360227086773087,18824245234613187911437739385891706,6066456105935859728521828541338855672863927190,18824344281917248577350076471716759,2297880289440174087348404366234,2179032001040868554887240494013,17850679677382808095158699160906686,151547894632194108161436216132327746500,391676691436926862049719129339003089271329904976186934837289692105,1361254430288363056468764535830588060314570,91352193759346118451537635505169970879180514962380,25714123113262747722510730292534792155085039618355406169058263,3464728366365803048070882076245776114944069482056589328455235455298555,383170293469155598274685055869102347026278930721483773,14273674819365391619237795852537408443386801151]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 56307696791490742227188258585056535720819325952755085735012416753232074754871478644462297878088218739489899553722757497940959857099441400213452362245640715561650670561452189999495057642133673102997934347510242089479616581680684430059229988965835633324557538051255472398537622015525982654685209862469800878452309732520586998612750623762204874026869992462390992877916172016840943314622042835220603376381893617574643733927057630091015203470958280008784181937842500642643365889426973841478992142282868596009191061408874260751376523345117021688626396049659179771685424363115673347653137935407130714985563222380488567602048974272089625418077219441342536069340842440807977814388259993130350678776828449766816921291346926420686057377475370353314017371963370063246599185033259810356082986202019028931135601538027868850834130584383448642139414111594507972406209709119668757099336649773011750477728420190353344165154465682770516838378569035545767814504274559901840125762172650555380046203032087592168702108065627762824417110831872734779621131062011167081740819973531428573646653144205922222976632912106724719750889297594575025185918268686619071206111572466757820493340381168813735582530236335935254820159554627650880536137596411774738736662261751901145253204233179576858475406198807097114458295616867625612225178410545607096002059740005800186244234813236387132234302670711707922869916354451261590558900423196377539406087956850892343423053411067754340736144798593889050665922586287301379934801348553709081517291093399823899105267254654333074939205671783779875277198953720525569545807244075650281776109784500316991319693959111641845683766084165014491252544132674102468252041387182899879546880562508314157935396418997853306310341028451827369524990947499655689959099378466283741459014653746270244092952255414251115831700048487312779901973587893709651116293041916744755716383422420382395078020509749237818781496371509953709367322656159000880865385720986596888692536081975576693127645021623261415499147591609865542712082583053407620458765427538383824605254007533448928240094194688416597851582839739998764733246268403721280164434392751481478475433560225380378195238766405532473256549063656799125615855123118048521694383305661508902209808588184645303465268378896813903829055291460016715491670470431095683718950012194679947390432026911234981173149110023343597580605598121344656796834883790001998106388780159266785301997592086967525727045206523368512879570939148677754299614914481163754230207230540352061131991303286784623254301296036626087308564318488612206618439288250367593369329554322862791299902449327324964711286985290409903160867522825645043401124965211743349379858684039466469964640921804622747452860673598668334358738059799385348267715761290577720006024575804491707849170141553589487059085874559696478430173503098940119658080068188605377981724057601707767593393396863975160679061235633835483956319055290682567609605285064738686384065138200560481592374899199412755155680017698882326797817454969872261984929211879578566395711103199252628806849891323165037884430015591205332358)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1295952783629360081451789644888580156828679,283055511015719612801286635411329501141686412751926568050430717012,667554401465036777094186356493035142771591688785243301,83084620242520763512516186517696982208,309521317301597207743376660,2535588958452387882903489228054,682519078447531772383901363610154618694448823281003992,881809936231897,422930228193496236164894016612457183505447032864511526138514910692,156867484368855062273441594458952445415,3464744821210508959701599185795922516928173549307293403064353092152824,44397009299045566708728346653895754256064959085670014403096063]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 441568393726290467268125874888216952519801358430033357501505401565411220106776301947960642163423191194718597056938425113351647019223254600475743123529889680435890332499927605722846694311278922936880805137554911341326026171321648434916446070600774003371295395256615643119369222219193311421626523516407635904149025273894143887305172303349081179552169283439000060101152079945863927134476054642167433384205489205841238230473751942755775350183808494917401387291733788068101008481769852477704059377116205386390455039877771140997054623124037989431495819435716987183030516891366709015740368968912097918092030425548936521001978533561513481970715951650688935452882231286677120941984211302004702516416789218814297876517346606261662716954446877402806705354006511455848121153198597218860570384749867701947123961959646916183137916938835600105789653688589368129509041826097353279414039349876781260131282004266473364432343708633988014627957933147306660864642112250347603059981236893372450454365797026061872565395318546909669936923132550426009942639643843426489456125979789088236530717812099514266773596694574314570270619092224765577987364629887182560340591327698604644101420941742104388758455342217279438883009894139536939229624873158680238930008422716755779748471522293256328199497208386258543799398620239857342207705626253941280237661077840201568671903304185600926045999428800803979934211884044416211380233402539555456465520854721646992319362121962217598106291868265814647701390364547087404501843562967326269590289857208897622552449919188747231867657583823691654110961271501051741299866465379412173276994777789565616852427236605619583851751101314828424972694810216283628775068792761487434250335943391517303862506574794891554852160937066784103861319224802933254996329517749644487610337752339529400811631061617789947896268685290933648914318238024466223794069253272546177799696436437334861842182755677837500104306539610819823082257528004267417853406518321813595584038894541746979798266365622997589118001870782404770701533270840230467584908385270231215404680745713360295316351899718146674290106696308616304792525412753707608066493148078651980991998744139132804291260300609951143166284795485645748590536474883363206182678943086662710171913205465904828893509394997923825336622334751131924780743831366434449997063244120996772340821091720560372224148347337215462672573731020640294363957157748677357843253561220948790965698394383137011945238984739020815234620444189148933670916587222383172141715449567322086279497508369474368928593080880891532186198833295884259900630090375668253698793179452821237020535523981532883361782326626917315762740439016269038020389555190632130168180752535225287468535208888098744511137332381859041889370101884902225151223973885814638105377953056863434861553601998292227639284389208940372232399678562084382791960234564945)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1176130187074276877892831045508253965102681,14136488680551007952346951721105262403957821355850696214059739308485652126,1361255759516358838966785764379592435347148,20771485327728116682767839891533518,79657905690640146199953082282560364229057933619058,2060103912908684762836757917556,32912919032599662767994,511843170911498230686180296378912239529851,511843171154887145930000341466279254962044,3351067379945189245,4125734904835387265,16950548240468955276579691075362800387694669698,682485097285496863892452241921591293366650807039995789,2357302620252880865880669958043,45802050175937278971277375590726170329255786034617213949980629,35355972043211721371287216152872201199621831128047417613758434,5836428516505338366115665220759834185265505575060994404333,528642376515886853385890598765648758565035672021350775965686717210846625174033417126261210283817084006399]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 11528416727932788266613806734603613936098780694073128322905152013611569483667253254347182796076476855908399632008526669688018360110606920622318830237252283232626309478085260324612002858974758385165029079019883098270869866428011320792023440163113522946468009099287997172081517528717285771707541646854250336235325020789915526128082957147327558969307675633391407388284978882610336514710800844997015239227061955790360787498412690515308737932897265735930574668446666399246391823374797108410284415058898102349744666453147141843489307115663078043811596299805339035250338178205671452564979871170064942407268525943018148461755293972870625363401595051894386411112335224238148950681779570774603723836906921405006396292310248599561611875611215760963489043429665672347594225221955099238784287762867464053757340843122875079200126717256595325812621314112625737075420221331276991070974647038598552782261249970048654626792680630246836489536027720906496122354446410533939899840970495342962699224043428508841268965427111257065029147261675519733667942539031153853341728314349902663371587199779462494776783357768747531532064508600211735564519723441412442431226876467093670454277656307076834616672935764395229800678376147537859049745586712773475245830051106256457737590640587956551454798809676384821503934602092052035502649768431014486362383210773434005764142385486307374611705395600759545539169402879625030265540506595720950815922127664565355413067580818787862830316892536952915595901539365050525655060210613851230066324503455501008528233966265522260343062675935430364254525259429080316299304292869044083627902919591222902002158365309451319533933321906594738532976628459934706317028163142623761338027115969316607130695805709917371515434087732031670690794904070610433263420712453223414689706391601025223177498831501677933748637821674378185047607109243203402229440371749675430830559532924583233421901378181003727769232484966446409233693968456233653113990701453655709284418875990841298582838573230154874186665437187899812263638530556239369194883747914525292857011592918201259530437228371328133765949301976737267557559450864362605948148445803093330641930346593741694725665717506905655343575857754532687735411316579088100347036868030102291325577630419732809213318896547940163031908228735174654192853509937321272305526324143679802648163962305110646205998973864701780120787486006798167096110254189749543044529824729391655638115069960049304525521191713718585882633932416408631851280959136278661412049402516649460264648476028976127970426627592104859638665926968270218386166193788582218656733198342789319883718790477155519724726025840415578129754271904508562806932514796029965112684699857072961160237151364825432688225599233096057350652718420296327257571926596689354288431584452821908521617926624363757719654287962142187736)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [287755043621218446800335090,285337191981989188450922748,6066456105937157852258899522939657809610027268,170161143708832727626965537564634394886,3927616095328940296,49696408463398657003568167878725241780022485856521,49696408463398657003597884486658408329162617139466,49696408419826563139479348735725082952454780367115,525626425848076,512391747219725,526845038581112693717685358750797507110736988899258643,28189813633912599949588,164431622071449730935173397,239387384503187719282241814,280502963722427840839823639,35274444490427802726680,70708609040860231247278932579795224174116542935363174294237465,70708609016909507433281171551900612745952541536466156793245978,70708609040860231247278933909023219959032415839170234574582043,70708609040860231247278933909347738512690842565953390595158300,297422907394449414950760733,229723651791840531283456292,280502226717422004498084133,222466555387520980153020710,209167781075949703746040103,251482545945522826891505960,171687538172378928994857257,295005055755220156601348394,2268128613360953731975429239084,295005055755184965788119341,2268070585363451285249077817646,276873234784567345235112239,275662243632230788681183539,268407360170508986159214900,2139417911223257939267744706869,212794558534718824479469878,280496765400281483133202743,309516741806289863638790456,309516740455201157858210105,251482545729547979421266234,276864084911241225310581051,275664309505415469482914108,297430877594884751455433021,275667851928765170456998206,2139341746829866384603021586752,2476146069849638934212356616513,2119539541461856821783172755778,2208751025201261655404619247939,18824245139106719762088555885113668,20771485327727672411656388434735429,2297881498365867664966400028998,2535576867865395525214792003911,3783298311641271234295469388104,2188914958988983899335938683209,2297880289440174166519685853514,10385465305445607871877155088118091,17526131347870817674273274819522892,17607231290234395427485394813202765,20771326846004871656469514645418318,20771455605072159550775814246510927,10385465305445312723967577688387920,19311191449137969167525516300267857,18580846426741929511550204216881490,15019925684684604761494979934734642908999196049111373996166026167895339347,15019912212941807177782502730934131198218363687972527459183596792256278868,15019925684684604761494979934734642903017102091257898694955518747763421525,15019925684684604761488993624028135524664139798183092799707008048067391830,1833487022056226167172487513944877536548859421904977404475466303287639,15019925684686212018340221812379334251972428228864501881157707314877313368,1833473855006121183531068872991044223924899505979072113772707052663129,84416120006834199550073040928391475546,3765220415117734236,64481724119356643929553830801525733427917305965045068358365535,15019925684684604761494981396236280239902114252796206712449045823827882336,7140051984267039487321548519649636,897228871971173,4129915469156687636049093800295,4209129124560900398918926807401,116241510762,855421657166188,855447430115694,864217750188400,7079856549407633778,7151914143445561715,108725252468,108725645685,108727218550,109799387511,109799715192,200705890634475240751378809,251485792572677723677012346,70708609037868903440137822454240914628097459780383113570562428,223814333747097920797556580363912512012003015074593826465506275712,18580826579801141520446746747220353,18499300742539029192040273706234242,20771445688254693585084869526696327,2169122431522172535670592909705,20041278952194640006768389180895629,18499142286214149678561920325267859,2535565982809553601575895708053,27321061142558885305619916373151322845513229487181862107492759,1833487022056226167174680167814287464233982675611747673947915228950937,1833485376551668845966445225143997210165627035614562842400035449221531,170815534124272114948640591460453822879,20771485326519190899177609689215392,2535562359131760282412056457635,2535562352047598002582197907876,579244925262741985635463263276216669076209505713008743180901953957,960829543564934627539726963681001301391778194464584114,2297893588804781429404318839219,280502668574478681021886900,489629273292863010929291701,27451853972719203266998,3169281252668854067270771454392,38873008163739214764189929997626775932327848556228258267856365425241764282,17688004358391191487651307537838531,2268029471997859302184708354505,15542996509041973671996501639263656573795221864759458098058791718824923322301102043600,2416739461125965468206112715218,5392568578355390685947780726419613835677882215106412924254551057510871,263565900895436322311254489,144896886359939278483441265263885038044,5500408365023993245126448786745914286889490731134919239312128425996769,263577412222345188289032678,2159189894478794874852020597226,1743213023516740873710689858028,2535569605602479661560227181038,3496049064678757844438170743279,212791016039276321471738352,1743213023516380572546360685041,1743213023516416601343379649011,25962752079892577304330685226332661,25962752021863400147132927416742390,11034819383448336926350673741099513,489629273238817616379032058,2436553754424059568037016908284,36455180094395117220349,2416724952687460116190663029246,28189976001016782336511]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 581353052725628417594917956574681701788950262024162834732834203725044013005376627256437378946838331491437892020924571511993189517018215055406843854822670287031728809201589773303027904681084147219743326177730211392635057772607077331869008545575402747505532106749394555512212836444622293258122769939407979442870311539179058996787154550025324048449145689680791825146567983102278770143631247054636892080575023050159303553032438455793886211368679238489623760151090247961821441423330196834509704719038133962141163637866699115768726600982099358935034246846646444979142887725572846335192864645038456814135995106107026355203094093056016340888433072878731458282655718774654394049232505715693926675640956982341089900387181829462933441247006076090396339605091755034515915398613840188624886500978579257181129132621798373183078412131340882883796969682694089658323490302948647967291874562457332310634281635868133346576751347295800707531438592723016234569316681629578941576838873108514938899056363962901477475841310292820073709407738950936014596125991195886607075969799011396304608515866423153339777316670553892349426942749096009073128002889780130826367860779438376656978983359989541834305465355823727664438475281179498811299540437283691552245377571763657421060284215076779695395978021187181785941602993836589827680264494293464162910842789122816016422303529279258980684407894178900819202401190328648983670963341541372988518599752116811722623912350331473451533144738976484832625122005333594081035376394003264042902663801090695279337035551554247044866568030891954895010713106354891563528495567133266893636278647387839911541636817502059414966694358516887329072288870807942663452850868717289810415942127136373745146839154817222789949591629514315334445030964963831697729268761360840891502429081139403107793848140218613429612725276378468882560015327600426706089297420477822159113493093277572193452246709751159153736710735881289378744341893095521156348535918690727547036394042053445231576160371884799153695243975798018722169397782717521578453679471052785813769415328479619820746809285437757762591051850037845059489555934978647967747731448492261084844525389864862871644244201809655870940775093834226055872803834411835892215216853097099798445435172774276189866906415860927349057441073511120066992028277744910690149636361195980694762714513773414454649112258457331727642037590433294040908962066956783398182045085068118276028276006125224560486339725707977633793255184204034676349250745890090759622896207833789330339784328205746106622726776260219453657042272436511716474668254394716648439010010106979116667508634615139575827427988048845291788720624300347163811402303650265292713734145139699363173464374565169996906095590913540097934283138072516111743174877173364556441422986061409144819704626826653995501055060014158728636626801358891891062418906397029106442187833121263340135905905695821122035421694871130689373019570367465176822083211417465967435171581004658694710455697776458889191078077741074283179592774933001554584135659512686203266183838983478451627054113767743431594442375548576931897238917404740512540053547548318559114968982978793890139785456100794198171028457284450035290723899821579339684999735216560620291038102975138314557139607200443455820631322426148171202714968997601889165863439092154421867265179530)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [59769198393410353148416,59621912616212924772870,2139382854588530986927174464040,2297892379880258979012788105842,280502668574483079068398196,25962752079892577304335083272909432,960829543698739098732776902094826141962271103129891453,7278065515645678211,212791016039280719518249638,60211920251179380814509,7350123109683606191,4315914556056475186931954983189457693649881257255056323282,2179039255776485918980942344948,27321085662490462519862894892162749174195080213552065125954294,298640836990807376744166145,263564425228064768018625286,25962752021862366931253632539865891,10928312592428033786920521529805314398226232102,36159545993970054869799,280502964587184952880149292,2159228583647229838663002895188,1833487022056226167168102741396715867577782133980930804942397258216292,253892933046525750775373354330596553583,358747314581685407652303166473789612641802675532015612619416286067,20771633864803512014380695655560052,223814333747121868962895268144763335198775901644880252315336061887,25962752021862662079158812429562816,11748873991183167189415183065610346966585785849749059412027764326015713561380671869630480203789273,38873763134394150192112676603188263444157057838385712003023882807408735204,2476148492572930059147942441957,433470320876383771403024232498726839095554121450132900281955653837050200749170956195785436787983136345650001290081279]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2899064688800249202708528576148753692014932782631470198962951279574880462368267312856390108447942153192990803139878764952822895500336185145227197323415950976371756405162417197417082498614528130157792992874304470301138799321472278219363407713826912336859016362577060989686377095730940375045745713443460345544449674984295117152761299894467565857838425089598225934175159500125955837480347526351508410395302870939147032966443108358331069989121008909419493029221764589575707267225395009805840200700947939919904663633818197851314797930873670215967580013353576365026122900553238066958144048001972112684414983820812037392684641889914425768719537836590846112377344876676528095660008496576023881457537296092759176465471093134034775919828420387225413909543374101960012322278451553559275028067089746862850040299942722890463726628337346236736797145602081897928436529203055748863361632403565540819394125598685042105266213003344353037474213536864517892221372984492839631901435200630632163287805200104893548651274254479432204315958673152953128455383625336384369067373828733386243705346499989414025974838311331121315795173742737059960687567035364928694149304125387710248392492379013299206333251622619267399618286019132315639794939993765875445207634736692444060586671286804069367378952149100510226308923266023276058762044483640668259464454631665613214856485342087181068124528292213999254386803148651846569936355985134795268840390786228263331695142259769678079299363960117103160238642830337067753347509325034123780211489854213216353686248896923822396465776948817243613101980461980490140431829994248955590394406127269564523229533903841306250394434125064101151448113592807934541077131210054271765910650971498015794124409864912004977320416089644970024524282065784372701295305576674749340901679068811187624441315497458709038354589983740574942500484728702483610400393460847592161990760258540029016661547589322050462859076893849101175516817226520822395269077616662833598549909629256269324149514553850011918082475078828270077828430585686576055088108832698981920545579851764133346156064384339578836997451576506335402162511715422756827139448609961268612784414664579132044012269501105057810527828433281639451490626850652461095970466098018170924931707991731951871418347946865302100615861706872892742068738472440385137712118823938526945893724909450990276365253664399765029831410268977276588685454090473395232108081492681134729797718477549618695412160171197858693715720071719185875220261610265332335866426502234434373495508137623975438123339181631723987726637533078831381355633274369485806483859808389056319057614104380368759918009632692669704242003263153504769041673376454908107077564384548536269347287358862232844809878558605139975725981071361578955514188670132041685648969833267445190789351529007282721065687541462472377538880818677175193217068036829307362168966143304874107679592299348470441917908937653303633131127613677630096713450860193691162405826875063446925386538421781955098495886265862122)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2198846296404187246268361749562,27599517931312745067587,3335069516858669445190585822266562954876199502570720474210,1837688551903474787,3070169886313872143913547674725,11034819382235131390103928521372781,1393950780285271648883575980398115495490675,6066488783014809363476529388717365233547621500,20771604173598960668006699552224381,579244925262727014377708993909629467513268936642453171389981668480,1862069772922665650094483977345,2535530923518675409106363102341,2268157629203667655414534911111,70710595179029360249901561500610691552730288795635859822097546,70710595179029360249901561500854120083266653011825263137404070,83314425163494277651355532085009447263538384090291,261157199129577166500803765,83677035231421724747041576007779989515240140059877,2535598630449366774875892233466,10169880344723151153800645660897408629724820748,5591190330639217020254961533558918189518867100593994380568,2258263790331402768468859434266,871206610418002814501073846661105784239436,1181586667591088047131155902517018905851216,93546319706632824615697855042192548934365687461207,4017677094368523608,22717170332374498969924160501069161,60359368032594372179306,2535562359131760282412054885746,2535562359131147726883444897139,175075142827439315555871917870387659081404954960931421822100067524128994720051189222880628,10169880348711484514982400818685830895168796039,1833487022056397830615384182425616014680846730862214686445884139517383,170158708720249280401499465363825243593,145087628528181715436582347,1347014173651208151810909418956,1524524826205567575710663725598194708657617,766332547742609248018512454794348192727362178113648084,357101810024385156255248833000029947473074338631561259492533482971,11419244822004575252808816057359400283208431077,25289832101664088381960677932926756843198278831761375097231024086019356154,10170098152024487997428903587236699081565058559]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1377328716148905709305381486579190180016091720394148025513523250525434304241123921990974177591395231666260276584574644011639359838772215227083367272851901482189316459779749803233259067767178791204688954436349978450781863926808526929313672968397529798385169840891729020198494895584430598734226275731142038281832712311239164330071954358318549230889309026104290078893837576454579912239947616553365861979006540541996330773804476583270637581079557606842538386068661411621211995156400745138202401616415514176721449287149782762469597360955047374004188740546711645600857500987150033108514783606359935872666520438196748428044433839012783394644515712638055595047043197490069072755647911330543438630884678583937906957660804921134000043249892351755379740791379711993280228259979255420871950180328246358791778218173235166175457631369772639936833725774651168941753577117464898927048847229952039232325540375168160176142952214180804486805406786248983855472651653739787569515681792254607139131038024028884324861840922610708139637061780928554898894437292298631615023788683375331645596937438870271793798407177164705348099685557287977837391979494094373122112726474364866625584062960197114981167325604892934431458509152320703024673606790365599509999106356301940009050367338375489075584617841812904512689512412072673603001002285699114883838831888867079848848665080662800513336961818868933320094793304602003816145476495916980603058174266442086816042101999247671574524010550596116423141664262549192965961303166832307746511155931852551255580592930913077405356644163627059752296743507285743543530437497952358784773398006197234065343922801609832857300058285956696628233855494711607031805245859676325768013018658584083326841587953705865831479868333549267083073856023596914776230251865241830134205260309810561337887814035309479972198066707974115460603810027699716425051584257920982627092754547198993091618285970136821424883674736583274630247098294192191675399280945310960236956784913616533629451713881332826141089554457965164871670183467635650414229945058497373923634445150659504724645443867234459401405532132038491874564126264189956294306966603769371304325919318376689000525197992763945633007406032543919059635447896696951772166270345043086766104386394950076352462674232208341007856205740583758186011771586617845395709082621277239944473036342696736654503581519992381925748706297389542597185713472255436741276450978792982575680255976785011117335285988878695268612910837863829815263690040521653116553784700363628756614968405708852295886965983412423089558680330258722847388309860801436336064353513970678697092629532154003537899900962829104335830146903518289138981268068345019635121703019161461348434420737547271950293124998858511849394887779061715374101405048035595568295841890609321768803859969238623844765940623634625862992920889045306017761169463360871389421671897392923883580542442097293239988738303273928962377296495718762608331314422115203383338882046117606613222344283237725146333594729264578094057584)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [275666965296099330772710940,1393950783855371937967871060237301992142463,212789540732175166659114637,19148456740462739520754849065875151,2268118940625960928889272284949,3335069516493294035857860173904712163817465505435332261792,15019817820213760787507679371805042544488189209047001636220098637469988769,2535603467923532602876460808098,2535581705044791921945969309603,108811883883325922932012965,281389490918053481498782160608711427317909255113422770,280502668574557846934665139,31878423963878402832308,11419244822005549204650499494646997537633810361,206269678879665679248275225312367534977696467236755348308227751915092770437059,2139382853850228645317562873798,2139420330550853104701094508487,18824344277081544200006649061324745,264774383200458481158862795,2297892380175406884190528747468,4522093454558214093,2297877871588769133247984842702,2159229796852694087189155166160,2268167310645685766677923641298,2268167300019928759890203654101,494460253664336325633259478,2060096656993232457539229857752,23964696803080300134752243219957721740898500779246372096792193808887592922,13843124165820812306093760102960547752075375514532775968934876942695316175058534283258,23964696803080300257396793319422104648010216017050277248252597255041857535]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1920932173553496473488176885933427540756166926960742929012089009229732242448780334675633286477427049478510891862512272871906110231500718079765902744896497513194060973044601326868273427254066983244777476846563110422688280834088227952228617782016117951930960897077437211481211966503694372843649247887049237817882504547663293033139956886362391943995836652407452647103864907933798068524762424496829485651692297140815963786723809570350735990701225265383200265895624671243312249543241917899875497439977337223822691686263203634106550261380727570742601547867635095617398917592321585797083796236280364423218153349669854780158569290928997371020745499138068791023604588659798880511224890717925995780559504239709199173252381859710992825112834304128936154036537885769819850269238976371980083219677307231676906289521786559441384459386691755172439621790038573921257650896968994536013726476623234223998538086517229183932219922109199561981877221767430378257383315547796143055950269505264715546443130405708536960254488603319375063442897518736572242969026737448258247830015245581753671466532614042198391758117030438556685257346567518071680698304881502959955237759926238831376463746104440388121311831957995822064635998866265254243450452495951921433295652493577722834384635265367483377349749785719632896980107086457640534116028921533095269066037227289872777872441553786578730989361394713114540677636562838540162123145495732831943757650374457267215307256246306639115024483438865423015809933814467926055387616945064433787859811414070863278921731599521567586070796468692303256670453201257247049209591087351575303941685357322596017344233612815514008904027694387698275987647952020322135738225571637444992431005184674037772445461999172909092579855127296187275303189068809492881111406631765643964377224482710329293461546817923271498994910563392885990118488130715470481049672353805580813464844912724712931725733695194163233942637787850169504907596128688815828564828454842617363289248586815616217574610891782227041470812336975538118487520514848420127847375680345626601260475471423838071865922871591756599294989999984106231950085697976682849614057526928430744764940900913212012736455954088010462057304698980733121724575159054994747134963977361160550312089190260709562689869185233882401609405786855084636988464614041664602665007554620530090209648421497245768232993353338614785321770909898911358415140421584860607208242310186335742286112444260119882876227919759620816673299868647019547661310140472821039009514216129458796038180804893273679829313487591920208849885699727475894404364243564762735340695579569946166588427641898439227607556743355969158329094215363460744620431473501487589294366572843028929361401099618353105829594543164112996575888888780480901447401171927506682454675302983332717171132007458240400413998996062390995229092045755820389778203114612509213771374266736080758499841962125552878353283712816319314756850999052118207534086280290)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [15019925696206149867744816533613435000990116929304240093514626098524207122,2297868198706760920693974775827,1833487022056226167174680167814287464477371590855567773078477772830741,2535588959042431353140837496854,138252693690434865391514238755942184999,18824344280708321658850536585443403,2416744295499457053150747179085,15019925684684604761494981396236280239902114213182125455316877027055908964,15019925684684604761488993624028135530646071457145657630421955093417048175,2535598631334684292848299227249,25962752096817538833002884093720691,1833487023462664778777443424513358764769301382971708995722182930872439,2436553753979662366807482644600,19960317700226171206725755173025914,2436553755899961236700544645244,28189633641664136657022,23204007596075348989834636906936448,84777309898959695018077462053407485301013972203656,25962752021863252519134942651758729,32779543200753768187101842305464463,1921999884235161930903583138072101895944339,276876482348299440700799126,2297893588805646221700731779224,18499726593909592568451356791683231,154208947128742911915168986427051751585,64481724119356643929553830801201214874258879238261912337791138,15019925696206149867744816533479603303221165351371530730983191125044639908,64481724119356643929553829471973219089343006334454852057446576,2297868188080697691107062331610,3335069516493294128417322756920009698822913468756282980577,10170038255681770052137105069177993085764286692,2297892378699090875561968416998,407112978087560307111555197009851230858092121612761320,2297893589101226498826147477737,2169122429012568559368400681194,56447033898061692551844020339495401861647864269347948161284331,230930954406063058631735532,15019925696206149867744816533613435000990116968919530571704386696371124463,147559723886830422706044369199186884850,20771009892253845056999840057014515,2535567196459216985310440143094,2535565985909219060311164598519,309515706932931956543600890,5709682277767816683739656567579622560871233787,766332546805977949680226203650701944255837537940814096,696982699922967854865461631448189283907857,30830530401702795198805495066278162,251475166815692914378422548,5664868450508939385056144709519617514554013974,17850669742423338087529365291972888,5709682277768952587818817657428947053540817179,2535567194834426185391016917280,60358917672637271947554,18580549284851740140262816910031141,2535523668782301303923205355814,2832560355123374241553274419497,696951461847953952723757231786985519331626,2535603465562223320026236598572,20771673515169073206773871676406064,226095398701583517203970362,20770930606057578788893208739723586,2297893584083135735797489350981,1238063364478123827231330089286,169180025295826313856384712928844226816166026478843507101292527180706809526608,2446437930891688765259745540433,35273525725321252845906,17931720104314854900554550446143829,18824344231137345540262684980951383,696951462983798608343929404212085426370905,222465964911566636352158042,289636122978011376483971722229576073038228969039554054217697212806,127323005804968532526244031883861176386059209977785910316338098784598464952920462206318999,231604941300342657102548972440019232298812584358046574257449878667420674177452,159229142613514481384863185717931101035083127596511161091822407738246652115431,4450095237373802984,2535562353081318285018697316842,70710595179029359937609453642366955600098299178737135622699500,62685482887516791033962511834115673868044565368469655908699731218369475681198450038761774553715619952012151634431]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 41813897303052709814947140604324554802385630943667103785406512273735148286141247827165678796485339932554006207028165813649706956409319138385828615969915700947307034177901503758874323408450092151854641530795574926081783541550497240177735258442197055586349173006941129644562400317366128577795764282465941424568315176156318466776780652158838495090146251414225661774194720067346036793223007583256629114342621383726671480464719293321657279315732721114312787372253792814617458444596777412535563650978255155058958024764623390219576207865142991783766230526386570952155339495477890149062541926334996171331966908677467672563750689630327713869658640182767604028081827637720644496509030894780419663974011776843229359209273346024866929439505218887701663990001670421945512989609365199600407058548352638970231899985340496717240432792649196704863747449538128589989367984367853545598185874224765546799979474235837955553824821219990033128344149020677747135456460829426732242023702636220821028869376510915816897779321225244986577595067598225744745426977491671821415254588798562682308133007009285831799919239259702625916877853339474340478254457271739739908630625866889226579054312646652200262713726107459251170154905292480936956640657323492839913990236792627033123345473365327220004119076974491784648449450302328972733147005556362115066635600904500488938453925391403738384368807987131722703065692488986483702073639659329609297692714653203666443762288555114278344568781055136239146577448460423256266349656309182522269918698861603397642828467920346302035085752610687092735629194653443709543962175534347809363918049376688729083688099173284900324936648298569612023508029675670011710793036838973266499611727502363305015608225692044563265651546748771915824816999113756478950755861976312625645648592606241214192729872441689010284733644700775928641366349885445232985488739125879302802542769972509055459332214576661622681663024967264934222334980319094413693358718499712159651205419199446123315733835793121828073024551323294902609337550754234456480101848456690675511615105696310642780731364531339477743797042535431346989261293694903847254294081525720800213916588480332205177180731022484839641570282018799260535387309111307238770335846046248232548260308545980710650313518109640295277781028185472403959786197296944391592565579651421543542622988335319118408524682138762485733425460066891664421563715871969824221303141527336690257163576591727034488514792979158509434108534688585159363852053928485548143335987821554446241046586608311902475158173208997103841264416145014735429060090779218603727664635381871605413788480087742908811488422973126273352932103469609470078888836199617705077529414360724937139890317488823884023516517144517715447015362382528645690056018912013679308474973701688044266314253080818129104112366618425040820237785749857084049929928731766447007651926845819301397562498061254735822728979593314490023704745077710402133057351041679171562824788556372813729661177714875648693237933380972438051476285505484616345523132395807329171264714541573168902854349477585121847394986038373792664021143299340394000785373386353398047483948462139220219161561347780276638)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [38872468912147516181100257712199835216446492060692700114800598081035450933,579244925262741985635463263280205570057677417112000860404702132791,579244925262741985635463263278210754508339068022464800346219887160,25962722349988821341387617333164653,296222098250340003760061038,20284747100435496822867385610943090,261155132914123325490870957,298640837170960157395139332,2446465736774700727990983768888,152342364163507415249861434,20771485273313171468969200352770934,223812726612894226364530087990849695202575572541432459848025521078,7850515726471824509658436890763248302532901828,1393960089262757666029753089578481627970501,1039965148913646638122181737423,223812726612894226364530087990850344249588831250229169953557330927,1833485376551668845963156846470895702836452252834948102692531152763892,696951461847934145683128665702587133344757,489633405435599714052160502,10142165555739705096326359002004471,128983095208913253102224584392923937115534937701373,488415624476171393586215934,14273173868551506560074714114946736601851640831]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 54601055390700592825643639587400990814595169691437980407929218697510037227697787964991200129774326272168269138094466203527739651224947651279770976871639072564406935764331630130028012813905934129101356434446936859677266383293093133540892331739554550217098531285498671334458505130939187105461521619375779724684293082110495150393274341787711043853880229987233456746500021495223288460261281283343114387058686187392658194394036986996306625031420217540060215772084040431051343570243234740066172350749984340484916461778413389654204534526445507944989414263608300572532145628688028695142418171350991603585079782301426269903351945891667046765387307597754545395029544054394409751138517838712220872253896353799000635505123885970153792901674353579539554789436730489820639862601881259789263418181951538870113253093875776308718462642449887544074092494289996012689558568794561210511753314325091284499848443220518460213739496317209626072625140849035812565325170556510182787439988397611647476221940822494993317779344517829736252296593878994911754682538412591572646146018651758914364692942389074853651248823182556255560514961416148016034236147479645007319190334077332467241695716279703951919215973278900074308692134541739089387622361026928127869613320587963178263524528100150574696341615204782239251485453295229908526291035641492775451617401446848687783429306790772081274037007241808554128455224607975180360962954126116129333271582541634401083533412360134860665179078002295305291292018724741238865481414212164583517196628082677864862099466307023619800542707159974404153851394338506395997060074460334554066802200205763789804490028978570945001533026046433496265226778223285485368820760861237162997911195750593905098148067556205235515595720848922773897654636854243301340267861542249282334965635544430505020951023122242528236762810703684879823590718631724583925328859257580912460171388800706436418934062792157845087860446893339342133571484308945762894125634721397387993815015087312134369931532566307394790541844540497613035043196414426928939520999059293849227812934591525748839781304553021963174182167491039794928718554218295036689020836797848323998547408941004002653236368784526775838490565133998611882138854338418716433380850695958655822720350533671856455766804192396252821066731143597397106330538686703740676487568038982582040451192821445507938626006651452420013895270858128858451534429225036043827724679311229780718060460870672097754993942644331017310967451173060690692343292178151815100145721886399460017730066625497081395018801162462989184086335306662599632289291578278258752819478866939326801175813075236791631762100248954112266377023181901878287810144936384577467857661617355192061003716544924670299185916313383560065080803337772360847681647255009509170900370154058272863550797930533763370339551478793065332155961771676830207248314796502126053681398281586250512323883572451136613875659213312608871772733021)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [59621768577994689133618,2535603466742940982159049767989,145087628365994935454678120,2535581697221895113273558580330,264782796248966718487936179,20771524941809963462332004196695220,4090307435037320600850784631993,3335069516493294035859854340416932315425573178187855314106,3405103981625490620,60358917683633999723709,32617771131804933045438,1743213024402472815226316668096,20771604173600434858289926452821190,2535603465709184582953863756999,35274444358486407396552,212789540732175166120410317,4040787418271318019507917143248,15019885244764604035517325713713817142986401562566189897536775546420214998,36455180180157561060585,170160007675954599383557646827228249325,17525745081562569861402293193948458,46003211670614961177122296232531901082970711626267942199639342,751350324934699096986693551445167857333296288262929711,3335069516493294128417323000348539023900090724920070389155,231607149859213124602743726895393051761955511820674250732505778765315071688191]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1950961962033395566930913659042261365076370678500671807029614378725117576396831386104874531545244435537346803824468045629122485664459346669586299456632481329436632356503066133562416759357128167144294680993142869846190414560023215645824785033297633581624113034932275925442238711933083759012351786136890840303187986418099423068899195342026158774757058309449159305042211149601945677476870997137513385014728024597064758522063371660795216229691060761182180721493141094341657474717721150176534718808405985207109491470153869500523495451223307824737840495772821525671762809946463271231833720796275687956296496893764721640310759669810894064018811471692701408719110797880262449330390456904850952251669210017939731260985715830461764506190612517013185189503623545465232844202360228737318156040882017693449644377302379149270017704660720573934768002011696577452339885920681719295020521618453146841207449909977819466278568820775375638726567042722257248774507627320080192875769741696527848356349776181480543740586212303341541221232594155798963804768137706467435405826208991829520692846256097221714718510478602426146034612921814352554029518892781919803159264604340680474843361408725819717463695527641368804534478568438621160257032802609291824822615018672361683869768054873145322186473882599694544068148049653237029663696236903416790538730777412176832998152610862252521095536178172358923311018066374676193967892742011853554600851470424107204371312907316043898988499669675549647886747317864570492541931584039612005806223925786181136906782317230886914933239616678120490615837120103705810219493653181297578559162487082586344962341809524589590436964900972080364988370329534934560461921760313744462527697065766418283417239772167550508218604393421392464228940976958445161549351493926432139213433771331454404422737999982600151595288621266528387513868641764392223400476278770911854914744314595480465188683597229135552949310086000984292243713733805773260236077170430854163991415797913027894235602297563532803387595911239108555259206426533156878486201675840853392125903838074707243410157646034668433901914914845669168344816074817392103089071002104142969169424522396089374530930405136558040345769093095904627575984497120824426808856961114729332166863497902836808402476575581631768852936400439616735207534242883964192353988729986010547193747123862468659484289491954576184568731092264100752892488642946083049194239224988826282661927670402159106161980889532439579196783503877392049119962884811576887729202823296649999221266506507765463933776881199451687487522811149707191021984881666375488666898299244880509686446506463614720688901828605825024681241587120523468490562042469427626612204257548909478811250556884812314756528060528797281519728337779501176907700714081380806568274531873814632143593716657597235060305156684919654937309766604302706892079520069487058951625071311211856795840170834140418013953759288419152187724736761121)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [289636122978011376484729963903203526744754197414788809567884164610,2535552680640932999145395731972,407112978087560307111798625539176308035348285400169997,2069168025356350918719399040949275061992974,1833482085542554203554361049037331194212207220783722045119453538172431,35274444327690955013655,3496085333339222410390691069464,15019925696206149867744816533479603297239558220868564116573026562122858012,1247958420835731862951499349534,17850382523409262296664967264222762,2535588959042809629112130747959,212789245584269987306421824,7278047914869702252,579244925262747973773715883236279906673405032572088058376244837997,1753075437992262007471620439713,751331690342808224003873991632836359271828445003398818,27320889479113065499994708024607530393220814792179661962100490,126951527354428860476473111,27320889479113065499994708024607530393220814756124476664069981,117279087761794098475974567,280489386702651994480721865,27320889479113065499994708024607530393220814972323647056920550,47608874648652397500597212415497318067996561077249362658213872,17039762110298981498453493104108275323452735473,291281627682488077795594213154312999314063676406884084272030957563,93546632004185871186193909688802438291671937859583]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1069248961040804995493790536110105790135483450064242704458814270133399273252014099738519122705543671604166035711697520026083732936020162086751029817475240755181611743806761089201246337273649448034076842386790547126901273298364174494371831990754711820487300374968984485922140094787265903584936921211022336725093376794986002203751787543185088387893715380300832910031000254816448388574542378609697995792316550187434494256807006016806900467066820683496378322905829875226956142658452329048639394686627075372747029872781981726677452541377465147938383144725934002130081895061645053030479847220344604257600522986480466434675977165305864631726178098424272463693010010973249599720576541700567367380892682605679110609563850537770231628033624923799822010895909394089875165289827095506599199740641633318551521344051595285665910192153276948847223436978656524945139502969679558585685974538248739376334923172139130934777842487879689546541909849000962835047019525319549980013852988562415262841838487765139816927399039350862555849443179466018776681878854664920818980459314955869635597829156007151303286445637951709797013085515061650700557606668364963680844467357447539364022407324947696063407516595777660693625958800172125460521840540880253682440286759339255886709668074436081451553785764039695972445221042276759351555095509822711639587595211690879888956459107006439079214406258809245348651890160473116137489232770808216883457738608534546731056989438749821712894968319017750958394535054166951992411296954073876370151421850338415605971682574763230469472238213812964904971832690265424499411328648265497893734085268773739999115895839847629165307327946417523291086358857706114728415037224572580519077451832402512526693050700895761145598797867710668032436835901617151653610305948743738950571375029175495162587682989643116753548230485022238603680577614936594047769814126879611481265056278421354105710648570667669952187438189059369974732927978854568968368700414384786485125737732417395259462801371082345890353609738113260597110845972510607831544596097490861242082667181588684880106910294446035851760890762688874471030507044762871021086123320638678162090348724834064128815566942037432716859068821109972130223184213892613471424703690670190510283529724469405246730081891968047401254539802509757300058998145195458561232563208558584820626445221160851086949986114152017480864081289800614594443087969418921200644708368511357616081216018691757662276343989274685513724298499950676054534190131034814098702630750538928246537226624911844113829558949008955975472390947311660353873667829626139426715781595343060642824350524771574091106102018791647295958545381155337525107278712413581713035933955451572586556736298006472067558073137826228301187033972082047842656593470405092319348963170213309792270096720612569202737042547201078380924185219121414511360007929475094484482918454268031709713447432046654472394695907486140934664748775802247551949285374048776573050715428119184)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [622325192081478,2060145014026017047105339670600,407112978087560318410317719349375834399404086788243536,2535588959040918117268635140177,19310973552346618513284580819026003,170160007715505814136634319543647223895,170161143649411605002785029671404355673,309515706933037509659869279,2297868195459395320595714883682,2535552671195443384688241950822,49696408457954139051703514048704566389514445144247,23041728506160582814375937237729464,15416285380118614875452197007311034,41617205837728362381499,2535581697221859084471168942269,2535581697221859084471170777278,696951462983798601090226912571720701722815,1584713173616931104166351749319,35273309541544290140360,2535562359131760332989589831882,7871277257850625073237878589309237115225071085780012777689,383153118773090507558933010079570712030568451057795296,19148773691802702756471680377864420,2535523668783166127002182697191,19797998999851022399842955099652333,30830530401702795198803287720509679,2535494647183932993720283840753,2535562352047345801003065622773,2337430285527586430845562667260,12132041001939529618168553018821537129864249598,23204007588821794072146862932443392,6277766294804488247128836094888439744309514157106779439366,3405103981626671367,2535523668783166131416336449802,2297868195459431349387364679949,280502965019552494453014798,164431622359680107087151376,3763492480381102515906794111250,1743213024107757299604541423891,579244925262741985635463263276216669076209505712954691189280489749,705948776176459879623641620964551208596611405474127571136635093274,1238057318815881969752441241883,3351067367061078301,19878940413349447979050687999557922,25150772283934577445842702176043300,24989077511390203284714737197793573,814236912485927320092028048360506293792797339542503718,263576526508297135630598439,223814333918782321628105886779421617039662327555021123032182833450,280502669871647316712374571,280502668574522663099449644,2297892379880042874415964504365,682517618239424793224808582828868622694709808415162670,59031869077812029309232,33101853229491247060929375728484658,1188557851574266641206350201200,1584708337913652720420739039614,2535523668783292317977473466755,93547078019084521559982102849487095231024488268243,3335093464659435686586779749077011091900835289220331487737,170160007804746309733950298845922181627,67643549591474005852873983928035425834581846384946501547496902947931684486087727611265535]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 290610339700686891488521574940732524155433783490478596389775764598009905949743646864099886274208891404492822471715624346285968658778871927130018528516853141759518752115103076237061799893152414089821083290965758803545463780951423218519419646868595720627225467377541699963252171150666736460821202427901017765298319181023897591459864409193573236005980990792286085806535242476805321777587737460802094208881899721282314090059666303946116434303191560276175821174530614072625175905044438610656308283035789093671738369391393707438608675751933609454927435398319460597810562754544315047827854437590742690217583629665930157639140794484849833989119026486882735471995929362100488531419154607537630631682107387763339851214584169047958833457087673806766556071801566736540719907094498271426837827431538371260797322379691357336441355714729853400990321503228062320118032657087113350926984281946698859291807758708399000510978762218585258008849122901151890604319472561854518549445369453718250178955636198800330747413254973939500366213331430924537380487060262734483311839158956631367730085277838522289611253824356631960923152832922880358733426194059994228221212410516924126395763836321094412336481675337476400076956587254478318142854525925843955242816400301464756167470823987240375836367894305821241783337476289445070299531412557037335417118026189356434892247308870113376875359485927321020714634544236529968898120337882392983323550891305906941545406208733254465179706174567116063122474900268981743263966634023475069014449348472035408733439044804375463225690292542491435392997323472902649032899846399986203735228237753408770305134986651537565713432987783875455438724007254255245830464358869793369292404466710909615145348656436613960020823106794558550149962811309442520946551725197975425976431264016930089005500678873285035410249967389202601522164445895657377403176784986729307761907010267873261008293994921365293514125879557427635201328022624834638714124809469862597705808062299344426246127689977686787551615701062667437413301468254598030658664408070353531880428163404486361349708258255329611605653406315506047115636665538869944873450100486099032528201284682511278749649403797298709572268103385965936037743830750592102091544484795079201001195269963778381409715200819212171452215267867955322200313131316791940516132510438186045754176053707415507518561444663060368285284850546039020636553629025248252810020292015962409460672270913112303311459078445939109072807021031117459217534581617314229722872488937641368922848908192266904477460067262104093285423444080919814003191753785757576270303030978342129988275826788803372648010348054120779844305824116939183485384315708171983472461827471571845958984214771125823079965178749722833768243421826855780133523631048812942572601978881452477883868873410458730638569913228895205111151426276471600959668263126490609392781742080734958782932767765332122089887298372720969826189919903706209524502954193540384785880384559131954160206292906424492350328260811286951205817448816866853102110704690601)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [22717170332376269857350838571975315,49696408457954138727135434326225687119346515722935,2139382854883768964110349517501,30992789678530237440583206598066905,111003925623106567988034025847136404202,2535528502124648845738643833582,12132040997286420257309038144707162782998610703,4130054505366995250581545566992,170159763970067466370298431852790956855,154207973474067284493222021660926559067,44175921793887360670968620541334176027118789850362313874557706616426349407,170161468286796622884107261582956708735,156866510387195206671496153044726891393,579244925262741985635463263276216669076209505712954673597094445954,222468326707328422930039722,309521907417263582159520697,49696408419823239420333917542309477451068113830862,20771386281640804102818834073666514,280502668574483080143979475,16414045444168841180086410481589924871248561108,280502668574522662562579413,25110613998554665983166348571523862900214140435749904683516891,35274372406449513481180,16677748315007238685661,170161468167965259445015095105186448351,22716843513784947770672631221863393,2535576868308117382983821247458,49696408419823239582662529894350580797247395611619,17780732076354548542599103588605736193787857753277590086520743392257917948,51427706689314408174225456319518428790072946786285941811332095]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 55268889022217749889095048003040395574722120799666542870566440573995241546614482375622314088968396358671872149789317235031287372574332469087448312898940426595327709717559199083097098564358743081923056237296723746429965911655363370061807495705749289044652426445007152967626143559508719626992813486011738418534548891944872395898932258715785098285624055026048930790485384748019850102926302199852669913923965172326398140540482266713785882606422958006094342345402903768647223661230899685695871331617644095162170473989058053238056629089402156943422517926467171945840669588499719294020768134951105093321318510589626894000498772232451177992054394048277206213473946282218681283830766171608984555114654891516332918690758249905860069596316608331020748980935823725701119789368750567946618327394465436731136538179636544126599380589195241525068472036537607938168696928893929044163901412986868013225026432313445537882821082042122934409616163640194731641878453892785333175717081600188940814930125028006938964856045563277607111169417004956257131108707839840584489320477745434883853046880571039226119983479391697438244342680807703855764644202025901196188820607417190844044109348080258562795039440891017681800510576094093076385857813279218928426535379817191599141010587008307253021972536627334757820837244559243448748692638000503122000830968068273754972955652300823272842537896279276480277731959796215632753130811292424509909596171399351800696940520421460613382506676566133080310333900280487319831908994584489184099923128957147524856567339887034299820765372956424730589639344272118908595240695223871028957172617571029140705214222265909194781574186542385329189388487082219459397805386231333781354384919256721798078243565336790656732912191764531989592883224976772502705105763274987324536039725587994773906652054006694188584831467842772010964963782476456558094772040383846076988352019842693323469863353737798959853657550768319974710039336188599542799018696833339746534708063346386789864559351811600411940025263809281899308503327935415290444046691973051931434576746285783187411205194719617747579513216071335644420961293600474278303535807814656234236126368359244522128093330127247965866727319401205136111728360136242465341293159302255166131855547913782311728277597220621157303700504404208358212861833185462436573947250079061831876120689490407930025525531743892262723820818755468033271190285046354799145850537152700494144994273936570762786219859759993982361971055109275441978358715726166779334758135316881931241924011681594653163989507695353387453858665048983509973856895287614796580373040440846347440607099388644896680347183723002863000538960381288421255782009880994617285496999336913084329510031901142797866045823439623312967473962201259127371015616380994824595244935667796657336735410235992042844230922534357122146743157818327365954365673199881171763622087994881143472902739798078478439520492020290546810707528550501371425925920112516281782795185503728884730944294130401749150076827953516610601329424937261865524)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2535564764881614704620713821261,264763314289316523996759120,2070046119882213238056178730114,261155133814869626356778117,2268128614394079486478650721529,481947708282263780652884926439416876982577786807010560,2060154693697147641525066548481,1743213023516740869312106480898,1743213023516740873710152992003,2179039251644037018873460835669,45059345326276552835775240549459893757267079908570198104571411052242290006,769290622194617941595074994030099848911091372216436110,223814534786037854000953611110735303855865305438286890286851442085,5689150292732760511344484266906448150684106029580058510764,20771623980641064469211637412971949,29232619932544799243201951009448812637510464325041,4745174427149657959133236955480702057023360645941041352256469826946483,49696408419823239582662529894350580797247395612087,3335087478348416810873329695066205353317539051340757616081,263565900463090758084478418,1662289000420709217474086917801315170236642129691313300383910845394910099432680560521184953823,4634673628556223099652972785555041570502472380450932409855]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2054693414104902894550919188973433707190321358718733901861683638051889116260316422564040789274519802767760400911206818077851215896687154748476465623796591983795944745959662562614883951155746698928976431456957199487023013674168420191017719782548226324870652347928405725653072313615581004340333026684549385783218839730214679256556803257010971226846012775055756519575108602907870496355770001837665489089253962100551910960908931037840215640990384195839941729893344289705377227210523580509389044770459972015731925544353405912815483559177723490811632532989789070994948626919426722319732407617076860170071392741079840968462013542616596900713689948890342318313957174392269249039206378267602413403074809208490524648186423323356111016569242471541757023802774881443549540026479531872963906390039845797525991549825227229640974753038834515948875956333445198829606100995277352238671389492386051298169150766717132059765039830769464668985155465882038143671328122882898702409228891024095500882646217083869585180699400914682565169283439088578105684869848368403535873014838021852628029513506164079948193682777952477361939098090443152210663034529461762054714176474917618419237897759272170039979828755101467911915424818215131791157349771358594196492027605946705265839999862291757676266630325463644457941460702809524260906963281134092318632193231898717660032974006419520918253335352814058244934035198868659312746158383474957252122747189431141144590401530035518941773220247202335912655007687397315271159120100760551821243022988060338402993578473222330752622809500839266876485435711050452279886442711945569861398770484473426748376938045111961894467908097761569410247567219685871401495413284884800118073255001300869534824756806583239403405210657661480234248443235461694425217441570894134171392134012439148659158655447285018917891008035400288413899736650354394702973050260021590167721498856626176892910897007343904403075750820051043612113615718986926405615911578632196689940485266584146064014897752173067976487395868762580816287843052437528234437628769429925819391296924161410742777155066525473417384903359507807851290044147633368466458974550247732660466638595894507950409942086005811128815088382431551899793879389397561168838070362634705574046977690292845112003259553849872114775188847379093093727155357106669687590104623074939961885062507477055012049725564540655173571576689674130248041739320946838115545796627009477926124792522737329295825237542331334332433385108427654556869597307202598017127119214175335399895295491049536716963770261330655920916025551245559497010366449564810762531569549612063147498849877883890177308565649230389590244386883789909728537666354834172702184347569825917266510314006064642081326555534008575595665578698641315796339940318846186519743809203017670085166125659790376694781632379902464645866129520189322986057819932077573193869389284587839164868227921432333154273208598795213644242220)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [164179536538728979562266101030691292673,49696408419823239420333917542309477466461276620413,49696408419823239420333917542309477433475927787235,64312138498665663854992935119685191814740363593542,1833487023060930267712695855611531363703623137909698605021713494329160,5392568578355390706905349187174580704358798168819722753474602647832393,49696408419836532106009294296899663955217214490515,15416493386684441025493285850728357,1837688551903479719,49696408419823239582662529894350580797247395612584,18824017371440036667251330864400300,202929251221208422366606465793145134052196552465027805608628263382390477316436640735053741,1056633536106972102537265061620782820839598360556095487]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 42730562057973080543187444801658067524624786025871071933748790818267360517156241119132274105101100636532257253558087770972690981970751202322533251380641772584863117182287131720053420521078274462402885861482337367650358296887162519946311989988494180393173937016018444670971644094069933459269927462466357649535058238620203322616312142275979649696141076775814985139225626599267833655278124299957610382314185956840023730612482546766041396795539881459054301072826983002878110689273423845593993643469373032302896321930575684222794374557015321275601415206419717216211837835754122359095095577671797254260613559167679767819439836704189451243303250276016633764401545878622803735090077295996040667894782043840265754488377153733159190145919938651078943993495850847867883528890427706646814325092354271411660052402459378769442028379262394213017420338710909950912024091519127992698864210624333867410163443865121164971910139034832056679521388870855761054151127753248805781432203061167230223316595905055487392305036064970051106126947979106944982309082639411330745685639121998885044707698148671838323162831216069758289512046825752201216666220119310708129998523638585767704658185574502098182190599740412257153359463670094773252078179048191248974625609758234859487706959131763660098748382597417475817934671868578384812877354257154939384687366585678613151720674821906573388509446633607206341633120746773232268172630219482629775815005319869538535512577647411618959568422369233729642219831588582267170671055020265400657073975732760068154857778231359066725030608429738283158269069324293013211223001589236540414289411918730350941138172155575703621600452429500922054525322514106825314732820785974132108864334089328777129951364811330254073850728325212084397888355276833949448408400774639437941042705638318925535643398820201197798499305476997769586251370820389047612911995125246867263135918676689809703756083203543609787359638337732773953919788156033424052490967597252236063608334234043679166298824438806054602304211609766815232227075592011967777327494425819004583809377708280276355720781035049316117104893998909770632456610996910622579052130575028393986244864804974284881448638944835005114484511114459562016112377694941520371827371073353708138457916291835260914762460784507136807504449655457583911300092369834835698717984497512895135586977273254458886838280753279105603647277336744276719034553802840145045613804981882310150347287542108971013974085247492834637736146576767822464003721817020704927620122096725801528391652403224995855039735360394875228641422476028728994890166814189501454042104095222730585588271923700904829691722803848723701112975671165185795515435921913186635169995226290742173957204681060215143631418996745872389612799654572786192632820097099128315672224327859052021575310663873389053348913006995672064756370159624362293423819804903068379803313546)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [246088007006988907124346813211984050388331358294331446947697789594995930581111,29856974723800339736423778064287864,6066456105935454030802480168738949879331703040,2139324819506199657273210194192,10421376793424116517968887469457450400664746752692048775443,2060125674164814610383950596372,2198842668444983816166006737173,2198842668445488316099013789974,42188218846011678300187412680232289397236945330041599417962307491788376345,2060157111549219357077883341085,3050396699445268115057284827423,2169132100418584969674354084128,264768922135545932574902566,19310973552336877479487758448675117,290399868716153227485738039036395795835658100471672004985453806814658818099511,13202656457838535539742040076412316770344519993,16677748244638494509372,261148048823861499735066948,212795443978526711851272518,49696408457954138727135423445597748324950593390920,49696408419823239582662519013722642002851473279305,571756619234543965646024430646993874415037251428960642,35273309541544291256707,64483808337240388036771287463570287010406283768462894616955268,64280856863824270144996735376385062347733130666382606821640581,212795148830621532498446727,17850640031862394986377110977661323,1833473856613696808798995686142944723415781936408655605206779842152848,19488583175461174825334967455844973272817173739851955942517568237932248607896744642968,1891744067565656877067483498907,9813367905922602411546772175972258509727746471,3441165778225154472,2297845225869705466926352058793,17850412233970205254020920060561837,1891800892688376148704153717168,251476641420166569510062513,183037051140067258258602101248577214933744208397105786785989017735847570320264381960702390,314323713411560580165802368270181610607404778935066307108555344351,1415588158594014804848548571489940047027833664065010470474563058640615766763915775]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 45198036505008139110764417531341626356112165121299530747662129465967304793702270917976596217327215292591417187295064007356455869192180851967585953947406494457043001452787369772045476060669448507548224786196919019239105051750352157935639259818412899341209645195773460554133195658070665450089423240108027826842066487154907038903387948530718501043441603709310287378037985704422510227212462018058156118309444066168647228457736565177593800862059870958038097321201861519801664861625379462064155708411132336030515625968145867020525556686083647977336109328999111086384960795649513104021521345199566102282626290995386477974964714104576349330210724645661262879942975794911147295960151571640639406706295431028468422330431888450569975613623451676840742299544285680561598128427796738047378105314303543843688475370029500727851320196810403853433029673350547573042514719382887522094338285192650425025441605786881184782259188047781794590790442991186421791633017620939263639968516164524070230077816895226355406381804998207063333901726441249776212597137666383147443019011993726847772998275144989403674787924756119717634064315142100006320627312566149840423303287007575569170765136111792829923781190518188426261663477710802741638272491933242894410132365855881914855842359534051386763150023908825433623160352862878609632776501610909232600558324103871214816403922024356707815447961469802164215904343761864212015282928909812503582056675942345284544215241877478455654531464933820825039025997347306704359491974547318398911350157684199424843059634742971702887944546908343575170535944290528215505100768150529917382029656841553816745941380374291109278770590298141857144193969322153105421176793115862749944738921078423164807671588815226705425457093202033237523346374045997434383051373039258702802169311947588534723245325837003067710746436738885930801005131630368041764214249256691581989334111402122686296264737939029170635215818933677638708823139447669743789014101021749733992174637070454334545074328429994310373719590415469238826008384089939783464592174348505234687706528335141987231564797489724104935735930271773956923811865822264697934294840250608263193820729927004081250027595530531000988836857947985466285389386939602527963513191582189633869294452528693286026982156667779412881176700053517241123533081970173697166100536845012931895465906140181472196601571950305883053729355440864311042700030013206696493664081198973832865384132262797459308490419653829721171076491977428328300048435672979212890962981318409186287480390876468140325218599056732627776083512062144874660464168062498623390106425866584299887457229484054300300194141367173202787644515830983093661456359811806316020925773576864352497473916151442000320286055828382577794850480909591394524787692150216803076986099768775626715578306744836303226451020389984551227929267034180830815492697438547624210566030112568757086886908022790929270466009847908136806035528890429021877)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [38874410041472190087501719195879165989220364354108625569871850225061218896,571751503978813307485810717750079367424468455665060435,571742368879874455947319253236863105548792305731914330,1891736813420443378933729610331,49696408419823239420244783438234873759672356194912,2258271045068335359589305240162,1584732519971495633572797631130,696973397761173723444146809317993090698066,571742369459775518151388205870660581019705437050784655,4683713485863931652015450576823526698292101382607655291806,5709682299703567426364565671505391845741480870,4683752402730199570666936311814701320606605965341734620072,123043120781007899200616426418394999477343778493467332692898257745557927906235,16087452500250486524862,19310161359700239786780070009654210,314321303004494191679987592909485154254615895093215565846465891291,16677748244638494510044,314321303004494191679853761211716121537115863810319397841509960689,211370632765628644860183484875884772652905058833780534309399323599871991331050765269748727,1833493605681761343083979293414455699592936054302662823759333617617915,32777681329270360976896337276029951]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 155962362560023928833301611411711444299799809158155404039151304986258952809264073242576107781649176769342006398587279141325001887147731164463541057000581464564873718413353737871691855251137438076847431485408704478832135104095121846174088167743112447658034480530308126838468950821465298892569008832320074428227018505320266108838049678542381881473618246594640336389709781131442924959138207114780253258322357772043724046049241888947481612061804288120260472757891602599889238978246657968146022716003750755589520393037690420398414753151281149498897517922643841550139466118652506515359972821125964117854178880457907806046341279695156187202146306669420786078061743313972222321472863322459940568645119298326184055004678096674590486028712414359335855427764864753722064587687760487907133542702816850919182898691446523559824152076071851545890613057265092111623742338034290708022260503394091395991192132918965976164185716772041747513097974874903194909981984162677811134418889100063449326532113765180550918114213980948821207791893376303396721632016863114167770271483635970970850285339974142580484398524735324664962826658482034496610517116064360850384019880505661222289416607599029220402605013990535083488782346645542114370965534897076041851916387572415768566753479789208424733948071291034267947609481289832675717822507585483533985530292447615784677060698877577841742088951589486059957014238647221391797257057815689046158819449753568996677853160611406785526326572524150614938262219829744799135749147572770849279506390541421613935487940098573289813197552398412284385906652274369727859806771021131722062570608685964866651964488253794791785156262637881234158623712914430147182503997828034420542372364210493330498471686784626935923410633506490191591964875126583770345667186363623673219455193882420375327509735057816324754975903334235793567922000545729676430564672786659113700931309125201794345221928238342724440348808276141907368398186464055926024117502971038054331524814014901867433970544356410015533913287113207488766527722315519575476886117044621697897442134017772875675450903600796912263506269764434184345290155173804015556654513842693755439525478407309901520852016250264373826079338168276277615643637750114098332131016701668994853578124538639007742636066040816044970528749940275028072274851057701743838355630989526150494391214500313996883169296960587984261938240779124317694036603053848512407069886771350300809642700403285928203328232685650280417478859203789084719871407020149405324257315298953348074019598297079819856776619414351317786915644656488112806394270733364194166811348854505210600700520089721361154738745651865629902322055813855853279575187155845958704277291729857899795270751142124613955130203159676268059323519290851863833235590988795138771700216577489601519964081462121301169199960734872063656419818137048188381160739703732029642956433103699054960067899237668)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1119224743350656141197825952838,59769198393410351582306,25962752060549764298607203038580017,49696408463398656597870438861012084293241309121964,21094082614460055395197921768162979530226749510272127628778769233106587135]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1029929452771689391868347108254830357535500750288295968728723228742870875623098019591484565481468035147766220252096571596596976047541465522451043777520809229927880715066263463743108385323133095677830944501933283239009759736825735509273530938404816683854680832697214703306249271318728386628415392442571444628928579471636676301234636689175144894741412458624674251950764212236557645063722679179264774635273377604043159966693816538868835002277640056484840527079750013540951961413928044651802976731924405421156823353345117819367106391833461074965648040943373603326934598665489586534785844104834206743255789090678789065857251070287306751744171747776227563901288291575103723520221865788889810035023425950929570735573775614155799784649690610003725261001210838013133823039717816023859492929723732730044545509972137067300175201828714610195949047067218136852104930365764708849781060387622438702361969115639099900970387557399037945283592341161642090468038705787788150556465756138986498972049917096283822895671002835540034158276525842361553951531418736341996699172636521144544421475886783176360953718373936835825167551377613288622941403174721221051787448767830667528912241456139621214856298610172481513177808040011540577526600636640214145723643606744372862350816515964432874188441030037904545756536520936088184383957981077811170201176505030105363031599331366170567080698856139001797129614771457963045205649907132579370431112205295535911588272928062518427559574951931557919027995490026760623684942730566779239340124466886558429031769131044742154978342432259788533512633329313348450069543889591916832355550562443916591174161831228686052142048174458714493883853756106492028104717725040335894912237713986002016290077140108214551363576128636390542338918171186345843582359889839032208510070871644808925768336233950373584944418799217192590119737943737701980372457999481051605710665855672518401315237364523351826200035109575228103801586996559080659926227467862871181492863802937287061072622852960036121394209564381487185496096496501918726394013462785166666097148835219958859159178174568477042349719864562249766531596287467057611854862466319216900811771817742579069057585598946775491791452471557960335196567874694610592353644792677006871032334139577327521909131156382026827487929018723740129477086020569139046772147456859338368904141435599101343002679433973873643571979364210231397626632047247517833369432429030817734865012271142960609879708598105917387423042316990318399287191959971942714359265733472455476171406346306210866675871196993051315417430255977231874331559503726990682208476981625653265719248349393197658647603057815109928251093632733167590461898817240907898733357945323497506325859163039998983957603261631848828292149841262830594856034138241976859989949905479986190643343102805481177414695717515245)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [69792769638656549798256742361743314344054188297734,3335069513934372678299292320931964307329465198534830739010,268524826534798369910125298565777968780,49696408419823239420244783438234873742080170151672,24771992971816056237480241804045341736991384012366601593881802160866266710270476963584,20771485327728116718794438963121921,2535562359132048534782735568648,2535567196016495052774621794057,147561184497597473619993049374015770378,1529994598759284436043091306961797281763088,33798362752554826485521,696951462983798601090226930583920187821847,20771544747641962095191738801737496,59621047916287034347290,2258271045068335254029744754459,11034819373775602203928498144431900,2535562359131760337401865588510,696981374102783336583550101968689449029407,2139420334092844139634905337635,2535603468218662498069041336109,309521907741423795257167663,261148049256207063961849648,290399868716149936476427213247280599641993533115362804160125994146055755812668,2347372498994386739852598333246,27321012102701577597176446247265943900038889524954105102094335]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 64508962862090051561375639349146650026497911234073088515092629906332767294642143998276680780832687650150631883117230301684360621417312992774403008791698672558661207804698648064043862669297781207866902848364244596741609441441820339165918471588980780058038693211183288045640928007193360900204052532052162799220839105987695003551950456608260048894385739044138320292225713249860930115576597216383292924638883651661318913752529513300141881722464009159418462209689961222460609495147100650034726469774344334677599346655545752635207733750937128306983601797235963064468207088119668098099567492058610615957130775283491142127112767381650364568620179858471658031610882007032703575872769350880865592885096933737231040361870841749418796163474204723323545435031633291409625203140108562471350957586075982768448840278084813364146367263041952632061677334339866525588400167517009981204385382473140754221766666071333103910560041098399284727229202125567961104307856464323619798445480305857872744858446473758495640367394170380121438513461849492183786076660790082059863090827516917151272702517871515711041075408029156079314415527046001493719466061515254134854571638786485197488083650497412833039951305732595593586234923161775240835089082759561881872646008979404169893270301125978448576307871929623482902672398913960108270454573758807378837154594872145569171756081214262877361566569381564458243758598599743579689472182568141649090575038312768670985824078966913894615316259859474101396178622795744507467272388394334383829637075965173636621662279222213658789035091700120960079154265778062808974822414377829137647505267755916520298665941947985713435162982348553713412378747035038483062753316404555801404239583501464038403930791475638268604129362505966556937621972962526163584812704656532595736755225530310946178951925319553026559764980620278393226523628551969657995244985426449782101133825677079115399928193565703628003175259600980771070612076079651043742299587924205708643243364510200824497532151704957979963063729901009123909870877003252848097873207041057785679366930616607621989067921498509986420969255586087619569244655598962650568357210098951299331044897801141078950786516491883327500632499777337583103289338701689644045670100695724139349073933206834857765900948981857018487990269282427261526136612180538296119474583556610971433996281018929332927981927861137531282327674661647236781540834241462574431280694225069533645919141570799440931276592823358328617749802903376150883297924594455415806855972568534969129036574480944658082071756655912175022257163575686935432470425869475540800213906925851825637605759090390094489233203340909555991652205926592948182823864349840810143828300926959729408833082261978818217539226585212093782928867633012631073415337060387799314585809429102543261045827345154770839753305594915271893216159956327979532178846963092671808824433988249544366562726382125524464113603840580100039734842143706931691576324952443869830023775043460968280028819004)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [49696408457954138727145346309020707411173373530150,309521907309078231029600296,4758654401085835045627690879693921411706118287125948626878299088507084,49696676110452664060503168060951928942777776361785,4758654400884967790095318031975038603736382768765733225964640261001678,3335069516858669537747389705950895434034429455401989853695]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 35863487978423627366726488676568841999667190904074178355685539978157886747820460020677431895792496148924373671313532898329703733944086965252071643644591648044729873143274187483762456011798120275461822797108468477707788264959114063420376651101626715409579430546715486785619988257602082864211937296956728116019139734322121994754831665048805420532667609507258931642068808415212854459649922936678577918467594135737588365499243779883959679991603425570795511766890416886097625059921057798695082819000138630506210366802199319558487339977561874532115363094131620540704619969705601153982927146423410303410651332532641062034414150779704702083277808112537549469728505218463034443018014475978081505930716707341347058666967648358187197364884272470447078392294066409942594560934106358083062210739685439130585229148530139361259742518854950696596468003195515471767992551792551699158241564059292807572095971867969231960338387148909663616407809713777194345145392069556336127109725910273050167292423182135671925501716423357282977617814242397129755399381774193958200256228503706734219532726915485880125798105964416353521313278433425994803500717926698630372426288396219051352783843221992287500508960925125207494200711195062461384218606017535365226340174967474863115598719943239700367239678190349511848266703911745151224062294998763520305067385944628832198892236005046907039145745287491641360312223448770073506837330263137464592368504528084588710248344940261479097158356521961812993422391616107715910467182123564225970719405584121659676411216416705230611746840631637231152146170839902309137492241005839659353172912366276769877545364135429737620551079712899769543532807148613424558265032851783035097597178372638277396102666251099088447019495271556856421425471223494158576985728646839553567824183213905859081630379926432555935108341625207626543026731445590807464539444107526370233071018349316502240149044397805588993880585890432956299630937718579512458288118076771094081100603290622746279511681522455494457634313955821201257221031691767923174235998891227094392804060419634815868466998131298518029762933124543406067773735773132478739522489599195863507563381301535405497415087049025231088571763976106642484837170464570775485572283229687492897646312705938413772954852818156367873923224922294646527499353293208190218961559043874098419683126340449544010399617098878371172458297109368703308474079394772997036371157576674164901398030375598485429896666061595741534606136373050630029105703146088806031365407170407670507453818305106798898842993251182681259631891624109094260319312705687531151731153585502978473164139692301683612117402572054157768264580155766642509297597935856321035397549732304613586473272631703678199225102793882313748188892363011766239572653621745094384622542219618542402212973280456044215537917090721250417)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [6066456105935454040714462963759241706189509133,70708609040860231247278929920609065858553336992484753664004622,16677748244638494511635,5459968445023267306393844271004711490101201037433257734777018268144148,123043231303320781323699710798932531673091468400394907002837655698087977570906,209888181668328519346171696103515908364494482928852276931206578432268350673512,579244925262741985635463214269574306489961510457696832519399428739,1833487023060930267706118563003879465165137220159426519448612484829836,93909330801354587893006550654255373491907896431258,1833487022056226113291306338228820293937047629158662588170743064973979,1897333009535674781398689981033575128469505488604119102167214945840422326211072689,579244925262727014377709010243183079718315182884434323716809314995,85080165671367694771171014526125167286,2535603466742941052527793951417,123043231276360833049414897247597895172968155884798435325673693228246921007803,3451096986121919307875319184896649853373096577067455259736843575514019,57451370151772836857135142527651057531546505887915541329499075,12488907376276090729667213065950250772551848938,25962128096456675228617107169006571,646585868441295532438433439302660860154899748171699181,1833485376551668845967906860613025882116558124001828053917457910486000,64312138498665663855002847103955987742624864949234,526845038581107249199571234821349560110879346283140086,13175109348172065045590558724458457032230441124550564222098565671513714400029841708031]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2463915130138622221920679088376255551226696903274815434747199319017753949485782572034567130663896182705457125199452363847760808876865375045117425752577321886112518638349151493913715270120195662263132734529630950298747475054425377547707389517684022875664789017419041685316751572836020703896040067566860564337063859484140735687976667329513297685121194982911323191848565024182501905655928636317981203598690309464920936327638477319575845777066288564208135205077788392392457656768715527341061842131278168748497648876874774842913910718992600346366350976834714344893174949139816994052252302317408305653507027461603081835572395093245966625639593275037559546492847709227041501551366201443368087388596530501539808572454086754216927491862295135229966459357628415201047738510246476837714573524780188042277451515534422087833127335508129239680009006115004351563789140352177163843847365860171354255700394792980579955404722850061496891340074810969923801963239173169022844673884870017054564149396004304695365885182149046380623969745209019757676122017583782856480588336791981531812749113781333392546355305251099530319762020962524112100756809852255038936010989225206625308186395294308531397734639498630818019342625399655026370444607077072064711026712824317589125777408787386538029371382230266682383909965555075589024332492241243890241625929811490557709511609897685021515965159316317900176055104337251092756766511956682467286522376861257300378874189375091183820594804561497792343757448583659344950940507304644256824018731206566969112685832189904300782217505207950591663668017253262221818506765518688976342205137323563338498722505341724755588447276001367423686636075920450064301555355158418776786774741337910260422945356350985625056544303316349023082711118733940822769431037978643960807916210975039704199349669151534408545657951814431118216528050696738619135183061370008420741527562515248580385046520448558182875212463756145365151579525976253896346973201602550503814201657071341897590077077832067278795399311824369583588988000365109253234819261863013501594550802302559244691261859759970170833593703396640031257217923582630810550306940315066978153065974334351704635061671008703369473511697327769829550815654565566613325340179765716025356848190717282431695359526776610553444285216733915472483418305018364321781728143935932750142938350340316009266300988346116208282166584645416805917988753707107981137894018076460557993681558933996893371097266168535995342101865047203642440772085663111007114913815533716010856501316775177512599841700227890415066820923621685108669781857931825321644374243221145490910571451058496663880431905966063042066212412825327077793557675208230615886131805186798866748305288330607114932528175000373928510308715525017349509940425853083764058914980883241062136551673047947615237143819110099666409141792636693157191703146779163004101515510534440291721267986165545919124274887793)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [23042055361016580382436644197127186,579244925262747971946169770656563473362961685417612964471018509334,7850602844075398419800152234189479014230545435,2297877870112795292611947811868,19310200971363644649151881139934251,407112978087560307111555187099078247137161458030367788,23854268861531651114177241868747961497940100531942282148437001616805221431,360393622804203140755180762319676957851432651051154291755497706560,7846784284769423192351446150513271636210534964995087815805,20771485314429932144582765125325980,49696586907476524588794978439771941986945531532563,54639228574319603741110458937475182809345226658260707012924819,49696586907471869938010601918078838377919054763431,49696586907471869938010601919407040032799719577002,4610153702095469001814521936098606661490196833687805515224,24075839196379866120307395557557524343642141468409859229322099534894093823]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1819311335696804065986815232664511833998359545175808528864795989554605334910065836445107266242806523154513073030542424637700909819468492452386557306389814633076653294142727163179246168787804685722165015868843658454950848817388457214042405188134194052549012525867090606958493409597547361495675916535256375923828868473552892041477219962133148301340917986912229115434326053641185202951261373979781411950638953225781444925024633921224746304176364030594427017651091708720509202515416426320137762067941406145289283773486966474262744331788424287365616438347569251834532606141112622592027560631200581298426495671842026136338760546589786130693818519972993560037308751108652305951488594233247686905538501504767119654360916272116390165114409818065508790275976331231795637879151397945048139649573841950310849330359878900358969844355157046409308682585799269596713815262380092290342670153281869208298453025950122511589962155319899979165508840095641493331224307878504856442305895050993109977862793615555768998924336233477699879701621504398858715278240812087464337798179082514038842352868026028956528289638739482047353536311584318390384133623552385825746852289128079185605396528418000955774373989743812271046046473779188939141345583032925034308532544784074555070896082918941006235952286800932565915973875505534400521821463583645748689947258653441249735547906623394898085923763102491409751032579298258014816577431077140188925097123543889259123027610983274865965004499951066719699028327402673654626001069687988619277820807657377607395139747857291875321862260872172750514482816183561304612676770593487296881609171714371885811653554834890530770256644150316935420635033347032899448725177387213519783446356361018455251031176774732077523517654063943929999721421131524868811416715516523093543830064306122216244058420819402087606808556853013025590925181826667107697775634702479275227475723726919949736111317139748726749598406337304397429325551218703675114683632006235778907430706948740824145128363160497910159409380605166784343271808077895499952248090993377138709445731896478829768215047259386866826701883688033609437758339933443924924724922804765680083842300624510724716710699386776794512619402046151285763357807354275482504635163822696976374286003987613381039224569679377329974233019416062023900622288392642920813561236719860828551384424955836658026056277473543874335938574172874433119173005081104946922438641193160644750860083111181886982596235474310326906971468236684675077024107925395388193500471425993106604308975711960983266748417793960933760714295268412935998198955502245722041410287702806134483002879312189798896149927047289252640524340022701133166251366677945040279367986108292838135306919455911162086769754693409923646762035355059593222370814112841069335243485899231972065400601711614371387798735275994430541470712293361812318545309041140854964012484327876197498724)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [6066477893978499748292309804452983194255513176,6066456105935454040714462963759259298375554886,261148049112096275008083812,6066456105935454040714463849239067405127407467,6066456105935454040714462963759309875910432743,1629803852932162552699946957389289841085666445061138558693999646188357561037961866914985826294,579244925262727014377352116647585824930921356794838947363259832319]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 16293619767005114719669857065607240433251937918494098969729197667266763530567591853219106002153990762022063213429815161792474558772050376903494058100396069762768761734330284263514156691045639741990712922957240564958164438172832617817733102738354083150578057822519737607593316467018166030181263955700360327513676155866618995674870660622556442445877734149016057025136397935194121414302691615762959818526527661785737237253686786417011833902601313283486723789860166955590630304515436806580307380174292437496972794951144957618298649943958299579197751508217696085534173272521945073543811569336633080587604190178125009138504038557623012171917127902901065428421190962815316407359460013093464309490737411611635376792993547653921447158594945889792386330484964178976082437722620191369469147030797035700512406369352828060316096618248783660346279938068499259026380105385301272027476480244795214941494434356775807669297518836738389358870685075293895589491498064851995835284775946988394062577307927882319658643585958801044155604381124098499019161927417645994685447121505638665516277986462589345291427936413962319633451957102589757672128646304756761935318352511874035455709986120183211755232028710051691615430038059870328054672236252147759764417695769189227462911913140174633788571107252178605346436967806355087076274215680060756030349835819324003076899507733058760499112882144513596691999396586159288543441435747408924424400327403862820516859456261952993945660852423565569707009252307454580181487408037699448614782849491536681784916785300537318387161616174098451140880373066293609290345812603259481194414338089763838050082785479786829540675700026333696016260134665622715894515996372051053712225149602481518519266199178745597778081022190334416781600515946908019487292260556348608192711791354027064128934986391122660576988559646980486732845213665331555184511939256392370806206437351076708545997296489315547351060268765872226785346521103078921685500529356939668394736145077234873065701089216948989207134525369133180980468938345622523839471045194390831929344476728641244663823994265642730272968055283022683738328237510853097696748814423155073955891721899555262897257716608584600638206223805447758130920452711358794926767115362204499265836671464198521459343818203000031510207982912927490806089516037863155415019741052030636026661013292902048736257637097630461622622972888964165701897817564919233363244096994543728044863370017732495056350007524399396522182475720503443678995347507943154476324233497092768228736161508935787315543308410288055630035727244654717949599940820208047741179522567185803635819102889388720302358817051217604817475059716127475027245960101472030496740850922169614078663704827659415037118166058066296869330647099852517605587316070315284054331772053876773036)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [740534192619073979579402217255764125440224,17849798157676967089055805060176104,10466971344131489986125007734954225,27894665860693970934002,740534192619073978368115178344514830096628,1277706463497115982224467319031,4745332397796896786153271752733716644926475642888807030476966579034368,1188557848917899406415353141507,27321036622632789436118990374547597372370121422796034125486351,2535552683002116275777476909330,740534193187179527351153220958452927977755,27599517825753185573149,20770415615745909977354031097338143,15019817820209542011102315788494035837268561590410822693624265055228025124,740534192619073978369590557560451172030757,460768596939395849857478635025748843554410693189806189067431467303,25962742190879372964774616442525999,2060145014026017086688295541040,574468258085996513728928045364,23855239432775504128520972690285202816677839572957811285339961933372217657,309510984998974984456395066,407115170696866354882867555298164683903465796980070717,280496765400281483133278526,4327295254210557550387489634436870650801014841030009241049020321913163,740534192619073978368410362304879480953165,355456305270859618170928742094533125996358887527889133527067941297,355456305270859618170928725760979513791312641285907976802193791427,2535562354408961440769010063813,51626219765284722037472124977734906639567693520756386820151760,27321085662490097144562464487792445106843361741459056146668025,28272464959195322254076536602092538398146170679338815275330402863609436671]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 36566809072277231843872182812552199516599273793184381572596899338774104207283927185017184705327018410387079204298296114919762776697944397683899159772160794433537445122417603669504206585385609043611017040930498923314216453170388631308487719549017513480454790715463775446548682514597505931800920065225598355346817067631002927459029275434521970986389386331260515108367811915904184776549344518642615528835404558972400916104393085511857648583576804091598897350072030584896137350192534386594685572305505759163672984726612398123959750857432929956199134200430982561602313310409530494768843090548551782391760829095976420298597768063973000569968281580477533945238841733192814696884169832469692837234561420607982332412970768196960646514405132162715334495421258029781567868938099017734252688136985126182310772921441918588687138858554543426095966195761561837562884567243550498569898252667913447189279587423865013767984402529009486884363457774309249344829999252959654922877190313610846148940911713262585001124936471629329933364027698720497631117352626582319021223500756109848814028006900972090746389843992296101921532806442012273024659547190146396216579539013989428630154601151028870417649262811002442011346299978996541139538207615257246971419857639526356007364301155956916405139522939705478578741529501174710846326408090493082026593095871840560096447955387926311299917123574909617330166852268041844591770093308820071567537449777709489194643731833183463656065293177671304571001756980589449262455093755114055816487954850378327412870050049158530321629788949567456337528687415269892926056575511285885559118518790468933019927098089981245813946168276791792677796627485017679831337673955908305416744839404979758629845576232333682605144781429544416445212341319992834826433456601381821447458950116347842429566088499894374007024462366270004255056075599987615533107561887263463739998532264505748169804500318626618575255795643951754405590221624527661154538140435992013213110266794040573749534478032136043370509384989485482144695217062368509289616959956410879638545181091199879375616347375316687722645012458342072022650850646874320842972175410610316439615251611491289272374545001331452031014297520994457171970553354655755013325225871686575512007710282307610348468478790501471669334977703835631032753634815943077632835398462337735183332857975376046718425828945879498791698865960357333869831779881296964427976196480151333925937982821950082688488101374306619559519704784387443159932045086711223806919185158467545030984197235557916564403094543718215008174797697299530269650021619999383691598328643936140949209914423478793529730523202068485391089548758328710285925877579926465447828143731861282125003939885447655758822642127977787191917210305565510201137671903522512132250645213299030272450438760105047075433799394979941848207362232781412874253933314344641817781415573655745439304464955318669595430220884393408876305783885344672640)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1393950776390553809618614051716505023568602,381792413270580979376602440104766713109218485590240183864166341394,43994244876148108011302226651796996366653948418388775229610773,1833487022056226167173949416995622013018339075502508005184050303228725,3008719032616475447,6066456110590104825089773369823946080440703846,3948115626248661860928610558372566516246208142199188773736,1644148803793362675376203783116,49696408419836532106009283416271617048041956203501,43390662264509596109127167739870271969793082885036159348661243,1208829200151853651198582823148846752226303]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 522434717987613746339360348099241936823060190069209383033449787890948286099791337209557265405176043239413182921118029745860629933175658896477173976461958591296223291281841957615564096379742314611187805907348368761117569266726026859684430852703447906256667980876123439501140800171548364498959294184519174979079925771977567588777804831992544879165760293663997386686307388869631130901874811950606569361591141413438879757519939226480047519290216698000318106939271950719898639594195827310370880112706306283831136521644101564698471425319670373409444197748997229132312336707483300047445128596899266581965615921306536677504017558423688783681033574695645809857264292892147566580433369530807711107684018641099777626256040776332770568898797198998191203405953885350353612283420820107334850484467758676115032686345631241526942826067302538280128039175970333696403433415426718548853051621249870487375540805304568845269660944709240443841151717785780793015836993693723397846491956339756971799484368698759643947144634056969260582917842453506420767557764597762849676790001324726180174792992209903539924574763826705649818207236159382164798642832125229312987237687566135393138452490538260163203200210297696185782028415076332187683630686980775119465205934864142413678186397894013937962119330565557865473404434490917503000051215700816149975596271886809295899689409599778306090045569472792016842326077850048430291083092916144378597403314597134251682396403919201547956393456138090174908650020733880823290903541009949606154295003988823935809164563631886861143880156144265928509465187916875927701537370841247051434959002101793463567688284175030621851367033524554936913029126069338037004531647392165877821049909827052652515550998265118776273252809833520132341684687157881942452661201234750414188917495912012155335663890238410771064654846265856597272509649431002025430794059433668472178431721003434402361935756304787223870299633915442744707314222220515122220108884722980802769368092468537274601479662005783718587228013598210194702990559313570727968085006437478847943818552650724696997941495771150151639239908968354566887541747169105231395878051632332249195459583271952422184346513391951303703461443782324730668578237100645649648582140999304391157436614841287347565573749248991128648016039556752873125648240416982267977948127858422569972623753050221583501002076818602668288377489861838713704633072706883378759571519105642671949961757007256178882258543849583287374803850483474096639929757736645212729209101897846770107730534408775275980107703488588563889748955171861527836486324163010313329778262465443606598282352660812300756019149823186513497619193397778513892239153669798928348638294032084148903213074766375868201716965441767957791101467271935188105532294112743252444763456630478078859952793671630919225115279276904229600627898088549727014434374617720824751936)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [18012948825086024868673196309371969,24627264439203738156115443892704599272726756731955317138946945732462140505,1833485376551668845966445358975694979198394054459589960658399824862344,1833487023060930267712695855611531364514949260425544311482169583361291,6066456105935454030791599540692042704073416005,11034878813031374818056989909474631,45801069348861033440574374162144310686379302155568946515959129,740534193268398293821073157504369462238555,2535523668782553505502337981789,6066456105937644610282346534463748145254915422,49696408419837197774742012208775130384419260620127,6066456105937482321288909387933860203671477600,6066456105937644580565738601297251781681765729,49696408419837197774831149938593995169162363821410,49696408419831880538240318886856788373022118665571,49696408419837197774850956979222561253560749808996,49696408419831880700499595716070151764600128953701,49696408419823239420244783437496805805355021000038,49696408419823239420244783439857989046789843606887,6066456105937482321288909387933860203671477608,1221257080535925021202163787662837088505216486130998633,290399868608277230877685204177691827369382919780266562630231653121988457815402,18019742654606011896654681437457380466294414699,18019742654605362572339228479478220611662273900,740534193268398293821073157504369462238573,407112977775306324836355296743078371604541736740871534,740534193268398293821073157504369462238575,1833487022056226167169199001429185235950173746821105818653023145188724,407112977775208314208625653521660323673129348736638378,3451238518798895510295530605182063217032616009584794043263362034458060,231611788452864914783695214326659192680681761906503506092754471232081221541334,407116266823056224154997117762064529204617831082253823]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 111510472158258547924150419623607773029973758664306883425236306263746596805457199108286753213343734498924576328137318539198289481600856979911266758570033287517756523902412990201143073280083823237410710754648949279864137639376103648193387934442822143792096782220508052984782880509275712014863019268887887912768114869949375687255929487950354791558344394001572327851331359040488999111697290343582358758311418655901511304684981202329701421750675266392928378413653333115189781085037197230912796930124446224682807855842666715169330180263848652896955351755660043692359041816669032251880594341197260768976426876433117082091956870095344795616691265430168094862979862823547481882603056645067924513749933254927313851220806968912758059593239429175916056243729287126146300736134275888383616897915157791955374341997266919187075355550334999070972183562804462298078038116241010686544158822517297543566631764869429742176733719889437644677849827123262728046777728568178335094420260463841871011644809948125292740756567284853091623673120809596807944230763275449095771984532862430384768380894362963629182344465368819532721889778044977806001230212349235749597133679521310907887011763160662079337343871252296132127325365527091088654793330716916831712711040088671211142335274850562677993056511811464574312238327792342195894815737965013770785013463069884688574655629707222058299185384209479397182682245789840290502735677277868981183320138570628249425130204643245786304810728392597679544260497002311805746705438026768790987818193875927533804787808803961222183174422273343119991465009934751353010218009433554606860373421030332874030104953872118969372221905574819093245469815145871528876547992911300659255275411488872008473548865842451264689152004425515677988514256795417610112163496406201989121700146509433303212005160275829342376109209308932520488691313946015708017432298512576939401539601222921532970374542140334098479778238046839112494121644396931517016206878190805519754134163327444330768706355718784353844627992152246010340383435571862417345050963885278935782437725177123035743522993513325177423515085669412862127983687620191168718998759395094679624378784892111510283392851437341288666066192372251589165990199035185174082287148596227232233247776284993385891284426632132494454447823878172165917576128699829418624723591752720129959134596014187339177699616486210548624826889918413395894057246754012554594743027007636122175226768338434930339651021197212899112578395655030411954465099818118232820067712980871904128186117890616629314605709195509406944282508199023363318508439796138808669204904780242830182369857456568452163598434456753133220691317730687198613121364589419997854769324008833117366506540188564115300990941165914647278892279799815140991022639874954466518211372386013516351661046586777876854473895218038739467701902907643457011365019125945412562095279445833897042067115337561626457059754924798682863345961433399631615536153869930800409)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [49696408457954140430907367097018155217927532600963,740534192619073978368115178307131434754022,740534192619073978368410362304879480954857,64280856839873545394356782986291984336671768271333896940052460,6066456110590104825089773369823939483370938355,64280856860832942337969960126278477112827897591978213387689974,460784867579457730849880182171623560100267309116352009400402206711,49696408419837196720007187963761935457983366586360,7552545138364875485967265200730676599161654490418871689209,529838194202013441555874244476780706370320229738897402,212791016039280718981390331,212791016039276320934879228,7601584995672583929434732224469848076659794947869123960829,7552545138365366260255975088210338781876595929076795072510,223813731145331323676069447656937511663301579710451406030875287551]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 97033786958009542005026049593118874413187141254267314214118344613230612886630516504439136836895154037526793908370797864579943404985904391052216950183259329591684059225384811375009646223960760766705163636844887813800013429485512937478261404576632697226695101909040864354230699632551051559543240369148744437508123218366687380052615975475918971149814783608167820400389452544631939756088872186838920526586019911323642066082216773599151021955801860226443539600245129575229406422138037169173572207243923795472044534524523057798363787804384247142389331599490091177107131134701086950687534014666186467033127308677192536159099559144844483641617575161437324160228119710401027269624335202860326991331801565475259825372649813423685191395358952784656252469378965855597382853219250242769066558138340409088470255535578803368772150632549259047100810341972783107856391549277428215088747412041067830776687580087282514878131363681219882692609250095019241688568239457321709722811698308234582502395057788570202172016167515868000602610025058322944602253564684829104702083190286068718601118997577115138146994302910912459838288863651111499848370730888717726620685624279962371202771685829366514451025998450955370541984343715024800896321048258381722676932853522830946576605005758172597413802757221015392653843704033219614497333522530853994059958209876133023754227435309896211165618641064975262952595863660353535977231356729440773288600074611471589573629215438156167844973169605687619957768355116784476109867985607232373935823733622189180203358639108165393959528650443056273312194333327537658037966337383169141319003560220527423553178948985215691869697137759672669511419097205095889676421641290793502461650432314128173644886336056172635358834459593986617406937894162948706795974154337990867814379970439358202994702124036624773475570505010075484196117495011846734528365866983889309786659715258209784975283341515646438187729129530491913438342808656771262033446423359818732461421423021249210258373355956974187141668202661236145134535407286978777479025461591118907343256741280560667173361347044683269802612360587242773065107916043032631128172047083163278159426967674810775319174783253233301851454409902462602924819086347850111566680930308918454089654474772222674130188105092458281035731303865328444889297635910671971267511012816684708565860502414424406042810285307611162553841484641621948586736767630115224270329952727737205790639988777321118973390869234806498497333695558200382592913596161217324080323894739422104075660086875728114072019225927332148125750785314040431904095440095509714296704702218615922003361445219878667644802698360222534641270730689492846428953160126947338390240794152324159133292686512198449525354495467971804023563072940959022217429821096205402280230787429131314591701852607703074312261381306106404917083929708507008919780471594610768223800700769818070628353251969714706412902)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [90397240309945554000014059847112876447]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 416 s40 24576 (Replay.Compact.unpack 416 24576 610243147627084079477871456840220473409565452427861779122513667161445134206225441882406231109419725993857291234636227028439424284617363098789792797579646619029862002192156384672287324469394401018935333052547063285973793257557894191063259671890292607373851678676345031083446384880691124442874321193492393839890925569910299890636439044552489828477752071177288975947554708512101053881306930968492669204755739747502699233346303283822086064514298292186551752677279156665064004778444364764558106518303794328591471339883723779250340501033617888084222384290612573671473568482973388516690056796398411496041928331824919822124582142885485051618536883951669974730285301250819012046188478376687053505597317446405027523980235447158394910611478464576592606820657661882161785243496824802140565341372461640595210399742166421011789972801120970107947676652529106957732681999435744527496371708622945998478511772267175907768995526018454363066465198271773325611576250550027727492969846714018414116170978458520990189518184194935864713073813215133088070527411146200940016242416640634427809767286109743356735440496969764330716311070520402773527759126286032487188858413230010473865935010237778776323387059083457869846372324301454403518908329853752373174214831284962662713957955126811294387761356506243931021275931269531221864325118471040010644292278200799708043654667458495009969549741794248246837833476816375393380781209861733928326431243091430817192851998909456656221633310678220339967879524272080569723216123116744920025251894934213954181157731434830443021310026355444322019544354828995868545436804570494910863874099763608330024233240325461824144999758584105238610519873197320923926043402029842824880744271978725243643706097688481579073257525604531137529376583467681097921061675760329126181167204855483128967757439241499503647474862192329762216196395670306974778946336491705327874915639779651662030998042311878381031061303615547117147677111169600891607780468890403140592847910619314693228856410424328291275061391386701652044218936442041907397773795413554003356691140045832880638875910895941127173771718852480146641991554655945787291517085426693652123669069332715552537597167089956301545759439572113331104037742540978835304084224160314084155092554173067106224515062821049762147340071241617229664049471608325456934199727119672046035166585039155590439768183915222265799964712541130809966132345856164485529603607892891737485358225184502608914024714300630)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert001256.Roots f) : Sat f 87113615200320850847719236160832864780368 := by
  have h := step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))) 24991
  rw [show get s41 24991 = 87113615200320850847719236160832864780368 by decide +kernel] at h
  exact h
end Packed001256
open Q7.Orbit001256
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have bit1 : assign z 38 = false := by
    have eq : assign z 38 = true ↔ Seen z 37 0 := cell (x:=37) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 35 = true := by
    have eq : assign z 35 = true ↔ Seen z 34 0 := cell (x:=34) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 3 = false := by
    have eq : assign z 3 = true ↔ Seen z 2 0 := cell (x:=2) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 52 = true := by
    have eq : assign z 52 = true ↔ Seen z 51 0 := cell (x:=51) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 68 = false := by
    have eq : assign z 68 = true ↔ Seen z 3 1 := cell (x:=3) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (87113615200320850847719236160832864780368 : Nat).testBit i → i=4 ∨ i=6 ∨ i=53 ∨ i=55 ∨ i=71 ∨ i=76 ∨ i=105 ∨ i=120 ∨ i=136 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (87113615200320850847719236160832864780368 : Nat) < 2^k := lt_of_lt_of_le (show (87113615200320850847719236160832864780368 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (87113615200320850847719236160832864780368 : Nat).testBit i.val → i.val=4 ∨ i.val=6 ∨ i.val=53 ∨ i.val=55 ∨ i.val=71 ∨ i.val=76 ∨ i.val=105 ∨ i.val=120 ∨ i.val=136 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
