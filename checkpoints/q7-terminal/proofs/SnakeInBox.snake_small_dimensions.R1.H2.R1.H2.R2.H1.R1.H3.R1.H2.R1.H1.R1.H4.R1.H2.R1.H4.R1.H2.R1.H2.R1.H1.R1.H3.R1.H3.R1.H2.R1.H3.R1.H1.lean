import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
def a0 : List Nat := [36243148800,151735020720130,46182978195459,81367350284292,151736094461957,81369497767942,151738241945607,327692318838792,362876690927625,433245435105290,362878838411275,433247582588940,433251877556237,32987764985870,50579951030287,50581561643024,85765933731857,156134677909522,156136825393171,156141120360468,332090902286357,367275274375190,437644018552855,367277421858840,437646166036505,437650461003802,12617945115,15839170588,15839236125,46981877791,50203103264,50203168801,107764219547683,98965979041828,239705615667237,239705614880806,389273560977447,415662914048040,389273560191017,521216030314538,415661840044075,380475319685164,415661839257645,521219251540014,521214955524143,138551619981360,107764756484145,103364562489394,244104199114803,138551082061876,244104198328373,389274097913910,420060960624695,389274097127480,525614076891193,420060423491642,384873903132731,420060422705213,525617834987582,525613538971711,270496773804096,420064182243393,415665597812802,552005577576515,420063645110340,420063644323909,552006114447430,552005040443463,552005039657032,57720606794,58794348619,58794414156,204533056311374,257309614444623,195735887450192,204531982045265,257310688186450,204531980472403,257308538605652,486042396954709,477245229666390,538818955087959,477245228093528,486041322688601,486041321115738,468444840104027,538817879248988,208931102888029,195736425959518,261707661021279,195736424386656,208930565492833,261709271634018,208930563919971,191334082908260,490440443531365,477245766602854,543217001664615,477245765029992,490439906136169,543218612277354,490439904563307,543216464269420,472843423551597,543216462696558,208932176760943,204533592854640,270504827916401,204533591281778,208931637792883,490441517404276,486042933497973,552014168559734,486042931925111,490440980009080,552014705430649,490440978436218,552013631164539,481640590446716,552013629591677,62016098430,239721723891842,257313909936259,230924556079236,230924555030661,257314983678086,239720649101447,239720648052872,257312835145865,257312834097290,222119872073867,521231064535180,538823250579597,512433896722574,512433895673999,521229989744784,521229988696209,538822175789202,538822174740627,503629212717204,244119232549013,261711417544854,525629111111831,543221297156248,512434433659033,512434432610458,543222907768987,525628573192348,525628572143773,543220759236766,543220758188191,508027796164768,2436534410725430125772654481572,287757108917948966192582829,2357306248506169578182467326131,1916639787596195274129876174454875664453823,2297893588805952629207409529024,25962752079892577304352679485509826,2139379228401367999610865586372,4558128865828278469,2525676974328895557482817556686,49881743569902033473747,2357306248506169578171998114005,2060182503271364172575288856795,18824235340775940004952372886638823,547619342684395,157531205901098790202829356354121240817,3927616117072990463,156867484349034724347402609087121461512,567349610680589,35974680849,324003336069812544786796818,25385530408289024741651,30108185121534821667092,326421482892949391765868821,326421482892980178091446550,25680714342265933467927,30403369055511730393368,30403369086298324701465,30403369086298055971098,333675922930111125498499355,31288920883831541240092,31288920875034642354461,31288920883830735376670,336094069753274360756637983,31584104822205959606560,31584104822205690614050,41617476053705467728164,41617476053706004599078,3351025610319040808,3927547935273619754,3927547935810490668,26566410312165588341037,33650104160455031427374,33650104151658132017455,33650104160454225039664,355439244338615427193311537,26861594246142497067314,33945288098829449793843,33945288098829180277044,5368418311523930423,409065038942522,400270556762429,409067186655552,33650680682787769553217,33650680691583862575426,394124871286929878497300803,394124871286943072636834116,33945864629959088378181,31584537260141779816774,33945864629958817812808,5944923052346544459,5944949440625611086,479442374070609,6089064631386116436,479444521849175,61747630425,35422018535401155072346,37192905966477272027483,442485446296803133034533212,35422054568596757483869,37488107939041946046814,37488089904852227264863,452156853015887142856626529,36602790304504392388962,37488234020042450866531,55785224165821783019877,55785224165821781971303,55785188134816881381737,4540180437751632235,4576209234770596205,3927616117074071919,2297893589101226641777961996662,4647875355150160248,4053699316060524921,19311132020761791871055607166669180,4053719109958668670,2297896006953010001630434955652,2297854898456781947083126116741,2357302620252808949037007245704,115707253131,75975725457,114094018962,110876397971,102822351252,4341995662913507733,2540322680331964823,285338815872115366722671001,1822439980205265580131436630427,115167760796,94768239006,696962762638935159077171010893705173275040,500948818095706527394396294813466606440866,3477198974901162406,8560118009291302113706,70124486461922560908136876,873013843202477,595936913002926,110337495471,102821302704,268409573888073368427499953,229719520333741153487622578,2535602258997767112822782464435,696982701302260848059084577031786800845237,264782796429249274263835063,2535592585820268684136760644025,287755044089764339914314171,180781498372283938640136366071795159489,4017696909206098370,3981661515922739651,22068054025910383940439480696312260,114095854021,115708236230,4268572016704919780217359110599,2060124467157618645375054483913,251482546378110312668205514,3945608525885346251,111946928588,170160738001220739566165751368980795854,296220476486251540264096208,2535592585820304712933779673554,2535609513438434796107540140500,2169118806368279365270903329238,4594091680336908759,19148892532837991487830687366779358,3765460142207799775,164844312776090016863052362226432971233,3405130384136409570,2535590162212542693958233362917,1393966071681135048841261553443993367253486,31584104809011551048175,4305850309610443248,33207904792773764026868,552014167577079,3477194574438240761,2198831785457429241946085822970,4522135252916670972,288967511359931377867952638,2297893584083225794603953426943]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2971710346647556188557938279186650096535106990500188185887544530522288215883020335763531346590499397275929086616247575068532358066822269164440844843409214396655191385777984521044828463083793068815496192866557265234827944982242935130277845311732695244029715246734738372331569370484764346173042877670716024535978776820597869039542077336723828473563723798516823983608017090779053538005247260090652153471129975825668239325650353493757725141184433757945431615944671389324461400354072589053843391447626550809876720818224977426683605129246078524175940990753762223752661692537784227257238448738701515080460175857223307993132485923256698711643787396629678475040553079018783342641146340449680613578073754904341675016817289870683861011795144181647992817909460283085686915031584849784632334092400016659461520095100558809284969287156718898262441465194383239925285227471229190292956699804480005647239120647558677977786722494744561719528201253229285483697304738365451017466651288865118583934662349600684584742323116876951279440634662756059922270263736099106769979725133323148503515310582070071017477389121629802645194462235162233185828060260989279946741032036820259429942426582738095468965040499149420044857190079048534888623394701862525655033723561338165140187260986393874097563537606051549763079644518720438681799418939334867075269942580525140773944804211085195947884104090973366898495113031489196523734519684876445481056907797367083358152426816354995239371017580284412155401365007073391713031135872102039981248131435916800196390124012649693910041291721990181813794880677342610022530352966763009918826359178840165620947570712332857186396184244829456558205894215913470182445391450046890851561280794929260109031157330265869917778436778006287504409830792150779977026840812828459307250132338447256086838707276466148658077776177980509788628053901081396378517301767517156308733487395086160099509561010108467845953016047467701125631720827794553098034984721601901580820475688073522900549615061400568398983041963940048916203698245259938532805495155718730382463236423620520171964464204487767293713317600899272645178394813142853070665708403605629379044822903997637320962551908494705313825388382916223510163207018521629890252531732195730597876624626546634282045291432065146783018564618414688369532282789863620313938014911504121282734932263878824185233753962228248724889977603290085487604207688798183696063330555886322487732054427604943758521261686230095392428571329793650916011505898489123154544012288789183764923192058195695669086385741863237192600970064937254848259053484334138590153398687327636784700551064279918904546612179819645005423605483559700755977216628406326136016177390456782148054396756639058844229867626111212639589772976166924514276822183611438792434227578471355562783772487133670876360306139394247953277189366652257555794536149049019675363357309419491933564731325691797190802827355477192742799300617226406276782951094952004029502431819350844320328176383612591919522302317002899890323935638935309060274268148124170458792152040723724556312590264627016331854181069439893947224883035949796129099296486213448177771771519036517948867343207505344638149117066078391902618942586465991356517494632550242386544669845693961055517134228194623624184880948572870020151304458168923838182759231527020978795400524421521326547498851130411744473393794055399425777342814128751922331932790091087733449183026121428942321331513889492575776639489551265818808207473737530720679209959369536531496047455379848616257349819968641319183072083439595537823396557207159619313254520746406842346056421235387058551908306343459894384240485892664510368801462326075634623912155642324269424593423061322533594139659423468553608583835606176523855644578523704842372329001871531352020446333076982348065151097143554735837250296672331261035784949056970118963334669280977843891266661348985557519757083487772301358452088273540464816391030660751276061068842546169336626034255666417860584095737532321568559066028276873633284860239031800636191131775533867959220549655295072145410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [111947715073,17688380770749217584264499580637702,4594162044787692039,2297893585411445419903467917833,309521022045592442388615690,4017683700299797007,2287956211631825748207247528465,115170382354,360268011767427209803207188,86177976854,285338963446048150155301399,3793203032468739769020022002201,99063206429,3654553748068777178231320089118,696973397761134109362889677149202493215263,113021063712,99062420001,114094805538,154208947208012177022162898000879424044,114634035757,114097164846,3179184780067605673664686068271,696973397761134109362889641120405474251312,696975387951878086046353748763849001669170,696973397761173723444146809317999265190452,30992789678531565786300503344222773,113021456950,3654553757219443221461431423544,2476149701350653378426719244857,4017696909204034106,2535573240645701392648641352252,290170534239461217347539521,3909566521305731651,268414002169614923212886598,113021522503,7368016546076430921,2466257059745631569768366740042,4594096082683040334,4197858482991665750,280497946748621297888268887,113020539480,86176993881,85077731782211629645561195208813187678,265991427100934532141814370,285338963446061359327220323,268412230975930273119015524,116243075685,4288379048182891878979671691878,94766928487,696962762476675882246628941419891997151849,3496097423040248503044232188522,3621331742275080811,3351067395250229869,2466257062844324237807165117045,1911605513399592129098072658550,696962762638935159075842304811470007439991,2535581705044791921949191705209,309519841453954130643522170,110874825339,3909566512447361663,99064255104,696973397761173744000165855818933655835266,4090267537976101792898070811269,18256327833180982554855119660487306,2198847505773485527942927553163,2228543550455887294347646210700,2228481893468145460779187311245,355439244230526830670713486,2228552013379598682492070466193,276871169469932398631457428,696962762152078099218090728669362250551958,33945918673154616824471,7296029331521409689,4017690312941638298,29856974723799453842231720176751259,113022112413,7205957338973999774,86176731808,2703815797897605127108792685217,696951461847953952723757231786985519452834,4125739315230020259,154209028337650595318607792474071208614,2387028900330492300761214751400,110873252521,94767125162,11419337380806439275296353779880775758569673394,309521022117658833593438899,696951461847934145683128665702587133465269,2297821045877411490272208753334,295012731384345206474019512,696960766443924447134867558467195954991802,17769252868069546728704124511457983,1188531254173361584019180622530,25962752021862809779247376313062083,285337192522608083263165125,1252378030660084130047924690936283323929286,2297893587477859120091429573319,285339406366090708520145609,222007849007797495653606184589300536011,287757110233186986440987340,2842465089381982238892124279504,145567342533693536998629865288148161240,32321830500753933701849,3496097430124626995241842905819,4268572016704991837811397038812,1393950118267669842612781244019419936494305,4053730105610932962,2535607094701117617947797295845,3477185777001829094,2846395917488853737,2535609509748563515424168219370,30992789678531565732224317902525163,2535598631334684396218769937133,309521317193497621741441774,268409131166235392758715121,7097870947917107954,25962752021863400093087526690984691,23041778061240626029474670658851573,4558194827937649398,151546272009728555187592467741438776061,33208120994192310047486,696962762638935159076727748540202205254400,20771415992205583838624601183458049,4486062457981244162,19797969269949480658733260479533828,3116809838364332805,24988522914252603434351584269177606,2535609509748545494415703970567,116241961736,2030464684493664496128824185610,1416366628672050859461282075406,309520578765200342527644437,79734280982,512426377745175,394124871449072659222172440,525629111014169,4197856283972637466,18824215495045700029818409625621290,4161697735453578027,170161873994442466179797893304043377456,696982701302260848059084072591242455094066,114096050996,308312391481975981499978550,899402122269496,87052842335593115418825531,4305949251963654973,3477198975973397311,164178481843523649295872594431279534914,1393886972148473922122832784594127403914103,2535602259292915018002135290744,4341995669355959161,1911606721882599805169040757626,3765451313096561532,4341929690601624445,37634799049756088701822,233350872999499270508745600,1941288268605760148672509809538,4125660133211771779,265987294922175630145360772,17769242964549232445657527271953285,7223901358000575368,309521317301597208548676489,268414002115584923433702282,2387028900625261846389479183244,2169118802088094299418909873038,35568673641508608709519,170161387038330474272429762144750539666,280497946928765282983089043,20527967600221025729235321494868888,18824354183020596827151089210168219,5709622378101785280891729909657269445845619612,2297850062753575552757534987166,2297896003263084653559863841696,547619341636514,82955768739,24015373314535170297297300772623270,696956778759917285346620280948422051369896,479160777565176226953702093323530156643242,29856974740725743914823576639247276,122110067899080249199236018,1881893743530923385672295715764,22717170333585195676965467746210741,22717170332376269857350838571504566,49881743576498296492983,170161387008583642011920172474902811580,2535607095438915343092547326909,267204928253599370121384894,543221297058751,1546304224644784389608787255643186198156226,530027151365061,2535592585819890379569038267337,2535602257226825638558922707915,2535573237251068091348810634189,309518217906306064357266383,2535602256193627789057327928273,2297888753102674166295080211410,280502669871779273676952531,1393965406418208999880958475570239835149269,4341964877123032025,2535573237251068084749056512987,309521907597407567254328284,170160007824566652089640150980863726558,511843170911498202880738763196863418209248,116241765345,3981661515116876770,286549070163583255576482788,3945564532533760997,2535607094701117617936524579817,38075322851800333456363,2416730996874286865272409822188,265991426992848141084922861,25962752021863400147132921242686446,23204007613001343482107573087474672,479157454008339602278853957216899908768753,170161386652036358811943847725466883070,2535602259292915018002135290879]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 566965879511587661687889853288989044741686431640111677760749674728775934162500735675779326121895371214422963830706443036322397086743671203945916507828000982576817324916764861218688400680776814031236294292705781094376042106240507667683692838772180673090387723116261111313914308519401727636563537137306785580949169507132815998759180671881523518027421227302754348395401562458410768337278217822090858612287232234431633532621061260033177585531026388219540648747954253836120368123924095185557433787089759988015794260192912703051658992807762152435193741686444521251341788218881161563949832672193798242519743729302862730005912873832348963781320630362515491226791290538902685806539409518713882741594431658850672556702024503926724995274706253221737687659023805824425049520135916321423987477880887022465880984996374794129317240889670618835001854676272542166058856317179109461232751565340079246186943409217775277809464777960371078497560837325638669347749242795097095354785731047417341646107647307743242508988583691791499320708066919522836757458121167962476809891259038591347920710157919008641758107577141514930508031509326548319153543771840145077931687000004396740799918198358165823652688710009123538024557737515385760895595697103106174539218403683748851313434715913345655887450355247045227467023262010307570309848996736291185598664627342164966846599997313025846534680208039183525667503368571465708514883735641310017033454582526475039071426203496999350837339396610733160456136661548911927664137953353700624675945946452497941838263176134175061467512788733578994488374037977555179623672919062576587404175153602973918275693860614248005031851803373301918600909417271719467961622480255428456794014852815794896275173644634015841625511934118327714368429294118380538503444927833806225307225406565084064301381239493306549504539229481090406520686700832050927022868240077985093509249663946595866415453383140897232221857986689127242269872917144609107945799639520822058739281606270576582256751266882583054099947076309521728018417278076891960736539161108903210966246722526482047617285950018148044471989374210852136740328623619608571714797743156300946204070328222953252090541120639132379547056587188709035286472697558257495556606584089314290325145798182343456335680567684177429300869105611988922350721519243457424250981103645872691091717270046978324779477528893464398964417696433168232792457185835698146253178331662784678703897008869914009877029045529635003716272910444949978310713055019542234646533694446777293461051413939997743456172887961282486986459694820575932233211646231675588071319701161409424773638749795048345830346402500349447577433768738252569513576415503594324294504242742638911076591181008557357190771010144210938541127820129939344911805976964321155315822759497864860655658412986221981240500620082216445287669108750738414407798895856151522833277398009154470030869774322312435073121616423884133931788715997199271498263556291518502399538127678374948419574092400499540100137011709928508511490948349466741468042677530865870967814059578461392310895743689517810579644708003861295036242513651823488946487846663890864749230734790632830523062341595678041888314423391213591372949275541548557441664438208577490744491447168223161757521512097390874669760146638915030121724245264818370488403933840589331935469913480648735023048350689071678728992314372237850224968123449000061144767147926490705906619574890148544361047694707504138286250760692394814565337159927348773007198825527124729771404637049430805552750641981934072636949582914026035150556988196911214171873680195516011388239557184154740587258918650351678085485324227277947344494825152454647805659146591533700015820612073967775336082009795665799746406347230947984650845882257906432236630992281235362152)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [20770534457981564067822663197758535,170159439768501420551750969110901396554,25151356595260045214190716010337360,3477198971946865745,18824334375979673022966373621568604,2535609505025620501427032953963,1192485675220418613649667678595349582451842,745470494381187,261158675986180504375530644,101748151467,287757110125100595384095916,2297892380175551157742910837933,10527149663900275443189329334526042411112731833,309521907705489559727772858,170159358014877143926492222572964320480,490437490349284,20771693327045848313648310503970061,146232848987333626170310382036657247508,1393932833192002752535561172444445500478763,2386999882568470136582303913261,309522350535433715787928879,890606029247793,7295991936044012851,332090902189364,20527977556935994590756864205919543,2535609509748545476823517926712,437644018455865,170153597731321544337827483960055141690,18012958767296393408820292639659324,4100197654363700845708936090941,2337458098201017983711630759230,143574068516793991600354333629519992127,18256357543741925403981720729163074,309505967592638138383537575,3441156982128514472,309513052259431098070603177,309513052259448694551614890,309513052259448690256647595,309512757039468324679849388,252682173903670528801543601,3981659314748134834,3333052994590610867,3405110588628538804,3765398553984767413,3188902616772384182,3405128185109550519,3333017807532856760,3909478559836280249,4017630921591035322,3441082206209906107,3441104198589945276,194651372802360576362190273,25680444102081852184004,268409573888082164520523205,268409573888082166668006854,268405146561409287078221255,214005254827404767355508171,214005551038265018326488526,214005551038265018327274961,228514431760966088202819028,214005549975309946708334040,25680444102081851725275,25680444102068966823390,25680443983321711023585,35274300348855474427364,35273309453579601810919,268409573779986977370609128,3981454775249933803,4017696907860121068,3981663689977632238,3981663682459211248,3981393197230069235,3981650488319677941,4269898486992213494,3981663677090502136,3981522959197935097,3981597727599236602,3981650495838098940,3981650495837443582,4558128864216094207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1472794553174756025500955336105562820989223894726621939687259474725511160334344445030838228280449958799907232590552493868578177078414729686010395648718977181572277107960626756395910999947975274720175316860032795335955130992118583802817005095065679779905758168058906998771775438005916469695821439186494386828237043805793783049069985519131237736599020037320381759140863696811977628264110310556593961366542939914863093664934112759733300347091909075259425712058878803109735111699370492001055672550688491260639323300677609599376985073830509263060832142122324190835469396412218987058776537813468029688834151638534818022597573530782839127535001707011634392985804298449418287875250643981720094477150139592047208521387656336423630078490179585604720319772994929778097335269163372279648842535482926361489935644938311868604349719285120178367322658959044683468321174485119171072263812399445312227211550423234701053622800021816811312833230792016311433633062359531793893725899812133781295512237614715710679927005022334487539607491367042910660098223503052015924742456457330877033692696051624365028194683720411742912564046963201699802791914140970896080762039763182390335857370419420508507971215189928429634329060948941928330954394638654798609880817614776867120889065476875952129902806578115112036909207033235229751089553770316154335669401843998021230788387048119884014324033594377821632226103449083511157825696020007990786122811300049961326716102208320299990796679991194886293888674935353751329840158097172677857262705929009028635701984454751026803034267271598672554182722887428313410890305863081152563382319962277079611939644410362972000021242380890078364523669229249337082524427852496650525104393358685762121584879088338810554204229311965113923492143707480107953012547499842947553954379454067317094188535122296972488898228855696969064972690991657084485254639225792799946038031829168090245599941856107702061807918925740037825481313480415642492208704230358111578021635019548436049692285545773002680186391198555326162153439242812725350027864280092034162388686779288375653063843223140175953858970252933841761833532531420925544777810241785387604472229011883457864480749938290954018590004501783263826092742319703575629795248824480618342655786668586519772415402142398713939558508408554349932367506827517797766124072464026291474823280256530590354141517290989781129099715806210829385428025746090141355458796143216972670639613901489501905135041743469332082173810914396795133296046336293962884078356678360957724622810886453938806030220778593589741668383401778363038031088360438719357671487778655952816006604493313925862951836304580916767718229160907197625504250708822865869030965805106427272438909946361652541018326146722199438734499327712690971639964658355424418705167131467195667338426356814615362631346254158667437396332719995525810160348299318395268525587525664142419457333416233720193406818750250701262263051095669301082551702865173318720708840362296283434479183696696190498466204588547694729280370367171509806518574990866715052179660399515123753387704155431319913703504004821381176768784015847032919559832323707806827425808753556426435618965075129723638981011135138557)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3981650495835870720,3981454769881224707,3981663689975404037,3981650482950968839,4522025277055702536,4522095662174443017,4522095662174508554,4522093462882850315,4522157244489340428,4522157235899405837,4522139652303296014,4522104459341272591,4522152837315958288,4522135253719848465,262368487501494530526189076,2258267405007383091863064286743,4522157248784307736,543222907672089,4305900887143355930,309517775130387494726538779,309517775202462680950511132,309517479982482315373712925,309517775202462693835413022,3405132552821675552,3405132568928982562,3441161366483703332,3441161366484817445,3945564532533827110,3369033377931728424,3441161349840705066,309521317409670403855226411,309521907741522755330184748,309521907741557948292208173,3909597292329702959,4017683691439855153,4017683691440444979,4017683691438282292,4107755703583053366,3873533306106811960,4017683678553380410,3909597298772153916,3873427740104070718,3873427767484683840,3909597285885679170,3909597298770581060,3909597292328130118,3909597298772940360,4017683683385218634,4017683683386791500,3927547935001056845,3927547935001122382,3927616088884123216,3909388378676401747,2900458903957935702,3909335602118268504,2535596212596916686551268464219,2900529274312988254,2900529283439793761,2900458905568810596,3909388385118852710,2297893589101226498819703445096,3332927624225494635,2720464454055368302,3909456569066853999,3927616082441672305,3909531328072914547,3909592900724070005,261155133526670053709977206,3909592894281619064,2436534410725429974018302940795,3873427767484487293,2297893588805898449671631935102,223660869926533203548214915,214005551038159458767771270,214005551038265011884037769,222465965343991384744138378,261155133346521670568646283,261151591571659518334736012,265991427100947728428832397,227301668694507496554763918,261155133526665655663466127,3188794843963332242,3765255600024852117,3765255598414239383,3765220414042150554,3765255599487981213,3765220415652763295,3765220415115892386,3765255604856690341,3188794837520881320,3765180832697292459,2540322667446671021,2169122435211935496847382550194,3116801011936138932,2900458905031677623,2900379739120735930,2900529273775855293,2900384138240988864,2540322680331572930,3116801024821040835,2540197323121104582,3765176433577039561,3765180831623550668,3765398545663268558,3188689284404614865,3765398553447896786,3765398558816605907,251482546053851139497531092,212794558642941571084326613,251482546378114711788459734,251480184870609704674924247,251482546378114710714717912,2900529283439531739,2900529272702113502,2900529274312726241,2900458905568548580,2900384137167247079,2060101495058054344292986001131,2060145019929407496256622171886,3188933382428432112,3188933395313334002,3188933375985981172,3188928997266822902,3188928984381921016,3188928977939470074,156867484349025042756026921849924884222,3116801040121861887,3765323786657208064,4269858886320002817,3116801040122255106,3116801040123827971,2900632658202072836,3116801024821434118,25385260165893034907400,3188863034353784585,2792559461285107466,3405049010607494923,31288362210945330353934,31288362384674609993488,409066377287441,393639928436499,230932283436360483549976342,230932283436360486235117337,36454892057533815166748,230932283436224144108132127,31583546320850542106402,31583546149320285525797,31583546320850541909799,22286062876997500835628,33798020300830587262769,25680876447639637628724,3549128996864399158,2684437855522789176,35274300348851716331323,479441564702524,31584411011985441068863,33798290661958260070210,269622040887958433879267142,61206665031,4107720486730078026,4107720501225592653,543219953932110,501430726399823,525627767887696,4107755703582857042,525627766839123,4107650132480366421,2535603465561646663559252809561,4305942654895003483,2535581704897217967157269239646,4450057842971121505,4305942651135792996,4305942668048340838,4305942654893889383,4305942668048799593,4450057866861877099,4197856262227498862,543219952883567,4450057866862073713,4107667734061651827,512433628354420,297430878405757004621748085,2297892380175551157725460436854,280502669691635288582133623,239391812262298537112508280,280502669871783671723464569,280502669871783687829591930,309521317409705596817250171,287759176700890805498812284,309520136673969680592410493,285338963446061344294836094,309520136673969689182345087,309520136673916904034277248,309521907705524752689796993,285338963337961759098410882,309521907705524744099862403,19148892519530213993956032435722118,309521907561374371651917703,170160007804739049095212523436757391240,309520136601859309996349321,280501489100014571170830218,280502669871779273676953483,33649960029864125437836,296220476486242743630174093,33649833856485584836495,33649960029842918643601,33650680676173249550226,280496766157000580476966803,2900458905031939990,3333017806995986327,194651372802360575288448924,194651372802360576362452897,194646649823383758274336678,3441139385647503271,194651372189866627919550380,2900384138241251247,2900458905568942002,2900529273776117685,2900529283439990712,2900529283439925179,3405128180814583740,2900529274313119679,309513052187373504032675776,297431763849446150641555393,309521317409705588227315650,229723652944902799149242307,3441165780369020868,3405075401034045381,3405062206894512070,3405101766496098248,3404994014356576203,3405132568927803341,3765255604858525647,3765255604858656722,3765255599489816533,3765255600026687448,3765255604858722267,4269872090124392412,4269916053140019166,3188794843964119009,4305826106662459363,4305718350763726821,4305826102903248871,512402485680104,3188933395314907114,3188933395314120684,3188928997268396014,4305962459794511855,4269685155698186226,4269916056362424308,4269916069515761653,4269792911060113399,265994379336696616186157048,287757110233195782534010873,309517775202445088764467194,19311122117241477588002379567241213,287757110233195797566396414,280497946928769681029601279]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 67016395809618278618934689186141684681174362204786461944680705519398097492442909738204908015491758597952591066939491228679852018976125443382132856611382594244855578194195596636734461506041535760095496786819293419599979199056523271547559199191021148143268995681721955142904047475813774653925541224309464044030897559861818294063959903854544681953212406627830641859900250270611894116493733062965474556859438347019555353839853069102473497825251251717529402392042252641612187415995327485930918184226917670774003448184388056403327379377184421527214662758789226614561079200818868421642301791847620622206633726528685746837082900286784436008911242755085496785480361832922772852049029589276108524052919231858995335259398324085885153881479254467873801692932024873035331695947154802292813279881240217289636443790037249247408800371163550934043599370795665969339189929551664213845425439421045795048991967670898764931192489203680881675140481860160631020541453771746496543271356739019691753614325233396513135867876150277599354440209339724921284602337082195715967231085738289824463298427292614900349244253400458364251642369700608115426145000113913424164794812986513590256282090477897220146254721165948167745288618727802518426660294029103083245335578414898584448221215705886837852250413824116541865192969100848518699303307610757181271450410196614545178655438893970321069070866900915508380951937987829631179005449144104187268240409572595593060808440674219090663157919747465312358490851189782576728331652103713096351757009322243378035097867844813731675344135727577787123597469886996812152749581006170136072256389784651670152418063990935686872300358204577251340568311912756253187884747576261628412984871852293963781633155658396686564692273295219262246421680562572138676713529209845227373120344724453622403272708016026480213611469555240320775285663121815778979490372886902815348601298155354166973837131744629017947471463140389749796358894374502803818089516503029901413037701876240091126214020046205126922231444017147305604919804806387696301854208550947892339606711008457808358501288669975425982170637441152933888563802459755326667454487810065349813493088062937508519762919460052443461127062209794605739012471592741353766570102206997778504842030628761872112546338610252168281585934820809355279388756969961320248116897928261268271726728694396201346521580668285452660893934526357516388516793127111144058962520523192931966422216518087713925173272425665182222803779506506496172707017853680741843646793339604137436236125621607577704422152197877527108051291311656337155560945970827180590402255090699860994220530558198484511764979537578335013302142862767530744581625551967389906147637380159609952988686355896422820831402286172943071542685291797346547467875459314488627764033400528890606642342913637170509120791743786322737027610553522888570812921140178834277848680896709017980177672680220990806596873623689674147349922620329843082176109668986365469632795470218431370366120275841523083959146257721836492366352136590940187125187031437842050423725682963092804444460526857009803701604975275928197520322580663181107108430384833498666829001034505758385799530483016757140043637085188886233860898039396207631759524713767383020575714286028882293707186658899798580300059103586704152255580773352937964811742573336658335092522169681402450107003250938641540425537967183762631563827541877603283209635759246249478885443527837759717188734900712981037241251261515025935852405410666161485589509902127377684982044378193573963661381697891827863553447907803264097919386857324230851109836258440782410467734550797627069228965159902129160536269013409883676505404069319034835285703321830508764598017682180087878153648865342265152040840507944232392356995794230486021697374582059368463541336223410718472923459380531238882618794716170237)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [269622632751087438440929282,264782796429229480903383043,2576349265979250694,3152834207538485256,2576230518723450891,3152834234919360525,2576349278864611344,4017487970315474963,3441027209422116886,4414031268329297943,3909592900725643289,3909592894283192347,3909592900726429725,4413996060066453535,3837394572687579168,3837394544501725218,3837394572687448099,3981650488321251365,4017551754606352422,4017630922664777767,4017564951967111208,3351018979690715178,3441091004450412587,2792563859868555308,3441104199663687725,3441091002302928942,3945494130235152432,4125677733987751985,3188928984382707763,3405101782603405365,4269916069514582070,3116853816680781879,4269792907837708345,3405101782602225723,4269916069516154940,4269792911058933822,3441134978204637247,3188933382429218881,3152834220423387203,3152834234918901829,3441134978205751367,3441134961561638985,4305826106661345355,4450046865303345228,3441104196442462285,265991427100947726281349198,309521907741557939702274127,3765220415117727825,3765220415654598740,3909584125302151253,3909388385120426070,2357306248506007318821295364184,512404633163866,4125765703508957275,3837500125805287516,3927616095328147549,2357306248504818227780569208929,4414031244438542435,4522152850200860772,4522152845905893477,4414048862662957158,3981663689976977512,1916618517352064656163246384209309533771882,4522095645799880812,3981454775251507311,4269916056361244785,287757108863905770664138866,4017692487533467763,4017487970317047926,4017692487531305080,4017487965483636858,4017630919443552379,4017670516896110716,4017648511631169661,4017692487532877951,4017692479479814273,4017692474646403203,4305931680447142020,269622632751087433607518343,4017692479478241417,4017421994785970316,4017542958513330317,4450029255668799631,4450033669553002640,2169098254481069365040660748434,3981663682460784788,3765180832699127957,3765255600026818712,3765220415654729883,4125730486656178332,18824235340775938725650769203435679,3837500125805418656,4125765703509088417,3837500110504466595,4269872080459536548,3765455728054507685,3765442533914974374,512404632115368,4197858448363493545,512402484631722,4197856249340237996,3332927624226019502,3332927617783044273,3765446932498421938,2576349278864152757,367275274279094,31288362384674610124984,4450095250794092729,4197832090420254906,4450095242204158139,4414004872534038716,4450068853925091517,35433715902,367277421762751,437646165940416,4107667734064666818,3873533320602327236,4107755703584823494,3152887011477821640,3585155595396978890,4107720501225789645,25385692511463705712847,3945599696237893840,157531205901098788578272613858451658963,33797570015628197402838,33797570015649135827161,3765446946993739994,437650460907739,3657356142858082524,4414040056906127581,4269872095491922142,4269845692180469983,512433627306208,4125730501956999393,3188915817355155682,33798344705139292805349,2535562360018068763859588487398,2258183991487427332013947099370,17688083615570288263451235578550510,2198811229291168951014592616689,223677400317158580895652083,22718130971425804566158526311045365,276871169469925793505482998,288967511359931376521713911,2297817418804300265453525932281,2297893584083081606820726577403,2535596213187861232967674108156,30844685640633369991422,2060103912909045156361137559809,154208947207933592857931807986249373957,2129450318431083584368109623559,3351067360617830665,3405103965519354123,1406464312708218363874652985614,309521022117658833593440527,151546271742305698307154429344836229395,268409131166215599398263060,17769252868068218292892819480516886,309510985071032577957304600,2535565987089810747016990300443,1743213023516380572545823807775,285339406366090706100295968,285337192342321130247690530,154209028337630042398362065739267184933,2297893586148450357558009665832,1246933512789299564385219461471410936355117,1852151749040718305702393551152,230930955270648633970596147,2535567196015017806108428081465,1822429096773475492203684698428,2535565985908498484379911985472,2535581705044936054729453869378,222466851039882109361854789,3351067379945969992,2169049890511011729560755247436,2297839180797218930679503657294,28189813871430196992336,230932429028570899455646034,297430878171479644713195860,2535598630448555915809617877335,2297892375157298020988570835290,2357297784549530490520306915677,18824344279500281282951445469206881,1393953442636010837451178461258227297294693,1881893743530761225267168844135,1941288265506346599003325995370,286549070091417888993712492,17769114218784408734183412611291502,20771604182062917289062339876231539,2297877869817647427013937994102,2535581701945108272868317206905,2535530923518927575501123754364,2535530923961829577255247812991,170160007794835532323136774720495294851,2297868198706238467936451565958,2297868198411090509980540606858,309517332408529725697300875,2297893576998793164637243447695,170161468306615757050550117569463359890,2535581705044882011532850895252,2535596213187861140621582277013,309521907741557939702274454,2416720116098882105694975564184,170158709334357009991501748046717131163,18824334375979671852001866019248541,2535528506110190488751030933919,3441128381135985056,10527149661905297515723439466091696079345326499,490436680980900,20771663580209160153056197673490856,146232848987299775656831130878224505258,2060141393151948727135888742829,170152218319475219526063859363863861680,309521907273040628790729137,17850679627809764824306679188167092,2535565985909219126299578997175,170152218319475219526063859363863861689,18012958767296393408820288072587706,19148694439457835105177112855615934,143574068516769809541754613398512605634,552009332136390,446443330968007,9635087193502663481855099349133304400081492426,20770534462826565261949644443720141,3981652687342934479,27098388731364037204315774751316437,28190030033200551434710,309521316905196859665422809,27303343029487363725787,170159196379522094512960489544112642536,31583834590809112418793,81488529610992135197042632871551875206785679497708,17850590514263332688694288652442093,261158675986048558685231598,512404634474993,309520136169443361992219122,2535562359131760216435988503027,1822459319918948041456300071414,99061635575,2139382853850228871816958188024,5709682299702999508984888227205070866900097535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10002630999623073981889097008375284410311185576907488714343101265530411986428022840446004715835598921878335938883603927135764182560180005981248102743985506469764687647987661381111468772361037902203689897045769309824804361069157442107578795163527506524398209669459267849925401745551290155725739366224733852316801019982207031610000836235954716648354456642836576751461873382298820392718070901259831095355306917246060487484748853082079639728931872279777451738773441800316203514909182806688992614023355094290101075350974833764777986499477453365459503640140451205431318908261403050355280929632115589139445724075682098418107612562978872754593860421969317322246966519841365353307135273062070829707802949647934801371480971692014393221568878861459783765160090551457974044775053485092387954422920577799155779852668320675482403154566074459206418805772309585129998738638335149324711109635030320416253720709249354213575129787700223388295237211681889134542588858723484922529266876186654814199935586149409016278617227427187744448806690432047436558385046301828460458082437296850225260530733413715735914479350055007589001519711851666122379757430800737948068293765086664095469458837010064702920577862361242366871405887450817573813268920272385772347540214209036216064233075437961359519456567808664246520874689459991820145709677258777811272901743346924537088183538125480839243283831195909476950884599649862477375503369112923302558918533190103207375211419428272689492656455177097243385378751698351960970052954427210200555258158952518918880835693976294922346493301023543662921122508761193953143326815811705875232018844397044134346899739381761617837255851543051592998933310069478298925323127782570961049030369093927639885812666055294875113991734716606265340679347851510807472586842788622990734331300513719516241205821533998554637424414400926564022986276174971988322555925492496398532018460485404557140219524839978912417278841856465752302098507847346824616168828815871409351074530035600384153790220177543698276793663795931392930424587042483638254174730901979974294092384809966958185791971914957390504718607633031914358123754942765332950184731423315284050906333392519744122806755549894808724062994101001295689100048140742410622295224376335101790243468189925806507962339228990615697296336676005029865459057682869055822477975340482513106880585127806983803109144533327729606267950743378825935606589597606102442699974453927067171638027763941158564805095928403054748752542128954479589888158847389564265203836889549171475103381245834342908752421750245547410753559690428774533901900543855235445397200459342943299401223879544686158403235398111492436516068509757088484468564613341546796430265476954277933363581274656696996355538887078128437889605862130657255792556236269484521712798299383957064206562543298497126991027627419041690397879284018838608325911608859778898578751981941810199267883684726935622541513530326509152809116402232720844033039651923339366659109261580819218884283152718369886127877259652650368906093638056611475524866476330666919460054326415256233942855638375213087076725837215104680496590012860655860499399735175635239130398117819627778117831201709918535095108773920986176547179693472214312623193451947327474993002832581134260858279296052591266536473657087872934197188542038629857312350499828923151696686275633707897407515285458205695488848809379319677393178075220930929355542981350439831671778045512059920027720293306485989479339572742805498948327903200683619279627130930558724514543555999791431382454241609729079275870734653898123674202208529255265545286915536336900025238437547780545002000972209995160477118760225193766573138905465539114172128498536511090487426367031198045449061808198433197968124598036978676303846887981278748814216166)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4017677086317025796,93545739451643063067189011797971774498112799742522,28189976001000139332160,15497622992459378887449708069788225,24989077512599571844205938400172619,25151356598887265412911173145926243,7350072527049857636,18012364477489683332847107039599224,209164239247061944949283451,2535599839965536269441942690428,309521021757150927789496967,25680966568003985349256,3351067379946756746,2535528505667036179848013748878,2535562359131760216423640472209,28190029806692029307538,20770772142474862407087439687326362,2476109802223759500156074859169,147561752286267665527343790987393145508,6277748306639748895919410255044489335557126404830554266283,2535530921895361825057142217389,2198811231504886493376563124910,6277748306639748895919410255242579085393806918608418118322,2178967920002462746757592259251,1842248227545807772321128651444,696982702600245922547482235537405664074423,2060145019929407390690621004477,25150801998122445363827561202391744,17688400592293413544204185710893762,2198841456863986099572565351108,2535569613867269586506467908293,18824334327616736109313106874997447,4522093464225028808,2139417912699249904239227181769,115169598154,1000325677557521055544687893195,24015373314535170207209914258037455,2357318339239943043799251163860,10249641492143285779209649530669897837027598710951954356966,4017677081483614954,32174941154674531900139,381800449750942654845736186440688984446441062121092979027975084785,17525586625236949595584543513647859,227301668694489874303720194,51427314292619290566027127611046208147975916610399647359179572,107651111733,13283205156062256831286,163514354633365198870747718323588569912,7133829365453167417,1743231160946602716378310384442,1733309503793474187024256211771,2060125674459962511164720028478,2208749808454220971421008272194,17769272675107666105039996893043524,2337496790025765971969763056453,19148773703892994312700421644753734,15416216048221088926908364905814863,2535530922338083814777230859141,17525586625238721924242267716721543,2208743767957301670371270728585,36454693894751898049428,51427314127992822955371808809324545779448173846323230623538148,32912919032599661190130,1176142149720452081433963117671133309574135,78928849946415091780103502064391032758235799493627,80757511210581633201559519858587304077836060990463]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 26565789863903838827564996064330150811778937765471188354761058883307502108733416628527842617922061163349988158642340731190026511248278665298356676058728736228568410877823029037484768531913386500410067406006614368968390330509100051746446900568867067202460566334709761895328705573943460741858671342313828852575120249253690469893513130516696356221438222212444962514480333194213080865934641856719108200103879669454205007784420517988432450478306813454562712620270418338912690745970525210653126166851887721071051952050488336723834510294680509654838989601794500675864505947748871003111998197981416008480455990147272618592774301819118777549077702592794802696133989138536322119113057438646808151353900545633535679142783797031506439199031166692517694907324785547207658327988485864842802986552445262693201415102674838227173077068892375870503622278561406092075992397243753537355148350931936717345203831892299525607438970958504347655847710048944232342866759388942930097878328644117700981793236653622981525060318598361405621534865926471298594532670414717658953428121428312921431117061387038381746437174959801961162246645663676273995829150631966589624229542436141278160236920890252709061899141479263836677251196757306545069645632055713404412589991863899859501629619942580240947091363461795671920347800894794221834593300941541851981504454899242130137696207865214539482584857127269641434220524059343416286590807045243136518048491386652657276969783183907566985382582340813736390219543848848267857834655453173431116339203538043052993099234856083486511508450778007291158792886472433470310619508907435112941700783177052427755455514500109964171766806756960627676506485326905350991066485687339242586946963343554183744487202086234364769031808195732159639931110207502980114843432745893796843503361839705194607660912327622440507780074108180847429855474213186183582780942224828255537697243042999502550864799486208635469549508732630057194371585314863129705233639382574570305799459355105754896996452204005840586305417360024184117914782557419805572710189189760514962217515980505432649960993018834979757546243502378384737230850115410556349116926365251524351443473331619019722434918599841127301287675208495371304442831911171441895636359777443148583003887955449844554587926219853879891003336373980476372859682274128281977869521524129477641714660988000826333900571668085039994943188008245148341746435113802051021901205854829370520283908666716277647699386415848921741527109092212758887763089901486220962134482724172827331823606579309002549984322901483980055226819152621733264897433709042961671439582878718462056596183150109834922270244131091688527384883282283033585504497316829673723463262036305251254910726684441338389136118697758444042364845665593809367521223801241819925055474243259303853693801136698029306519040379849038087105020028958621839106500859441134385381824398624297646523236054885319544061058379230759301106404142359686024761018785643374073749159651714751018294958869801097175030140108961376735604748913244914210115784416507076034169341223625249577880547600846398348272179411433612944110249301044249796397053302191061431403283726800783240)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5296825456730110056536570783023526602220290318729841482760,170161468068884114758811227460225965164,85080896313506582342221948180860542062,3981652694861356168,20771604173598960740253411202309269,147561670859495833541610190992147520685,1713502463460056159546954489007,3441128364491873456,2535562359131760216436525440177,2535562352047057531032146812082,2535527295560624970889706806452,24015403058946036095633515243379893,3351067367060282551,116242291896,20771396180328070934007425956519100,2535562359131760278014008433853,2535565987089810681040923991231,31435972403438526667968,147561995922750363989575823342781242562,2139420334092844139635442195651,766326697587859972646412384648986842850025484890184929,20771386238117260482927595959033060,17850620224821766672318369326996711,664560880558245502565590139285172037752211815959141613,766297467198279650680077698329918430023541750221020459,18580410573913156322811114636975452,2535530923518675409106362703197,32322604954940544425313,262368339495334933072584035,144238438729606213890925008972388638072,766297467198279650680077906312308838960380040547704284,2198793095403874700790646447581,2198789468626416028436063526366,6277508851288306898371196504718696615194038312057399287281,421292759160073902229011124395216863505168688545268497300679695871]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 47438009720364469924653739652070958436681301983388725453475393882127727845672918583964514353495912294723586850671049460324779107881817284811243179285913098997086424947207991840564991989645729568990705078591344205071663857201739884505700923429134622184973526036298824729413486951483392283222157500171960462444122129480873022850029698546468382928235587339476575890865141396732656107635103594891329187226170961298642817245202621167050392222027752689117336690748458995939404004799647030264458474787224661374322965702238924908504818145218891581194570482347668105163245527641117065579892750853461466845274044363300761036956601613827166760774504463934319723840064076386487600271114172790699418355786886791106752818106801748731016335903809002851074422111992748019850082238759896175182350176663641844579139164472298755910512469546827756252494453121564675645205397019390272477708606072808499740756076488264434258697735054832627207318168476166528124219042264416103860634528780924511320578094116184758141924750665797819789012569202396971355800588114211681659143477287820377096231166772445087162965842215688275647122690169186005648047772705091980110158140204919778176180049800816433669277396465677220089353156383610243621923097344097245686602503503698329184854412913149645277097297077988196757708180419269523390349251765061503904343501422823330967524349937615370769558664396804007968317611990618908564509735748502477934067973662992289248105774084750521543439799965008431886770868564084607758829075816799642236984053129391473745879592061792710944920236372166567600078765149249768403412423527218408368159275068816035510025970779859419955719646934817305541213846420428597539447068642844194892637197735227814698250623631697142008868194374820026707995195147552699482460397958616874134984207608451834147929996907643175364187866539301861339084002238194272198006801922615437830808590594551429622421304375921996240788787844472950254661041351258428732119372264714532311277199863379147738609708929891982908808332491276273370086637259914600778747928940505259258494176439843871217965513114247534850790038189667342652172801031423032361753802336068963742531427728630514310727544941448355402708928210705750294613034016342120863875328482634604670811236928670977439504749406365913591278943797778777535248977550883784644230092299195786969008104304741824338066606553293185002129963476295199685734049468025560558176441068468623285619480951543762598796020351160233729782960445422252710204091095199830089551632609036120138450570693033656969012662830839759481389725876106131384313617856446880607305388706650415128815406900658969139548660230449577381701876895924109455624156283849809574891187554304363404212559585931540998011348679126575616290014613954253208786736297397461138764059750899693967972696267762233597386714496672690943114915450355653587813613218481974986080001553176279808881553386438361415355224562306959232773592069670077026099929504384986109595636760894281176245991760089601155066735536211421731497332241)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [18012899311109460241028002656067078,2535569614457565335287153303047,93542171288852496420907922159413870852483123813967,18580509657479382758276354280791632,1743228743094999515916443065937,2535567194835038674953224265298,4522023085813964371,228513103631527124539055701,309520283401124580083899995,3927616095326576221,1393963410709758211952468378280476298452580,2535596210529728387001160048233,24015403058946036095633515243380330,158195494736574561987572641389131341425,170160494651923198763845927932567789172,2535569613866404833786033872502,2198811228404356035635086630536,2337496790025765971968955784844,7277944553529024141,309521021757150921346522771,309521316905056100699348629,3179126742034551938718315585311,170160981390135984568207736486223388468,3179126742034551938718852456254,20771485312011637783500135794220899,2535569614458574141600463331225,280486011504912399878806811124483792795,6277853097041732133835118632051673699927708598688914612126,196734912025652211337310412834322554783,2198841456863877788879525781409,2693927995832334109570003902370,435613939438655513286353821220750024253349,19148902452075374569645160089821097,30992789678531565786307100413992874,3179318973047498470709062999980,36455180290108186959789,2535562360164129418984276369327,2535598630449366774856296439728,2535562360165480507690056949683,8544970858099362363560196996183957753100668676148480756698227523386033312472772185156805162966974,26064121934512989930850305931747443777295331933164872289369444194528305090,6277853102157166706076781978261966416524300839362317000663,20771485312011931850528195403849690,1043087262101560926999806669521163750203205136551538633862999259404759092752537714098399092709,15543174363879802027419533595085534279057544645527788587890279441338889855520979296241,1043083780656632619687344073070485618218546477375620754176578432748359794673941902066365505535]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 26320535627574845710992116955153396687875683139930727083295652646377526041469143096812445664113132442709900668071892328509080000538036648217364156308484925972394710951500598295339798897908535634641065202759956661327568076114302977047241161118302741957822508052575189034293508491054181916202400985357591803274067003453356289035866512228675462088660104523452979097808970003098195384045152090766861192612915181865651437116007386970806076558533165521027065395358857548949382497294672618778701777758935701351657659780194208037115129306036314776156507262709926647115486621286961342195314002121421713635891783144854096568597703370185022146753622124134013067922484875345205566942058203147741162950767166854442980512620522322810268785155960798389246916367474638299411519557807932696773669328691924805334708301377126234934394275056012304596000256236795334870297517889307193697320373847656720296947043331078506103338235985065824694952285434896397590188246563807070804715231234452327941605567275953607316265222375271887469055904294461807136124594429439582778141483703441372440205752730041739237759716096995339202015976887906901665435128340516554631176157178031075892887230645966673055124392363569817956935571488944691187172940918406500559811799000115413469660046564747214411254822928272523708152568602691278902006413756540655840358135150667033946850373000093497276761071361437455417543365179503948231039823130008776152217008003270668838042837185172935233844166540448542583613578135442488864860137953653905581487985462108086236272222518693601683636053716927782688593870008924603603661868088125387563555728340307859727807816210636263573742179897799618579200454785827036380617559335231805657726630763180721720815433471604320852247521203157180288690503144204293016922712425393775448774198706949646818422720669120771887001869355940065394360835584346186373454695173870233559551594199592564493155723971272561097836035784006676460804997062101032991294870749138666268450986960800238572789168716264435900572912903068910764634428037690890618778111419190737396083804758885143483206153710192796448957873398579501480419096310563398301685545107619388196079921708680403893277986131487496662828173164742518647878272248882430345842876543842719852167373440737712736480191254048535609410792616662251047205644641867263667648940923866512193199645263169443143840429959574732141888393328138852574333399145535316305582676994798637446133985571699573996415168534608159299107957437958162192673954099707720104608559915154612636407908407556167320345357953515273387516595283753094716601297917070507220424008640674715524971360596768717756423500643029223163777233608388265002018274140050167924057807699800058379623875317371246912302996928478701231498343373281789794235585775848865762283067653650043628572366071740239406135564993461404103665440044750363720261562025511255677844158070993622906188792952499748080840928161781275415254498266531568328107989516308567926303445331363522136118124818480134000)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6277853097038253152247273408319116590076136479786302971955,24015373314535170297297300773609524,7169891146477641839,51428172612871508317706127934930402793019505881358393508896998,104508785791238058622830039847036759177161010094313,24015373314535022723344711096213738,24989077512599571844205938400698603,1897364675190030104184819862263193634686016088716232309241201549222012722730279232,421299589946563681524926635079978423824033884923963399380189061547,421299589946563681525060439551169607562883099233599289549224944097,60211920251179382383074,5709622402028132613747336216843564544275653091,28272869511440711450678263116061742956615181607649228092872209562937205244,6646319044552998270957177034814197991214129663]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1752720855020870967328612538560003791353600686394724966241996670122126863356937492665602004367141351599752808731686443021683062162863898110277926412128170716484991030715469934293412729388526457967802187488865391882345775541637798565130795691995795035542939201612162954517964403820567438968497513591832657476498443535223120664955080310324767016193228166700586727912850160105700566632904025203768653810533181785434708488714574555505399488748724994372101523722324813659531411152246626122424687578108131250846236285446303120108007362390879084758185468463237890202170937731078785329024665657498767879326785043665322916606527202271354043312724157976669068331764924498724499683437348401143719145198281019930785469218336632476219829686450981931520138967174330579745919262288523628760942228067761854370688264605950233102867727556052683261658545716723293516259611445182915444670303933119674009857356796180775569161552399435605015202138557620993245443758288397994474157514426014404717569490035447011885880570874179544880496478633716795563896977299216538486420731006399290705347844585685971823861736970719156725122478004345538421763088474996095870611745852119489941389971686156873105455715968236940705460143855872059179324695855477234913494878765192673213870184860548107477799952826776135200943224382614421282048281304917746195729795385598491874464592121953411171907195159818974070718653844993904884029510697118936078832603023171185776578426986656259631399104769630069170758284017925530342582599984016896752886001116303410099887308278069993036298510640036604967318301126068755736333460152161524869704517417699400917834464650770217784949665462959698468045343712008754208351801863580134137763367507646105861131601202018003600126153452966437072057465792122827541362532207739816347116971637061402475773551932733845324881702598303539298344346350250679836164869177689086060675321156338753236830141349016727983736312140281151456921325897051302475314042000952972818528808595540044708923262330236476208474582339679412485045398938032243143227378090622942330270768313065672179738562983650922431887986177447743948696532300592908075405915648698929541152843028859587369726876100307487155801763193076314635004581037608496947048211407167799251443744131341293140518333832547281385922214392729925303324835606929949335473616860969273714403289101526959791295042804924838871885520370538811885224376686770677718911486687128289606445078811386207306227898444215647713754825349306500677538793726017703592461568908705123052488816016258306653647480686151817802412701695262633210669038627035938309644049561741680590490106184425951606346186758707510519102643380978165548175981881949086247936840779501733052021900120621709828563982753539032149536083298497563982620008383979609235508002471817906802809922392)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [231599198346397184327534345058854166110090765078971247532771847420631072088628,2535598631334558198655802614326,2535569613866422815212348318334,6277853097040483292104000917155747699704440290444579709567,25962752021863400039028940415705728,2535530924108250537962446267052,6277853097038253152247273408319112961970421986194923201263,24015403020260409777877994600309497,51428172570946504743682657370101112125775036050288494091445155,51428172570937370046238906447433615114070503464338583429325755,696982703330749425450608353186247878386625,1611646417788013330349399737090192057836483,766339489384988008663984424635116947677369165805265863,421299589701118933591733625436016316394603914426376962724667597813,127329988049506946003689610469657451822905139627231199670309460574887824449460621210821631]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 10445598546350617988552593832069080510274428949011085608463117463722000715648171662111192673658897268520392988910762938969955718460958433915994414936869895457407412796214998031676898429528053112655211447806662495375256930702972127954043975200454981914926154770882000505100455702254653870781968472761558146143061825349323244900757798333698855250833828998973424754877230173392700626036869482913971740302783516522131277157598874827576236722410341278883673491927950202420940111283878259738101341387695176208953775014870587331089135181181999219439936435575460605328913945576057116679239339983137746364046555414615166130884130860467544169226164634698066478731182485002580920595044513798677487781636831965705086943828490936077385404716643492993473182767327413964429655486794693523469801947869606883242430032585611238904773690740320127271361090155555774977494102299226651402598689421494118960295168261500243843305804821521903291855137125199424858375018085183819008630995870196833382577231191619104884324705323647868558502827410314851658742426792813159166531864523550708611373443961741074876783268932380730823384239746670385402266928675419811553362507877612128197371556905105535562721697176990307181882673147880875400517193041541888168871264015144467715686770848441308160197112032754812426079278747666392184605169276453860582919175817150011692360423209394075205291876105821232288681734613079465099286530332625949599394816768411108391893129708096333775253481605387866880297675178751566453206573832224603084467696391455748881927100432104562039028096590712862821449775955912293557647028233136943567261624112004620162897842006190301450494653798187670902377349342600590118056130729532370310796961919660565752369717923884132099480285844103441951745570658394715736777059242446593346537425689648594076371551280974614905829904594812895653144482955102127558016632213166830181786861952929564802526962802363155301456294700641051893226828867442222355331108990479580838617296777799471611004030556407901642862837514809766353839769475761563616703691211463410299913991859137246973817236310352647321580594421349987620505466907359062646167265586239026361573884211105691877647094613968747594782561265702160254127870741641549944539838682673000757378231907731893086095250597351683882711993042971000240694746584398878109973381038067875843294171180523559421920934343495205044916167786654405179288302913661551929782850321101757272369774625768633069125380196039398227316096822008636182252372910059052352745773341479607364131833861874850896138351989854713150097372397042731027655479567066431816227142783607327564697591421962597895726366287715211733181010112655619552512735975258785336936175018702413613178024311568565254898058634875399337762842756705760568838398478814058499620195008476863386715475386737683719635695845038807970944651436)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766339489384552386748934742226454218990530027611497542,25962752021863695313050305718920263,222468179205455416449573962,2535569614456844759343553061963,2149233175524770069871635637330,2198774960630740479834084615252,696956778759917281719842822113331962455126,1677109568326485447087747843059809403741274,1209352053930492300733306509034648854148837366801146983,2297893588806078593641962808426,1246938829538498504371523430086752292054127,3179212581671135059529842697331,170160332323306011757604163750027732085,27894611923054779966582,115168027767,4129908215306549972306515076218,2535596210826659908964621100155,2060145019929407496243737273470,4248677919396140413903840748678,2941413237910778843610365568135,2535569613868134277634924618888,2535596213187861230768919291021,2297880289441255039226347791505,12488896476607579988569637305156245123376653460,383156041464176517980055882268518263961047414952436889,2535596213187266553307159602332,3927616088885699747,26122625378351814583461,2357306248653761415396066731185,2535567196459216985318495364275,18824344281917247478462971300291767,2268172146350153175496248272057,170152218319475219526640324516092847290,152214293927869900726313203302484157629,27451944108478056375486,226091266919009441020781759,2535586541190792128280534656192,295011697375720221089998019,2535586539420102991947598013636,2535569614311000435317500028102,309516889542310443088749767,2198846292567264597671683171528,2535562359131760216436525376715,2535562359130607255345741833420,20771485327726934523887852938798285,170159196409294317756267852102044230863,2060096656992944227163077878997,2297892379880258979012251231448,107653342425,696956778759917285347653298629745267975389,3981652687344510175,18499726655565990572953897099830502,1897343867694311376959587435188368502818283213677618307824790084124543643560715537,3496097423040248511842472699154,149924954849867552266200340,2297892377223171205682257470743,2535581701945162342461251921176,1897343867694324856932921010508265836325826723492955126401837795649082058556843355,2060176449049022326806313575773,23204334447304569099051456342205791,1743184000442200590878822114657,79734547829,2060170409732910858853820147062,2297892380175406884196972766583,309521907435273584501466489,17688360914141154404113054084015483,26123129928841416975740,75439318397,2258271045068335359589305034115,11419266594096723118176703655221461529911666054,6277508851288306898371196910465938400251252236598770312583,19311023065111011883288682832602515,631622563580861022732666434645176529593749,20771623987888568638672653711844777,2535598631334684292848300336554,251485792572677730121033150,25962752021862809653144387723437503,27451853972704707749312,147558669181723992191463021828406519233,20771544747641518814887614634993107,151549760970389864186353729936581731800,2535552683002224379769846703577,6277508851288306898371196910436223003162240653133223568866,2159218905155970148289531356657,2179038038585444126181752186354,51427363167850130663815284253825749115955106482742222040770038,17769530224663390695441683271919103]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 233527495114981694617406783641499078689138594779614202557980845254335703632493025036286411589247245482354659632582758909172842418279410173318341490041345547294264265467845275739539399399730472489433707483871751504248744382825551099603338276157587474305469462223298377264605952394989898679871131356276483557597991879496644116123532106804361467829179050352588765581588050912941594596835226074030983506598221987800960984124586584582357546377195983420512487857230378938993835882841244027578334246786546430344812537795191767308852395967817400378279950277864215939422905798497633721052629728038688141808020217657201606427617683766687380503691536298275733761491052804716042018805356724020441269939143613985996816328612978661826231431092953979624516256695536894163286285590628550287953852264316649311814760306294924762931362845985860148476834284897005805132787048117238670751320769972290943084757675215832902584551856423171244874643914445670515984489029670844254539408681402187738296397108619123339409598768397426232493374824989784802177121441198221103351136098696292224984203297820487210149296989948174723084777969130961201794901954152011900120601282660327447080961305511638226725158914984983386188767148302285206958888628063939676905738557475853737089225166875982770033790927244759130460183736412041980676454870020084756629369552944844302591385743241473180306642080057973717581083220467221959662261729853812758865011461662155713963625082811062354389554018764558176916844686674172141820625740539222099730357533792112679367619872028237393423385955537531442849718473972374825093880678708488715271900940178834855285286293871585391642321605179689177724154894164404191655499902160750242169174683514147272630186581869720150343639703500523311645361097270608518546038153669082434573372558431138988034768545482499043036003049076900068844349946563190925185807666528211265348644498016927645931343868509038697712320171723800777069157347042792750411332564814974261188424429146614071377444626128919532015057197954294996386647211429356264233926230174088739298734371560628312237485736641590436430772248151071412684514148199848709546571626041987470118143441925688057784791269833568195232183958228874630085836030698940936982347715467248296539891135955207810105647811138527226000573456935201815675163948700992053253911471831775732626524080199756072870168152681229989791840590977907078018469112151389499210612499574049864454337537710229587668459858440775462216533638158696182937678483898331578228792705213438254061476961929853429319543526249641533760124094582692356413881458125864844940485121453054944823463389227429627424955755258481174224260843844429696811661972698647781294860841022379019508348870794400361143368221000645965855847657021345691248427766639807041012433221595685079492025127213366490464319441030312916840358295388053363706992227030770380204331496157364086209418436548210554303184387936206700234827145332037833256296602256007817896039195256096148295811413363333124633022029685554656739633363405580299409795757888400658882475197477167769573370084369103048070945526756574267404449683336605189725078614731362009335912609239316072666662603449861815391885628753290494433901284651227100328711719421)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [24015452580181025851598129699497472,25962752096817538778942090742048257,2198832996153631706350212818435,17688321271041249842194519007962637,2357313502651401092881539409440,2198789467740755968582950331938,170160494612280103285962040764497700389,2535569614458430026412387673638,4169488446050004713983294318119,2535562359131760278014009943594,280502669871647316175496756,20771485326518008704273223764026943,2268172146350153360227086771777,93542171267071764940315090382642359297105708361329,2535603467038070947707220665970,18824344281917248577350076471715443,309521317301597207743374968,2535588958452387882903489226361,2535598630449132581085314295418,881809936230018,2060103912908684762836757915329,32912919032599662765762,511843170911498230686180296378912239527619,511843171154887145930000341466279254959812,3351067379945187013,2535586537648440805375997322950,93542171267071764940473552752890281855797375444716,309519841021538182639396590,3927616095328937712,298638327476898666365855474,766297467019851906368051837414830853112317617264699123,766297467019851906368051837418458663750970214763374324,766297467019851898391061250130002853489475077093762805,525626425845494,766297467019851898391710307044360335509125787520640759,512391747217144,551996445599481,43388579617984232269562,48110946184425351390972,28189813633912599947005,164431622071449730935170814,239387384503187719282239231,280502963722427840839821056,579269029529574280648660609115912793491723679306109795671357794049,579269029529562306564898506930694462088771842039638530655219885826,579269029529574280648660609115912955751000508519473187249368082179,579269029529574280648660609115912955790614589776605356046140057348,2535598623363853252408357168901,2535530924108250643524689864458,2535581702683176224997904492299,297428516916059655077897996,309516887524658227607774989,251482545945522826891503374,171687538172378928994854671,170159763970069884664731719430316500753,2268070585363451285249077815058,276873234784567345235109651,275662243632230788681180951,268407360170508986159212312,2139417911223257939267744704281,212794558534718824479467290,2535581697221859084476539610907,309516741806289863638787868,309516740455201157858207517,2535552683002188350972827674398,2169132096876810107522122000159,51427461487020097344272015112363617097643657704514990229104416,275664309505415469482911521,2535598631334053687744861841186,275667851928765170456995619,2535596210678527373681171113764,2159189890936947955105211885349,17688380721181782862058284317943592,1393950783124343513431157561831740689360681,263565900463095157205772074,2535576867865395525214792001323,1743184000737420553652212868908,3783298311641271234295469385517,10385465305445607871877155088115502,17526131347870817674273274819520303,17607231290234395427485394813200176,20771455605072159550775814246508337,85077731782216465053691744148112287538,18580846426741929511550204216878899,28271386523477009336332967712812524562557000962834909846997149088153085748,231599198400323660483239671503360201216466951481835962226756914266735668504373,231599198400323660483239671502629450397801500022734119810398772756907702232886,28271386523477009336332967712544866619513796869995324059846858958403774263,231599198400323660483533949563341879839615863283078982784885727601023020705592,3451096986925559957529481510504678255218333679404825964665833743722297,528258388252616893341856564456635090136149777941964380282333177660,58491305855124050699087473197808101183,4238854192613801100240216729408,4129898543899848922489097168706,4129915469156687636049093797700,4169466682728740335865865414470,4209080763985872504662637389640,4248757717651027156436544989002,116241508171,855421657163597,864217750185807,7079856549407631185,7151914143445559122,108725184339,108725643092,108727084885,109799253846,109799384919,200705890634475240751376216,251485792572677723677009753,6277526813143429695176038624339817310926302652198625879899,259946207274591084597749597,3981663689976981342,18580826579801141520446746747217759,18499300742539029192040273706231648,20771445688254693585084869526693733,2169122431522172535670592907111,20041278952194640006768389180893035,20771554641490426360864395141064556,2535565982809553601575895705454,766297467153678160282692052348732883527129999533385584,28271386523477009336332967712812524562557000933121930314602953101332129650,28271386521831504779011761670389881098750211606641831326692493041101907828,24015492190631373436247124614883190,2535562359131760282412056455038,2535562352047598002582197905279,147617374976489670476034390182096216217391503255443,297429992673714312448747412,231609358984229305666236283993643914720607171953671085838544549202030448093101,213348476734665526566745837075931211711,2258266197557429057738313836482,1043075822816894540947593542065517088471197800166210675218060745604973273532718259934002161663]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 51165042095890679630846555378357065552394839321232086823855785024705583754716872143607536150575322586065646418805426448146502801766138423178693137140020011567424917640662347756245717905462463220663389854201552328347071992451905758469646515472631810376407681515348124756931533314576384989558753170862521386867037091687186940721648547271128153530144931189310714219439081505310883570974827906638865124179768981911889884673858982815373944433410664884354801795607515377963948981938289063689426935699558736403626326994896112933575329401175688665861978238563046166911429149885123219260839868169488390066388837183632473291981006172376735973322305861950990209050152294840467050694554207985005728202715300482622038912214872148440871601579931135801572645086232580926443786741316921382442266024846362445576165579417614565760811601653322154929945716222063557838262405215767182010947998873673896190532222598937998505611684264435501751301961068579572151951226584776371039448317461391726196975371104165827772083575247251178323586101592019547687623757884926825360609899329186198999064433293048446898310782476485660847388204916998108582428469864722525660738598790365346606951041620444548206024944462420508845717911584708550828335489022482932410252555223535532361355253489745457150385985329247007206384206706653429225988165349650307838102075486670332811939269895478322150280497012380849710330666487315323382365847384148728677272462797873906525990263398213517481454437179771275834187857680879885532722474895561032476401411337012798077347792405272999681327320201573440482768808301140088788779341835510016102276137374490993908486937973126872074391628128448328623995615002095217418945891715187914422077622088601946491627703463700598925711494162408947238446898440532984112503947262744399548849473999769968922742722129063563519929909671772485404688173887940757482666481880262662318302281045861932535701601564151502243418243952693600969883295480462086084452259321654862878422918314123547704014244679117491947255093108674756474820723880518553466351559948360746622897445169461555267922024532368936511965770630840466223735774259056590055934081743591486139546891109777588596193527850758709615352165149404315899226720396070056353568091261148123230438607628329000894689719058041618094922321781096397833150639248416831571408619236946546920253517237197251349660353805365045044962351884799151754159571042979602259711666318622451592729220980157534188936035958879794503628130807903558266244882451881526396463639946762102850546439378377183846120899749476734135748217191468455217839693900146670855949234490465968062222805694377011650631057731175582646629940043224420360234060143365827147275139245610509489728899029459741652905577861852984090857252156467984647122633975861816673585756620386647451419610589467843191869898561585189316208646231679448817433467829858195050751860725777991568390834665738406502084135906965304308278298378288973745185970559597323285117700980791791267317520792662467964680668839018029895517303093155264551517512794665690855762388906353161048701710705696788306270701330818888662231541196938250429984588622574494126036981235511902282304211091636070831828094040347333226238594136989762269751143052320112503148973057090158208654386663378267448170857681550142814708225499447895873668673012986210806189937082674045244334258165834351006681806054869044988066874121270002436622408314000114)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [45059345523738706676881160096654299711204149985337622860517621830289172489,117288762680316888673742708800177398393156194150423,280502668574478681021884441,59768766001649455245348,27451853972719203264549,25962752021863400147132920974190630,18065215257227592906542802098182954953353766954,3451096987729127116255967655997158198463201252824804761220910853433393,15542996509041973671996501639263668551898247268631332929923645224740659520909186181246,2535596212597709531199974418633,44175921991349514512089511346282840453290651455525618144351032694237079758,263565900895436322311252176,45059345523738706676881160096654299708545937412393595877604221674322831576,60359061812012455864538,263577412222345188289030367,2159189894478794874852020594915,1743213023516740873710689855717,2535569605602479661560227178727,3496049064678757844438170740968,2227025810960412788175596604608123135863019,212791016039276321471736044,1743213023516380572546360682733,1743213023516416601343379646703,25962752079892577376412472009828592,25962752021863400147132927416740081,3451231928744749971824391843595013342632012115387801714024153816246519,2535603465562223124311555123451,2535569614311000329764383762689,2535598631334684396202395314438,36455180094395117218055,170159683187048635395642581155515934995,28189976001016782334239,59769198393410353146149,366412281438967886766770518550650900382984345672814824922857583470726771288361,59621912616212924770603,2139382854588530986927174461846,28271925735574388807734428715470213812224040886245210745601861733174487511,38874086680082228916920529815610647583488437629636409343027755293193284057,2297892379880258979012788103642,280502668574483079068395996,2535565987089810747024508725726,2227020495995659784898191002026189597452768,2535603466743013129938811103713,46771308679102816712408620803966630555183315986917,25962752079892577304335083272907238,1897296819206761620381371924835070377594668739173217814802525205382265819898587625,960753913869884288950945851882,7870515873090088415862176878832107,290413120176980498345010443809812777966543393884416042414661519282849830447607,1699090929204375095574273319649048289039899238800290277929103796803441732946112144675825003007]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1463888397619753405345902922369420342975380073238954034047416114311735639254411660371522205503632048878802684829190588120261971882275956312450825418219379858353723251281441892396182579319954275776007146987084521327297871862460657442178527352425134097684103919337574881686781843560360144210443570390082250430164145214730466442160931353583636213618619051444954191017184100568315726136426811275515795177319331489014301434979447356501215949706309065020203999971567260997164501865190177518963209583059225179159053862171403228595213350844199998652613175448332725425247822124597107794137520876363767774704914253962550927047094347945732624626329304240465704712187314084230584650380260090143922559765801143316657613143968746097679592272788025734695835291157018658217255919407493880732349695078153905278645221456082427888588499416269591569463853671826165297787507036425623658541741242073044669075337206992250222518819069255842530074266404675244283120987858877054982868545223982864458677063064115084315144209096872610242584635626276159677928834931102752360671501160071853478171759583170940766061265028280615433390994683483825311921979847549543768716758378137909111981962808685251784219760301713668924069316881842146458956574999732716390491779823302095102723159233119949087974584196034338733752927557800951619751562479236434954795475020861322746344341875553895170623763002956913889182279972228761912691112256894168500796608841632158155042722917892769535312469417154194807098831604183967163168884178167110528861855547499962533617110379058037495637691200712663784931224578884432042740831057002691693551807241238622951044659709820977807588948584778278581674689896878924322694150083255143874841563912065831683073545464912776246057496093534511370504804152829649610507781589364146118253269206743419193773112072507285679892635183694927763136597992320441063724528891768972718832635048502468082504115650834931973339405748584725608712417179469502008666473757311706025789600553694504594764763568583210748215511224125789834198330926811212712444225594793211659014108922141756187619360332115845370956808799241517795597924094757953497116181272282617669299365931719383699139085851621158037535425606885586171319750556269612536204452295529572667716571945296980628770198654386644122478386994807471278842506055228993611327261319674457437757751357223777877489421431101331264396785489479595167933752585503072337636981906742520323234616682883564254332257500202016273005283050052384301383402195227666844616227907300523713207501345463498085483754611648628881741223437987953439056536456922570765254704066490662294552173619638324989936256472219714060780236097443825367534068487577518865639403588081970464197757344060461902142581347649860132063064346369275571947430558461030817215521482037624653246149013894660634827160621372922355142317973246948771700077442380489941619897977265312770743628346446607685748472488498898634030461037092846134749993976411157527001058466664309551741258020287595978254302873368941554329660078435516060387487612749745472674256)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [117288762680318882515736413982527286253582061185561,1000343813511066795016349493796,88324483623,212791016039280719518247591,60211920251179380812465,2535598628530202631736539491017,20771604169972478483168782021176020,421284522646283936615801285437795725646973265502512477698951490261,2535567196459361206059687488259,3451096987729127116255967655997158198138643079039753880358875507993349,298640836990807376744164103,2535564764881686867761425033995,25962752021863400039028937999559467,36159545993970054867756,2535581703421045987946286558000,2159131860134765741670522170183,3451231920709863591100209632111333012506723863201283546502550138661754,488422708944744374469077883,20771633864803512014380695655558013,3451096987729127116255967655997158198138643079039753880336885275438033,25962752021862662079158812429560786,11748971775377176083307603524935686963321204269890405208301686995040118426954788673519359929887717,2476148492572930059147942439912,10714353054852803136941582601000907764774239166976061993889318526964933293342145565011472386894847]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1195268597280617891705473444821348636538400449515697948575676933095304121173589102340150345184528017105771241341704148693571198581376057732354060812260102724803733696713058468942463998957038836320752616075665557093807876867891061611604696630153816149968143810670203741920452850058888507349826131289278584455363444313805413577062107747010713288573420956339885357044430396573660553122714748450854068029829810491292406137889318733758532278328163215729591238208209698859429980957566388222308611531730908842592533623468592097213014909721768474593666666331835324317549101230297199930317367576261243150476275752746808951150775952941034067968494524121563928753716779042280227903664036855741117207050480841947148968442509371194714174807745713217146069442518578441703331206622001953838033219964785233155175981362297839430569596884926505614704931260827197312152237767306729443081136191215406738925416815477855076230587023943210654439423283699069572595634763622110045751344467611013953693646590573659896002112143332882830270308343951761650798897846814469223360720377638707519287287937159285600901578938592911727847259194339120258740576869355654633464715755503767189772154621963787010142218348878009782417527366164620861089043752746058395460316298714923925952615082170997272746714817203131927732056268769976599476211373035197673478007399950793181328936253695641845258479734785904931665069564150195036939932436375023427309871559401564596308810695291538392866406291935361524167097420083260641430677239890016924640263296643755521247940054736065181884360041663761080897111510249274626740483371014660036939528246960830757332321302521796661234380354151179917534000076013828664964046824385883669247532741162899200399371279873276702208366012727541909079734218025207513806636848068722227852276828379351864587447594809641506859341073521026576134483630024266986843603207907886029759432184788383075217892299384339254795995839048230011177199388003856027792565317451256894828173649691460539823932752038928551531223458584618108560169984690003113431387835632451944408351396043249201455049283878332312257159131973717647025278644243390957383726388148010706629940919605317447323621794433681000185973751034732290556202232132247743693899382031376948875521927846568741428616382925176252712160245944045348834312946632325514233777271570927539302804936617397397315160332706274763670032090151256857963813758041421879829051418832902921242888561287477357122960929797083810816666967039592544230473701118492261309656333882684242812975281357433054455925674872617349183519178991137307412859303548759940520000554816674724801516554646271630344780680084902157665363156526724582601873484123265575769688291121483188366755260165348864801010054963909741329231733715139067517221984956227915718018108420825303037858549769230540468852899881288137713279121464366387750811990752891960125931949622691671949766617142809833109359810290377732600075999806487874860090864146755053354951588743301182459141621553726766583277)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [27599517931312745065539,2535562359131760282419573304390,263565900463081953400728647,36455072113554222459976,2535565985909219126307097422923,2535598631334684303856571984977,51425352497779726884594324037407997418105930253860610060594276,60358269064121313078374,271849193192003727331159669572232293481,59768766001647307762795,1480962034665750042265106195472731745823853,22068054018656829022751705648049263,3070169886313872143913547672689,24989077518644348570274869479091314,11034819382235131390103928521370746,1393950780285271648883575980398115495488640,20771604173598960668006699552222337,4745371889906272507073827709877554945098042065312445503263541361093762,20771247574317633252710570736331911,2535530923518675409106363100298,2268157629203667655414534909068,579269031515712448315492572064622615683269676674799450815063895183,579269031515712448315492572064622615712985073763811034280610147486,170160981390135984272519399351586106527,10170217915465610064892959586745677006737222826,4017677094368521438,22717170332374498969924160501066976,2535562359131760282412054883555,265991427100916909890776304,1347014173651208151810909416702,186099221948921823206868130566185889028,275666965296099330772708622,1393950783855371937967871060237301992140050,2535513989997190978160065522963,19148456740462739520754849065872662,93546631938846337228489484593410469819842913152284,447615408980144742539654073112422955493757530345016063233353854244,20770415615745909977340833736568211,6277508849826626811522562700237644146043185160184219774386,231599198346397181314133163279943419286869576310001487035028511171244808482227,6277508850557556079713057827943584833641908540593440435661,6277628580425440320607374369314293033337586303727192387062,6277622607268783837880615477113408376140134999726022864382,5664917451834389918831373416063417385501339135]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 12734907545802346499809911835976555405743724456395565172776665959678907635838381913733996486700090469919696641626882080511077522419325054172407575127445055615712812922715447231685739584966408512846754057209527212448254450234437905534886601984541726508777080813796244336371711480201071612152222274697991712254254063984569171999741647374914443403579784077962340062161704843330442370980731304929360734818846999214098132215811225253506629400359279754147608612415989939140496945657046491189308169647679106571591544602868753864008724248745827894108064527446861275613469092206700349593292059906211706426950826734301015883756823844549220713038224037929460161604308525443961109561820430966600712929057511330709177654408851341779768893977000983034168633254617498324293721576042598841748389944886832791678216972878886221103365926068949145115996255017024292988722238884593797178917144563078197775859570996282934971327108500106357354162285292480331812891796995146304504555376419274857158784340697513075677411212204417948982532264833448547637960799198307075957968893576446524868240228143767225877748378863724651140877940682043977137354913220165764653575214057451301096146601612263270381848339622006972609168646707308553731445234109542899123047019732322117821491383170877290631068197089979193106687393767300763223648093617655351243925577989046569826050780456572253879924904269770454032425955669171054471251851114709614244551278752989659042331276869224799298709729021584331699974362735009276368635149181775824858985307477477003091370173924927391696120333361799645736649362365910892074282326725212406497365307861678439482102987937366340865490941580931660723759495732241015270863675923368071783420650850369067317364669117538475526472810030034406122852286527509659248918669577473140857406577828327767653125380153909384663678063771571777367313136197950458486819892783348922245886582635973281767792619117825202917514223334187055858693828742148539283401278521236366595391804268243431502224786692867041010364246339909542201324671477327565603499956299676195733358160857027588199201582585478563098831024232146935699801028880464668355766441913617265696453804963597137261202728326997991484123757416543017235552591830471653636901647903011232405317888047099785479336392670604843577447642602114867956589348647847003258401725499849862598468518859796246681249926826745832487291079000857018468961168540788832961429902661878900140798866103212583802348239634954470170899311770652389306956919844186333888263790228034878781344861638612497564179884894651633401546035301559062205952979944034822812572762894895864519547613689169479524790490192170181071425372661770390810286439533317904631405392070606510510400436593560158688213006529860348541804946772474647975200598713387498624262751873264605398544406760113595119914623926030006933018121630768565436164086720280087626128159455830151527718727762867809803586664446354200432600334525064640840852040143735701609456887165720622235339635406544542258273116578877206104970038414682643261986175617460777778285815191032599066324918944)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1056652537412583809509415638820419483310230019961531926,2535603467923532602876460805655,2535581705044791921945969307160,31878423963878402829866,11419244822005549204650499494646997537633807919,17769272675098219966896197744766514,22286351052397265825341,2139382853850228645317562871359,10348792710280213090159515961894800514419011138,264774383200458481158860358,2297892380175406884190528745031,4522093454558211656,20771485302332408942338737506627147,2297877871588769133247984840268,2109701313326237384402598243917,2159229796852694087189155163728,494460253664336325633257043,231599198400328597800846547869122573367029696953870995834761179323997178834553,22068054008984389448153350376205947,2535588959042431353140837494398,22068054025910383940408691954790027,18824344280708321658850536585440939,2535596213187843014059461848748,2337458098201018016666910994113,231599198400323660483239671503360379622428540132528713752494436509428151758531,1043039016768976857170661133731662242585298311787608397807599805468912689406653362464579137224,566283032220008169602598250934962393198288,2535598631334684292848299224786,164178481813813084662809882781314985685,28271386523477612036236150862930001631717492303939330546235495522947870425,2535598631334630148497164152538,170161143778169457902894029471057129180,2436553755899961236700544642782,28189633641664136654560,23204007596075348989834636906933986,84777309898959695018077462053407485301013972201194,25962752021863400147132927416741611,22717170333585195676956667089694444,25962752021863400075068734429998832,1056630611676253738070475820664176827448379919630020342,2535578076938807102434107207416,2535581705044936054729453874937,18499726593909592568451356791680768,154208947128742911915168986427051749122,528258388252616893341856564456635090096535696684832211485561204483,231599198400328597800846547869122573350691490719112626287115004397506532454149,2297868189556365084641385525000,528258388252616893341856564456634927837258867471468819907550916369,20771485302327391211813092379209527,51425352497779726839992844939109303193583849091954558150520637,10170038255681770052137105069177993085764284224,2535581704897217969360052170561,6277508849826626811522562700237644146781144999529907367747,2297893589101226498826147475268,462438205959768651655657797154341069897226262059489016951616843589,230930954406063058631733062,28271386523477612036236150862930001631717492303939330546235495522948362057,147559723886830422706044369199186882380,196734181858888345989916960092674338638,20771009892253845056999840057012047,2535588957566367706613127458640,230930512530915008923545425,2535567196459216985310440140628,2535565985909219060311164596053,309515706932931956543598424,696982699922967854865461631448189283905373,309515707473509047362924382,34481096670019432236054082436214623,265991427100670617406844768,5664868450508939385056144709519617514554011490,17850669742423338087529365291970404,2535596213186131580214257266536,2535598631332954743448978534250,69429669215685551340789885427366608364140040335217,2535567194834426185391016914803,2535523668782301303923205353332,20771524930929336136079934960316277,2832560355123374241553274417016,696951461847953952723757231786985519329145,2535596206102581891097382760315,20770930661673479405766517818535804,265991427100947696216354685,574468258086050565728871067518,1393944137147228043290223502061033472536450,2535603465562223320026236596100,2535523666421370369629758566279,1043030063372139939150728254057460734976687263780583345232629036839261167107352293907311636370,226095398701583517203967896,20770930606057578788893208739721120,2297893584083135735797489348515,2357267556681259288755142864804,35273525725321252843429,2703786787072459582133628055463,17931720104314854900554550446141354,18824344231137345540262684980948908,696951462983798608343929404212085426368430,147561752256536547826695640003958583220,2535513989702042967414173085623,28272087561076984509588497612128629231137738356630263443756817785117487043,231603615625830330430273098217712477009557852377314634283371917952722701692897,2535562353081318285018697314276,579269031515712448315358745802731715136929569564116153826320068582,8544893415913806423308811911445618101193135193982446158816488910382863678370585624721864404709369,1897296819206802066884797220599500977171549848198820428419434553682673739204440063]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 906114807528590826610932962181364676592657911534607833344816003097722726625300668828448346724569819154547633454412884983803975795245658663486145400961451600138917770075915076388685609981407504493366619975359238227762240296844459787530199173835423089364117284686595580766982624973607527253924890251628171942781303548983852462823585946106381151509117798044213434739619035011194467254059337532355019158877741724417434540987448691658502063360968772478311551635460509976297250568209585442866931515767846497905960777246726102214566187839660106008412338406902000443794723653927521692464079552234460348058498358120447161040480870587543502235854940148740044705153881561994195164697648283707557802156022469653261088787403032604338984278796778791892562344181945536239509127242410809159621166543666143617416317636327634688131692892099482933158183440527060640160701538925928700981721041936269521245151481754996235902310082868012551322596908347398482728190431448890748662286419036585253993176448315840560850135346515413500722050880185832485228744342226398674023096592828231866970413539588545460024038174088534685944820696664142290074145674630958340346028962745392850376236545159718255545509548970651908739642256419935346736013463383219245900843780078322879403294991755356393353571725790593169580983234259136423642444675794833200266973259779680869003418701438195706855928609982629343722013415982864470688471421490077165604093709794508209590323813830014573239827279302997858659315660507586145547588289010146457522155547678078445738734625485947897273740149887497606020660490263454012424220444697955823857171448229251127397735646654726076037228885067254275344079058577876422112353950659462670840605297868081019990501926831012009283384600665209916409984667712268957102297648252122080559580520909665905289137332614985480171662375669120043972457407982917882209533120199327434471908945344187649612707150528353187860139977025426972819246083247756523930363178659430498584128487841481345354893946477960128848693352379522210135351361309005882311724412277513730339770353569832924175642514850983663804929700268520234036578898193338326891609946520110690158286251116389591770044810555350109992598974029472083352077212330617076959758121975367428585556548403716695232994714343161733393673573065314369622500297706340989236090192020891801254907585566886626020877475345957965451062389794332323649314469603406064886916943458169819487534775839301116871395171261907090932375863289257958870624840884566739400919350973788018337597097735659005258952400891249251149226718658650924739013235441207731590089589295812971273332523879108553366415076624592863097696633267755753621964563157036523966860579427453066697703061829974544561822953894769122147029497278713836686886967708225042822997811849601075489049658797830402251952064775640881399545926074000156446212458625506286436370923085730986268930222639719080706053529092639219704489990763990114426612077860932114328092349568848902668836279161594274334390252963157105379253761835115417338572190212635403509774635656158892923263726037594768646264954371628784958761931092478216975603768495052937128665028016329529965093296466985687750550683353385851906512375872202068606705149832011389732319824395905850682170283915052759945198813091155655354411513728855597252591229080)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [271852275969719143250879032322589143048,296222098250340003760058412,170161468207569667228510171101495046191,2535562355589372926318897279047,298640837170960157395136645,170155544634650223713450371646174802068,20771485273313171468969200352768186,3451096986925559990462228833760993240997584321916314802413699907236047,1181583341275615874945423192259776907882710,2535565987089810681028575899864,3451096986925559990462228833760993240997623940833422823077376728543626,696951461847934145683128665702587133342093,186099221948923032428213968141138801039,7368040726472634779,2535603466742940982159049765276,3451096986925559990462229591991776503319496432340885629632685644755446,2535446288084824797928861086204,2535581697221895113273558577662,1393942807513286926839014270212448726168063]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 24246929766237537101540077109029799792204460267503845153407951523859533690764919639267884153317239971329010536204023291811721665495728742327297041423735592320991206693624197326143355525902109418764970035153109610822079901406842767236857636094184436523408766160009151375010139806572024004567520060897117928446531987519737314986300474438109587381924730060847945507299814028658308602907843924582408558162118201342708098305761068224374159897368462372531153611557886964672526758752325007613538503290373010226745895137269571282670897989934751580681830710362919017276827946299434465048677045017546659023670604849106817338180467070484911921194173002109009642495348633238941465411274942380696038367281427718551529164962253299483792798150085777870392778031382654259086486965015528691070902533895259113537837996747852006787314472837228108812853753187971808389926444204898482960449110759200676980524367037244048626096273993969397837759944593500179090410415747500888491927453817573167037170660963336172100044023813360420352153722530237654756826201400740299200251762439701953610292499472677893025034608507956453669531978543525358169517674520868769910868728368850573714865203221374538651520490553380946558979646874449237649666899733892899455197469914273957596491525269671841310681451218313108354483862537691212846251714934895156518453428009627130682440953012804431136977635784947297580105729093075771857834682428761952082447133458208963938300432161576729931642068155596330614802979526618420712387720456111790203809856971469782079859272217287063595529741399649886403124200955415194295638764242476474651273476206805701611259170476351886027961297106263323266349668842722591351778004450861225527230337903250784656118184045636374370056512656852971581247292908499918728667229146866546589873626025676113425319553043312275367691396229045685348823634341960798678515463493365721107523606280920655962269381280977684684759899003693506766295221730938669706914744089884298602196600083188237013063427622602022105846655165816986396109693106068274810332308514292743429761480332056803963445375132792300328789579017237527436793710596863179058852762890643777386773332095966856503230834944133112467824837291035592909032245210293236030319331317030427478918594575610325393512564079304064420007214902424375522892070977434800032201909526329286602644738734857741741208272518424101619707550064985932654080952003920613221100009607956160604609826442957106887627783663524708232490513338068792621585481697957747362515825691307769615511242089316631747899123292073268833163090376625669290858017945353343242294154635355709225660095426202710199472626344220742411704282198941597433891800559640363357894715522708260740011250775700816949215544030489998648367464978724722462023183765690332969375110819595026672574106580677082850792229947382907518891432020726690873742380408496687300985969047670265133486601147866988012360211751327225973291139045)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [264782796248966718487933451,20771524941809963462332004196692492,2535598631334630148497166316045,4090307435037320600850784629266,51425352497779726839992833640590209379756217013405164845445651,3405103981625487893,2208744972750870455309197652502,227301668586403500695368217,2205215836707222352357351290044202191368731,60358917683633999720988,32617771131804933042717,14280529869477977959367253705634335,2535581701945162346862520840736,2535596210826083311872335819298,2535596212597709333286267662889,2535603465709184582953863754282,35274444358486407393835,2535513989997190978159526818351,1881862310573683023905181676094,20770930647161056799879397255164486,170158709205550794301548706009078051403,766339488001906184440036107451239686086331614240715343,2535552680640932999145395729076,6277508849826626811522562700267359543427272584644185174724,269622632805130633969382085,35274444327690955010760,2941442254491758925938220610249,231599198400328597800846547869122573350691490313424818923603117890202232959692,6323251812009390797,35273525725317493633742,2535513989997263035754103583440,17850382523409262296664967264219868,5709557067814008341828988470043989268601516771,28271386523477612036236150862930001629723082313650490591260144026196914917,494459220340333252008129254,2314191928678613680421399036486156779008745,2535588959042809629112130745076,2535513989702043072980712829690,20770940509577302776129456937317154,766339485727175729011205196860442282339009657716880163,3451264848076795503429294032656157545298588568692386050315125173007145,478744218009339546338571105,421276487661811522273221385741183411732123495115164155255225987970,3023794633363200818560768800218361278779749422771287689494263343203722948277941140,13202591118309933480873406207576964007772599190,28271386521831504779011761670389881098750211606643040548038315219133674394,421276487661811522273221385741183411732123495115164155254688723920,1897260632853685727426732546692502136036024678869390043677345793707827111521956833,231603615625825393112935920114689697730737818991861639408978639707420884743141,573423051459281397981185301941122874909323016540288812948976989180378771527954310616466337486477720073215]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 81843037150964294742447155480660505945260563139589766381194015746393207660395989537054984124081096271161304002103381876963896055013421549326898950097136540384133784716320947999508728841104576117846188736531751958608524617155418248763546124794673073705416225157396495476272467901458918543527331006024724724080309174760910277086762450748117847336170601706893598663177495188986306459494192873850763340338681336773428965546464870972870317180743209679438051996357105887907602287979142727748307013516342817423768110277742471536087452838037626980023969664366032150117043932570380622823668348804516138540615554415852854056984609829577809879595646369689273246665375525427273826498899601284096643641168819533310159775247001969372654207322029769146329007147267332122239307475848974583556362637232449484077801357755780336159428847766276115133312150382147448082906570224580531349814712075868003185394025241870086829792329149118804917661784147221074186462938903061071970141232129405491943680371771445466129735500603000332696717291218257940912037496531006092289000006502548837444216505690407867808351346172187585810502021073544336758468701013993414701099974813552833838775732351382369447786044737828633924655292531392783446243189923383855571705315021988128620455435631674307919090672765422686417911807980165203043185444504677147131242055960894285957397552606791668822653983278935919142300141134540626888282593162816887943291499395672446623134958209980264281311219382429463803307820454932572161226294146123143473950397516391661219363300590093546393627179549525190269164317310922928407173590889619446056133746143362568728028626415278560757774892685588073857112998975133641821815265942685511753103321926238875658377684664960331748447351228533102232899348704841290982315622517835963166133377179901804541107323938143918790016964294825354703350110783835251879392703973115977624370929164207955827457798100671872902710945177495446112352758647036325461869639903544882497120088640625501007100282324087011519471044649791647296536200851144299293732958788325765577892864559767011006821016397607195793829930355179552316521684942986135607732417324608650110134166540118868051245691696493707598626692194673700470794848491477073834243303904900176233216279394230223998607274834852770860722850783182834544443056402465632817208198898523532269274065240462126757095801957952455255758822691183591719108905293277293648273906462473414414267935108827604857604866473262069163193465492149586417409782799395885004207813458286056968617050751977151917935024002798695312666478511235250882256050436598610488139519380393462554792662502374937953722995274371889645065714223498681733101623871798559039048985840405243192849350176894227467031659418163917534033174227981831190782537528403588499045071428937332554505733079365813699894684681656280553919349034792068447216248171751958808635976595545422047647167401412791259939325035836399559672902098896806633764541036428179391379940113826442401810867006175852507384251474320949480522684194727026059854262963713236477143513222259736657341138783024498674)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [873047934579722,51427829046493823143209559075248873364511246252897058901734431,2535552683002116275777476899929,6277508849826626811522564079481116112055144455256465618040,296218853208590713466172539,2535588959040918117268635137148,19310973552346618513284580819022974,170160007715505814136634319543647220866,309515706933037509659866248,2535581701945162342461251990666,51427632857132307490758790751401258636395566308773781799056533,3248595254672217664877706359958,2535552671195443384688241947801,20770940507158270257049092139529382,20770435413112770479016386824647849,2535552680640932999158280631468,766297467019851905703437829618852602377371887931897009,2535581697221859084471168939187,2535581697221859084471170774196,2535603466742760838173953504437,696951462983798601090226912571720701719734,2535586539420102991931223454903,20770772147312927445226151668626621,1393940148408258220672062727132467362804932,2535552675623490668688824612037,170155463524823685438973539740679451860,960849274639968881011375691882771283820351937451701477,5709426384763278179748848230832378745534559469,280502965019552500897035502,19148773691802702756471680377861361,2416744297419774078206919062770,1611646417788082663454228155745767921038579,2535523668783166127002182694134,2535562359131760216435988575484,2535562352047345801003065619709,34156607860773789823034002208208127,180781498580269956859477654379927188744,23204007588821794072146862932440330,6277766294804488247128836094888439744309514157106779436304,3405103981626668305,203422264650073226678641060342297891203806465692916793653010797826649548481986576794268958,2535523668783166131416336446753,309510985071032577957311778,2535581701945162346859298436388,20771356563828962162547792815273253,20771485302328866446847866187822374,280502965019552494453011751,25962752021863400075042341855933736,1743213024107757299604541420841,47377038021358158964068415821642225465668516862470675210741741249204860206,3351067367061075248,19878940413349447979050687999554871,146232849076444754749005105380132173112,25150772283934577445842702176040250,20771663582627454856447592990487869,4961051463243477634412092239487550888553040467186577726802189991064896,814236912485927320092920593242235995328508186455127361,263576526508297135630595394,3451096987729200688017108259635009964565805946490390792223668732114245,1247959630499493302522752742726,2535581701945162342461251990855,280502669871647316712371528,280502668574522663099446601,682517618239424793224808582828868622694709808415159627,8386038545448987272284317803332008999966487887,59031869077812029306193,33101853229491247060929375728481619,119847773366091461006622458677222473391047065154902,231599198400323660483239671502629450397801500022734119810398772756907701843287,170152218319475224839500844304212178287,2535523668783292317977473463668,11419321047247877657169244535457256336100963708,170160007804746309733950298845922178430,22717170332376269857350838571971968,2139382854883768964110349514118,28271386523477009336332967712812524562557000933121930314602953099989726600,1393960083501929351522030125133749915235736,69999166149410593510416136915515707586177516923250450446252691965154255279695620426735000620408518045,30992789678530237440583206598063519,51426112738293212346138503789044916891399130424295898015872440,2535528502124648845738643830204,170161143619690159743116802439270413757,318456518164202328386422584268037787028275861414530850508988494902575223551423,170159763970067466370298431852790953409,154207973474067284493222021660926555588,483584644194789865055761861,361889152953135222883110848714274315883828201493284754145197765408536757450184,156866673013000213161088169722658731467,2357306245553519359556166497740,2535598630448555915809617884621,2535562353080507595304328771023,478751302387827341071431120,20771623987893291275472656605918673,231609358525895407604866010177938121919641922932950401186178773319174855603711]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5436971967322765543524292007507926642809321439027625720075381746242139746683846135845283952523945705705191883176473900035024296465113724353919920774529044437792373622942500737887312496229906648764787108501346231178770603315893428915547355121772015211589823491013576990417805485748379851597493683015191497092240628842624910091123295364650572303589466819781272226610484029147554417131970300879811142380756152687037030545792734955073172547520758848971304991017807224544733557761676151916791075644172925859218307874255176843503978225246994339169257641760313958794013548674259732902530304532539113536992385757205403113595472954216815542486805363794996138565732950850844828790763305617930391929573779207482724035028804574516064077806030507176171403493675760558805423986606477750525680422115028205896882761835853750690656237725415695102722784266395025842445637996838839431750091641604950972495592075234205602173754030672281488882513420652307297045457776697844134850300311377676987708529493912323641001946731605718597021890652608074881987534973105393652344876326715902332414713659986017780950166228214474126727617073020243729005665514129031304325007821071975859017114485165304200018912395347128700473652969121492585856616037194541132280296790801707551666244268960626327862955858740068641059096464309059459692897354159287851447184782125299670517542647659086190107638524611450478497640718848617955548230021989380651873194924827500676344478579131274035267355025160011882664627349497683147226549262751291748121060602514496341373659689512006696873620884275806092486747602135585449318189910721906823865157937646343910035703735214441508999247113021673016427084054228100004070923830583225491854220584394092069022848995451512330151187906876769484833407763225797320999418599367439329895550342590589646736196801822497220574951889845589766768217401930583164988533054466714329773934537031646656008087240658604063145806952944077821663002410757615720091936046976354363273808978361522955744920786307168895263272993697698744006621684809722969150849532692570350896140326316337155244908971789048411425872310965736204177215848940232622716256307824314377339815662613175324892620230736897615074105392910911397899956873059077665097636122444125557992948712329742500131288878096028431269430702354070050859611737106158315014642461495329405966718704831986396956268206891550767323368537684187678762916121293430469663931933513602205488349544385481414577965184601320487036416042605807652956862189571049092868678009525465403737013633534977312376143690077139356726663242908905928330889774869107626529673905054729686758071352404082234109327606993621327816708984155423802710417618386730234997644085945273537657676797311407520432132574605589067524459817374264317295522629090895946279327563723485623939642024508569788891923782792551173236353312947785443460495209019076448673659932875149896044251415283775376132975349502127439889997125173496763527095464061474774602317209356145270921628064366538350473286769574963880560983221692276908176977764494174697794628447191221237378258252582153878943427079108215994550457985221564882847321659502243717546488634079343999720217326973532938875903549259400)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [170161468286796622884107261582956705395,156866754192193717993083289775834183284,156866510387195206671496153044726888054,2159189892855481396365043185271,36158717223893187868281,2535581704897362102140314334843,309521907417263582159517320,766297467019851898390655502888218239159548888870565526,309521907705419173803243159,280502668574483080143976088,1785870989651850774982020728434242535732891,186763024353316060068203497843056719516,22716843513784947770672631221860017,28271386521831504779047680996532041452211526109310200514534804346848425650,2535581703125898082768008263348,2535576868308117382983821244088,2535564764881614704620713817923,682519444090637137842503908592101073127760996547639113,60358989657654952245107,2070046119882213238056178726772,261155133814869626356774775,2268128614394079486478650718188,6277583683095141515262414369789501354317210735117343897581,1743213023516740869312106477550,1743213023516740873710152988655,2179039251644037018873460832240,6277508850557556079705745045616854198835896802231312168949,20771485273320550887262595147118583,271849193192015818950557076095357958140,231599198400328597800846583789545020096004056630638049409417893238907272214527]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1525881196123550477901847713863902172263563260629772223493341530165246331124697568731707503249946615717387518653572100528513540128391871201629084636282728960668563128251752551714936509270068674936329456316912470187823589136056982017219438780918275813815506103574664177566546775861314982810691878878890988985868874508416036247340885228918108990110588302975372471252758620536248789120614682440891578964749509261357549450439910676342661052084242263696642580584489397718936126285567634270314329821269587063647510269080188037682208041108557773821348948289289028874686157293243464000555991623155733148766349367749277093170585390583198386800983961734577321165781965361456681689739592977462886282905863301842951210058327927628114682439029875087795157892847145712056290727518602292575204970603507263383995493009397345334080492118660504356223683942539488522640095207123423022319319412682221330968880104649321227269050318543724832260027308386367620454815982358275345783748232220473870655237934553269807776641340849277139703722753720101580476657796048799865258066315475266778389286646353974293846400620011114882916552752427049821269998783299251266507152378370166131229547220650357527054601272540858619182122692832086554115664091759335410991345723651702987429451478714160926283094361847170849078472343680746427808362043363293255210519358708536662569119483276494545878964864349670496790688838473572977346553406870255340533181837512360008882036300180347722809275763547659791825201558634205732453472635577967773547877057137501608489215994276251922874727409031090386024252111467041028211887636895679666246174237642094044600003517124692353540499992426246600966318368486020355654862887770200036980243372778417703490179942928872181350660204273068818893500923414282186731929672653952611070065238207201486222933430832703308799113756013436590150487548335850340172119386178735921128472807639094241689224300444612468315476599256950133469398091193849360451300818166366485559467572589820861584754520714749505532573796145610589601775101710737689468994518609175581534184519406016730151298949719078628777023295552557836569220943640171455661806452143648490793271681580792617616195119711715140160584735068691782466391883940649362359978693269676361412479491289901514167844523732951085331970137344368974776767924535784199348629380418599698337961653182173280312976229922554641440666860077837799381536827085454760408710634676013963990594918568743417851094097472320512500086027419586742284639642591476739120286209861050872241832022279858284282452289311309429575196311348157507459411955069493147779437233304556161815556924382144244475342695683165702219651422239462365633555097527080648929506036588715641347426656147596157481004825558507322758369456415775437088994949526504782903620423428668040360523174723110249408367915394625592334372627224792376725733793947564622436609909631477236228304986510007542970534534196477028390150197354713495590198660351149858624148)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [280490862370085112834701312,309512609465515735003445263,2535596212597511370632916121661,22148936044882700998802108185851968,435599981733334053206472858927381226993731,170161224907800619546575275652045093026,766297467019851898390655502888218239159548888870795474,766297467019851898390655502888218239159548888870303995,766312082571464882885749705442817675601998848311179531,309521317193427235816388876,47377038021358158964068415821642225465668516862470675210741725853894588685,44175921991349514512098492274691688950662459874470699796237111521853749518,766297467019851898392278164987197792258719961987692821,1208829197799203133938987978251959691786522,15416493386684441025493285850724639,766297467019851898390655542508344715775677584305830357,157532341636793914593063313598184700375,18824017371440036667251330864396761,766297467019851898390655502888218239159548888870697440,766326697587838191914931742291144838432195407636609532,2608795794482118177776800625139750290684726631124343538376356493790565040686840319]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 16081041842428713321311108042171536939657925112080720670079896076697988730098358885417728877581479445825193627208055504235856420628894198279698640910213572374079927090934416912622849606559141193741959733551911683960969449600737071108981164279254476834650337929979681226271153504322198848078154944858373597934435899490967959178666438733859838561172029368890513386582034057436588799436032841760194417153908014552819127742299924819612868503341577841524797406204330341564766084160003497870075455025964503042106662532244889942601460682334712853619293698944088659274409900845664623593484420046996802379031787405200056235735604558052499928867072008404151868849637639052517534603064142303019600349640228711129524878018790140200518695472639093484010403460776098710136174913746135555751205755427437337014183518774791001010719550274150954364182539741242578366553661075783647875282596362837083718767099049353349464474756386020516973249252104748324124893717420468853119750576874242707346612899129734749329773536762410996238725632862440419178547180402049116320402697369944016796116821370988859633592343422735528101341260456016628357367467074248067290720267994651285080726907758807321543361110666038912865045159050566252418858639456033033242835098055451386915217367877946344181558784312645261279463667881791866456810165433034768006202067066683421197013372751844873590943580394240650881758778049423923087702891661760656383362827731719227377617187124825371546080153456555475691700826796324576535733484565505234124694086914521074321194250409515453205861421821302318292439771358986887739730184336661225883621163404887472182404900248920441433280579212366142452932844949402678210813483343756988253390492123822524635437023161390222915067249057203432654141900766282968537550041817959754289245463282365760602806773895368272050227767711177076133702525613663184898464819237455990995043068276339020688467015320310343451820195969158409534290477758217078555429468955073808973954437642888849460909179947787345907915481477102178786064525326733037207612497914586719143242466946053270845364440028620368268706547262771306498530227942420848722162023436086097655279059454502702563294456384061120313247049583077668791651680615069239431093522195113781093919080615537634765433423905723330284886754576201360963596424738123086774282430289486940246040755003549804148490855026548210201743551026221206144826404104207830415039512315864423957483547513363581308556690930967034253374006134309296415682704693611824172943044045496040338789747812424772855081295531976846001016708923077820016493828172188367429246415262437859476765869877205390084786597270815434260378393439041541825784705311202150673024126422203557895063806521796626961594754492270129757033020569985895325599991918734914928048404142628787299245324924714195786277087710022300492410490350599427967838161702390711484885900518110375672460137766)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [16514686702819916273069529239259122320219906000238280604816324579262869907464882698805,29856974723800339736423778064284214,93542171267071764940265564317409453022405870238308,2139324819506199657273210190437,2060125674164814610383950592615,14898672778560131795894836629756160619506612842,2535569614458574141591336663659,345605890404137632901671178947427980277158407475209821581404371597217827404398,2060157111549219357077883337330,3050396699445268115057284823668,19310973552336877479487758448671355,4327492716565437599237417384942587572095721854389823634971893433907841,24015492190628864552925920927955586,2314005174822791015243368348397356844333721,212795443978526711851268765,766297467019851905703437789996307536252250983081327288,6277673492005915329589478168837256833412924203902767610678,134463860240513538054224606158150086959626086136650,47377038021358158964068415821642160129460226048608316433461403759287745413,421287535655125903150441535445271956313640415315242066245424036807,9024219787301344448867153632730622023874086998167504829384,691528879159925320951942595620235293277136,8544714148790960106288024575323478944072649121373138219174894039705323812580722301685046010199000,528258390336834775623971588078388302727850496881509027747137076185,26045980062239511463562978876693382684890363009219406908199358261192467484826507885539,7798838314674679979993564619345226918581023178188578459294717400048864352195726691001970008621967764514618367]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 7060298268547021500558197956963871887846097407256138422569944656698663186820776108596682516251166224173675398881336460297489050037239723554564932386753267898036473583562503010739646325922030121493313352078588192173359018372923916425164923491713721366844405292448374664643290646598136942874835381755120873374647845050544888331714789524397042824065678670183826455205579055055944864677740849183759790243388704327408011650162637829741704226257644620137162867277555176453377822494588083496577744428685037758237730240055343753102162796696673860918923837833845496450278944580602054944632156026110982146297296517753856112191545589092688240239388655187153624996155185490618293590678362615593521555075754565459461144225238911013120016456234656150306202271181327010790518831710142182305184335654597212834858467693533069769484807676205289361012750123786948771234778939134357077609909160590535079047312982713896562222941968839131463208001518627020759725560617447592694916090469523562522152876527207641068862217894700075665253448755942241390493484439379090616793683480856786930811933921622640602832145074966279952934099884811523963825934276986100136823516627881820274073158747060336096824499972602224651302833491414252376755864998817576233323739078589863401698192091694458930430271820345940383277587458720701786419191860492704284828339896624849515628727699891266580944655438041689664294361856907614798774583421226801501150824641217434367236675226341167201084695723270785685162937610457386263784897030111058633672789229264599545630873525265550343334733767835328798283349193462066520550566941355401556519351048950546117568162419447606229085488345198867225665992542073617726768484062101764498248338455938260602945387670704150376254327840403185141719964017727491167495434488312487130976157212503393620714504113859458166046208490139276514777002465137256578544565095819011970342559897893818168311077079160461158198383955778345746346570027397603705408012839112616883751250893059762804242320536515426403610700964796790674974817020965318558626421536812136631519766306374302504382906268245247608759541929648774140306572655078654077014218960525839666456514000377721395341698092013750791227145894087121439383753702366347016155238716485026061741283988828206438267866859824482698650000803920906644999410667604902107855190932795869406960104730270761253130243375440687064765610705121612796219137597966258380956343828489974678616317756623948603661938757649908592622739501900822026331627301388261255548615795385663791475616436252383985396119650235964015771237176096141601023508692542498164187604399544464654872103122302495914725882805312504974291155351494447804843563707467770565962693058319157185638238324553859987365085607483886119349060002976716601224610915068351947843845717718270292945169199373311542291003993352412459981829954164509420217541821160968610925112352284826779385811529033375857080056982107388182033947395618837032974477297)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [526612883695295687299701595260118817167053085468444056473130515480,47377038021358158964068415821642160129460226048608316433461403759288040481,212795148830621532498443299,32617699069812848606306,17850640031862394986377110977657971,28271386516894187466386513471986121734352438828201933844576563107753409656,28189813633909915139193,159656301424529639794527731466390936205775337468837498877352834229265567591073603436297505,1891744067565656877067483495756,3179184780067569644867667115433,6277673477755739125937708804225243568632168637552745397677,46773092929300752364591520124516293700507517861300,231599198400323660483533931601851953931838643542835385665118025550695772732858,3441165778225151419,17850412233970205254020920060558783,251476641420166569510059456,1862048015504899858103909891521,280502668574483080143977922,1485699734680718772007619182020,21371433040321350886659731850349735161542619332166968436597962078459463766808394415572,1952149025106910675655127890122297613436768324720107472188842217908398162599708807086002251045912079073739900077615037637689295977950,238298449795997565503531821439672344355572361917306171652066215719727059787854214416268388451774346330091253609215294345538846183,3451187497108693466275646357502683732820933938650201116599109086920191]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 541654474315176723929112585739322568321152362266538433280660082059346538465693544604802945086731273675422851666245999834398377436859539365275582780081824658968039442783921603327369651320226995244457609498092244878217889118674459359287449910362296143344018419248191175748670725527131791842198692924723793534701245973023704606814427575717709516148193918419765094922299363390553753481825715718910792966676683787600709551309415215308085222825926753123628147714719255651942525359326361095225595642543898504617868073086746442105791891573328800340279336139828632884772276359425929091320212070077577197883120581467859678575985058211645766018411802113917616899911619324784694867922928627187186600394641971268578111865709723291224901325807526084549635394769177314536981702477860206788144259875086514757342251609276365072399200605491145996663383003966890262159049593906489337733271260283622983692420781411441400676020979598697854548595835699051557997967413319425584451090168160306868026400267762575105437067796820693007872026152109172755718860379320619996919209568949603587435894324693523083275254575280056219728605821794914762590848753085088258118889047088761678547894221353002794765625826367077052253097823524579296802512731807996577707995364234250075201330725814686359671991389942828543503508210851946121279607837484484681397777021378544748528897765704510143768660374705145513787905281101349029609337674671925551877157777921477419902025827767184305325663611111570130562415902729421976336141937463961464386216820851929106747529958267433503259187806747692990928242998831730806994668325013980014287849698933576916762524858388306374243695957217129183871062980516509597525211847321268687490283131855010933316221752697030000907751623800649733024526838297681691234362123890519192271088760864484711633495800880415518940359502659864968258242634510619489142945033394569949734643435190820295955056868758784648927694684264482123133716521938404052310499549012357999819054693055737097395295822151857981534970557372816586097125239039343977803310036489152160236964414665898598237564205690986389796735108620147448827901739155258864941043683077707700672233339154725964544524268592964400721137234387223655699251186941553995430973596780293185019525745290478364004126588457446805480518088523682796476971620869054687966549634370184610812451027643374295379960953038080391921283450214803683356283801823218839994687423745495453053071750452947436385068370456048738910471270008993010405569969072268416495717324168014283963619842347067376368201013048092493102350753512992249442149148153633902199022050868252897822834197770634446447557690479982471143230322729023479557702557295804756314433702764341799762725278995259878627748991571546275122715995438572980548728185062324784162081416633628644575965892916252606016550324361429492440249595949292643983857593265321326694533711451256541736005264871773)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6277673486890659598931317955124359918905933635107003711053,6277673477755739125937708804185618606599938079324371828308,1891736813420443378933729607253,139579116047405584716261452710971210051099661450859,6277673477755739125937708804185618606304754094769928158912,2258271045068335359589305237186,3149776426453346912702444508506918720264529290362608056558348501128010691088891603,84776908480128192618359875793526079391710526586605,696973397598874832533676313757624482938618,34156696992454699854986933623340871,696973397761173723444146809317993090695134,1723405985545298670633683402720,6277673477756140561141983532612480500119528872088389435366,51426701129775014919681723816898870690989758189051018394615784,51427461412191213512929777724561281234936315858646833277321199,146230577020683921439768289500784902130,9724072359018621000855384711393962953101819895,231599198400323660483533949560783136800897292660622417006681145401625778110463]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 739297106288736678731132132210162120433043638782743122008821762344348113464062845548980851918586815037306086887623131520257804574437657140123673095342307210322738050124347867041173785616891199663603129205422077417402188532786574566976359013395472328252496092895458059211218977068311511746001073406226123506871041933061906896672919663571732524280084209528623480357017845632393349008644894230046411286467851085280678190906062610651071745144798374305479898067028195230713394264991969792367954089446188730147540139125682895629408889969226684487247310184024539554092289032852547565664594064778178364615850336126046134881093493276963335194033348081454057167716106668312894667820479819738018276142807603646218382901177814601567943341021951170858182718839745042959959389137624676625197945496070820627026909811570516062032808180453778825376453486702393024241896259101719408559844081803835305272896675882962731715938968802097610083157927925836061574501172934372036778433576766105095089979583184015713497752763558916923447194753667255095702701717671410555568807330240280396403967666644758726601167624848125045818183853813945456735823027340758643844394105528780705347814794306582930121650341400420566001105138472113857414596421696372787195587681121370520289765833121342687748159695654723187254933904409862808829420624090171510139497694775118380586270836938873249334387564402071373341161882669348986145437719208130430771539839094262391003196493926080597679112331298411874072187624690857854925461638990620124176261015703897282867933279345156152954141472386322485966025287614163428860198229123228096117955146147860502535456633900246760499573463023163218085927668895625137257588765108928359055966220646695380021784923999373464253338310265425966380087002232840867058678819069973111433717403190525714852364659133047966349804132480442291166160373094209355957697289048599908187921037007767384302499347854425097484047962157362246072680270155946598930068899714955616053135430887383787162698152646998914518138814901997833791064882300999564241470422971764535886564797171550540408214062873938884625019260809750712985067400183516912071419861434429132438181162236047988837550247336687214937145371738307725116656396448629516860429539571998858576594519769073542968654551686004359121389199123961835103826329017875331369209970727190658650223685003421110791798858195549225987794406001823111852141688613519895951266138705984038072505889254385587500807648313582271735442963495545460194277827240417717012978784581712514736353224259346467938985706533500843058026828650374291292120163297618749710596041950835594544311304138183699707896117916364393045062815133376453223897348516321104634018548886221434813996671938648119780131774064176171629354783019143069745517719117782602555862343107485798460964942296569389276134914090765977134891829592443682639720964194079753172893)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1897260633295451426681110114813917212649620994125538789774032243865643604194672755,24015452580181025851598129699504308,2941500292524812660884054229180,59769198393410351579326,766317563202604873771692969260939771277435802584236288,131784130462840736694092036,2535569613867269586506467918085,25962752060549764298607203038576907,766297467019851906368051787888765472704154518321414413,51425352497779726349240319014258174652492247528403534954905912,2188936719210654711356936962369,615297653277141846818628660362472384676199,2149323855292570888576600392086,51427117968562130441451183994280022030592985916921371316208041,51425352497779726349349214024295428285311005026136483013607850,2198841456863986121562798178731,17688360950410404732038243670573485,75109901374223885105584046176888734126,2535569610029734320833494696369,231607591355260251743670843756464022306155568584377740067029115631263365743034,421277693159595835906594878093880125883146932456901314167710433749,146897138288354654966406762176493404630,343948621574711524405686116493788990557422979514940158176473399770,421276487661811518252976693364802966753216490424516185045781201407]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 20462537175427536911870058884756114572616997573852064877692076809021672984455131289528201170284621373608317744979067735873112722142052246819798744786990165595552611473367528339190601181095803024138850157358189089017031763078337378105277607752022550316431921998570593511734055123407000419187304456794594354181778886275851056905806052614429158737680078655961858629212534040098808104484310505623794664213353311706479687689959137921232912760368295179554265717306684999678025436548425968987945538040683880822486501780160446030250865052428675037605113435608171611350660275006069796669836249264667139186745358371865837397208395422264971439253418184238285116041592535678623725666768863799422440483437874461922065676152291688745197305641961433782184501769749181979865701190804321011808680043337812348324454955590978185341116029013297134894150153805612312258202579525882729520425257850212185527311858824821825565639245417399622077317422192319576814600457451829846098591879776308882590405030707239871694514899766681063479291463340944376648320884630756819038085132522497229629672452183564601701057682607184810008268724967809450638989084618920511010509818439342478564809767106808944839384913174874960658624076442919898065893809930516588809052782120301771679648152911699621019930313706734938422524477426948142732404789527307034424493655057013734951816760762477517082705297217818664858091459002235761569519444082591870833109336246575886998605691770811414534853869375418515321896480457181568883296511345927191348273541478402965188635090268080790261245825991695722917428378563219826106710017919633262022041139863101076143383892534598378642202556106220658912874027997313952120427297063602490588938568029284331664239430803747892985262257772439927471435232250642316937268420781457884464208833931382787708645929593826120641920846479968146966179063822314504710784916284502889128352000092892791480066383806570613448301478245584835751139866099115038482524706020486123710383246448249269173581164964297604871409795139999737100958557187231728504339796290262538006778241800850200150076201286565275997674026167602607075254203105844247181046468465044739249616315967068580219443816107774973561729746753325826069367840007107372364738360098725369867619586246034583861477636966426729426748420372058161757543623984839076367249001572076364384795299003731200323072718703653535034494747846708221704214851118007566813752686045263509659824448062187457919503829449528059685485132625581599591581716608699411490447584211668010173430157912904024778448008804040635400941098060771532152086041595234552762667327426510478317864862622539779068512219826112120582761910793337525769459325129039253644741337120806083315598034353330925947398370255594299645873178905394615561233760983402155280956054972953410946111029909276988621510891995108085157330256753650104777286716916293281013348259078016195641362653384859453016488533666916089132)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [766297467019851898390655502883381797975248046014350034,28271386523477009336368888134991693595195146916850022664198944741665293011,202932166425141567419402368132452596162164079025681100734784810205093074879355734868148954,51425965531915399293095049349305021303864257774062027405804252,5709682299703242907810907244670504708357472990,20771485327728116718794438963118815,2535567196016495052774621790948,60358989692839324336870,269609053821613815522640638,696951462983798601090226930583920187818820,2226988590629201588159366924439995931575110,2535567196015017806108428223303,2258271045068335254029744751432,2535567196015630361646165082953,59767901196167495697226,2314005174822791015243368348397356844335951,271849923358749458791294931673278595920,384494192682299907126661905049794060645098887304506750810613121507840011551572,435613938627289794823138348901514170614654,20771326746870149822324409344345012,311325063490911846476662432065995405660509493820703688,226095251956269072660349897,27599517931306301834186,3451180910068488542023107835054543001287310144217413803150843067286479,24015403058946036095633515243389904,2535565987089810742618943865809,2535562359131760337401865585619,93542171267071764940463643187356604930093603275735,17688400557238106838472456219149272,149443181407693410324400529275125520847698938446812,2139420334092844139634905334751,20041160013229276589337020874376162,3308064732114816859956259800035,22716853417305261981650635548967908,22716982166699224299154886180914149,2535603468218662498069041333222,309521907741423795257164776,261148049256207063961846761,2179039250019876652520776942573,4199199006992853840580336436206,28271939215548525950177126267071325022570603843331551150359825229843809279]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 44574222376705104177199222044672238771224105181865777926910589067140051646502292388902844106250864858041375314974687711390248526685159248540036021022820292061624245977524698340920257529302242468921598886266982781975433891354919810716435499639025700595915470818697826354060735794482244201325949500410897634991493509827214010727770135318729215050611815695531922412505905705174588378794279167453799907715474119942771386240104627944840817606142486056804013208206826105558173691191517729946626039242382780113274772685156999336442514433619589906323974737395723880529708707235438978162033158496224672417982492148460898785942417525669245835951738812709005583309116977472641384753630708287356916644299512809816680489040379619798398845288795754967382870952811861373948602440699878936371885555638634361038029859546376968180944448111627971793482547461555296514880987382344843766152405601809133720680349289603363293960860504135610121646619553263496265704336832982849308580179818493847776161460471007777899173137884779213479425372623572830291404368882184479962632173417320554123102210622519296915579213051463849989618378251780286659198996801842363295334463687098847749745246239822538692277441384768363041411832664157997221600135719508042327004642581840159981653285171538874987402235728373688888595024088288903685734996253506423136139135429691932750564005902254196261255942912454632849474133883729993499323716177087648787529827990150864078400021524056723715000558014157516979374256599279552180577087082977907639968353620715570663471214896686411208985683590592184884987623195050233881748398830815858576988794048019589066338844576653041397691226572168942358901353135359475536745719631210777353227563943377393237808149091436989356698821354894769689482897429933413869327001554754676679698247120884414013292238079321665931435395097176387417520689105063406158941780230772738326539412983736060635921395106011557814008381277826096318114797327132414640566980426945761937246797235517366692586645888096651481938628387467894840965520044039914808996818947727748342810299451405530168349951834519688676222326040836053185166478286360688008698527096731020291953781459797053904954232686771253508951697753931997521585127206941018426669585186081657371434140487794341541818203089774364214133573097670069446789970173227917929716122959541361709833909672529460829877103416242235479388397570679882281855269521069080682853722826742550360691856628945173165801266778789581726696921241959599827383879853054354926331713309540514764576486162244136326526021525519991091877151670682466692190792824898859794735908842731699336566480403781498835072565204857219031390938444940898944325080403284633209325048727429826556815381618005060518189013349123612390040580701669434813662377907918925089784724227753882054493490662294545952642783830790889712325416196968759324110502043295906807789893031700238069037644083454038707942580592353536621709914164649385698282935472944981077082617188617727253571153510109045701958499769215354964009355113)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [309521907309078231029597199,20771663582627306976245821210641428,21431963477998369265006995269541044568768379783027324550594208891801269221687231824957,93542171267071764940265567944924781629241775637908,253913215466043805158924678221169247639,579269031613792162930775632737666168441736430601848256706101921176,170155463861563929930070129624710923673,579269029529574280648660609115912468884038338050835632722600248730,5709606074459210831892851836946613713884169627,212791016471613092290905501,164427046954660277796488632,1897260633295491873184535214394964934798463262434702808764380869998785211461748176,21371433040321350886659731850349735161542619332166968436597962078459463771207783171538,421293764550780339981204880486990032552159121180909194875824457174,421276487759903212433589801754806819848597588811810558821914166755,18020679071798313561165199178855868788637877748,28271386523477009336332961135252242629408212299585510295879907706483262965,5729409943257270859579174295842443601478852506620893558220039396836856,267797477747810596104425273436555919831872917475686734469822169646563383887356,75110225892760615176635297367840671231]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 8931765495322795377683069625436471953841930180281022328008995380747707329328711156533413341414465894537840667894987964777556766778103990080214580394499788003066107663284929585583418997944388072002976037808403500807745860493372718008801922007284432401254113312663569983194208811903243147823645348620908462694365438619864171246555974457839370815510324200867513872130491072998601013364698700268833244810055468310042168610886390014897585118556270101292959406209335888629949885808836447341204012089102644113399312814655033450552069986914745634140739513409628111400483721677143449379603932489545019678256301692383515512444899205313195535512534334648787142823046509715082442886482589857842245850930387259890083877189398301143353260905932912475576823786817482708819534518129625872382052806776846479180989344828492391483255724769840295605020568005783776243938591830466561026530437311863443708747772088096265808506428594170523561391280125639401736705177205807434564488370240865939493438235016166959742251820190263009545924795837121526537965479402149827801184458884903500410399032180226108503907961412355765109668834499604717598463471583083054151527237575616196580328181334487655540783440247026142396808158663297809437733890508570761990253470487641503687203757542283025831339758871744241021628361762899887508731959415329365810634622786664183153205368416507674533646918674875195939020568822496526438020724602789102950959754672875417647985792170572232512987975558126070657437069913924122050093208924638724748641839146268872833479250487303595202757853531604322741978488358762574494379477114255138778566278835156038802797006110259236478412560751915622197320130437107951351381002566536453887428723256765826788182854732080015321983845313902064368247243222912860507037483932333164251840252287923872827128124014335883101960292081044249683016249869544746533977179708865579386719612212201938767954735509143415550083970332946060195914440331931593654934636224606857015499686687229476160823804000451592092098008985272926740693556901488883144901422875351233606544555688562725145255951667230850369632624855779214897068019410606783073350161646265166202612189822272568066824939930866205113248705976715821027562272857253963719172069628146041286131251472726811716249440974249500954837284830424669376824572947468304993774185204213051717469066218882596188632990868742938789048597887340359510377741488420947134430560676467271804648205855963275632158803470059139671874506868196350245130094027561022894513166825384350288676939889094617880453954969396347467205271756232104405378963887698826388418676843282663995416260878036603809891198484859691890093133410847679559881336458300176800079837443429892050967552770015252573157116006018948163333982015244831015831232904960632861388330320657535724100892005022944639104293040774993219961717040032557817566079967426287682006150380416047174047084075593)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [231608033390585300463707273075387410518538593307125603309662699565845823899171,11419244813360536679435418180392394746711819894,4745371889906272507073827709877556938940035742686254858974131781551756,336094069753274360756946574,696976717179854062712672302911672782898832,2535603466742941052527793948305,6277508849826626816967080246414488195143525112239176861478,149078876526704300589935410570613045101468677097296,3451096986925559993455384543810269381900554030250189303977867651893223,59768693847296246597608,28271386516894187466386505798210392486019865135199325383751388171342202876,24285969948617752314713507848479510243597462983531261772612884736456271403079858440191]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 77834552136430375840357185310622043381923154674721430065520919489018547911913291837247292417481345785347252975243074550262062432626725878789265969380187598426214864302319276998097537938234952164726726210782155324344084042226964371672814793178402638416238122513095006036219827513989085312968706566502680486842409344660871091437822453571911128347325161279080062739415367069604195373650560517184251259180205800403756936229740628437658055849751539952089737683708889989032155151755598970213401282722375692147267908399471719229737538447505237988609585316972626132670565446387426894067646322067737210676976227557837545389211512674727796073547883738664497029306516471240158515990144711873598414231806667748427918255565916181732765206060567471953041695161029858584174845424448009593051381950143262203471785524354377420605104784015858748296046580877337399190878594747408402496981235190754778370351986011921830137742900025648725782337843456346900839191671850037313283664712068489689917237670399741243723809856291296856355960269055215991982046028291473743153527266961232482252932783789971370936899906813041040268019512702663873249378256018395903136194630003943734422531191933691744019079327072245955205218933529508574171955309676485510623543033018770203186887078927213357600114624155547881733993998457526708606129204171073247364007960851970369141055060270417232409908359018790124615385032607573323601465184436675836447867509147753715186269007719060617371451195828328346725292027975887982455008566776078046325210283216481403631608178094155095717769408974852615018386782192566697006397492264209764466344379701586976210655196572045492783228973060096000891475617537838060905977021895314134681061332516259419962348594416696526716494169758161286213628866758247063184055386045592364631773558598585509761533911041518561435469382735780744363167203154192756512725623909021878291915334640580618581205451226787774240709718187753006784895296737735723344417506624089050435972938837627486370922140539486251678544010304567697640663740806334242147441907798367960515818905924404735004209334354572853795867763680481358075968005283982348532660845975982497490183733167757037105377517993217404624407884190104193448288287167824631015579604578936998757993961163485830617070531049417321429639551591434860367908458100241831524168881382756715603620426924738790369222440445150732027727290266927435790472451472972873772766003319347528923109544122298511275899170341346269820752649774748358098991701723521691674991526343440073163978454485830467322596835102896834682209064451046843643712214211330201987817497853909958308641963570935761119747650746768944861537388256190854940609178706361627719308709607756372264824362478144717153958942744929753432346710342372256237513364826741470882166574685480130738862022183490572159348866170426275668080959761800202045007986989738539761672)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3451096986925559993455384008570604551516096818261636399383718403033134,231609800668969731806035248189378322288971621639484437234119347052251300743341,24832730977674174313728559045107041923121830317773807276545885927030114674013236316374,470665728746362707782670442868622980786617450205059083705640602022,766312082571464882885749705446445191020688672418351528,1524524826205577481648829719964630221277613,28271386521831504779011761670568303398544691350144873940394465987103050160,143573987109818319025330379279100037553,79550715992796487147671565069157254822437994099239795672893880,4745371889906272516054756118726054975605841495469663242043856553691578,4745371889906272507073827709877554945747079172629298956829853402253755,10348721928892520945050663382504249306605439422,1897260633295491873184535337030537761436871892416137677987582606053453630176283072,252684240227307529974335937,766312082571464882885749705446445190930605684216842726,2297877870112795292611947809255,19310200971363644649151881139931638,231599198400323660483239671503360201216466951481826056286820104577396953598457,231608143171435471147374846880580684778950490016784388222361090811126107130367]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 47959619335650588366979001905669285405049226722969663680729455489017310177810511135941518544769492477297403444338852426108272530934608762098480130069608321390970976969643423880697434232290639741430614633585772758462868028527118615078661192368043239134805645247704002616507617554632957008034763198850760612451557218626955661694436033333407513167644463729977145913780936353494370800081063340729974258593607854960137957652289569241525442110097009604251255064390726292457704765793284171426747336881668786689239511909923789157816818632552702727218271900599066989834579132811705877869876168517871836691948171192964991643211418732215593046030679837402756145316881084964696064933264473303211442667401815643809152443911104710073835798725915707907112386216492120073194734036045794409662495963916808777946418843599120231692137643535445613739183559349572315948951937076069109465825496169553825253106922653077725393682814607797097486227199350745331927973294876720570560999752850941967163564596552691352871761071806711275423939555362723893260665790739932329762248606188380959741999677444806599075673590233730552676611330610133613258041482944826367460715249016348216173788236385865948461136503377449194850571103061166904308041470482730397580503532559081521193975366574256010540906616288078018364399480681068200987604752583648534689970907976112631369528084256756758928075657609065281112056774682482861948077178318338148115071167637421441954609035186295418476306338207524063912545604746753108303902920693051319611043852169676292218971289192804802159791751245587175677505570142425376361554908920822420083422698149718085996044612015081073577858701214138276123757657426274778733065822796587428154223410156012804675955651388507666634384022988961553536772729614348942522414117844442228975988677477084386625117740424059359499475876348360110480313551866144864757366815568879303215698157441046801326472315364829740546645815812194255026511198238270618820803099565387010102756636529432450143758998223009550890223911489103375662407792262424754245920605403250260950258829915747147236377419033289475927726518874786275364296842420096483491592504972651427966134614565196054073854775594794773200016753110342725957067471799451845424620115953941274999189144787892622954082076878752337959721184037345777812958205163550304862836281003597915693207674609054703460347906704047604619301233924180644537717429735894827257113188725404538113082975221211740677127724665227105850682325272677389372640648276559708098326798566724518053469386944473576076076780191646967315578377569487816736993583987899348648709372371241527767368930308033057042467935876851902539274734044683492629037534261148848883717178981966565590415431865065300974002158962099610896878001562645678116852071703998103645883381380143931700379711689000166085080961408905110425290309155899260821864)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1043030063372139950006678372265261469664773810923769846177058892249522460531382569014479047452,93543955392024521836639368340630516471021201705925,1197939498903959702936310796420573745957844,51425352497779726839992838957258763990095369411216587866557439]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 792893088617449484363578603280893036037626438959637284615386248528522839308609180610869955942900616029945526358221341640548031316957960866320163724944932589976346359943682907657752027223724412117662581509163959072089399133255651897024673370779391180880112190437793782840313569650635771520858816423670947168321291920910920226064069442801415467207859055748872368510031345844745525903629138657465164505196389745489541796476892300537255637785967726777353857605124596645496864058241583956814709354017078971957088079361979818162349379124669883726782110789898303918124948894281021814165164572727438515173530770760741561069129676450341509896080990242703560121440190316473914170934578854989373338008858003942013820308979729195804736016814307489287360718044321327473330087395843911039709216520892442107244565722199089205142696554930266230731289725627360694962651132780138107068030053861192204980226895622962666008200201931797754588068290503860351588084942745106976251844477874227873353009519614371879755986853270275275286376041247064474067961535460178355598800148214799322837487728051790797334921213793282053172407557553210078893393395070022321035435676073997981702729121126046381563595550489100777666360980216808050049713881519116483074542726130632304434882826777032757668902419508329179426268759641958899537467007754639733625267092481840145221544189000176523056381075176472421057969463202433307987688912208674230850116833492351468791427170666057957322762402433005037206958723620376269369549975412447059606589426688622723526702080857389099827149430629613121326136551770668423741046565838446536326295671281654583750960717642587928322468054493142634182268535683260920094460754281247448383654709106500590691963254229206386932867121716711796121706448433162636797055888161427302715835190852768542331481016831366623612848833287638300165020761254662277927997011761164874562659595796314326720603113215076558540380650904753819127581395095515945530086173106050753016217179920514088372276337555840560604479993192218732784540807793914380315651784059329854642273266952595685196435077211073675803238678157979649102523032467034871173676707324915620417163197940105198032846784664407650677565241210294006227377804978531407734655732211975606267134426929771854990487451177673057928764843228437117778908115040557670513205265309799791865724452925577220705658068352305864296152424502679366774704099153894526966931460722290856484167039148037539567902912513583795889830685773459616463411241672218388724304937068155908123709437882545564484569722341534965090560974445682745072671045742193798461072836490221157548888967696241181956018477390152373998702397918219082897007475915854646849279130031449675600035818457599510834815527255721243644752949369709434906005545674297811393183832369319104804062831896977)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [64283799279210533953167522164421701592901444625910144186371078,2535581703421622576243013340196,93542171267071765832939183349601518794768624831639,766327062963247524640661293215980532831557157525572792,766297467019851898390655532604823811106748632323247510,231609800669037199099823461900482571538451266286611374821728267067785514372607]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 972137999137467985788456830859905452498407940889000217170848287144539781368418889707705835446642602932111069243926809850484052340225652643234049966127562184805736533908986091482505916850739577157748870266400600494282019497796904863443113692132834672988318374294009097650791896290729487650766382716309994611309590977110742986923839966161392516756506171549009687485863793177226192661133266292865238339810772361347014874673949462500692843966284634095148230774340699655339775724695575755579064116061448157590437050042697977488107113787569390089746777903563979553039654447737149601027972610248659463051617470229275107327634524739212861777533203700397626226310348019364302578126381735428817118088668937218971138712736022792394222566105952358208461553417726750004369134703802725305553090070625274526821475536770478562566300793501245550058409645138172845592870232498251201875134174692433617828417568587081601466356131211362931147609762291974805154296969365639544167767909331393178665029997289439392922347181315404065447108677421874165692990924232529063000423610477468832246560527634104566748456739872526396329561943748348190232983536736762394710713104711858739986732807424049974452282015499913345935942036712394172407517441914741609236470545851607755267757960360291501754705261404899143158657594216564962617512921677038570997334400846495630507665674658596664068381666638899871663011899278656827353241796702553915871613486056600315027391935796427022438845905711397146386282269127740922552876483261387759033748244419874808629206991677183972636991326950345952067076889866757848486657518078067451486322939079493276164155537259619714844233575065688206293987277067929660778998768141682992872961553938521347964153365653821555944160638161139416119976966137261992984976236387078048073416228670213740097428967383594904317146614299019342154490035553406786567844834932909374428708668087131517987423048248117680283424194877029821304891519591849220207699680744488204409654860035593092841118539464309933499550885245162454625819772041890201587260190395826644973200811127090913484321644361430296281178417750505805691777154918310347821589158008271289618632207308431329330703827328102788826671987373549473659978221476129730548037543144098697053255835073672948095828916438026135798047320749044495214328671979486174607577346322453888148712773838837610948153724091818629011018068587838356616116605948569476842850904177840154523334850409942232595723471327450832195902844783613679322486699860895695285781471851533943041458286868452719241312767023082862154856392741990178195072851158064850105055900910836294183364112178597661573487358724255824314901714073485997324991329586755209348219122790187048622090840931090247349298630431880409080280809681903107095903635046090495520475263578445620371875862162193950881962)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [51426627713664894996615006546787823605940831181492596134268428,11418722078499971306184761712026950882475822892,20771366360951407386944335807795017,51425352497779726839992844938784715300774046387032620415111053,170151407023091078773062256958217637776,27894665860693970931601,6277508850557556079713057827903962288723375391080996163481,20770435427623422701717239460548559,28272680614081470858260414862417446909424784951522449409152921584600895450,579269029529577273804013922697444714244341849006491593582555680749,2535451124968983107548249346031,421276487784423141087399422012100529511008694038377954060565762041,30039851265687556518246019833539573598287149691296588280457623821934153727]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 26337057863320996789849745748014816328740402365021240785698785011492424072431180628812022789126949913748236973789883876273473673192401237564729411229459171657412483721041245750399494550994292724464732638186286967442742290088699431755579623625647344264753319341944304079810864283692255724595652606360903450891063967203837308229763699219736141763312587575383476772210922599073978923664267164834758357597268729926725552196501215275886261505280893758997504839587254025212138778030235156844955647692101603810208214948254926725001560461653809755775679398463226040142187252622741788335855980496392794023783647929919077977761053907549617135225760422122551899644041850125682729215453946549173655252429020323090510523310141040131299037210586326541955071415884876218271433141381133746610894604858460752595503750279990637753392097426921411585218426689589906788920800621413271961598787370052843769791183007394721255523976726093171251255931615393403426938590480447098300379093336015398897424251385757099184271400008615565509220082777828870989076805011770471690942431019753222827704908227688604250494331781621355852109435608142570436201133017307774315014101185041944478619861341136015805449940028532546252290489530655843153357808990397239288962014963331584445929050313633857951727827502984345620683244172271230803873488034450924381575771033141133327622587146629121744780169887756807415404420110598530517619061492021252661227591200278013344330331603740965519513803996904237098186793244865546965182002049755532727812709283964361479341967898004522876703473374728815102534187332559329896772141609453565605525902128746185933972594389898431152617754143892814895491878069244880274705311157401616611786359837236026546669119599107546367463819041069525258641209107779059685426390040668341225619941025220756737702166760741142191829781018533390737390819155694132280389358170577827137899210265404625607964591853536361546460224745378641823807495505805113583491689478803666428133398454972391948963932005214230408924063502277428284759432576415988527376047795349368485331657559542489378270364420960256784098779416996091554048162687433697589395221031845725536058341387461309025379910364210266053934321288255025850474144649689763783065040139595951893499842668136788620343470780879068480371875902419653843680848354983331516476301629760385129133237459765940400466865007909664112877433795886033872560974670280485873828690277926902496826134524332955336004697872263495204273414302501717000117108363233320493686693307712491098201775851411744254019376571018624951293458372923844661728580917556684221381231071174750026883877417230521714415519215592220249372016546672064521751709697187678011787984276881822543194552407751132869497478116839561118566755154875642090061877802521268631483263460880769144195615946151131277448175162462441212265212819361405518599814055480512551606187469393007252)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2535453543411062341521977528326,4745371909189725209585025612317051484121387923311070208455703580889140,309502720713440007172968533,2535581689547797297853796733105,6277508849826626811522564079441493566989019334354567942354,6277508850557556079713057827903962288132989504328475595069,421276487710863355125836756810235501668152162378535305223231918408,2535552683002116275777476907355,6277508849826626811522562375649756173419624354245235429788,6277508849826626811522562619108002104068748810152475349470,2535603467923370332549164716511,6277508849826626811522563998331670656819896675069074362855,27599517825753185571305,7258665179007869485083522176086753720783327646179853390316,20770415615745909977354031097336302,158861894299714318452889633069612978671,6277508849826626811522562375649751336978440077592171696636,231599198346397181313618169939462353510376915070526555898103080178612934758911]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 61765465643837313620780157810389574924302081741723331882982531429310834703631040365192271527297767436965447504461094900986616867278952235832000460387576680462342860351308836049134359655494174398003730891604298582168296044667341817839897163251434316772931326645096476529159634774775237330838248106689835252889137571056895583589379254220146568104470242506067174200439872665463010672397929004119184857066316999148871231720140717843774398443142689839513453084325162738110836440383558240667414285709921969738118465472693173103833100960626361370148936250818687047027297945273896482897355197532541105654269575565787461415218699835693711078597520441059206749625275151422740725011097375863318899926164472695983344998730651003701592084404428784824678662490798989613532360266911878095598890028722663107182758155742791751458378896154475599490727570051950937803807889338424183522778524585946134693756674259746987883179863636301782879032146284203266918140375479052527594366492171713596033920766094228251263516462711999806220053868031044192587162021808762898793581317419093206959426269707059209916988994733028777103570000043439080658695638841232270555317561361254660959708563594830324349391936641856534059091159792657795933287949017454735624809959101424624742533782587853185215692246636892456442280552183777550400975192681992142149243916328966778458267919394457726307640848532662320229305845635615320361750868732433945497959348826559263614320393991131473867535467822918239759882321564264261058689266343423933656965597879690335747083560259405952621277614148691059915307005665654652577607835078309796816443964343351150972935186984820972612844157891222312826641449756067260460168998923975377044028403204988558564423134747586766017219105809137055185222300722498882598112841716843898286027136434198602540819549878434145711150406753155179861482582793932284246469611398741644826525798943607356101269970077050867792676289115082666164519047887916958855904698384338540960556827791328631545784299784719335143540107663469756004523601022210417299387579197204209276307065773283064914749163575231489727333757719210645846977289973638598527749872058085303398414173086012004384802857838821082263237116723397140228198530837041100713620456164797802272322577943857004934319607153335933938042155789990003729956551409639604186847181165610613816744346020192760534903712628472300997787130096762855338800450260461114390135950498597111861648222673831407383914235987539577497337159064972988258220084766527191897084972036676593767365589054220889367529695484542967009943222087222813966277113578539239565671892905003724728035211489272686910932255427007279452058801986244572921283656909190685381500548689302804376308754265734872938363740191367703965646422088821243005791433103686724093361575131021014212669384759425212769283418497676713300560157715321330729234094822240060332376579216340533541462449996935765282)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3774813809888751382771636025545525719113271963826000298103332445377042,70125519785888246304821782,4421852529900366737844740692344192500193272073043011972828591250756124,309510984998974984456393245,2535567194835038674953224081952,2535562354408961440769010061914,1393950776390553809618614051716505023566587,421295772193426815758881168649733256162435563027578610446444024620,51427387807507921740684010371256494354661982423114584582542127,3008719032616473406,93542171267071765832939183349158634796417356387138,1743184000737420553651139138371,51425352497779726349354667182716082991708463802556077382292305,70711551456246860430744703261219773892172961266151349881394004,246086461015817101275310054653735764298265341460749565453304090741677725340554,447628664943865823192500972314141503469081235375296043541055329167,51425965531915399293095049348006907466685484741808496862319505,84571392087979189877147373353743292905423755115111410840097687,20771604154251128940908473703191451,2535603466300201184758838612893,1644148803793362675376203781034,20771376373287442367861450089059249,2535562359131760216436526961586,766297467019851898392278164987197201872833204902712264,231608033067026447745922119997250156956467254958971078864554617130894450250723,170158709047094470453611521797029385195,38482485200171260866078102960394511328543338157294883515262716732492947293197943542612317223994377382765254956031]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2914432721136388748646858365093499572504237755665999603710355861420455836746966694803828603787806152803150879153326202772903823208033630710220006381041837286058026123009212088371292731842086609429307278692377067107028163605696737757408215102805919271029288247050121294732568555559942506169519372665107860550277382078026716696072258527748231684391896789144443038067837886561497155097416062014516478902288712252166080515022844808330806575605598691515711763280447951763314370704999428843129310917133713462898928490215086059858419376981064391845981622942086816803383716216534951714466134030415426430435230098469229524735998163458005315838489337995217137503493919110845279480193885985867110851753039427678011701568095672530684925394744078487397439156049321007082449333884431722041198246083069318328336642927143521093937188494769447726938825936782807290686893344145219096821928091379903611151598436431079979410909855854509930438436244943260343953611425103975929395403872183165878505669734533733260870864171710624876811454541270369834297090667847973598997517929469346835779399672825595268109390280966007954070611785519516929676604155718356475546307790059426857113059147096348719212542940761392951286883684053351918176061189042499479142428580698555838998399474240505545919218290196752413593664899191250713931203214072333527208397954562615433989069339919149235375314590180957391255263177655543569220228895014467997856910113128961238319759785668946246102646452701998895055070768834114857715869171424003165625425161606774837138764471844723588917094783645136138611314976484842053758575525812280621545906378578686904885048760331831142968696612186057567266666062545005115865446355749511134508487890598368081031675167089930657841188970108646101917442887819988932722517251732810495164369067401009038164814450505910668182638093922914493019412995929729878407585496222714037166965632982587610094123516609326797109684224229364965197534518484480615938081209646615714167802688612356994137208519726656951292453649959533230606506621211975075951743444016218785985815993759532181156785688798503220184579578719148057061914094852237836236212006671309621620915336297855856866435817091745285572200587051306494376215227174830080191576804423928285443729841152168547449277782731879436269283227462226165800498307763073786274640714554202075087844223241433875016037942377833088662406663371265269196089659096560391647426034973613208102132502373374653857885798381748148973037340660190327873133688966716063531530958678065150977390000961637797764668782257637914169455455116012337157499712357588173275895076639266979466495197767013972536271731816640528268292666122702808318557462210989090053695108167268329821894646616350859085593543729559356040662951167995357417677187591888046136543107093567272026714568631967944116211669158182436193198633520392742910702371954888123649697059265235178261929492688868209119574914629124362832725442550770374298827083224122728053656765046435611132128435671786)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [20771009892253845273172622170412128,170156112898656739378342329401129587813,2535523668783166168799731799144,18012948825086024868673196309370009,421293159938271828688532323481383035447399441412605444702681453793,20770435427623422701781025093604640,3451096987528259860719209188280016776972222456666575707301425670280497,766326697587838191914931742291144248046308650551629202,766297467019851898390655502889427164979163513750050288,766297467019851905703437789996307536252250981470328310,315248970725988951626478228404764049203817341885756938542325222068423248838896987644383862281540013069056235415295487]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 375401619040698983247147844509805241543034793623984370962795337019416613732754641541310233564496867509771827555143492929953304777416687710948894388026069090949071643380907631519800794777148754965653066969195331176774017737710213194029135153494998776793249530271818851177886619507003627912514370751382860095095452407988328556717747881899156301808390994758569557447171061453972935141854792870115402239873377652057151794957857910575825654500060695754010800392219351752221123634853060354624042736022638449286297998013271239556895084840642790764325840928054380168928438466884709749902339213455875187772176890405953639008902279019070199772263305754179808419982255166841985691187449619639123275356479770718263189309315741682626014160953363084465051514059878189915969436622559824898622018426858826352333096487024638121179280551862109104246191805958850175710346950912067761201570541657528655925263686966122431050657381282348587837133039840455369491401616955202117143611566216672834981052314717338630705167742682053429520143581192116414667525580143115324942659437840205323081687774297866892273927102551838379011951684084417149083565763354849207731973244348176620491050782707923925680341714361322113541507639759752370031635042243099344318928547219879355991802958230256161203543782311115502635693825103097437246079981050887444841966538435727517091448725511186805899133487844076048024146340960607095321550438492823665359549250734508147941274345894385794011637262254809366312678934276204402822213857037564787042703827193513533101192934143597048510887585562430157028403272150671587218681524138978772350997662101735031014281356536651850232292871448264257035344209851565355944643195792343856215660223830962205201822156209388974572328032203693515395595807925900122178202762183346377294027246448861644180953505275862039062587584052568541713759024083796338001946928378163682323727555521490186424265082745452547675463944582313324558745013706703176893361923958542184761995025027898099519440481652296060643296681620186285868382181403243685444926153208545034455724214999899679206129911023334719608772299811370982043033715342367268181496024078406052562198203941791410212384470479840497692846006025772691741889186047353459493123997433323435380875696825956994915622775286438841120271251326411453136844770464782636968181359507273707371759606292928467606454246610043647875063392582500452979344986610219080835345885542546903431287260595012674996700444150378365691659376922989656954276789362411212953495582658460126194624179190749872498112767612893657593857807348372222809428116840417932358172609544704714135183196959026344331773077395569747383003441420515256159604481368681908646846200969664316490402407003780299793635355839623853878659917241412818203084685060656476022086653847829694358724423201033590229065404211625256844061720447768)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [93542171267071764940265564316819067135648785258038,269623073887671523579156026,3666974023220148823592967162370620049721978097004271021720417637520956,170152218339282263106505360705793578563,51427608367135938455213948160494656791558629318446011701286512,46773092929300752364591520124073571842738488628883,7258665179007869485083522176086747675416323770293462259459,766297467019851898390655502883381797975272234464630665,766297467019851906368376554038895565499944757145950090,539776920153853361553313072794592058986231837004837414922786985867,766297467019851898392359423379839703227029693106280332,93542171267071765914108466069201118835442475259789,93542171267071765265031714446911862925894320707470,766297467019851898392359423390721068783370065652930447,766297467019851898391710346658441592641294584293152656,766297467019851898392359423393138920422599324002342801,766297467019851898391710366465482221207378982679140242,11418722078499971306184761269142952531206526867,766297467019851898390655502883381797975219453611464596,766297467019851898390655502883381797975237047945058197,766297467019851898390655502883381797975272232317147030,766297467019851898390655502883381797975237045797509015,4961051463243477634412092239487550888553070186211329568880891086264216,59462985146432466821804213666502636958219745383851245743396761,7258665179007869485091499572371753059091052637177713842075,10004897188239542319261681752670517427749473860396099753884,290413120176973915522846183372610198373490745138967251419350550676076975773597,93542171267071765914108466069201118835442475259806,1212321460239011188239804613212510606890552337499477919,6277508849826626751616249879620667316086253112771945387936,93542171267071765914108466069201118835442475259809,3451096987528259860723593871532630212490524180637897792025929462634402,766297467019851906368051817607790224546233218878953423,28271386523477009336332967712143436867734010895076924263706654765606295515,6277508849826626751618244289610953738189571183222268385261,51426333330847034161911792193200178748710224008335198685779965,170158708740074457426189023017123469311]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1560330567449263737932621225118392949839973956898735826439656723544806478785922126689225271726460985871272511670360139072095039164352311734342780226112683882547150098070233056414816527362729836958799388511262978694840931118679844112574177552002817970533261329312715950937135646845167093336022181622049667765738521364915475682656209643416738991717781920816800997350390625340773848505708620506780103947181551701349215982597545329099767815769034605440714486956869720787235328067474358801181790795319806477859626318357494828982480963687868529648774888554618952366080423734675336209553363750730221898807039244584062370400644503371895719561754612396548536064999957108736578342091870156967561438176774561477676353023874401831375598797282413680598650314355230954076050407200855261734782229273853279406013294425978191861833801763846174290214066888710485016651904005784121411001062236847647742122201540390366726525527190178819134230465374257847999198397386697131208239165715823414822383924862113129900736706901173978199838056385984460757735827304939561000972100306622443803587821765143152076452813516148744332638204457832845753386685295974776139080269826818623386619726302219204030395539958818417183694701977460169080691156511725391153812164079165287394048002401457796788520184516543333902750128216635520581379196853738880769510708336238013033365937798515606069060565516056218194389237920868265505179857723038698614804579149061840342786630029956650852262674022862579063267345888046840232865063398582219356999795721652535056275714384731234121441385080260994914968138148462659509808258458740250130321344414726021008520943026396900394390000587292801899144064301810286382009325451456015190387349279247482681770392784406669735930809944269683295189115996132963671638551968469471812310972848897640938948607289396416746350616656295520744082954734915871762184168072177972021804153676057325821343115916259313008142373647091926322338159615943424503688028148985645272866610887237229664500994387658880253005275267231280699308764469490878306903093487334192876572038444554251153805562525019655951049416034332043847032263558900982824517596279066132346334416790402857151883887725196720901965124705429970625315637901770441834791537151185933093613501827543496996006050454592797557451340946757828291117156093231540037707512576645345561714901386937262929824348483615507591731117760303145177388090312000921794688777661591994689540871355754214117144546911040872105120979656115379503588072312069423479370493576652071235966030608728277922304312215311879906511732955187427950268333076728408673303221551593115659788453391426399314918619690154573576609836163786337712354936421810406084987498010069852167263362378807251040800464019558327934499034425591329215309401916505117116404385457706747668625104003714297630645167426411433120873566042373316108611314009859892990549534588314954355532125659347242148699470152544384181442314803735720889322386950411081839429805302030105591074461026608823285065319538353772599412529304)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [93542171267071764940295283341570909214356053711003,766297467019851905703437997978697945189089274212800670,93542171267071764940265564316819067135655496407202,2535562352047345801003602499747,1200348838825996431533880027062898816393530935959935198,6277652534437811413774357750221295922433132822100736399662,93542171267071765832939183349158634796417356159327,6277748315409115531828004254434952654512123060031159294306,766297467019851898392278164987197792258719961987176804,175077693469650845057122902511527965594972352232136636304268310220709571927182381156686187,766297467109076669885955205763776147318835058865625506,705976097262137325264096965491411330629252948940604824678751295933,10495295761316626753936351097428200671219100796345230055870,21371373754784251729879861153068288560693455007667156747941577774103580510464720525795,21371255178255571816002891674773374724839630052079680766209365298466703081278827944422,1434236465875603562442862165286181142561264845732657761626575259282326584743212105050695981567]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1719171779005232188238668805395778765323912131434930024887056784856391696321133463854341847181713333183221142294978517367013491401735856547846111152027936170585684499664524685839119434348991316080813119861425504140051229621309713523414627783710685589425338734495439094003774147053808630155959795582044456133913594202979421587125108479440243797310860246953298755097995693240942414662462654072613416751097847344484309945002430412498791692313945667213760830116451412440527794261685110022254214621359911564053081274184378493129232316450218059245833232950925155074359805046688913486264512094039010225797076285032266113916514462230891054488771874504697876618475748969372071347214098789048987253571084899886053116996273125193411647350582261560844962440414853929720181071595879695461892835589388946206142056710170163542820029297118513741338801563943733552113862346157758064702741237822064206402153984229965702130263698484770710613278070947453863664395704670568421967504643552882108595059838170976922930347584414024195186005341017122391716358027914455098749579762017040215450871426088697735181825699954774816987824297082956752723650365717242521498849927820539427893540094432839424945092672211700855664110175714826695236849500034633019378505891650383863488538600285047466680987693366219331925066026263975379368264531773984374033548830909500575261781158369116265866582838287345158810583844622867745962529751669697831975934362934502180326317872440454690973089229122552998603558194072321495990914621649208892444190761172017736679552920000359912410407645650639402715761813632428538107921833507913542069319000699952102084247213339875328038597858843440103353929499695166102685981212907785414371715332866751984395749960295762889261978045211880876311569628755074773016549015007041653976111336477870685169131133778944596841588310956359542285446974877504004864256066941368711984018212787224595839295689850368601060259337195411542247650589507886832157825334055462559235776444595017814377355394097217909707318039614617921563369057170238536546153015961984245084010915891101822146360496412852057197072281460016936580211517703516367596894979467317664761452206553929359759496758092643409449000594073826471360379817087469767266572708172403763167301816868291394150275036649890326145420979605253085809148738703240791084836570941471711252854825202836428477011307113241524829768698844081516956144809886815987099066878470795578601980185515729438639641885417182165154659811651530737764040213648838040647394100539794405386386618218876309482919102809143734240440352197018472023818867146508705844674988651456283846652441462299147248019124615991955706678666858770360347720144917819425644127109052945029082868283837768463275478098844901268628345337457894079105355675099333733258659474384805007076049103361674008448623293404360678244081438632293971425292557166865953672456)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [11418722078499971306184761269142952531207150339,24989008237524215982892268939565829,20771386279218524091943038210693894,11418722078499971306184761269142956929791482633,2535569605602479661563717245706,526612883695283713215939378737366419769132805396382413066198768397,766297467019851906368051787888766210663993858371935080,2535569605601975218819543489386,309502720425209618135276399,2535569600289312921180797688688,93542171267071765832939183349158634796417356290962,3774813826159293332017322540375631800170686875115273081579776271211411,9931337402277979654060480527449914447305884670919812373403,766297467019851898392278164987197939832672551664147373,551996445678512,7552904322854120145898296043578289796155206259229801995185,7552904322854120145888324805299607038671121686149418605490,7258665179007869485083522176086747675416323770293462260659,421293764599963863629810856429358075061168535218249486476710173620,51426627713673664541678667431101885040241151745706535706876853,6277631573580882799060734260510596810021358918864717142966,6277748315409115531828005146910516996306609025999649299383,212791016039280718981389240,212791016039276320934878137,62275126723885699804002647328099671516260378081793027812842426,7552904322854120145898296043578289796155278321222691740603,421286732186094792727430155646306518711829851589039770892436921276,20770930624191761447164216326249405,231599198400323660483239662517316536599198465866729973138287601285365305400254,46935326255163562881672595831139770234865679604315231054291869481063177151,447628664943865823192500879757337700973819173337709099862527990723,447628664943865823192500879757337700973819173337709099862528056261,487120774319574768204354058944780582267577772116419023622896769991,487120774319574768204354058944780582267578981337476615423971711945,93542171267071764940265564317557026974995546430413,93542171267071764940473546707228003973941527894993,93542171267071764940265564316819067135646905981906,93542171267071764940265564316819103168851636149203,484794307758040260739816404,8631781183623705902172602816383458107261674619603888298967,8631781183623884329924890534816872974825992758955364506586,8631781183623884329924890534816875392677631988213713918939,766297467019851906368051837414830853112317617265073117,64283799279210899328576854890151222798712239627257201911421918,64283799279209437648430099943526174290642218621919935558343647,64283799279210899328576854890151222798712534847222174862466016,447628664943865823192500874312819830288327404419466677456105692129,7847143466700549234445416856707912939295963726467282164706,3666974023220148823592967162370620049316310097890609047159276470590436,421276487661811522638730621334470245926127364179528035980303293414,59462985146432466821869564496869401060073903203775231216081896,51425352509753810111549415186375962237729196306236298893155306,421276487661811518253110535950278107326456747974221919514872306667,3451096987729127116251582214432084426992366695078525021431101569588205,28271386516894187172120425015460491767796593124947064824167684961076665326,231599198400323660483533943575569671602337839006552819777915383617895370611695,2608860931838316396729989387266754591390078548075480067428308258147327146631388145,539776920153853361553313072800574801941557992030896797901753998326,539776920153868328792294618759925173985356036443932373360045251580,30039851198219459162873593570897487436385576487240734400207622399557032959]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 145264754738373224422173642201106569272080042291767436938224442474983859735358127038985993196320127951056044784690502128648312467085152695063209243661337719997772319642562058675970218323614581274161577494804762972401052685630428846626650015770462085963989594750178247274871926944558741870357508905043251195044421310082051958875681021216845610706683881440047072972636628610756984804778573839526533940744111308467463960816560996705230190910505800963865996800675793302614027889249566920832637371399510182600078554754856185269125754641852028955817554510957752912064415267903669840259102819346274344778880144238153668296919188296338617712453235607476467877640864397153250588981549516361537898647400132934897713685497153326617810594182094080426509180934128758067659335580100789879295331793556924913041320696646371894972237563211358674028222336153073312344733772913664370232044969896579334288692043270002905764697831456008293220922570535271685482030873516584241392549690753055310767126764437457034559941042056160293559619189268443742673414108403391786264905813597080001384045120080971484327535020048918161820669451074093562152981966318387311951229688478304291820848847091145944324879043916777603503514018209968005585843248868688225477100887678734022899821652448074800737647466088467177640779331104466430671300808923600857507201771719633436562945438620630403140850389308270862148065915312636157952986116534278540643563862390007880256683608120670066262181952469312022865668375560282109992488417525549891902916136819142435703262568778609024004937550028526320704419960381541262524805146369524699013237698790301942067361607887803697700628304351006618281792603862693754718450042145628489478980022247333063227516429358303498951958946372466501217893154173481399380147423399267485225469720993210336591206187849375568351115449297549124617066148680093105973466655909646324190914718437558786719550686573456311997861381341106413923252867417501827832965054476581056755033972893459993102426542735866684505151544842419405942207060977444534266413470450439567090148819162635670900336711285684889916355990937033157983645979346592784388420952865089654617213688017359220429285106536217125842675336072519859102205613853106868070407094713358507671067510564498752329932214039816728685586922812515481411461351037324036702702529743245345555598909660251117591787558794128978276701467709474258789937017666493486859513438781886118918543589014372667683974848953340816958938010674095474387262788427137439108859275867428807878398156961523068705973283013130750951855971886453518536211656419434253008618285637868036392845290934846304327092459658363586400441620648377502561333278689112968834917905565547002079899544580058768278187171602207994073439556584085602210845756886881720115705673130404610162466579287539251057335437289516269634830038738089419350844818316697414476792140252503936825547246057090586618273490729365716441793733295418939693926297294422998476046094024481989046675618604694617701154616480475714308969004516758137309407469938122568495981447296676769784562212387350727766127078346872939144)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [93542171267071764940265564317557026974995546692707,2535494642756101882487856061540,309508623815698365261700332,56249109057914486270720297457756283068091355416801666633325806,421292557925019438585733263350800034539813312012989208407055490295,6277580689939788261573237888642959114928402203114700594499,766315006645240651095502546087362901622740856048246129,34015796490367124300979606957752057072209001011964842353388582758276586872,93543286369668565917945122268639453021824754179526,4421852546170908687089331036295810010047964330333582893917252445593063,7552904322854120145888324805299607039261453531902213283305,766297467019851898390655502883381797975289830945906174,253323466916685178540664142784729196106407666772260026543203883975452767051263]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 44861177454061398275810856386619834402032029392741638878201760960756068169916713532521909172716331410420635380336548142865110621747092902969448100472379156590398961896376038866413567423647526997681752789113067280395058409247238152895182475998673418283202862836429969509352454757005175309616117768765225944345324442440478749623551142518723458496572382343842476516283836965529055298243356823089262281061085761187090286089004379108668827337285243449687682417599203341058103271525607255223001956304285446617566617520283585856665245627878619836788276931822685533650420884953563050540013570150701328234603284764306735320556271819202937508292058898549580962496655887553247000929668761671862712634707257423220348054300803655444956544507807499089707804973851692514922296737247221633093065851617739762456903280197411494060468193340200661346861261494885400979680583392480536398790410220650466076695360409192362916167861008900619480278642654073829182970143282891862354109078776062583311510804603138471338966833442356962738902979502940252269920986531761085375723651835778336626986969479519710722186468601795682890783393097813392062771237585197116862886375540607936309919107587874452174435204258596247393925361848462483550235654539459465728794831790712128554651717239555371619141171242662410484077696184619495091839012503926658256761416901780459139032189805061868023707772605464526135420297107885777315901209520253917933751060362017640707755847452118963457451907264130215089212194595553893492563217566861421393727293854541144297731835898878957751179945173351721214502411199415019791533729354692205212566916266149393179189748497153778572069476861602337614442407289734863380696648296839585320359353772548476785947004573285678417129600063204072519764019302057537804875987087293034298508675114303203644110372288729071169263398059837739481001832803474416671604097972048257818270333196557404883725445021150412646636701127224188302228391825848427608701594214931296589670225082096765369358115097765775674670318229405836778910018592819271557761616201020810322662679620933543662949673084846493382017938119489589035365455348263429851041797464203486238813040855990030596496107210313418924646715515503163056539029143169655462263394949631798155649584340076922932950742517825498975129828739507740814190558381762586381265942724844895639865208963707561846752090282579489496871924444335322190200028645992535164229276481819496316863167658226747085641502032118454564734179528939755290526337189037804415908712091444532867064926903371588800923230320528771888785177899589794201220234338681853066175907675080222517375926078090476028536514922949928721078749592888524791379824655164516388098697990232164700378271089911874015472603537293499047494053310448661808085039418943949073894422907245860900260841833517283865442803335064336898430063040940183125661206088)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1212321460239011188239804751885975884680894124868165260,11418722078499971306184761269142952531207708348,11418722078499971306184761269215021120899178173,11418722078499971306184761269142952531207446206,379972832661141985692755168146751337762989459628713665681584229499422919679847,56449976313446860055163036737772947361285202723927928848572270,93542171267071764940473546707228003973941528387483,421293762883371309606700591575050489158265674592955534082908774301,51426578530131745648573055149136698666255068689921243706056607,16514582922359962784370945460470190642927941735816991189883519957492988260907496660898,51427706611495292394372058288941293975179339284200765454475172,6277850109002304101452406143037027904203322023334995320744,28272505463297232893087543901095124741562374346764005325853630139878367162,421298183630494834904444065405827246314147195311679025030334668744,3451274721306012120009441390217050549171744050536829695165117222117347,1897358342810149918701293086009682938384402888565384888841304568033206978057625599]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 57355436971106813700971147721230547507934945642097531684992736713713968722487867784303740168994163117988509230217401309221590061268463367143289216445628019101728290807614854817977765495628927306088927644428766466693268393831930445207116731704360569027351079737283496440866641127392625522081941091566470758464148460342604882936991601455514394056445560402230674219874160295022938349212996437888918087958487246228120745502338560104617244777517578538861877777677239356170862831365923714292711158706675931060479148460316454033690021807019173412883765525696611396670632643821761758969139700926403204068565793994364714243055218075472320622878041638230524528690884025516124335703526439837986991144364071513280177101930258108033443827137844817132583179899722833657167094715548558361747562237095358049124714478619803024870804781669762043354584075072262556807585376582655077834839242537359014411368085961152675074462390730964627260096798425986208616618877856630243003766817358211049037707243229520521635921310661938315269305376419551436604287494965118641141956194034704097286188800433754747213086190048448014874710294487683189460946709604984496546236455807201744598740704281279048676924628393234995317879022067113333767772784616770338243473481839812172309255160008422731777550650556129994993393062624000383344337150731250670257479900840489950258407012705658068116394044684255464943279440821959774191371680693572272289029978126308286997990424824867829658222228585532779421876703997781921088402835427676402971458377889132168599125621538659743326939325686244186359731455331642574681464373869667242997324302588654747819825735888641742114946090101387314620463039640741018433137372817376030240223382451836384032516978244909094043609403403113112237993620816001703489082388715383600709256049512163082012928609153458127983686587956290209833053098743376266789823909222303754766856084487206780111104169953635149065131510033867578339987163899717661580460277436721747230291107688336695117374955413188190996313597279140920106105187292437272473188414361295341397882059958443742802407741185171555679216769773037684685536980978740755103853110692767340221675623397576008424464537294132078780244727551717865215111984069873104988277674988484181659600865339383025680259234047788917842817614052363674082168816202844361424926868298145264439157424203305568747194453044488332448596514217318759023050877882153667217744010846311678554661838710735586096596899863261582369009282549608763572962209883705028802883782590875482977959924537001524472166432053161361777042610559316941433242234884328324613909380697218720577866244559073198026125337357904231273781161457167336894835266013132290793830346773613334460273795685851668320492574589434904395895219774027312128522089729765579902094639494711695624379173873379227519188579701479243771212985076070467375441760134005674483568440249)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [43388885862758893478258,93542171267071765914068821763765316492206362091990,254228092290312604453250044608414212197838346523576125966308492906867605135834,766297467019851905703437988075177630906047075019416029,1140867474610389683549109242428129194881600145181013991619611413248263012075857218848224993787,691163339427404317431927049506398330848099182186926318236183585279]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 72402952331876994866059910611862284306361937609099705809531008289376662672975087841767400706032760990377975037263101561726775117702740230232541148035726096931057641904741093305791467228649111317275865554007345756132799703149183079073886609460143828593917054881337932497063032844581145937018748130447500212830165311057805043118471003503089166031559141006774557649120372255049128086314893422528572387799068302259206586313993929551663302274863467410391182769251477493815879918851313178433620469489637984819412791838471405458159391014489428851988692786604540640814336652531597848345520078957392311125709894073963515716384608752885835376042078629348018247165187287100163403101873806827399790638626070991782149569851547030843524731640184722375980018909033560460470004087207512566147038938043886453722636067204334465942494915032167294052225775681477118871674001999560330842538776866230725623614997395689782416215460782427343886981860072271136864066120846777162292019981975732223343959261647932567642469831747616116061418051586956590964786117060010883198140968212727747169699777828357093038525221196286665983909254936306907851505734909380873019934364226936735128557455868903294997098856838858506644508493708291087156546932704611993066792299136689638791464158310880389078454199064292430588483459557536120220694960260662648451607268493667238241669212500261552148212721870659947726601265998048835560633523782296031894747061857745084364567307674227113464807039059241238481799398630846732254969727908254563982664657648127749425329783998736535188128976154955607976956577330876686521332421963490432255305712559760340852658529362009696067819426746224653857308029923968541210472817777562280271367942743409453863688798652842014628486417763369145070474113281258363885872043633532320794857580248279027911774432420882299249654512549717626396676018419775105911659683113686368833181516636710793229104713669235050146223079360190744784353763267333571792705785129530751864717757909123949460558353945842616914458268512372421053240727602751743872345599578682617021859621903382143233460754201309674453230179638300967928964512728270478935080612599936625757979035082235811399436556820067695556908859367170454126330089279159113738832194416940830836047940856355127203827765297976433616808569329367103753999869573935806337283945571917473750644331744880098589444465521049133568358317424171192309737816874567076019070130378334616817484983670847838632404293976403803824729389509832235148909874840357618041678161998788435326678712747886358842349482336078875731738104652116242545932853933947167154084044965975690217382870742031241246521204132661882699285638298807565259853349649460291513200219493265422193950171377525193046428480570175255478226212728111375312572495792632682265096669807869846271299770159780327571398145206787957163101911903073650965240)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [1393886972473141028587006990862176822682282]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 171 s41 25088 (Replay.Compact.unpack 171 25088 5949423903164364973225160635453904306108919839068275516504919684989484310946999667062252905384301896184184735749335829426700588738470355192023257022607202454238474575866394979175259263350596982161523911715679754816109135769223896566498582385080030831891312842973771298223761711220132795825132061459053835145760362441365838559539547788175491350190775999973619038138984601197940096991541501773187490376291751372722965459320650608602123041865439836896744339165193553319447051466394040242871383294820652249824617426112177425514462000673093922785130020074635332763025802662272670658915619900535688895850409893033196645423527620883084344997704893096790571182012543207460488441854051498126498589029934423039208406182748167651947439405031975261520774896840358544352646681063596066389462808066007387829140921364582946660770630904467499267580696929439937179798274301021861930999938499166326215040827717957360880135147316228860200801553700996053193631164543198559295602104)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert001256.Roots f) : Sat f 115792089237316195423570985008687907940404867475864455532526664527237873664000 := by
  have h := step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))) 25258
  rw [show get s42 25258 = 115792089237316195423570985008687907940404867475864455532526664527237873664000 by decide +kernel] at h
  exact h
end Packed001256
open Q7.Orbit001256
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed001256.last (assign z) (Cert001256.linkRoots (h.model cut))
  have bit0 : assign z 34 = true := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 38 = false := by
    have eq : assign z 38 = true ↔ Seen z 37 0 := cell (x:=37) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 68 = false := by
    have eq : assign z 68 = true ↔ Seen z 3 1 := cell (x:=3) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195423570985008687907940404867475864455532526664527237873664000 : Nat).testBit i → i=53 ∨ i=55 ∨ i=60 ∨ i=69 ∨ i=76 ∨ i=101 ∨ i=120 ∨ i=124 ∨ i=136 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195423570985008687907940404867475864455532526664527237873664000 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195423570985008687907940404867475864455532526664527237873664000 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195423570985008687907940404867475864455532526664527237873664000 : Nat).testBit i.val → i.val=53 ∨ i.val=55 ∨ i.val=60 ∨ i.val=69 ∨ i.val=76 ∨ i.val=101 ∨ i.val=120 ∨ i.val=124 ∨ i.val=136 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
