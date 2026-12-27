import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit000356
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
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
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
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
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
end Cert000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s700467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15101321425) (lf 57349) (lf 57349)) (node (lf 84628054144109948558278664) (lf 3293455) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 97318524493969) (lf 129206375243915)) (node (node (lf 40133852209157) (lf 7449960491) (lf 40133852209157) (lf 40133852209157)) (node (lf 53328528777241) (lf 3309875) (lf 53328528777241) (lf 53328528777241)) (lf 12819292311) (lf 8781650092566125297806)) (node (node (lf 42333143932933) (lf 9372026984762097385646) (lf 42333143932933) (lf 42333143932933)) (node (lf 57728185999397) (lf 3211609) (lf 57728185999397) (lf 57728185999397)) (lf 68723570810925) (lf 102762974726248130400518164)) (node (node (lf 82209907429028706310520840) (lf 68727731888189) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 97318390243469) (lf 3219847) (lf 97318390243469) (lf 97318390243469)) (lf 125907840311429) (lf 8255168603))) (node (node (node (lf 2483200005) (lf 7047258181) (lf 2483200005) (lf 2483200005)) (node (lf 1269787) (lf 3375385) (lf 1269787) (lf 1269787)) (lf 8855301943827497320616) (lf 100344827939109294114897932)) (node (node (lf 92919001325701) (lf 68726792478765) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528894341157) (lf 3375425) (lf 55528894341157) (lf 55528894341157)) (lf 106115288719529) (lf 62128917192781)) (node (node (lf 95118293082253) (lf 68727329300533) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716705222793) (lf 3440993) (lf 101716705222793) (lf 101716705222793)) (lf 106115691372719) (lf 6376054855)) (node (node (lf 1220629) (lf 14093884496544902529086) (lf 1220629) (lf 1220629)) (node (lf 91276186993368266130636814) (lf 3539327) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 127008023060679) (lf 53332555702301))) (node (node (node (lf 1006706695) (lf 7047274567) (lf 1006706695) (lf 1006706695)) (node (lf 51131384569877) (lf 3293473) (lf 51131384569877) (lf 51131384569877)) (lf 3825639445) (lf 61029271330891)) (node (node (lf 1812062219) (lf 69826572574823) (lf 1812062219) (lf 1812062219)) (node (lf 1026919682631049348) (lf 3342663) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 7084382990303170461848) (lf 132505178595473)) (node (node (lf 25839664226311) (lf 1684411688424226870) (lf 25839664226311) (lf 25839664226311)) (node (lf 10994736881380318601226) (lf 3260777) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 35738356228145) (lf 16577650839)) (node (node (lf 117110136316053) (lf 2072801) (lf 117110136316053) (lf 117110136316053)) (lf 7010555477762724118670) (lf 57730333745161) (lf 1135030266232471708))) (node (node (node (lf 11208351879) (lf 62129454243913) (lf 11208351879) (lf 11208351879)) (node (lf 10403111055) (lf 3326251) (lf 10403111055) (lf 10403111055)) (lf 1499191) (lf 131405666967751)) (node (node (lf 13624500363) (lf 140203907735783) (lf 13624500363) (lf 13624500363)) (node (lf 100616656707719) (lf 3539277) (lf 100616656707719) (lf 100616656707719)) (lf 16845856939) (lf 712789)) (node (node (lf 113811198713999) (lf 68727732002875) (lf 113811198713999) (lf 113811198713999)) (node (lf 59926403964965) (lf 3506545) (lf 59926403964965) (lf 59926403964965)) (lf 55530505183301) (lf 119311441666201)) (node (node (lf 118207768879239) (lf 3326211) (lf 118207768879239) (lf 118207768879239)) (lf 62125695688721) (lf 972888033719779464) (lf 14967038159)))) (node (node (node (node (lf 1106053) (lf 1013431976714764496) (lf 1106053) (lf 1106053)) (node (lf 84122774184073) (lf 3440913) (lf 84122774184073) (lf 84122774184073)) (lf 132503030849681) (lf 128656686538890)) (node (node (lf 40134926016521) (lf 109412288176133265261412394) (lf 40134926016521) (lf 40134926016521)) (node (lf 35736342700049) (lf 3211577) (lf 35736342700049) (lf 35736342700049)) (lf 16577388695) (lf 44535523156041)) (node (node (lf 81000834017446539126980612) (lf 13577312605488510992464) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 89462576903014139050622984) (lf 3391835) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 95509714816837451367415836) (lf 14564368533)) (node (node (lf 97316511015053) (lf 14020088513050675216444) (lf 97316511015053) (lf 97316511015053)) (node (lf 96768634470540) (lf 3342715) (lf 96768634470540) (lf 96768634470540)) (lf 47834058006599) (lf 8255135771))) (node (node (node (lf 9463472261) (lf 7315693605) (lf 9463472261) (lf 9463472261)) (node (lf 1270064576834265098) (lf 3522841) (lf 1270064576834265098) (lf 1270064576834265098)) (lf 8855301943827363070096) (lf 112713566560397)) (node (node (lf 110511187435657) (lf 62129722662957) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517413531813) (lf 3506497) (lf 99517413531813) (lf 99517413531813)) (lf 12416639145) (lf 53331750363153)) (node (node (lf 112710479093893) (lf 16980549861) (lf 112710479093893) (lf 112710479093893)) (node (lf 828755251310133384) (lf 3539297) (lf 828755251310133384) (lf 828755251310133384)) (lf 12819325103) (lf 5839052823)) (node (node (lf 29138736029701) (lf 17114816735) (lf 29138736029701) (lf 29138736029701)) (node (lf 91277957943850287122137102) (lf 1376296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 118211393151111) (lf 68725718491165))) (node (node (node (lf 1543626759) (lf 7449927719) (lf 1543626759) (lf 1543626759)) (node (lf 85837127663781805736280084) (lf 3309861) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7852236853) (lf 52232104501263)) (node (node (lf 5033385995) (lf 69826572574767) (lf 5033385995) (lf 5033385995)) (node (lf 56628003282983) (lf 3490121) (lf 56628003282983) (lf 56628003282983)) (lf 8254890043) (lf 123709085556881)) (node (node (lf 43433863536647) (lf 16577650871) (lf 43433863536647) (lf 43433863536647)) (node (lf 102815948431499) (lf 3457387) (lf 102815948431499) (lf 102815948431499)) (lf 96716463925156082222497824) (lf 53332287348761)) (node (node (lf 954862087250813060) (lf 1974465) (lf 954862087250813060) (lf 954862087250813060)) (lf 8781505959783715618958) (lf 99135754527523827993837576) (lf 69825498701915))) (node (node (node (lf 13356032135) (lf 62129454227497) (lf 13356032135) (lf 13356032135)) (node (lf 14966841499) (lf 3457325) (lf 14966841499) (lf 14966841499)) (lf 7986421815) (lf 122609439695047)) (node (node (lf 24740152582155) (lf 140203907735727) (lf 24740152582155) (lf 24740152582155)) (node (lf 127005338427527) (lf 3490127) (lf 127005338427527) (lf 127005338427527)) (lf 35738222026781) (lf 1761493)) (node (node (lf 11745222791) (lf 13946306040904549089338) (lf 11745222791) (lf 11745222791)) (node (lf 33538124849165) (lf 3228021) (lf 33538124849165) (lf 33538124849165)) (lf 55530236715013) (lf 119311307448473)) (node (node (lf 14429905047) (lf 3482023) (lf 14429905047) (lf 14429905047)) (lf 35737416605713) (lf 50033081294923) (lf 1843297)))) (node (node (node (node (lf 1089541) (lf 194620672491620) (lf 1089541) (lf 1089541)) (node (lf 101715094446217) (lf 3178773) (lf 101715094446217) (lf 101715094446217)) (lf 106114751766673) (lf 51132458688525)) (node (node (lf 92918464454791) (lf 16846250187) (lf 92918464454791) (lf 92918464454791)) (node (lf 10625756950164750401552) (lf 3391803) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 35737953558553) (lf 53331750412361)) (node (node (lf 95117487743115) (lf 13577312605488242360368) (lf 95117487743115) (lf 95117487743115)) (node (lf 89464347826477860678582280) (lf 3211615) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356211759) (lf 16443416773)) (node (node (lf 114908697043081) (lf 139105000128732) (lf 114908697043081) (lf 114908697043081)) (node (lf 25841409253391) (lf 3473789) (lf 25841409253391) (lf 25841409253391)) (lf 47833655336967) (lf 68725987057755))) (node (node (node (lf 10000375941) (lf 107598678076773038304034852) (lf 10000375941) (lf 10000375941)) (node (lf 12550627467) (lf 3277083) (lf 12550627467) (lf 12550627467)) (lf 168229171806260) (lf 990906280989769924)) (node (node (lf 7379382255801213173892) (lf 68726792429645) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229469349) (lf 3227973) (lf 125906229469349) (lf 125906229469349)) (lf 12953526453) (lf 114912858317001)) (node (node (lf 7526974222789667537028) (lf 16443547829) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 32438747504683) (lf 3260771) (lf 32438747504683) (lf 32438747504683)) (lf 140200551833775) (lf 14564384967)) (node (node (lf 46732801187861) (lf 9408965512754617893054) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458762415) (lf 1638472) (lf 131404458762415) (lf 131404458762415)) (lf 1646665) (lf 139103322218701))) (node (node (node (lf 4764917767) (lf 108203214782563847118569510) (lf 4764917767) (lf 4764917767)) (node (lf 86322065875085) (lf 3309863) (lf 86322065875085) (lf 86322065875085)) (lf 93091568025198314593222676) (lf 100949364581849158054887438)) (node (node (lf 10403029131) (lf 61030076637231) (lf 10403029131) (lf 10403029131)) (node (lf 30239724199943) (lf 3244363) (lf 30239724199943) (lf 30239724199943)) (lf 3959775259) (lf 132505178546321)) (node (node (lf 9731956875) (lf 2007225) (lf 9731956875) (lf 9731956875)) (node (lf 129205167055019) (lf 3244399) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238511067168) (lf 48933972287513)) (node (node (lf 47830433718279) (lf 3162371) (lf 47830433718279) (lf 47830433718279)) (lf 35737416622125) (lf 110514274869385) (lf 69825364451407))) (node (node (node (lf 22541129293831) (lf 13282128667113555558440) (lf 22541129293831) (lf 22541129293831)) (node (lf 104463940632718) (lf 3408175) (lf 104463940632718) (lf 104463940632718)) (lf 3691307031) (lf 122609439694991)) (node (node (lf 42334217674763) (lf 131407411798191) (lf 42334217674763) (lf 42334217674763)) (node (lf 1035927981531652230) (lf 3195219) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 68723570860061) (lf 5973385285)) (node (node (lf 7600842263877932630150) (lf 139654890217658) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 90673421238059478307651620) (lf 3162487) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111747322053) (lf 15101272217)) (node (node (lf 31337759285257) (lf 3383707) (lf 31337759285257) (lf 31337759285257)) (lf 62126769446953) (lf 58829040082955) (lf 12986944728738600517712)))) (node (node (node (node (lf 4630585349) (lf 15705358564) (lf 4630585349) (lf 4630585349)) (node (lf 972861642219094152) (lf 3211543) (lf 972861642219094152) (lf 972861642219094152)) (lf 132504104607913) (lf 100344237589254090412032012)) (node (node (lf 110512261111943) (lf 68727060930667) (lf 110512261111943) (lf 110512261111943)) (node (lf 55528357437477) (lf 3211583) (lf 55528357437477) (lf 55528357437477)) (lf 31339638497305) (lf 62127843434513)) (node (node (lf 112711552835723) (lf 16174948529) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318121824393) (lf 3318163) (lf 97318121824393) (lf 97318121824393)) (lf 69823216672815) (lf 1761367)) (node (node (lf 7674638247921714299016) (lf 69827243663423) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34637770711055) (lf 3383707) (lf 34637770711055) (lf 34637770711055)) (lf 12027736550504854511622) (lf 53332555767885))) (node (node (node (lf 13221666949) (lf 134155788124324) (lf 13221666949) (lf 13221666949)) (node (lf 51129237069837) (lf 3473693) (lf 51129237069837) (lf 51129237069837)) (lf 12483739828) (lf 990904631520952460)) (node (node (lf 1006739467) (lf 1957999) (lf 1006739467) (lf 1006739467)) (node (lf 125905692565637) (lf 3162439) (lf 125905692565637) (lf 125905692565637)) (lf 106115288604825) (lf 123709085573321)) (node (node (lf 7527046286980976582788) (lf 2023543) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 58827831877675) (lf 3424613) (lf 58827831877675) (lf 58827831877675)) (lf 1581121) (lf 16577716439)) (node (node (lf 99516339658901) (lf 2089185) (lf 99516339658901) (lf 99516339658901)) (node (lf 131404458746027) (lf 1966192) (lf 131404458746027) (lf 131404458746027)) (lf 48933166964745) (lf 121510330736797))) (node (node (node (lf 10134560903) (lf 16577781959) (lf 10134560903) (lf 10134560903)) (node (lf 990878240020267148) (lf 3522857) (lf 990878240020267148) (lf 990878240020267148)) (lf 12148056213) (lf 114912858300615)) (node (node (lf 11476787339) (lf 110621361574202983892762670) (lf 11476787339) (lf 11476787339)) (node (lf 10847144912193109417990) (lf 3375437) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12819325099) (lf 8855378520966094717072)) (node (node (lf 96216999387271) (lf 69827377979499) (lf 96216999387271) (lf 96216999387271)) (node (lf 1053944579064422538) (lf 3408241) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 12953526449) (lf 123709622509769)) (node (node (lf 1252047979033059334) (lf 3260675) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 26941189333009) (lf 119311039013001) (lf 123710025162959))) (node (node (node (lf 13745036271621) (lf 7315742795) (lf 13745036271621) (lf 13745036271621)) (node (lf 122058542596238) (lf 3162419) (lf 122058542596238) (lf 122058542596238)) (lf 12416639143) (lf 131405532684431)) (node (node (lf 24740957921293) (lf 140203773255855) (lf 24740957921293) (lf 24740957921293)) (node (lf 31338833174537) (lf 3342675) (lf 31338833174537) (lf 31338833174537)) (lf 35738221912093) (lf 6241820693)) (node (node (lf 26939175854093) (lf 68727732084829) (lf 26939175854093) (lf 26939175854093)) (node (lf 90673421238059478307602444) (lf 3309943) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 117111478853765) (lf 6241869899)) (node (node (lf 48930482233353) (lf 3326221) (lf 48930482233353) (lf 48930482233353)) (lf 106114751783085) (lf 12175328519691929477130) (lf 12986944728738332016672))))) (node (node (node (node (node (lf 90117) (lf 15101305049) (lf 90117) (lf 90117)) (node (lf 84628054252200188107210772) (lf 3326223) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132503030849705) (lf 129206509461643)) (node (node (lf 40134925950981) (lf 8255266891) (lf 40134925950981) (lf 40134925950981)) (node (lf 35736342732817) (lf 3326259) (lf 35736342732817) (lf 35736342732817)) (lf 16577454263) (lf 8781650092566125265038)) (node (node (lf 42334217674757) (lf 1974385) (lf 42334217674757) (lf 42334217674757)) (node (lf 57727112224777) (lf 3277145) (lf 57727112224777) (lf 57727112224777)) (lf 68723570810909) (lf 14832836821)) (node (node (lf 82209907429036952849072140) (lf 68726792364093) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 792728653582860428) (lf 3244411) (lf 792728653582860428) (lf 792728653582860428)) (lf 1026937276696404100) (lf 6376087579))) (node (node (node (lf 4630683653) (lf 7047258149) (lf 4630683653) (lf 4630683653)) (node (lf 50029725442059) (lf 3408153) (lf 50029725442059) (lf 50029725442059)) (lf 8855234388183685070992) (lf 114912724082885)) (node (node (lf 110511187370117) (lf 59930564993069) (lf 110511187370117) (lf 110511187370117)) (node (lf 55528357404677) (lf 3408193) (lf 55528357404677) (lf 55528357404677)) (lf 106115288719513) (lf 53331750395921)) (node (node (lf 112710479126669) (lf 68727329169461) (lf 112710479126669) (lf 112710479126669)) (node (lf 6789194545579406164104) (lf 3473761) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953575607) (lf 7986733143)) (node (node (lf 15944596496389) (lf 14093884496544902398014) (lf 15944596496389) (lf 15944596496389)) (node (lf 91277957943850287122169894) (lf 1179664) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118210990497927) (lf 68725987057693))) (node (node (node (lf 1543577607) (lf 7047274535) (lf 1543577607) (lf 1543577607)) (node (lf 51131384569869) (lf 3178789) (lf 51131384569869) (lf 51131384569869)) (lf 7852204085) (lf 52232104534031)) (node (node (lf 2885804043) (lf 62129856897103) (lf 2885804043) (lf 2885804043)) (node (lf 1368103) (lf 3408201) (lf 1368103) (lf 1368103)) (lf 1531963) (lf 123709085556937)) (node (node (lf 43431850270727) (lf 17114783927) (lf 43431850270727) (lf 43431850270727)) (node (lf 102816082665643) (lf 3309929) (lf 102816082665643) (lf 102816082665643)) (lf 35738356228129) (lf 9076798002144061472918)) (node (node (lf 117108525670533) (lf 2072769) (lf 117108525670533) (lf 117108525670533)) (lf 8781505959783715651750) (lf 99135754527527676485877828) (lf 1135028616360984732))) (node (node (node (lf 13355835527) (lf 62129454243881) (lf 13355835527) (lf 13355835527)) (node (lf 12819062935) (lf 3375405) (lf 12819062935) (lf 12819062935)) (lf 4228325431) (lf 114912858267791)) (node (node (lf 7453250302387237781643) (lf 132507192058063) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 127005875314855) (lf 3359055) (lf 127005875314855) (lf 127005875314855)) (lf 16845856923) (lf 745557)) (node (node (lf 11745222795) (lf 68727731871803) (lf 11745222795) (lf 11745222795)) (node (lf 59927477723179) (lf 3539313) (lf 59927477723179) (lf 59927477723179)) (lf 42336097181701) (lf 14564384921)) (node (node (lf 118209782161559) (lf 3350935) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605737) (lf 972891882211819656) (lf 17114587351)))) (node (node (node (node (lf 1138821) (lf 843877) (lf 1138821) (lf 1138821)) (node (lf 101715094462613) (lf 3457297) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766697) (lf 1679437)) (node (node (lf 40134926082057) (lf 16846282987) (lf 40134926082057) (lf 40134926082057)) (node (lf 53328528744465) (lf 3277113) (lf 53328528744465) (lf 53328528744465)) (lf 9076653869361651826838) (lf 53331750412365)) (node (node (lf 81000834017453136196747268) (lf 13577312605488510992432) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 89464347826477860678582308) (lf 3178845) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1564735) (lf 14832804037)) (node (node (lf 97316511015049) (lf 14020088513050138345532) (lf 97316511015049) (lf 97316511015049)) (node (lf 95119165653132) (lf 3375485) (lf 95119165653132) (lf 95119165653132)) (lf 56630151028807) (lf 104576584825608357357895706))) (node (node (node (lf 10000343173) (lf 7852564549) (lf 10000343173) (lf 10000343173)) (node (lf 10537361547) (lf 3162395) (lf 10537361547) (lf 10537361547)) (lf 450613) (lf 121509793849485)) (node (node (lf 110512261177481) (lf 68727060930637) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119098552453) (lf 3522881) (lf 95119098552453) (lf 95119098552453)) (lf 12416639129) (lf 62127843385361)) (node (node (lf 112711552835717) (lf 16980549845) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099802173576) (lf 3162467) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200551866543) (lf 7986667543)) (node (node (lf 46732801155093) (lf 17114783967) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015240155303) (lf 1409068) (lf 105015240155303) (lf 105015240155303)) (lf 127007486173319) (lf 105181121517887267174711324))) (node (node (node (lf 2617368583) (lf 7986798663) (lf 2617368583) (lf 2617368583)) (node (lf 85837127663781805736280076) (lf 3326245) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 3557072917) (lf 61029271330831)) (node (node (lf 5033517067) (lf 62129856700463) (lf 5033517067) (lf 5033517067)) (node (lf 30239321546759) (lf 3539273) (lf 30239321546759) (lf 30239321546759)) (lf 4228341803) (lf 132505178579089)) (node (node (lf 9961448974183116652550) (lf 1144050110474928310) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 129205167038635) (lf 3244397) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568176) (lf 48934106505241)) (node (node (lf 954862087519248516) (lf 1843393) (lf 954862087519248516) (lf 954862087519248516)) (lf 8781505959233624260750) (lf 99135754527527676485877768) (lf 53332690001999))) (node (node (node (lf 7305658333200028598407) (lf 57731139051561) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819030159) (lf 3506477) (lf 12819030159) (lf 12819030159)) (lf 4228309031) (lf 131405532717255)) (node (node (lf 42332338626571) (lf 132507191861423) (lf 42332338626571) (lf 42332338626571)) (node (lf 819750800968704134) (lf 3539279) (lf 819750800968704134) (lf 819750800968704134)) (lf 68723839311931) (lf 1753300)) (node (node (lf 13892706439) (lf 139105067163835) (lf 13892706439) (lf 13892706439)) (node (lf 59926403915789) (lf 3277173) (lf 59926403915789) (lf 59926403915789)) (lf 55530505150469) (lf 14564368537)) (node (node (lf 963870386017198214) (lf 3514795) (lf 963870386017198214) (lf 963870386017198214)) (lf 62126769446957) (lf 58829174317131) (lf 53332690051161)))) (node (node (node (node (lf 872488965) (lf 1892581) (lf 872488965) (lf 872488965)) (node (lf 119307280490633) (lf 3277077) (lf 119307280490633) (lf 119307280490633)) (lf 132504104607917) (lf 51132458639373)) (node (node (lf 110510650499207) (lf 16846250155) (lf 110510650499207) (lf 110510650499207)) (node (lf 1351717) (lf 3178813) (lf 1351717) (lf 1351717)) (lf 31339772715033) (lf 62127843434569)) (node (node (lf 112709673787531) (lf 13577312604388730732592) (lf 112709673787531) (lf 112709673787531)) (node (lf 89464347826477860678565896) (lf 3244383) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823350956087) (lf 14295802005)) (node (node (lf 114910844559497) (lf 2089087) (lf 114910844559497) (lf 114910844559497)) (node (lf 34637770743823) (lf 3506557) (lf 34637770743823) (lf 34637770743823)) (lf 56630687948871) (lf 53332555816989))) (node (node (node (lf 11074117765) (lf 16443547845) (lf 11074117765) (lf 11074117765)) (node (lf 102265051635850) (lf 3293467) (lf 102265051635850) (lf 102265051635850)) (lf 1499317) (lf 8117504253868195217548)) (node (node (lf 7379454313395251101828) (lf 68726792429613) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125905424130181) (lf 3260741) (lf 125905424130181) (lf 125905424130181)) (lf 101716973658265) (lf 123709085573325)) (node (node (lf 7527046280383705464964) (lf 16443416757) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 25841543503883) (lf 3309923) (lf 25841543503883) (lf 25841543503883)) (lf 17114325175) (lf 16577667287)) (node (node (lf 10182981059645284720644) (lf 2089213) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015105904807) (lf 1671244) (lf 105015105904807) (lf 105015105904807)) (lf 48933166964805) (lf 123709890863261))) (node (node (node (lf 4765048839) (lf 16577847527) (lf 4765048839) (lf 4765048839)) (node (lf 121506572230805) (lf 3408169) (lf 121506572230805) (lf 121506572230805)) (lf 12416622757) (lf 100949364644900102929465358)) (node (node (lf 11476770955) (lf 69826438291535) (lf 11476770955) (lf 11476770955)) (node (lf 56628003266567) (lf 3260747) (lf 56628003266567) (lf 56628003266567)) (lf 8254873643) (lf 132506252353681)) (node (node (lf 96216999387275) (lf 1777849) (lf 96216999387275) (lf 96216999387275)) (node (lf 129204361715851) (lf 3285391) (lf 129204361715851) (lf 129204361715851)) (lf 11806208974138999439392) (lf 53332287234073)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (lf 26941189365777) (lf 114912455614601) (lf 69825364418639))) (node (node (node (lf 40133315338247) (lf 1925227) (lf 40133315338247) (lf 40133315338247)) (node (lf 122056126677134) (lf 3457327) (lf 122056126677134) (lf 122056126677134)) (lf 7986405415) (lf 131405532717199)) (node (node (lf 15944059559941) (lf 140203773452495) (lf 15944059559941) (lf 15944059559941)) (node (lf 1384489) (lf 3227987) (lf 1384489) (lf 1384489)) (lf 35738221977645) (lf 7852466261)) (node (node (lf 1187857) (lf 138555311341754) (lf 1187857) (lf 1187857)) (node (lf 90673421184014633310388236) (lf 3211639) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 125907840344261) (lf 14564270233)) (node (node (lf 48929945329673) (lf 3178761) (lf 48929945329673) (lf 48929945329673)) (lf 62125695639569) (lf 58829979639883) (lf 106389051217826615441096736)))) (node (node (node (node (lf 1409392645) (lf 1876069) (lf 1409392645) (lf 1409392645)) (node (lf 972878684850667668) (lf 3277079) (lf 972878684850667668) (lf 972878684850667668)) (lf 132503030800529) (lf 100344827885064449117683724)) (node (node (lf 84122371432581) (lf 62129722712141) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528894308389) (lf 3277119) (lf 55528894308389) (lf 55528894308389)) (lf 35737953443865) (lf 53331750395977)) (node (node (lf 86321394720901) (lf 132507124760752) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716168335497) (lf 3342687) (lf 101716168335497) (lf 101716168335497)) (lf 11732696719070832541742) (lf 6376071255)) (node (node (lf 936845489248256140) (lf 69827243532351) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 61027123585063) (lf 3408255) (lf 61027123585063) (lf 61027123585063)) (lf 118211393167559) (lf 68725987057749))) (node (node (node (lf 13221798021) (lf 1892455) (lf 13221798021) (lf 13221798021)) (node (lf 51131384569883) (lf 3490077) (lf 51131384569883) (lf 51131384569883)) (lf 1482805) (lf 990906280989720716)) (node (node (lf 1812045835) (lf 69826572574827) (lf 1812045835) (lf 1812045835)) (node (lf 810742502202318980) (lf 3211591) (lf 810742502202318980) (lf 810742502202318980)) (lf 12953526441) (lf 132505178595529)) (node (node (lf 1171471) (lf 69826975162423) (lf 1171471) (lf 1171471)) (node (lf 58826892337163) (lf 3424615) (lf 58826892337163) (lf 58826892337163)) (lf 35738356260921) (lf 14967038103)) (node (node (lf 117108525703317) (lf 2089153) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403384971407) (lf 2064508) (lf 131403384971407) (lf 131403384971407)) (lf 57730333745221) (lf 139103053717661))) (node (node (node (lf 11208302727) (lf 16577781927) (lf 11208302727) (lf 11208302727)) (node (lf 120956816408724) (lf 3244331) (lf 120956816408724) (lf 120956816408724)) (lf 16443154597) (lf 122609573945547)) (node (node (lf 13624270987) (lf 140203907735787) (lf 13624270987) (lf 13624270987)) (node (lf 100617059377319) (lf 3391821) (lf 100617059377319) (lf 100617059377319)) (lf 12819325083) (lf 8855446076609906966672)) (node (node (lf 113809185431687) (lf 69827377979483) (lf 113809185431687) (lf 113809185431687)) (node (lf 1417261) (lf 3441009) (lf 1417261) (lf 1417261)) (lf 106115624272048) (lf 15101272279)) (node (node (lf 10268893319) (lf 3285391) (lf 10268893319) (lf 10268893319)) (lf 62125695688745) (lf 972891882211819716) (lf 15101321431))) (node (node (node (lf 22541129293829) (lf 7315742763) (lf 22541129293829) (lf 22541129293829)) (node (lf 999903581216882830) (lf 3195187) (lf 999903581216882830) (lf 999903581216882830)) (lf 12416639127) (lf 8781650092566125297862)) (node (node (lf 42333143965709) (lf 9372026984762366017742) (lf 42333143965709) (lf 42333143965709)) (node (lf 57728185999399) (lf 3391829) (lf 57728185999399) (lf 57728185999399)) (lf 68723839311917) (lf 7852433477)) (node (node (lf 26939175854089) (lf 68727732084797) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318390292645) (lf 3342711) (lf 97318390292645) (lf 97318390292645)) (lf 125907571875973) (lf 8255152219)) (node (node (lf 48932092911641) (lf 3211535) (lf 48932092911641) (lf 48932092911641)) (lf 97318524526737) (lf 12175328519692063694858) (lf 12986944727638820388896))))) (node (node (node (node (node (lf 90119) (lf 15101305041) (lf 90119) (lf 90119)) (node (lf 84628054252200188107210760) (lf 3375377) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106114751783057) (lf 128656686547147)) (node (node (lf 22541666230281) (lf 8255266859) (lf 22541666230281) (lf 22541666230281)) (node (lf 53328528777233) (lf 3391797) (lf 53328528777233) (lf 53328528777233)) (lf 12282290327) (lf 8781650092016033906830)) (node (node (lf 42334217805837) (lf 62129856913489) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339370061833) (lf 3342681) (lf 31339370061833) (lf 31339370061833)) (lf 68723570745373) (lf 14564368581)) (node (node (lf 82209907429036952849072136) (lf 14020088513050675347548) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 96768634470564) (lf 3277179) (lf 96768634470564) (lf 96768634470564)) (lf 1026937276964839556) (lf 8255135819))) (node (node (node (lf 4630814725) (lf 7852630117) (lf 4630814725) (lf 4630814725)) (node (lf 50031738724379) (lf 3424537) (lf 50031738724379) (lf 50031738724379)) (lf 8855301943827497320592) (lf 114912724082829)) (node (node (lf 110512261111941) (lf 68727060930661) (lf 110512261111941) (lf 110512261111941)) (node (lf 10773348927599102173188) (lf 3440961) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12953526455) (lf 62127843418129)) (node (node (lf 112711552868493) (lf 1675407238955302964) (lf 112711552868493) (lf 112711552868493)) (node (lf 828759099802173604) (lf 3490145) (lf 828759099802173604) (lf 828759099802173604)) (lf 12953575599) (lf 6376054807)) (node (node (lf 29139004497941) (lf 14093884496544365527102) (lf 29139004497941) (lf 29139004497941)) (node (lf 91277957880799342247591950) (lf 1245208) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 127007083520135) (lf 68725718556749))) (node (node (node (lf 2617319431) (lf 7986864231) (lf 2617319431) (lf 2617319431)) (node (lf 85835946946058649289785356) (lf 3227941) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 4094074917) (lf 61028197556239)) (node (node (lf 5033287691) (lf 62129856897071) (lf 5033287691) (lf 5033287691)) (node (lf 30239724216359) (lf 3424585) (lf 30239724216359) (lf 30239724216359)) (lf 4228358203) (lf 132505178579145)) (node (node (lf 43433863553039) (lf 16577781975) (lf 43433863553039) (lf 43433863553039)) (node (lf 96218878664843) (lf 3342697) (lf 96218878664843) (lf 96218878664843)) (lf 35738222010401) (lf 1777753)) (node (node (lf 117110136348821) (lf 16980517057) (lf 117110136348821) (lf 117110136348821)) (lf 8781442908838841073806) (lf 99135164195684672269221896) (lf 1826911))) (node (node (node (lf 11208417415) (lf 57731273269289) (lf 11208417415) (lf 11208417415)) (node (lf 14966546583) (lf 3391789) (lf 14966546583) (lf 14966546583)) (lf 3825655847) (lf 131406606508239)) (node (node (lf 1155085) (lf 132507192058031) (lf 1155085) (lf 1155085)) (node (lf 100617059360903) (lf 3408207) (lf 100617059360903) (lf 100617059360903)) (lf 1126004372998013082) (lf 745559)) (node (node (lf 13892706443) (lf 69827243630683) (lf 13892706443) (lf 13892706443)) (node (lf 59926403964941) (lf 3178869) (lf 59926403964941) (lf 59926403964941)) (lf 55531042054213) (lf 15101272277)) (node (node (lf 12282159239) (lf 3449251) (lf 12282159239) (lf 12282159239)) (lf 26941055115281) (lf 972891882211803272) (lf 17114587343)))) (node (node (node (node (lf 1138823) (lf 876645) (lf 1138823) (lf 1138823)) (node (lf 119307280507029) (lf 3490065) (lf 119307280507029) (lf 119307280507029)) (lf 97318390276241) (lf 42336231399437)) (node (node (lf 79791760605869319544422404) (lf 16040943819) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 53330676293657) (lf 3309881) (lf 53330676293657) (lf 53330676293657)) (lf 1515577) (lf 62127843434573)) (node (node (lf 81000834017453136398098436) (lf 111225344864161882050265136) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 89464347790445215167578120) (lf 3244381) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244527) (lf 16443482325)) (node (node (lf 114908697059465) (lf 14020088509751603462204) (lf 114908697059465) (lf 114908697059465)) (node (lf 96768634421388) (lf 3391869) (lf 96768634421388) (lf 96768634421388)) (lf 43435608825863) (lf 1810525))) (node (node (node (lf 11074084997) (lf 7852564517) (lf 11074084997) (lf 11074084997)) (node (lf 12550643867) (lf 3195163) (lf 12550643867) (lf 12550643867)) (lf 483381) (lf 114912724033677)) (node (node (lf 110512261243017) (lf 68727060930605) (lf 110512261243017) (lf 110512261243017)) (node (lf 125905692598437) (lf 3547567) (lf 125905692598437) (lf 125905692598437)) (lf 106115288703145) (lf 62128917192721)) (node (node (lf 112711552966797) (lf 16980549813) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099802157192) (lf 3195235) (lf 828759099802157192) (lf 828759099802157192)) (lf 17114325179) (lf 103367511432038939215052822)) (node (node (lf 29139004465157) (lf 17114718431) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318524477583) (lf 1425454) (lf 97318524477583) (lf 97318524477583)) (lf 1035945575462789254) (lf 123709890928845))) (node (node (node (lf 4764852231) (lf 7986798631) (lf 4764852231) (lf 4764852231)) (node (lf 85837127663780156267462668) (lf 3211559) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 7852171301) (lf 100949364644900102929465414)) (node (node (lf 80396297311661228071944203) (lf 69826438324303) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 56628540153895) (lf 3162443) (lf 56628540153895) (lf 56628540153895)) (lf 4228341787) (lf 132506252353737)) (node (node (lf 9961593089371192508422) (lf 2023609) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 129204227498123) (lf 3309933) (lf 129204227498123) (lf 129204227498123)) (lf 11806208975238779568160) (lf 53332287332425)) (node (node (lf 1237015) (lf 16175079617) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 99135754527527676485861384) (lf 69825498701911))) (node (node (node (lf 1122313) (lf 62129453998121) (lf 1122313) (lf 1122313)) (node (lf 14966513807) (lf 3522861) (lf 14966513807) (lf 14966513807)) (lf 4228309015) (lf 113813078204559)) (node (node (lf 24740957888523) (lf 140203773485263) (lf 24740957888523) (lf 24740957888523)) (node (lf 1035923583082487942) (lf 3178833) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 33539064438813) (lf 1744981)) (node (node (lf 113811198697607) (lf 140204578791611) (lf 113811198697607) (lf 113811198697607)) (node (lf 59927477723149) (lf 3309941) (lf 59927477723149) (lf 59927477723149)) (lf 11953940565910847266820) (lf 15101272265)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (lf 62125695672337) (lf 43435877294091) (lf 53332690018337)))) (node (node (node (node (lf 1409359877) (lf 1925349) (lf 1409359877) (lf 1409359877)) (node (lf 119309428007061) (lf 3293461) (lf 119309428007061) (lf 119309428007061)) (lf 132503030833297) (lf 59929625468941)) (node (node (lf 92919001325703) (lf 15772246187) (lf 92919001325703) (lf 92919001325703)) (node (lf 29140078370853) (lf 3277117) (lf 29140078370853) (lf 29140078370853)) (lf 35737953542185) (lf 62128917192783)) (node (node (lf 95118293049483) (lf 16175194321) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716168335525) (lf 3277151) (lf 101716168335525) (lf 101716168335525)) (lf 69823350956079) (lf 16443416725)) (node (node (lf 792713258540826760) (lf 69827243728959) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 61027123585067) (lf 3539325) (lf 61027123585067) (lf 61027123585067)) (lf 56630151012359) (lf 68725718605901))) (node (node (node (lf 13221601413) (lf 16443547813) (lf 13221601413) (lf 13221601413)) (node (lf 1286173) (lf 3326235) (lf 1286173) (lf 1286173)) (lf 1532085) (lf 936861435992506508)) (node (node (lf 7379454317793297612932) (lf 68726792233005) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 99517413499013) (lf 3293509) (lf 99517413499013) (lf 99517413499013)) (lf 12416622761) (lf 132505178595533)) (node (node (lf 7527046286980976582794) (lf 139104664330421) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827026571307) (lf 3342691) (lf 58827026571307) (lf 58827026571307)) (lf 17114325167) (lf 14564384919)) (node (node (lf 10182981059645553156100) (lf 17114833089) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 96218744414351) (lf 1687630) (lf 96218744414351) (lf 96218744414351)) (lf 40136939708425) (lf 139103322218653))) (node (node (node (lf 79187223900077411688054791) (lf 16040911047) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 121506572230797) (lf 3424553) (lf 121506572230797) (lf 121506572230797)) (lf 12416622741) (lf 100949364644900102929432590)) (node (node (lf 13624254603) (lf 69826438291503) (lf 13624254603) (lf 13624254603)) (node (lf 10846928735012546469894) (lf 3293515) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 8254873627) (lf 8855446076609906966728)) (node (node (lf 113809185431691) (lf 135256306548920) (lf 113809185431691) (lf 113809185431691)) (node (lf 1053944579064430763) (lf 3309935) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12953575609) (lf 12691792317210438565912)) (node (node (lf 1252030384833748998) (lf 3195139) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 62125695688749) (lf 119310502125705) (lf 12913153249393756520526))) (node (node (node (lf 40133852209159) (lf 7449976939) (lf 40133852209159) (lf 40133852209159)) (node (lf 122058542629014) (lf 3506479) (lf 122058542629014) (lf 122058542629014)) (lf 7986405399) (lf 131406606491847)) (node (node (lf 24740152582149) (lf 140203773452463) (lf 24740152582149) (lf 24740152582149)) (node (lf 31338833174565) (lf 3277139) (lf 31338833174565) (lf 31338833174565)) (lf 35738221977629) (lf 5973385237)) (node (node (lf 9346855575561) (lf 139654822969530) (lf 9346855575561) (lf 9346855575561)) (node (lf 90673421238059478307651596) (lf 3252619) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 112713432342661) (lf 8265118743802991411352)) (node (node (lf 48932092846101) (lf 3490059) (lf 48932092846101) (lf 48932092846101)) (lf 62126769446929) (lf 50033081278475) (lf 12986944728738600517664)))) (node (node (node (node (lf 2483134469) (lf 7315726437) (lf 2483134469) (lf 2483134469)) (node (lf 972878684850667656) (lf 3293463) (lf 972878684850667656) (lf 972878684850667656)) (lf 132504104607889) (lf 100344827939109294114947084)) (node (node (lf 92918464454789) (lf 62129722712109) (lf 92918464454789) (lf 92918464454789)) (node (lf 55528088969221) (lf 3309887) (lf 55528088969221) (lf 55528088969221)) (lf 11511056563710617616408) (lf 62127843418185)) (node (node (lf 95117487743109) (lf 2007157) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318121808009) (lf 3375457) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405487) (lf 5973401671)) (node (node (lf 936845489248256136) (lf 69826438225983) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 61026049777679) (lf 3473791) (lf 61026049777679) (lf 61026049777679)) (lf 127007486189767) (lf 53332555767837))) (node (node (node (lf 7231862348606289805445) (lf 7449944167) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33537050976269) (lf 3522845) (lf 33537050976269) (lf 33537050976269)) (lf 4094107701) (lf 1695823)) (node (node (lf 2885787659) (lf 62129856929871) (lf 2885787659) (lf 2885787659)) (node (lf 1026915284316102788) (lf 3260743) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12953526425) (lf 114912858284177)) (node (node (lf 25839664226315) (lf 69826975031351) (lf 25839664226315) (lf 25839664226315)) (node (lf 32438747488267) (lf 3178857) (lf 32438747488267) (lf 32438747488267)) (lf 35738356260913) (lf 16577650887)) (node (node (lf 99516071190661) (lf 17114603713) (lf 99516071190661) (lf 99516071190661)) (node (lf 131404458746023) (lf 2080894) (lf 131404458746023) (lf 131404458746023)) (lf 48933166948361) (lf 139103053652125))) (node (node (node (lf 13355786375) (lf 15503777959) (lf 13355786375) (lf 13355786375)) (node (lf 120956816408716) (lf 3260715) (lf 120956816408716) (lf 120956816408716)) (lf 16443154581) (lf 114912858300559)) (node (node (lf 11476885643) (lf 132507192090831) (lf 11476885643) (lf 11476885643)) (node (lf 96218610196615) (lf 3457357) (lf 96218610196615) (lf 96218610196615)) (lf 16845889723) (lf 8855446076609906933904)) (node (node (lf 11745239183) (lf 69827377979451) (lf 11745239183) (lf 11745239183)) (node (lf 33538124898341) (lf 3457393) (lf 33538124898341) (lf 33538124898341)) (lf 1613893) (lf 123709622509721)) (node (node (lf 12282175639) (lf 3293443) (lf 12282175639) (lf 12282175639)) (lf 35737416622097) (lf 7969930299079227113608) (lf 15101321423))) (node (node (node (lf 40133315338245) (lf 8255299691) (lf 40133315338245) (lf 40133315338245)) (node (lf 18143888220177) (lf 3227955) (lf 18143888220177) (lf 18143888220177)) (lf 16577405111) (lf 8191291231262545068174)) (node (node (lf 42334217707533) (lf 9372026984762366017710) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112241161) (lf 3359063) (lf 57727112241161) (lf 57727112241161)) (lf 68723839311901) (lf 5704818709)) (node (node (lf 82208726765350394861289480) (lf 68727732019293) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 97318390292621) (lf 3449251) (lf 97318390292621) (lf 97318390292621)) (lf 125908377247941) (lf 6241869851)) (node (node (lf 48932092846089) (lf 3244303) (lf 48932092846089) (lf 48932092846089)) (lf 132503030849709) (lf 129206509478091) (lf 123710025212113))))) (node (node (node (node (node (lf 141837671120900) (lf 15101272273) (lf 141837671120900) (lf 141837671120900)) (node (lf 84628054252200188107194376) (lf 3408145) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 132504104607919) (lf 128656552321162)) (node (node (lf 40133852274697) (lf 7181262891) (lf 40133852274697) (lf 40133852274697)) (node (lf 53330676293661) (lf 3178809) (lf 53330676293661) (lf 53330676293661)) (lf 16577388711) (lf 1712209)) (node (node (lf 81000833945388945089052676) (lf 62129722695729) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57728185999369) (lf 3359067) (lf 57728185999369) (lf 57728185999369)) (lf 95507501207548606221221916) (lf 16443449557)) (node (node (lf 82209907429036952849055752) (lf 14020088513050675347516) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 792728653582860428) (lf 3309947) (lf 792728653582860428) (lf 792728653582860428)) (lf 1630279) (lf 6107521051))) (node (node (node (lf 78582687194285503361908741) (lf 7315693637) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1270046982634954762) (lf 3473689) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 8855301943827497287824) (lf 121509793849541)) (node (node (lf 92919001391241) (lf 62129722662989) (lf 92919001391241) (lf 92919001391241)) (node (lf 10773348927599370608644) (lf 3473729) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 101717107875993) (lf 62128917192777)) (node (node (lf 95118293049477) (lf 1675403389523623988) (lf 95118293049477) (lf 95118293049477)) (node (lf 792726454291169416) (lf 3514795) (lf 792726454291169416) (lf 792726454291169416)) (lf 17114341567) (lf 7986667591)) (node (node (lf 46731190542357) (lf 14093884494345342271550) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943850287122169870) (lf 1277980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 127008023109831) (lf 68725718556701))) (node (node (node (lf 4764803079) (lf 7449927751) (lf 4764803079) (lf 4764803079)) (node (lf 85837127537679366701088780) (lf 3260709) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4094074901) (lf 61029271330887)) (node (node (lf 2885902347) (lf 69826572574799) (lf 2885902347) (lf 2885902347)) (node (lf 25841275035655) (lf 3457353) (lf 25841275035655) (lf 25841275035655)) (lf 4094124075) (lf 114912724066449)) (node (node (lf 43433863536651) (lf 16577781943) (lf 43433863536651) (lf 43433863536651)) (node (lf 129204361732267) (lf 3391851) (lf 129204361732267) (lf 129204361732267)) (lf 35737953509409) (lf 53332287348809)) (node (node (lf 117110136283269) (lf 1974497) (lf 117110136283269) (lf 117110136283269)) (lf 8781505959783715651726) (lf 99135754491495030974873608) (lf 53332690034767))) (node (node (node (lf 13355901063) (lf 62129454227529) (lf 13355901063) (lf 13355901063)) (node (lf 12819062927) (lf 3440941) (lf 12819062927) (lf 12819062927)) (lf 3825655831) (lf 122609573945487)) (node (node (lf 15944059559947) (lf 140203907735759) (lf 15944059559947) (lf 15944059559947)) (node (lf 127005875364007) (lf 3457359) (lf 127005875364007) (lf 127005875364007)) (lf 35738222026797) (lf 185823505596500)) (node (node (lf 113811198697611) (lf 13946297033705294348346) (lf 113811198697611) (lf 113811198697611)) (node (lf 26941055082509) (lf 3195253) (lf 26941055082509) (lf 26941055082509)) (lf 46734143692805) (lf 14564368585)) (node (node (lf 14429642887) (lf 3457285) (lf 14429642887) (lf 14429642887)) (lf 62125695672361) (lf 1663051) (lf 1144037465621446862)))) (node (node (node (node (lf 9262121092) (lf 876647) (lf 9262121092) (lf 9262121092)) (node (lf 101715094462601) (lf 3522833) (lf 101715094462601) (lf 101715094462601)) (lf 132503030833321) (lf 59929625469003)) (node (node (lf 84122371432583) (lf 16040943787) (lf 84122371432583) (lf 84122371432583)) (node (lf 53330676293649) (lf 3326265) (lf 53330676293649) (lf 53330676293649)) (lf 35737953558569) (lf 44535523155985)) (node (node (lf 86321394720907) (lf 13577312605488510795824) (lf 86321394720907) (lf 86321394720907)) (node (lf 89464347826474012186542088) (lf 3342685) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956091) (lf 14832803989)) (node (node (lf 97316510998665) (lf 16980599029) (lf 97316510998665) (lf 97316510998665)) (node (lf 1433647) (lf 3416479) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 53332555817037))) (node (node (node (lf 13221568645) (lf 6778560549) (lf 13221568645) (lf 13221568645)) (node (lf 102814874558603) (lf 3244315) (lf 102814874558603) (lf 102814874558603)) (lf 483383) (lf 121509793800333)) (node (node (lf 6198790635083801870468) (lf 62129722466349) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517145063557) (lf 3178821) (lf 99517145063557) (lf 99517145063557)) (lf 106115288703129) (lf 101553901350691461298454544)) (node (node (lf 6346382602072256233604) (lf 16443547861) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 3228003) (lf 1400875) (lf 1400875)) (lf 12819292335) (lf 14967054551)) (node (node (lf 46731190509573) (lf 17114718399) (lf 46731190509573) (lf 46731190509573)) (node (lf 131403519221927) (lf 1572928) (lf 131403519221927) (lf 131403519221927)) (lf 1035945575865442438) (lf 123709890928797))) (node (node (node (lf 2617434119) (lf 6912794663) (lf 2617434119) (lf 2617434119)) (node (lf 85837127663781805736230924) (lf 3260711) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7852171285) (lf 100948774286038799349235726)) (node (node (lf 9597722763) (lf 69826438324271) (lf 9597722763) (lf 9597722763)) (node (lf 56627600613383) (lf 3195211) (lf 56627600613383) (lf 56627600613383)) (lf 8254906427) (lf 123709085524113)) (node (node (lf 9961593105863866925062) (lf 2007257) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 102816082649227) (lf 3211631) (lf 102816082649227) (lf 102816082649227)) (lf 11806208975238779502624) (lf 53332287332377)) (node (node (lf 30238247673863) (lf 1144052859925168320) (lf 30238247673863) (lf 30238247673863)) (lf 26941189365801) (lf 114912455614661) (lf 69825498701903))) (node (node (node (lf 13745036271623) (lf 13282160193960349040712) (lf 13745036271623) (lf 13745036271623)) (node (lf 14966841495) (lf 3359023) (lf 14966841495) (lf 14966841495)) (lf 7986470967) (lf 131406606491851)) (node (node (lf 42333143932939) (lf 140203773485231) (lf 42333143932939) (lf 42333143932939)) (node (lf 1035927981128999046) (lf 3162451) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 68723570860077) (lf 6241853525)) (node (node (lf 13892968591) (lf 139654890217706) (lf 13892968591) (lf 13892968591)) (node (lf 90671650296583557193433100) (lf 3342709) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 11953940565911115702276) (lf 123709622395033)) (node (node (lf 31337759301653) (lf 3358983) (lf 31337759301653) (lf 31337759301653)) (lf 35737416572945) (lf 58829979623499) (lf 53332555800609)))) (node (node (node (node (lf 2483101701) (lf 1925351) (lf 2483101701) (lf 2483101701)) (node (lf 828746454143238280) (lf 3326229) (lf 828746454143238280) (lf 828746454143238280)) (lf 106114751733905) (lf 100344827939109294114947140)) (node (node (lf 110511187370119) (lf 1126030764498567338) (lf 110511187370119) (lf 110511187370119)) (node (lf 24741763391493) (lf 3309885) (lf 24741763391493) (lf 24741763391493)) (lf 35737953542169) (lf 53331750412305)) (node (node (lf 112710479093899) (lf 16175194289) (lf 112710479093899) (lf 112710479093899)) (node (lf 92919941079177) (lf 3293535) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705583) (lf 9003002018649834291348)) (node (node (lf 936828446616682632) (lf 69827243663455) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 61026049810447) (lf 3359103) (lf 61026049810447) (lf 61026049810447)) (lf 12027736550504451858438) (lf 68725718605853))) (node (node (node (lf 11074183301) (lf 15369543845) (lf 11074183301) (lf 11074183301)) (node (lf 15944730714125) (lf 3391773) (lf 15944730714125) (lf 15944730714125)) (lf 1532087) (lf 990906280989769868)) (node (node (lf 1138699) (lf 110016824868412175078228012) (lf 1138699) (lf 1138699)) (node (lf 125906229502117) (lf 3342661) (lf 125906229502117) (lf 125906229502117)) (lf 12416622745) (lf 114912858316945)) (node (node (lf 7527046286980775231620) (lf 1135041811574325428) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 32438613270539) (lf 3391845) (lf 32438613270539) (lf 32438613270539)) (lf 9371810785588751548590) (lf 14967038151)) (node (node (lf 86321931657349) (lf 2089201) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384971431) (lf 1835104) (lf 131403384971431) (lf 131403384971431)) (lf 57730333745223) (lf 139103053717709))) (node (node (node (lf 9597689991) (lf 16040911015) (lf 9597689991) (lf 9597689991)) (node (lf 86321998758028) (lf 3506473) (lf 86321998758028) (lf 86321998758028)) (lf 16443187381) (lf 100949364644899552838074382)) (node (node (lf 10403045515) (lf 69826438094895) (lf 10403045515) (lf 10403045515)) (node (lf 10847144912192706764806) (lf 3342667) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 94905178124558541550600218) (lf 8265082710607389065360)) (node (node (lf 9731956871) (lf 2056315) (lf 9731956871) (lf 9731956871)) (node (lf 1053944578930204810) (lf 3375473) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 12953575601) (lf 12691760790363645214744)) (node (node (lf 1252047979033067543) (lf 3227907) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 35737416622121) (lf 119310502109321) (lf 12913288357382577635406))) (node (node (node (lf 40134925950983) (lf 8255283307) (lf 40134925950983) (lf 40134925950983)) (node (lf 122058542629006) (lf 3522863) (lf 122058542629006) (lf 122058542629006)) (lf 12819308727) (lf 122609439662223)) (node (node (lf 42332338626565) (lf 131407143362735) (lf 42332338626565) (lf 42332338626565)) (node (lf 22542605918217) (lf 3293523) (lf 22542605918217) (lf 22542605918217)) (lf 68723839311925) (lf 6241820741)) (node (node (lf 18143082831885) (lf 2072701) (lf 18143082831885) (lf 18143082831885)) (node (lf 90673421238057828838834188) (lf 3277175) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 125908377215173) (lf 6376104027)) (node (node (lf 31338296188937) (lf 3178765) (lf 31338296188937) (lf 31338296188937)) (lf 97318524526761) (lf 12175328513094859710474) (lf 12986944728738600452128)))) (node (node (node (node (lf 4630618117) (lf 7852597349) (lf 4630618117) (lf 4630618117)) (node (lf 972878684850651272) (lf 3326231) (lf 972878684850651272) (lf 972878684850651272)) (lf 7084346957107568115856) (lf 100344827939107644646129676)) (node (node (lf 110510650499205) (lf 68726792478797) (lf 110510650499205) (lf 110510650499205)) (node (lf 29140078338053) (lf 3350935) (lf 29140078338053) (lf 29140078338053)) (lf 11511025036863824265240) (lf 44535388905489)) (node (node (lf 112709673787525) (lf 68727329300565) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716168319113) (lf 3408225) (lf 101716168319113) (lf 101716168319113)) (lf 12953575611) (lf 7986683991)) (node (node (lf 936845489248239752) (lf 14093884496544902529118) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 61027123585039) (lf 3506559) (lf 61027123585039) (lf 61027123585039)) (lf 113812943986823) (lf 68725987057741))) (node (node (node (lf 1105927) (lf 7986815079) (lf 1105927) (lf 1105927)) (node (lf 51129237020685) (lf 3211553) (lf 51129237020685) (lf 51129237020685)) (lf 3825639461) (lf 52232104534087)) (node (node (lf 5033271307) (lf 62129856929839) (lf 5033271307) (lf 5033271307)) (node (lf 1026919682362613892) (lf 3293511) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12416524441) (lf 123709085573265)) (node (node (lf 43431850270731) (lf 1684415537855905846) (lf 43431850270731) (lf 43431850270731)) (node (lf 10994736881380184383498) (lf 3211625) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 35738356260897) (lf 14430036119)) (node (node (lf 117108257235077) (lf 2072817) (lf 117108257235077) (lf 117108257235077)) (lf 131403384938639) (lf 57729259970569) (lf 1135030266232471756))) (node (node (node (lf 10134610055) (lf 1108016365720617126) (lf 10134610055) (lf 10134610055)) (node (lf 120956816359564) (lf 3309867) (lf 120956816359564) (lf 120956816359564)) (lf 1098979476296204436) (lf 122609573945543)) (node (node (lf 13624369291) (lf 132507192090799) (lf 13624369291) (lf 13624369291)) (node (lf 127005338443943) (lf 3490125) (lf 127005338443943) (lf 127005338443943)) (lf 12550758555) (lf 8855446076609772716176)) (node (node (lf 13892722831) (lf 68727732002907) (lf 13892722831) (lf 13892722831)) (node (lf 24741897609229) (lf 3482023) (lf 24741897609229) (lf 24741897609229)) (lf 46734412161093) (lf 14564384969)) (node (node (lf 14429659287) (lf 3318163) (lf 14429659287) (lf 14429659287)) (lf 62126769446959) (lf 936859236700815496) (lf 17114603743))) (node (node (node (lf 22541666164741) (lf 7449960523) (lf 22541666164741) (lf 22541666164741)) (node (lf 35736342732825) (lf 3277107) (lf 35736342732825) (lf 35736342732825)) (lf 12819292327) (lf 8781587041621250719886)) (node (node (lf 24740957888517) (lf 9372026984762365821102) (lf 24740957888517) (lf 24740957888517)) (node (lf 31338833158153) (lf 3178841) (lf 31338833158153) (lf 31338833158153)) (lf 33538661785629) (lf 7852433429)) (node (node (lf 82209907356971112272592904) (lf 68727732019261) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 95119232770189) (lf 3187075) (lf 95119232770189) (lf 95119232770189)) (lf 117111747289221) (lf 6376087627)) (node (node (lf 84626873552489231146975240) (lf 3260687) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106114751783081) (lf 113813212455051) (lf 15101321437))))))
set_option maxRecDepth 524288 in
private def p700467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ed26a8c4af0871353e28f822d04e935362f485ed181d352e161885e9a93066c0cf815118c1351e4878913131a262c41e887d103e33626a2c7b70dd5350e0ca8919032d350604b80a3001d277e4ef8a149a7f1ac465b8636950702240c249e395061b9c4f18af894ff29fc2184d3d800e053c4ea8b8113f534ee0da8d3b156533b62078cec8d6b1ad45e74387881e0d1446f88e5070d34ee4ed8a129a7321b42e64bcf8c7618dc0178bce93b327642184c018802300269bc8b9118e343c29a8bbc9a6b24b4154845e996f32dc2ff85fd0ebe1692699c23109c9334e0a88cd29a6323c45d64d2f94de0ea25f8c6e702922fc24f0c00713c62782696c5c50b9620842b748f391e62ef2695c857103133ce18b82a919e534a629784389a4f10c44088a7f1a4b2d4c5984ce188362f5446f88e51a1932de2ff85fd0b4a1d9c375410793ee041a563cac7086129be6708a6e958f2a0c65b892693d327a45634cd9924e204466c8b649a4714d43f2827893b3001c4ec8a7e878f0f1c5d6438790320ab41c34d21891207aa68fc22b04b1347646589109a37029c599c4011a292b1635b8d1693bb277458c8b3293cb279456285cc97a72f4c5d94d1996be2b9a68bc15f032d34560ae81949a272c84688cb7d1589343e1fb83c9078e0b6c1a1843899c7001c6718aae9a1b0ab440c4d0b80e634260a1818497c714342878be31759341e35a8bb49a0b1f3c4d34d038b9a172c37e858d1921340637a87fa99db239446f8819055a33b41924cff893e322e2188c8b150d33f603985cb009a061267dc18519f331e43fb4c91992206ca67bc6b50bfa18d267ac02d0e1a117a679c4390a5e0f02678c8110ade2cac5bf8aae99df10c44f18a8299db0edc1c34ceb898610e2674caef0365339e58e8ce597322b8a4fbc00713ee338e5bf89d099c32e645504cdf8ff63376618890e99b730c43fd4b5d93d22d744894cc39986023c0cf4347868e2eb266ccb7f1655335e33e8bb49853023c6144cc999922e9266ac8c9121d334e0ab800e98c302446304cd18a661f8c0f48274999f32742a74ccd93d62c943fd4ccb89a60dc2664c76303be086a663c3a9121e33165378b9916ad330e0cd819f02a230a25e9cbd3176933060c283a7197f318c5024cbd87ea153c55389e91416303265dcb8719732c645194cb793c62dba366c6cd176127c64f88a04996b2dcc4a04ca5994a1b9a659cba905b62eb2658c81f124d275e4eb8006995f226c4874cad8b9a171442085989947328c4eb4cab91ba238c40c4c7b98f61fe251ac9e3146932a65498508961b2c343d54ca796ea2bca470c08b0409236e47088da994b2bcc651cb75145d32864fb8106993f154464ecc4b0ff5326e3fb8c999896154264bcb2715511b463688bb094f329e42184c9597d22632649c4d5131132465098c8f93b2001a646c75f0bb52bbe3738a1116fe2bba645cb7f14f1322647288df103128ae5bf8a2a815b02b45d44c879886153a642cc451225320e0e682049903264c3f34c7f8e821ce413a4c7d8ff631ee0c28c79964631de5af8a0a98eb0614639c5531887310c5054c71965231be2a78aab93da2aaa636cc490fed31ae62b87fa93a7274c57786e697fb2c945fe898a98d322bc4878c6798621fda46dc8db103131964f88b971349318e5cc8a6e98c302740074c5f95561fdc4f68b2898bb28bc5ba8a7c98b71ba43df4c598fee315e618891298ab2d7c5ae4c53840a289459048e7976a239c5dc4c5187a2154a627c27504ee055c0f54c4d889e2632625caa918932c9c5924c478a9e31165ae8c4396be2a9a620caa5144b2df45124237846e2e9c11081a101ca095a52cc9ed14b130fe4c589a517172e2c61ecb99172d30ee3ae821a987302a45d84c3796b22e365c78b8c986b1a1c348819f013f027c5d84c3392261fc4618cb5d16be2c8a5f4cbe9171930be3e287cf04ee057c5da4c2d8e0630ae39786ea9853026c0074c27934626944228940984b2e345c78aa29847029c5d44c219312262c4128926983f28ac5bf8a10983b21b434e89129837142c0ae8278983315d42f24c1789fa153a60ac435086e1302609c4f918170e0c5d545319172231c60583c68a5714ac2984c098d9e1db42f1476589f230241538a7916fe290a10bc21717491d6e3ad87648a6314c421c4c118346069c5f74c0f8ac6157c5f7c00717de1b9a606c3f50309302e0b08bb48ecb1d943754c0989ea13a4218415982b2054c00748f591de23d440c4c07947229a65af8a688b4b17942f185730aea20642d2800e980b1fcc3108c03963e2b6e5c78ada980305840cc4bff94762ff65938b9297f725744c54bf9966620425fbc825105a0de25faca4917e7001c4ef89dc97bb2f745f8c00717df2bd44eccb5313b12fb625084ad08712fae5f287fa97d32e3c58f4be791be2eb25f2cb1f146f2e3c51b4be391d22ef25f0c4b5095210e25efc5e30bca15c42b986eb0b4215d42d18819001e18040714bdd8f261e743734bdb87d6154a5ecc7a30ff52f5e287854c97ab04441a2838697a717f431b42df97520b7c5d64bd18d6215d433d8bcf8bfe003a194c32917512f362cd85770dd52f2e5d48bab055a0e325e4c6c70ae618ea5e3c63b0cba18e25e2c67b0d06036c3034bc387d622bc4894bc18d061a1435b8606977f17342e180470b31) (q (ReplayFast.packedGroup 6 0x17962f28bb08bc7178c5d84c0997622e8c6048bb68bb7176c5d84385870a2eaa1c5c38b17550e261c48baa816b07b42d882f301691b6631e89030b62182c0b986d88dab1fa431e860b120616c436a46dd8fd205cc31e89030b621b7236bc7e902e6182c2d8863d0dad1b7e3f489030b62182c0b986de8ba317445d84099976202645d440ab97622e8c0558ba8832306445d1418d831a2e8a18fc31f1751028e5d880a3174908461088ba481532ec45d180a91749027e04f8ba281372e8c04d8ba4814b2ec40528ba881432ea40508ba4831f063c5d1431d863a2ea2056c0ad176102765d4809d174502465d180911751064e0c98ba2815f0bcc0f68173015d02c60b981ed0b6202c2211c38f120605cc179835b084510861798539071e0d6c4818420857f0bcc15f42bd85e60d6c15e46278c4e2eca314c629176518963128bb28cbb19745da46038c062ed2300c6011765196632c8bb48c0f182c30346098c7a1822302c63d0c1618122ffcbb30bfe2ed2311c623176502ce0b985b105e602ca09bc35b046a182c09b412f846a0d6c0b9812e82670d6c3058173026505c61c7863d02e605c20cac1951745065e0cb8ba2833b06745d146818d022ed22c2c60b0b09072e11a81ca839307b40e445838b62160a3afc75f1761077e0ef8ba486fb0df45d5438187022eaa093cbab024e2e9a090c121174d04965d98ba3024a2eaa206cbab175210345d143f7975a2eac1fb8ba888272eac5d78413177110465d78ba308222eaa1fccbab175e0fe45d6412b975604ac5d9411d974604745d543fb97562e8c1fd8bac884b0e3c481853902e60d6c212441f871e14e4179817306b6107a213c38f05e605cc4818539084d066e0cd8ba2833306645d1419f833e2e8a094cbb302522e9a35bcbb317461adc5da46b397662edc3598bb482332ecc08c8baa82272ecc0898ba2823f2ecc08f8ba28d8f2ec45d186c717651b265d98bb70d922e8a362cbb917621b145d946cb97722e8c3658bb28eb71d6c5db47bd8f7a2e9a315c62b176518be3178bb28f772eec3dd8ba68f6b2e9c5dd87b5176d1ee65d987b9174d1ede5d987b717751eb65d987ad176d1ffe3ff8bb6900b20145db47b197662edc3d88bba8f831fa44bb82350f811ece5d98ba70f662eda3dfc9770fd2182c3df47d9976a1f645db47e38fc62ef232dc65b17691ff63fe8bb699031fa431e8c808fc31f845da47e5976a1f945de47df976e1f7c5de4d539aa62eda3edc7db176d20264048bb697ab2eb45d18bd51755246e48d8bb88f8725dc11a860b0f85273e4bb87e90a72240c4c989ce880f2eb45d7840717710ffe1ff8bae880b2ebc5d18405175926ee5de89bb175d272e5d789cb176d10665d78bb908322ea220ecbb9174610745d748f191e223dc40c47e78fce09e2090cba302422eaa6f1c8ad115e1ef65dd87bd1765378613a821d04f2035c6a043ff97520ffc5d6476f8ede2e926efc27d010e061a6eec44b0365376e3b687711762021c5d24dd98962129421c43838a16148c2928439175a11641d3832f0705360e3738d831575375e25981b9043d27ae506831113d6295a6eac2c9058e277233ec5ff0cf927b64f68a769ba717f433e4dd18b3619f26e7c1a1043308645d24dcd96c2372e5938a0c9b93092c12480f301ce06944ec4d6f819e35ba6e3c7ad0dd5371639d806504e1370e0cf811f19a606724f1c9e308611cee13882770e7607aa6e0c79f0fed36fe1a1851d07850b6e16d84331a1e0f0c6dec05701b2003a6ddc32b064a00b41604db986ea0de41988335052a0a646934db78ae215cc37588190e72217a6dac6310ba219fa6d9ccf9030d35462518d5098731a8c34d8c39174536c628582709b5f00a40984dad82c608c429482769aeb35d45d64a2993da28a25b8cb7f16e12bd657a86e69b57114c15f41ad98ba08a40d68ca2815b02b45d24da985061a3c1f780fb18e731cc0c34da7990e061a6d2c8df030d1ad66b786b4814f09fc1418ba5014e2e8a6d1c48310bd365e0058d969b432b745af8b909b3f25644ad8d24959327ac5644c5d886231741144d9d8a2a26926cdc8b11b3315843104d97801a02c26bbc6890b1616246bb8d6915ca365656d861c9aef1a243298d770ca918ee31d8bb29b27035400743c987922eb24e8c9d1000d364653783a69b1f002c00680b49a53002c00680b29a1b2eb42948d28941f12ac25b843891bf27b450743c5881e0f1446f88e51a1a0e12297c52f175931d60a283dd18e936360528099001d11de219843708ee343c1ac4d8b878a2eb26c4c67d0d06223430343cb87962eb25facbf5054d361e2f386529947328c0034b3190be20624edc9db166136160ec86e71432360e5c08af093bb20444ee80069b031f144044d7f8f2a35f64ad89889af7116c15f4d798862076453d8b81143135de2c48d689aeb0d0c1e04d73992e061a4f8c9f115c516ce2d9864c87fb0ff45dc4d7185b210c45268b8114f5086e10d821f00b235be014800e9adb0254050800e9ad7086c5d247dd8fba20226b4c5e90bd6349637388111a4a2bd26b3c8cb1219359627e8552992f283464b85509ac7039407e838d871a2eaa6b0c84f1086172a6afc8b50a020de26aec2c50a320ea26adc3310a2e0e9a6acc333074d355e3108adb140d2cc659888109aab2cbc4084d538fba) (ReplayFast.packedGroup 6 0x8261048ba483bb07745d244a79752129c5d246798cf22ed233ac675176919863308bb48b4316845d8459d976216745da45a78b4e2ed247ccbb5175a23e45de45338a662ef2251cbaf09462e9225ccba5175e12e45d444a989522ea2255c4ab174912d625a8ba8895f2e942578bae89672e942598ba8896f12dc5d244bf975212fc5d2420f841e2e92258c4b1175d12962528bae8417082c5d244bd974a12f45d74bdf97622f7c5d9477397621dcc5d242b985722eaa156cbab055a2ea2159c2b317510ade15b8baa85630ac45d442b5856a2eaa2eec5dd17610c961928ba8864f0c9c5d4432386462ea2154cba905522eaa155cbab05562ea2195c32b17510abe1578ba8895b2ea42568bae89432ebc2508ba897db2ea45f68bae97c32f845d44bcd974a308c5d144bb975212ec5d746358c6a2eca31cc6391765168e2d18bb083c307845d245ab8b562ed2049cbb101262e8a04bcbb1012e2e9204acba5012a2ea2047cba5011e2e8a117c22f174d08ae1158ba68cdb19b45da46778cee2ed20a9cbad02a62e8a5e3cbb5178e2eca0adcbb502b62e8a0aacbb502aa2e8a0b6cbb502da2eb20b3cbad02ce2ed20a8c1511745058e0b18bac82d305a45d6415782ae2e8a0b5c16b176905960b28bb482bb2eb40ae8ba28f5f2edc3d78ba6925724ac5dd476997621da45d2476b8ed62e922cdcbb50b362ec22fecbb50bfa2eca335c66b176919a63348bb48cdf19bc5da46718ce22ed2339c67317692f265da8bcd1761167e5d8859f176916a62d48bb482c32ed45d681611745238e5da88e31771239e4738bbc91d72ed45dc88eb175905be5da816f1759057e5da815f174523a65de8bad11d22ee21d8c3b117590c861908ba88317062c5d14401975a2ea42008ba2882b2eac5d184151771102e5d58baf08162ea21fecbab07fa2eb2201cbad1772100c5d4441b97722ea420d8ba2922f245c5dc4409975a2ee42048ba2882f2ebc5d184171751103e5d58bb9081e2ea22acc559175d18de31b8bb28c6318c45d946338c662eca4e6cbb117462f245d94215842a2e92109c21317491dbe5d8876f176d08361068ba48ec32e943b08bb08ec71d8c5d2475d976e1d745d24759976e1d645d845d98bb22ec22ebc5d7176117562ea8bb08ee32edc3b88ba48ecf1d9c5d8476d97621db45db47758fd207b42d88774825b2e9c5d9812d1755048e5d38bb302462e8a1bfc37f175504565d58115174d04465d581111745095612a8ba684a309445d3411b974e046c5d1418983122e8a087cba7021e2e8a08bcbb3022e2e9a331c66317691af65d88ba30d7a2ed235ccbb7176a1ae45d845d38ba62ec2332c6651769197e32f8bb48ccf199c5da46b197662ec43588bb48d872ecc5db86c317611b3e5db8bb10d9e2e8a366cbb70d9a2ee235dcbb917621aec5da49199772341c5d946d397722edc3698ba28d7f2edc5da86bf17451b465dc86d117451b065dc8ba30d822ed2481c91917711b6e3f481730c1618f448186da935726ac5de49a993522ef2400c801176d201e4038bb6922b24545dc480390062eda4d6c9ad177926de5dc89b7177926e65db89b9177927065dd89c1176d27265dc89c9175d271e5dc89c7176d26fe5dc89bf177526ce5de89b31775270e5dd89c3175d26d65d78bbd136a2eea4e2cbb9177627145d749bd975e2edc4e68bb892972ebc5db89bd17790aee179835b05750b061ad82c082730d6c11a81730c1604e2098c2350c1605cc0984159975a05645d1442986b60bcc0b989030a7210a209ac23506b6182c0b9813491f718f4481899311f524064c9894a8b5b16c42d645af8c7a16ba1c7c38f0c7a264c481890091fb0e3c481899311f923d65de88f5175924de4bb89368cff19fc5da43c387862eb212fc25f174d16965d885a517652f163058bc5176925ce4bb897292df25dc4c9896e91ff0e3c31e8993120623fa5e0cba317822ed24bac99312e926c64d88bbc846708d4119425b84b62e9a12bc257174d096612c8ba684bb09745d3435186a22eb21abc35b06ad0d561c7835b06a90d2e1a58baa868f0d1c5d543bb87762eb21bdc37b17550ee61dc8bac869b0d345d5434597560d145d6434f869e2eb21a9c35317590d261a48baa86b30e3c1ac499193222eea1dfc3bf17590ef61de8bac876b0ed45d643b7876e2eb21d9c3b317590c5618a8ba8862f0c5c5d4431b86362ea216ecbad05ba2ea2177c2f305dd0eb61d68bac85d30ba45d643af875e2eb21d5c3ab17590bc61c782f085cf0b9c5d642e385c62ea2170c2e117510b961728bac85db0e3c17982ec86330c645d442eb871e0bcc17541eb83da07aa295cbbd0a562eb2260c1ed0a720bcc2604343975a0d0c5d5451d975a14745d74521975e14845d649af935e2ef22abc557175d15562aa8bae8a6f0e3c29c89930a6d14d65de8535175914b62968bbc8a5314a45d64527975e149c5de4525975e14945d645238a462eba28fc51f175d19ee33d8bb48d071a0c5da46858d0a2ed22c0c581176515ce5d9857317612f465d98bb517a22ec22bec57d1765173e2e78bb08ae32ecc2b88bb08aff15fc5d9462d8c5a2eca2bcc579176115d65d98575176115de2bb8bb08af715ec5d84531974614c45d6432d865a2ea210fc21f1749087610e8ba48ab7156c5d745e18bc22ec22efc5df1761))) (q (q (ReplayFast.packedGroup 6 0x148421c4e959b120c9a749c89309c20d62748c34707113a3e1558e8d82c6003a745c115024e003a744cda31d0f1e7c4df4e85822a39d2741c1271ce13a060b4800e9cff08cc1384e7d87860f045dc82ad18160c9c6b7c0571add39ee1ad88350649399606783c09b4739943d18e6e88fb087410b8709039511de16e8bb9103211dc02b8063065611f442f44779b1611dc6d1837f064939e61a388189cef046473ac345071139ce0958e7185560e32737c9bf1cd30fd44e142f3906a0bca732ce651cd20fbc4e44e69879a39a41f483dd025a39bc7388da3871a0e2415482ab055a0d0c1a383450872003c40c8cb3065636f402e8da29ce304b41c6838905520aac156831506860d1c1a28439001e206423b847d00c6217a737ce6907d204b41ee8e65079a39b65e58bb89cd71d0c3754e699cca2722733c4df04b936f61e18dbd079139961e683f307ea0fb41f0812d07120e341a18345068e0aac15482ad17da10e400788190a4232cc73182db0655398e429832b1cc301642454e5f926e255272ec089010a396e3b9821c9cb301b404480850d76395e3b985e29cab14d41e54e53855212cc1944e51802a1bd46484e4f90ae0bba726c1871b9a2442725cb19149114c646485309c93167c4c985e29c8f28ac5b24e45916220ac4c64e4391d6246a720c7c90fe938fe2cf867e9c7b177c2f187050b0938ee31485de9c732f841964e3792b6262a71ac7e50d0538ce1e883789c631f943404e2f87a214542a74e2d8e8a1fea715c08b10da0c4c4888e2994aa2df45ad4e278b562062712cb1f1c472e3c5324e21866637526fac28f050e37d40cf4e17851e0a1c146808f1c2d387e0ef82749c3b08ac12b4e1b8aba188270cc9571321385e6f88cc29c2b282c1038b5f144d384e0dc8e069c230b0c1d44e0f8ae620e2706c129001d382e3e78cfa9c130aa41924a0d941a0de45938a6a9c0f08ac12d4e05828a060a701c0fd00da2d7c50581869c030aa46f74dff80b60bc26fec1df1bf71eec3754df988ae116c1924df78f8a316c13c4df5833a046c62d4df38f8a1f3c3414df1821e046c0074def868e0e126cec8d71b3937b63e785151bcd37ae2598de98372085a6f3cc990ff1379659489ed0751378e11582769bc30aa41c64ddb8ff6376662585529baf0c9c229832a9ba7115422c83249ba3190430b4db7823a05625dbc3cd176e36dc4df83f507e20f7c154838d17aa0474630800f05ba0c8a6e3c2a9065937166c4832c9b872ee448d4dbb823a04440ac8dbb001d36fe2cf86829b77024c0ce4db7896a2d2e1f889be965f20445a58b75165d36d62c4864c975b18842af8bac9b5f22245ac8b8f168d36b651c8add96be2b726d5c2df05ba206400780351071365e08e8c61001e0b741934d8d81ca06526bdc0b7001d2ed62878bb4976f0fac4df4bb58a2635e253dcb8114f610c25d9c7fb17ca093a5d8c2b106592eb6310861d0ac235a24c9c75f0ece1baa478c45d0e2a07223f4c0e501fa03e43de825c8fcf2ed44788bac8c7b264c31e87e90fcd2e9e6f18ba6974b2ec46f08ba4975f376c5db4bab9bb22eba1c1cbab07062eba5d4cba7174a375c5d4467d976619f45da42f385e635ea644c2f31b552ee65dc8c891759283e5078ba49b132ec46c68ba8814f029c5d44d819b022eda6a7cba71a9e2eba655cbb51ba22ec235acbb3176a1ad45dc4bbd97622ecc6da8bb48c172ed46558bb8846b2ecc6db8bb082e708d40b9860b1b5d16c65da860b1b1107b60f681730b62365a46dcbbd11b62ee210dc21b17491cee0f6873a9b1f07b46e24d75975a2ebc6df8baa9adb35d45d542db97522eb416d8baa878b2ee45d68ba9078a2eaa23bcbab08ee2ea26a8cdad175935065d88d4117490d6e1ad8dbb17512e8e5d98dc3174535265d28d51175d35165d28d6d17511f765db87dd176930e661c8ba49a872ecc6e98bb49a7f2ecc6e38bb69a6b0bcc2d881ed1b1d34a617985b102e634a21c3cbab175a2ee41c38ba899c32e8c5d48bb9175633845d64ced97562eb45dc8ced1751343e5d58bad1a1e2ea25ddcba9177634d45d54d23976a2ef46918bac979f2ed45e78bb298c32e8c6308ba898532e8c6148ba49a6f2ecc5d88d3f1769347e68f8ba69a632e8c6a48ba897c72f8c5dc4cd199a22ef267bcbb5177233dc5d94cc3974a330c5d14cb797662ec465b8bb49a4307b46904c01976a2ea45d18c011759346e5d28bad1752346c5d14d179746345c5da4b3397522eb45998ba29a2b2e8c68a8bac958b2ecc5da8ac51745341e5d58ba91a6e2eb2679cba9175a33cc5d54cd3976635145dd4c8d9772350c5d14c5b99a62e8a627cc8d176130665d98c19176130ee5d28c3b176d30d661a8ba2982b2e8c0f68c4e8a730bcc0f685391829306e5d68c1b174530be6178ba292ef1fa4305897718b523ce4798bb491ef2ed447b8bac91cb2ee44728bac984734c45da48ed976a23b45de48ef975a23bc5de4be797ce2ee246ecbb511ba2ee24b6c96d177925ae4b58bba84a7094c5d341c5838a2e9a0e1c1c3174d08b61168ba6925324a45dd498f931e2eea1e0c3c11759250e4a18bbc925b24b45dd4935926a2eea4b8c977132625c20dfc1bf174906de5d281b7174d06ee5d281bb174d06e65d381b9174907060e08ba4837b06f45d241e383c62e920edc1db1749) (ReplayFast.packedGroup 6 0x27e250bca9f142d292e54f8a4a94c32a7c5304a1f953e287a57bcb1915ed2bee58c8b1695ab2c6456a4abf96322afa55acb191569290658c8a4094032c645004a1d9632287257ccb5316812b4e5a98ad2957b2d4c55e4a4796a6291a4ffcb5313fd29765a98a5c949f2d4c5274af396ea35524f3cb7513cd10c65ba843093af2dd44eb4af196ea2da2558cb75156129165ba8a4494fb2e0453e49d597022752003cb81000d2b3e5c08b6695732e045674a2d970228b24facb7f13e92ab65bf8ab8947b2ab451e40cd964e033256fcb2715bd2ba65938ae894772c9c51d4a9196be2a42013cb5f004d21465be8850950b2df45424889971e2222418cb8f10611e2e5c7878a8e032e3c38044d7971e135a228cb8f08a127be5cc89ee8e5b2e64396405597320152444cb4711112a465a4888890a32cec4284831966e20c2542cb391061204659a881094fb2cb440849f5965620423c5cb090f1527be583878a8e5b2bf4396470195f61c02373caf90dcd279e57986e693ab2bc437344d79522135a228ca8508a110c653e8430819b27d4066405593de0152013c9e7004d001e4ea80069df7330c0888c291e1d35de3448d768707147c1c14477801a11da6e4c27d1b912b9e4098ae69d371a2477d4e7d911e3a6a5dec6b11779398e2018e7c975b1a245d64db9879e36e2679c3f719e50b8e1718e629b2f10046cb42db87ee0b6a683c8cb1a0d17662ec8f289cf73c4c7874e4b8822392a704c3f71c1132de3588cb69b1b03f46c64e0187ee380261ac697186937e66fc8e7a9837145460d4d818f9e36023b2c4450ec93c462068f109e0b10347824e5183e639427aec1231589348e0b78d229aeb0fe46ba4bbb896a2eea70bc10f1a3d2f561fd8bd49beb385c6fa4ddd80423772690c7411a413d6e29283c69eb319fc34087e10b593d5e661811318513d2e0e982048947128c2918f4a9eab3d247a9c22d0fc6387a7a8c29506e13d3e6a085a49c1b045c7064f4d83761baa7a5c1dd09153d263dc86ea9e8f31e40c34f458a4a05bc1e44f4384be09740db822b001d3d060b2800e9e7f38941ba4f3d8dd63cee0e1825e9e7315c43754ed9852e0dca276c4ed1db13cde14a83129e6b0b041934f338e62177a5cbcb99172d35363448d4c9e63068c1274f2f8b1a172a6a6c61d1a9a18825cbcb97134d3cb60cf819b02a630a2795c29300793ca6049809f0bae003c08986329e2b3b540c34ae785be0c94195835b055e36f253bc8d716522c8c58e8aad16be2e6453b8ae7172e0ea432a8f15134d2b365bf8acc9e4f059c0074f25812a0b741954f238fee3c8663c81829e3f141412e4f1d8aea177a78dc2c9058a349a559cb5315653c66671856c9e2f02147594f158b0e352e49c8d4a9e1f0674787819e9e27024c04f8c5b001e04440cd4e4b8242067c0cd815d18b600b40158c0b1c96137c12b4f119a623c14787c11d18b53c1e7858c29033a3c1c0cf4f0d823a003a785c11102aa066a57bcaf70dcd3c2660786209e0f04740ad800e9e0b06740cd811118c13c0e1a183889e0306dc12b4eff9aa605ac3414e4b9816095c1158358942b0a9c7258a149dfb21741e44efb8c3a18842f585ed0ac2158c4ee4eb5905e3ad277cc2a91c713bde2fd89591309382616f8e089deb2c8c3fb4ef3946e281a519c229068228cc58c8a5e9de30f94042817c9ddf2b84536caad14d93bb61ba8eeb9c46281a774c29910d62992773c63304b200e42c14ee585920c42532ca6506f1388671083a69dc71ebc770c7db0dd53b7e3b685e49dbb1bf401181b49db713bc76cc33106e9357e14a8d5e95032a042184ed791be2e5276acc790ff533e63518cf91d9d39760368e5c9da706e46b54ed18b36176a767c0fd030d3b3612e825b00620722765c1a5034e249a6bbcd770ca904de014813694cb0c4c5328b8f14a53b26249831094f32dfc53c4ec7829227465bf89d09d8b1f84761c9930dd63b062b885da994f1b9c6538ad09d7f2ca446f8eb29c430ea419a8e209d7b35ac0e58ebb843a00ac6b54eb982ca1a0275bc51f0a4610e2757c5db1d5e178a75ac82106253ace1f281869d6302bc2f24eaf805e1612752c25d04b600c44784a5596fa295274ece9d137d3a862f185e510aa20dc40c4e9d9d121e7c3c68e9d123218ec48d8ead0c153a767528e890f461e7c750878d1d3a205444a8639071a00ec2c18ea98e26097a74ece890f3e3a843c68e9d1d5218e4756c83707193aa607086089d3b3a9474487a30f3e3a843c6838d1d523a74755c6090c713aa61c68e9d00760d642c184df0e260962753c8370b053a9674487a30f3e3a94750832f13920a3c6d1878d0d8a18dc31d891b112a03842b985750ae222e446d83590c16206428a843509be051442a8cc104b201b40e48e569d4b1e3434386a90d461a5c4df8e890c7615cc707c60b123529ce5af8a72964b194c2f3863695c70ab47074a0b828a0a3c28a88d70f9e153c5508aa715522e645af8b2715c6282c5928655030a16e43fc4ea382fa060c03686870d521792750c3891d1226fa74fc2f307193a7600580e101ba18dc31c82590d8a20dc38985829d131e7c3d1812c9ccf399c1ac4e69825a0e226d1cda30f3e39a47444e9b85ba0d0c1dc8bed064a0aa415684391cc6206274cc45b106a0b02290c51d0a413a5e303867e8a43)) (q (ReplayFast.packedGroup 6 0x411e154832288ef11dc21c49f793ee042a822cffd05b1410e5258ab6a08325744c4503f801e351481ec2ab06594086810855aa077209c2e6503989e6139c53f50378f3640cc69650358dda1baa819c5890b1a3eba818c1df0fc209e2815c60b205605ac33981650c6a16062c0800ea05740ac2be8581205a09dc13c822b205f076c007502d8fc21baa815c6350c7619bc7a481df04f140a60ed8270a04f0734138502592363fd4305805b055a0c92811c95d12b2349a810c48d17da081c11681a104ad407e71287faa03b388c1bc501b8456351280cc79b0f221b9a80bc79b0f2240563e686e69ee720ac7b9501393d2172a808cab315e9403e52c8aab06260da42a9500d85ba05a41e4500b8f9a1f244f15009845a10e2803cabb1959401613c900389b609ca46dc8b9051e0f7474e87fb165227b446d851507120e3419782ad074e051430548db9796236a800c55d0b993ffe53f8a4705493bb609e80e906663bb40c14ffd800e29327fdc1b908713fe62c48d249fef18040074ff592360cb4156860a9fe717fc3404c3594d22a9a365c6cb186a3f8a7f8c7a30f9e13e428a8e2f15462a845548a3719ca30f46248fd71fba092c6ce89a70fea256c38f874515ea178c6478587028e032432b4fef8292323a7f4c5ff11c6167433f4fe39746024c04f8f8518b6066a5a3c59f168d30d64e389c90d9630d40ae8fe31fcb04940cd4fe38d9637d461a8f570ea63f9409184f91fd2126c1f18553155231247f18fed8f4626fa7f5c7cf0ff13fa67f28f85007e048c27c8113023e03943658df5136e30d40ae8f570ea626fc16e8c610f46375c193832b1fc6343414982c1091a2f8458f8b2916460f241e0881b098628dc7118aab1a3222e4475832f1fae092c12783770a9a1a443e781a51142144c53f89db191e162c7f3c0c10ca93f963658c3502ba066a7f1c7fb0d22390a7ebc0ff1e6107463d187530a9a2f5c10382051f7e144c0d281a7150233bc5f98b6f03a230844ad8af6986b3f5c09286cb186a26da7f0c32d0556316a7ebc9c90d963d5c3a989b71bea14541e88fe109363f5c2a8815f15462a845528aa9137e2e346318a25189213ec0e781230335073e0458753040e08143d18e411f7e06940d387f50f9a2bdc57a8b6d1842265c4ae8a81039e35741628c8f01860e8a7f0c3d1136e14543658df51eae1d4c4df84fb1c5e2a8c5508aa9146e318c6248fe101ca048c7c28fdd0f46390401f87f5049e092c3e681a315ea323c48d8333018222e41d34fe18d9634c27efc4df06ad30d65d18f570ea634c40cd8d350276316c0af8f6b186a1f3c46b86350c76179c3c6865319ce1fc27abcf57174539063c98e409fbb069c3ce824e9fb71e4c57b4fd98c1218d27ebc6911bd93f5658087569c6f1e4471b4fd38bfe182c2b986349fa330640ac4fcf971e0c4a7e6c95d13493f2e7c6824e9f93246c5f385a49f8f067c0cd809f02b13f161e78e20968f2d1c3054fc39282287c5bd4fc18f2e38da7dfc1a30102081a7dec33301da0dd27ddcab516d93ee60d282069f6f162c3264fb59b3e20fc7724fb3893615427d8c49b1bcd3ebe647879b0f222bd26dfc8e70fca36fa7d6c29706f13cd66eb8f349f572afc5bc4fa982be38c27d3c22104e53e9627d84f90f793e8e43e898a82a7067c0cd815318c13e8619883351a4d3e7e5598a7e9f3b0fcc0448e4c9f372b5452f4f998a3a35b27cbc9e11f2b2b5c2fc4e6180b639827c9c5e3001e168c3754f6b80ae3daa7c8c3c1078e215c47d4d3980da024c04887531a713e3e46288bf17f13e363ce87930dcd3e2e35885730c612ef66a080d517792d7e0b680970d62167c5af4f89801200340974f878012003409786b702b602440ce4f85823e044c0074f8382da0b741e44f8194da2d8a476c8f311da20627bfcaf716f225027bec06d033d3dee0ad8155001d3de63fb8f77986224427bacbf313c22fe44b286e696a323645798b509ee71bec2b747338d6219ec34185ff1b121cca3dbc6b10dd61edc5be4f7190ce21844ed4f6f913a3db645f890e8b1f274c2c789f49ed700bc0074f698336067c0ad81551ecf027c00745d78c6e175c69b4f658d4e1d4c66d89089ec7066c0cf815518c13d864888f5f9b9a0612695cd2b0c752e66335859b17313ca63358e3a9e27189c7534d2b865a0cac41b8d2a9d4f264c2ed45d78cde19ac446863b179e15cc2b885d700b2206437588530e8539f64368e4989760cb26cbc48d043d35562b8863097333ce43184b8f95ee2bd45fc829d191d2e0631b86810fb234fa5bfc5750c752df62b8863a96eb1f0438185dc96d318a45b3c7730bc92d7e33f86290ee617725a9c1190256003a5a4c03b1d4d1cce33686710e662f442ef473380c2167c3998b478ae6177a399c5fd1032178c2ef885f0ae21ccc3754b418ae21da42ee4b3b8c6a18dc2b887c096731e8c3a987fb163e2c8c51b8b8d18aa093c4c681a5166f1bfc6a34b3582b6024c2cf8cb70cfd2cb6630800f10da027a595c6ad0f4622b407c850507da061c5038c771b9628dc5c68b2316c2093c4c687fb0dea113c6a34b278bfe2c2258cc2b11262117a58bc7671d812c2631b86810cfe1cdc7a442e985d20b9c00782b5087111de2078476960f0fe473e4afd8d62392254fc1111b2d2a3e54f8a8e94072a7c50149f9953e) (ReplayFast.packedGroup 6 0x39dc3e789c90d960a3c354902508ee0e241c6834706863aac40c82e908a6061467d8c7b18ee1e6c3c88747154e1b9c57b9093a0f213dc2758a812123123c847c5130aa1114e3e7828f0d5204ec0a1813f211a0f2422984590a16422c83a87531f61422e27e908aa0eb41d412f4eab8d520a3c3e7902507120d0c1a3838d1cee0ae415b8837001e10e4172908d19f61e34755508d827634341e44e5391b62ee45f389151ca5074636589c9051e1aa402a88db20ca1f3c3fb8b2911be28a45558b1f171a28dc072812d02322d4c125817f05ba030409d81d0a1170a3c3d187f716522aac46f907d030e42260798bf29ca7015446d90650f9e2724365828f0d5239dc7ec80e5025a2d4c74484fd0fee2c7c5949087146e2e345558a2911be4094125817f07de030409d82ad05ba07467298325091a0742843c087011212fc7924fd9871a20dc7ec502581ca3a246d94a0b928225644cf491992ba308246dc9bf0d96015474e86a911b605143e788d713920a3c1ee851514161fdc27e8b29025a27b41c4832f074d236e48c88db12353ab65538aa918ee31240c287f7027637fe3e2868091b71b2c46d80891392246402a8e9d1172182c46e8dff0ea61d1c3a6902509fa04b4756838d07123d2441b86350bfe19bc33981df06b208b4139502591ba272428a86cb07ba0a3c02a8e9d0d52153c6d38aa71552039463b8c49030a1fdc09d8141027a1f143e48af5191e03cc7568f4903be09cc115822d06b20e22756c60b12323ab431d4dff811214541ee828f0d521fec63e8b291646050409e89ed1556237c4f48c170aa2061c09689f70712007c19785cd05f60e8a46dc9c91232015448d88e30c160ab446d87450ea612fc8128ff5064a2d4c6a28dff0bfe121c31a883312a9236e28a86cb07ba0a3c02a8e9d0d52236c3fd812d210b2ca45558c1680ab01544df50839c1a3d0a83ec5530a9e12542478fed8a1e2a020ebc0f909f231ca02ac9b720fa272427d86cb051e3fb402a83e501121aa43e781d70e8e1d3483f87f7163e2ca45c68aab0aa641e424a8b6f0dce42064ad8c20a0ff13ec14783e50f22406457a907b20f203a407a8aa7191e31dc684507d9fda419283cc54f20f2154a83dcda718e641e6289850f092a33ba83bc58b0b1a2fe414c8313061a119416c506385320c327dcc4991f71417651a8ad69fdb1b2c02a808920b90b063a3901880ab1b2c35489c9051e0fa402a8087058203e427c906320ca26dc3e78fed20df1fdc58f8b29146e2aac1278553088241da831c9b713920b0427c86cb01f201540368087097e0cb4149807d00e60fa414786a91c5e2a8c5548e23189226fc1b787a306661fdc3fd89e10e3634ae3e49068858326dc3658055010e34ac832806d097e0cac6598f25065a41bc70682c10372332483150778a9e154c231850f19fd0b061608439036e08b412c907599923d22837ccb305620acc21c800f045e0d3c8379070a0e7406463650719a1a058c1e3506f877a0efc836c27704e241ae0ef8c809a5726dc4df89c90a2a1b2c02a807d00e6021c03683e9051e1aa427d8a0b1c5e2a845548c63189234aa834c74d0dcd34ae48c84bf06560b0c36586a9123622e41d4813d1a56278470690171f6f076c6bec7450439015636589c907d20a3c354805501f213e40c38c731b4e281c63b8a37164626dc23186cb051e1aa42878fed0fee1fec127871b0f921d3422089e280ab26dc82e9065139201543a981d7137d0d6e287905e83af1b2c7db81d710362ee202ac9bf20ba12fc7928e0d20ca272436580551772075c3a2903704560d6c0b18d7d10310d6e16f835b20cf06e412b50379a8a003c0db821e9afb0d4c3008a8f8456038a0ebc4fb0f9e0fa414786a90ff231ec7db8b1f165204ec0a1813f1166388c55588df0a9e154c0c3850b08c6143c07a83c717e60cbc540843f06e1015682e84bf1e4a383483289c90d96206c4098fb70e8a1d1c3a68055064a37e419582b112aa35146868163045609c463f81dd1201015627d84bf1e4a1f3c1f4828f0d520b0c6598d7d030a33ec5028c770f1a40645538a1f151e153c2a9846303ae127c21d8439045a09640db800f016e058c81b858d00a935f627d87cf07d20a3c09d8143027e40dc3fb8b1f16522e3455588df0a9e154c0c384630a1e03d45f989e115021b9c2218d7ca06f204c27d84bf07d20a3c3c6901913c2004407a800f1b4e08ac68f850b04e208240ef832d120220d44aa4fb789f61f3c1f4828f0d521fe463d8b1f16522c8c0a1813f171a2aac46f8d1913d2153c2a9818708c6143c07a89d117e627845578a81206e110c4c68989114226644ad88111f2e3eda832c9191c85418e7a48f42a0bb41744e45061849e1fdc3fd86f508821c6c3e389e2a0bf125c540505d8d960fa414786a9136e14544df84fb1c5e369c5538aa901d203d463b8c49030a050482dc9e1191e405c3a3874d20322bd4815c7c90fed405e3fc90170ff534ae25f89191236238c30588dd205634ac192832b106e351482cc5ff0c6934ae25f847f1bfe0bc469581db1e921d8c10e4ca7994e17e282bc37f064d41565598d2ca0a735b421c4e539a8a0c9c729837f20a334341e0447787120e34827834706860aa41568476a09f39cc73b800ea09b13d453f504b8a221542824c7e304f114b629685330871)))) (q (q (q (ReplayFast.packedGroup 6 0x2aa451b8c49049e1fd43fb81a10e8a1a442f18ff12195436e0ed8218a1b326fc09781450d2e015407283cd139226dc14784fb0306310c717505b987a267a751c63d0e5e09e2097c12f137d38ee03e8c8e83131f3457a412f9392039402a83cd09f626dc28a812f0ece062420d818f02463e143d18287182e2a8c5528aa9146e2894624824f049606841108e3b039a076c3a988e18936238271dc2730f8a1fd43a2875304311d9e28a84fb051e1aa47178da7154e2aa4039807d18ee31240c1813d20b504be4e489b709f60154481891701ca0f3471d841f051e38bc5538c77025e1d9c652902d0e6532962cd86ea8ecf1d9c2b88ea2825f015448b8903025e0e5e58b88da825f015448b89031c7604f40a0813b136e272427d828f1c5e2aa46248aa1187a318c5518b8d1c4628dc20f851501ca0f342cf812f1c1a1a043d1824f205a1d9c2b885e5194a02b446a83971fae0694627836f13a222cc86bca43054943560338278914325a44c446b5866a22841ba412f8b3e38342cd859d00aa245c4818e3b0c5618a42fe85ff10321bac09786b5183200cc38388389c7706240c78f850b3e38ec33f50b7919e42da75fcebf0ff1434e14c8378a1a30ccc5f944558f5a200c10c821d08aa072a867c08918e543366a282dd055a0c9a865c067043143265528a550621431e003833d14f543164ac887b1315430e1328258a1831dbc2b890aea17f2aac2a550bd990e060a85dc58d191d42e60078d4505660cb285bc33511422564444423384e609e426d8232a16b0c9c196847905e142ce4ac898a846709cc33e8232a16342bc2b881bb0bca025c6a08e0d1a3d42be7708808a15b25644d24ffd9ffa0b5a02ac055138d1f663ec86ea80ab01544db4e6989fa39a2812d065204a01c403d89e0a0cb03a409f8182a04b3acc0c280e901ea050c4f04fd982de38d26ecc16f1c612b8e09d8e3091cb1f5c4f38b12822f03940c14055822e01544df46cb96be2d4a362c78d1f4a06be6ec87f6822f1b2c14789c880ab015436281af0d96045c4e4906512361a5c3e78bb917ce23942b990ad15c63f6431a8609214e0e1a7ecc06d023240941f78d8895c715cc34b85df0bca1d7c4a785af15c600341f78085204a3f62856c055035e045c362891b177215cc3b985e51cee3502030c3c700c20f0a855c4cd0495429e005800d015d428e2ba8f2782da3c9a08bc0550d8a045c48d506f89363f2655585529f2b0fa434b818518ee2a9c5028ce50f9e33ec3c8879b18f613ec83f871d0caa193c83c88cd1f293c8e3e7869709f60fa407c87a31e461fdc8378143027e2ca48508aab00f6339e5f9907c822f01540d790650f9e1b2c34b86c5139213ec1f488b9177215cc85190a7022e18ec31a878d0bce3c4c3fb858719cd045e36289c90d96039470681172152362416e8fc912a60caa854c49b010a31ca853c4fb07d203e43d187f7214b2c7c5948a371556237c127855303e2061a851c7cf0d2e1dcc2ed85e50b0e01740368d41015a02dc8508e0d0c7618d43c685e70fee339e673864ca1431f3c34b83e92116050c79144af895e427e0dc845ea13b1f140b78680835f06bc4df508784e62d1e13c84db046506be36581af1d3a2d1c4e48fd391ae05143e78697051e0f7428a87f719f62ca459189ed1556237c68c83a9074e305c0c1865500a602f400989f699ef2b042cb44d792ba135a5bac5fd0d8a33dc318812d16a6167c33f8d6f16e92d1e7e981af00aa1b14365891b0c162d1c2b989c907ba1454843909ba13a18d2843c0e5025a2d4c60b859f210e2a9c72c8c7702f93f4e09d80550d8a06bc48d860b0ae63f4c84d909d8cd63a9a84dc63519ae167c5a9509999de4062729cc631ca5425e189831105323752778ca79142206ca729cc3d074e26941978957112d352e14b829513b133661d48d4b134d313e1e980f90f460dd41bc824f131a0cd4226882d0dfe336246dc13b205a1a0a0d7c6cb07a60154362891b139226fc45c828f0a2a13ec2a78aa1154e2aa46728c77189206bc34b87cf028a19540c287f90b0e01b43a285e2835f2aa46248aa718ee2a8461e8c6315462e347118a3711721b143058573212e06bc46d8e53189e039477841af87a62a8463183a706660ea45548c49154e31dc61e8aa3171a388c51b80f90f4605f475180450e8a06bc3fa50978c1615cc45c86c5194a313c7068eab8b3e3a9a627c60b0ae61b142eb86351e9219ac6274e539ca6421c7064ca5827a05041e980f90f46093c12581af134e26943fa895d12b61bd438f8ca5045106be3d1824b049e1f243e68eab0ee6179405681af145e08a44ae833109da26844c483a306de228442686ff171d06be4f381af13ad4256115825ca11b166c3358cd31f153f4e2b98675205a19bc2ed87031f153c8e07c82851e452d1e145828511b7182c2b986c5168e38347e986351a82236a5a3c6c5012e2d1a791c7a31e45421e3628099168d3ca63f08caa9d573f747eb8bee9ca7182c2b986c51fa618d46c488db8cd6177a23bc5731f1618ec79485ff1b11015602a89b688a714342a7405580aa26fa174c13b1a1a0f1a02ace5300a907466868d0e80ab015446d90650f9e2724365828f0d52114c17483ef1b46413c23b87f705ba03940968b2909fa237c0e8817f05524232229c089210e413a174c05511b6) (ReplayFast.packedGroup 6 0x38ba06bc0551206245c03185ab09ae18ec31b8bd30bfe035c37485811781035e02a83cd00c627244df80d70b56105420d890309ae18dc2ff81cf0c763aa437541cf89f6073a26bc5ab137e272402a8903122e018c3b386e90f822c9c26b828d18523d7226bc05500c6245c48185ab137e1d9c37487c1161217f45938bc100aa16ac20a89c9137e13ec7178aa91892018c48b890301ae1e343b386e90f822c242fe8627164e1c6420d83cd0b4e1cdc2d4873f0e6219b440c800f222a135c3fa875318522d260db821889af004440d84fb1c5e2a945128aa118c62a8c5c685150f923d741398279185200b4110822d0ea6126c102883909ae14dc103891d08c226244cb8e21009207646c28a19035629ea584c15f16112c9e0aa8b268ecf27244df80550b56105427d841b01ae240c03183cd1e921d9c0e7c1cf166b30a456241cf850e145460b8aa918922a945128aa118c62a8c5c681ce8ecf17fc5ba45ab81ae26fc4e480551206245c03183cd051e1aa459a863b0c6e2f4c2ff8b49081e13ec3b38e2f01d203d45538aa918ee31242d586eb0e321604885818500e6278480b90190e9a1fdc5e8c7c90dcd16ae2bf857d001e206401f85ab13c22cc480b82c10fed2d2631b85ff17a618ec354828f0a2a0f3420f808917a21ba42c08b492216061463b8aa7182e399c1c54bd18dd615fc2be8713001e206401f85ab1662097c04486a909fa43c4073908a966b035c35489c9051e26fc02a8903122e1e3459a8bd10c4e17f46958d37081e13ec7178aa918921fec3a2875303be351425f821c9a6f1ba428a83cd083e40b469b876303be3b0c341874302d6253475d800e9d87077c3b185a70b52206400782b91d76254441c4d378d520a3c3a9849b193d34ae3c686a913920a3c28a89bf00aa0f347a486eb182e1bb45538aa918ee31243fb87c90f9a1b9c695840f01f21d9a695c4fd0d520a3c878808901e6039c0c2814113c12f463c680d70d5227241478515137e0154481891700c60f3431a870b0f823d24584871902762f4420784fb0ece38bc07480f515523ab462480730fee1fec4f08d2a97a31aa414780891d5a31f467d85510a9e1d343e48495091e13ac4f14b35937e0154481891700c617fc31a870b0f82059458440d7937e0154481891700c608d406b8b3517a2003c2ba809f196e18d25e8c1550bfe2cee59d8b08846b34dc31d8bd3179e01742b885731032016c375894510bd035e4df89c900aa240c48b806301ae0c847a48235083e362465b8b758c6a1c2c3e043218ebe166c2ed85e30c4e3dac33f42359e923b0c2ce859f001e15d45ba881905721f04386883881af002c00685ff0c6a1c2c2b9911d0ebe166c3e085e317a219fc39c80d901ae447c18c8321046a255444b8937086a25c288fc41f015e447c4aa821104ad447e179838aa23b17fc31a870b0dd5446e68f8fe920d944660b78df2a22f445c614819718b615fc37551179e9a385a88ac06d19192f06816815f1781444e0368ac49fef13e407c90bc966305ac6f945818b4e16a42c0881885d7003430082eb166116862d085a31fee2062888cc5b03b609ca887cc8d221b306462d510b828a236a26bc517066213bc26b510992ba256c4f151079b3e268a7e6c5171f9944161898311058e352a881c5890e96172a880c959130d22ce45989db16ed43fe03e8bf2a1fb051428a90bca1f7050487cc13d191d23860e688e103b543de3a2875303b609cc13c821d09b6283a80fc745203d073e24d81cea1eb079c035504983b605a482481db02d209c437582510ed6086a879d0190fed43c614786a90112061c63b8b23140e28dc3d190dd18e61fec3fb824b08c6133424a87470e9a1e0c4f150ef8ed61baa876c1db042d43ae49488389f57165c7d589408b23274c2c889d0a1d31dac873c7630dd543963f186eaa1c7025c72b4e5b897a076c04b8e5aa1c3033c0b8406380c6271a0bec959119a2692097c029015d018e0be8055025e10241fe8403080e03941e68063137e41fe14786970112061c63b8b23136e1f3c75f87f70e8e1d3483f406380c626fa86fc097210305a40ed907a8ec3025c3b085a30bc541ee3b9907a80c701540978409080e0a3c0be869707fa100c48180e5079a13ec85489b71e461dcc70680971cae018c03385a320f7086431e8fe9837234320bec9c702fa26fa15dc2bb086a3e264ba899082fb01540978409080e0a3c1fe840301ca0f3427d89b702fa1aa4044818718e641ec5038c77092a2dbc5c68b23202e1d1c3a686e7203242020bec12f02de0154481891702fa2ef6706859f0a5f19fc3148ea682fb26dc02a812f08120ff42018903122e3e240be8029015e35045de87730bfe034c0688fe90cfe166c3e0870d0a5e255479cc20f096e3434138452f920214bc24383ca872f305c6b2850b091a0f2c4aa848705dd05f665b867f0b36264c79c85e4825f271c4df812f024a0154209817d1d123f4c4db417d938e26fc097812500aa104c096828316a6103c07284fd136e01544818917079a14542a78aa718ee43742cf83971cb205f286ec6a90112369a1cbc59f072d04be09789c6a1b32ba45cf50d1a1a22a027f8c8d517f104be02a890301ca0f3409790d9083a063c0918f851fe226fa865caf7170e259a7f8c03f050e13e43d189b70a2a1f3c46b8c171546)) (q (ReplayFast.packedGroup 6 0x3afc3fb87490e9e3f6a8aac7c504ed454e6a98276a2a322e4463816f079535e6238804f1af135c61028d6108e2013c6b8514f8e4a3612809c73920251d0639c874104f145363e287f6a29710dc21a800d02c60d3c8388e4f078145260c181870082053c03c89fd93ae27f28a3c59f001d11de3588476926b1cfc0f541c7926a071c22f514580de01e45f951438b5e17828a0ca2514113f7e06e8fdea27f2954149830885cb03144f042b7868a0d0c15b82b908720b94007513d855a0e1289dc06d064d44e65538552a26f16642e550f987ba135c07e8ecf09ce060c03e90f914fd44d63e487cd15ed44ce28583c6a2630edc193512f80f62762896c1df169144ae0b18e8081af059406b51298b0a1792870c0cf21c200240995127971a2612892c1db00d5448e2ad8eb70372095c08a821aa24301c45f9511f9502446e55a856c85ef0bdc1d251178b3e445604c85e2a21f22d407e83d31d9e1884036855d0bc9442e7458256a1e340b433a87730aee176a02ac055138d428e24d8312a14307640ff507f81e63cc2839c7d10dcd017e02f800e9fdb2fcc2898feca0db1c940ec50138e8209ea7a0ccd7100705ac7a0445590061ecc60c8454a0070a342db4fef86220c4c164829917f13f4e37f844f19d13e5605083289f27144416283a89ecf0b141d14f478c8e170a799c7cb0f8e399a773ca0f1ad53b0e16081969d53077c1394e678e9a2bda713c145030a31dc5538c750a9e123c6edc4951a6f14345404d2b83b609d266cc73f0e6a176a3b0c1df0ec132360548b6698bf3ccc2f24bf198b602a40cb4bd38ae217925e0c1df04ea419c2964b8f8c6a19a42ed405580aa26da5bac97313611a5e34b87cf051e1fe463d8ebf1652050c09f80f51556323c59dd09114fd27362478495184e143c53f497981f23d1a481c0f517e5236e5558ce6916708b4507483182920b1c1d44761831622ca398c1a11c2d1aa62c186348d23139c5404601845a13922d4c22d04b916062c386548afb3d7461485ff0456347c0dd8ee689af01cc0a0818486431f840af8a0f03be400c81842c183be30a406bc22b04e5018e0498f6680ab018c02a83cd122e240c4e489bf01ae100c1fe840909f60a3c19087cf0d2e135c31d86370afa41fc04480e901ea3e540a18bf313c241f45548c490fee0b043fc457d89ae1a5c3e7828f09f615c42ba857d001e00fc37587190ec2126c854855301d203d455489e120e515f600680b701b6038406f899317be01b405790a12235135e34b87cf051e13ec3c686c50fee123424d8b291e462aac46f8f490a9e419428581df1cba33247ca8253027641b2190c4fb06421aa404485a909ae18ec31b8bd30bfe136c88c8ea9051e13ec37587190afa406483c8aa718ee236c0c2457d851e33ec09d87e10d05136e2c086eb0afe15f4713800e89af0224354828f0f1a135c2ff85b71e921ee426d87f719f62ca409d8aab0a9e142c81844db8f8a44640b784da8b5313ec07c90f089b71bac2d4873f0e6240c4139800f09b6283c75d45b78ea6168624d8dda89af1e341478635213a1c2c67d813b06ab40b43404321846a0bac31385fd0bfe32dc4c985db064235042ce859f0dd602bc40c870d005a20e2175c63521462cea06bc9bf139201544818063079a035c26b841508360d5431d86370aba179c17585a1051a0a1c88b81df0ec62c242d3c08f1e85168634884fb11ae1f3c71785ab15462a84554879b0f2242dc6728c3d1892194c3268d9d0ff2051c0a485890b1616dc4bc897d1b3e2e3c41842eb80aa018c48183550c760f344e489bf01ae135c2ba82eb051a316c0548c8c85d70154031890306aa18ec2ba8571079a27244df80d709ae273431b841509f6106c46b87cf0a2a245c7178aa315422aa451b8c63187a31246ce89a712b6169c3cd82eb13262dd2175c9390c021bac40c87190b4220ec17584611efd169e2ba85710f9e0f343fa874516ea037c2d3825c96eb003c0498f928b4f235c3e789a70e3e1d1405b80db0c02038406f8bdf103202a42e88cd90e9e3f5c5f84355939226fc02a83cd00c6240c06b84d7082a13ec20d88d70f9e14543c685a70d2216ac14682871e921ee438c81df0ec62c240368c29031602dc11582730e720d542f38b750a962a8c5508aa5155242dc6728c3d14aa3124329864d1b3a1fc40a4858b0b6e256c3a68fce96eb1a443e7848d091e12546b589550372247449b881b16ea25744ac910919de1d3440887f10b1621945c5d01316452dd66ce8b8b13110d561aa863496133234459c2190ecf06dc62d4355801608ac0a8858301c641b440a84d906a916ae62f8e2e8b4f01541e68063120627244df80d709ae106c20a85a7051a02a43b9910e8b4f1e3427d83cd09ae235c3e785151c5e2a8c5508aa9146e388c6318ce5187a31246ce89a71f9a1fd44ad89590e8a1c7c2d58f490cae169c31385db0bca1cdc39f809f0316003c06f82728b4f18d42ba85a7001d195e2d180930bc5169e27d88d70a2a08ac2d345ab8f1a1f043768b170ae22bd42c386350bca179c05486571fae051c7f745a78e3e02dc2d3832f02a2038a2d3c3a3074e012c16282c91a962504459837089af235c3e78515051e1a5c0a284d70f1a18dc2f3865315d634645558b9d0a9e26046ce44d78d2e0a3c3e78fd30fee13ec59481cf9556) (ReplayFast.packedGroup 6 0x756143869b09f20754868823b066e2a0453d89df15ee2a640d98747048a28e451b8c5515462c7c488854f0ff2267428d433789f20cdc2658c910a9e4614122423b89f203b41b28bf312262a045b184cb18dd075627c82870d3608ec5bc8a810b1e03940768ac5191e001c50d8af513f607543a387cb0b121fe45948b23163a2aac68c872d0a9e1434287814b0caa211449f458f89f20a1c34d836f1a5e299c71182451a222d6467481b31222244c8ae87471422284c43a858f156615bc2e1423b89f2277c5f981b301da34bc12242398f261e743d082870d3608ec11c91951bca0dbc5338e231a222a8c5ac854f1222244c8ae84cd10ea2a0453f8ab515ee276c2b787472305379609290ef158a232c4888b6313da0e8c1d284cd1af7030462e4d2f947229a41b781251e8e43ba675c2870d36125424780770106022c036848d1bca34bc51b8b1f0fee1fec3c187450e8e1d34675821d043e2bd40de81db1af6323a697c08300ee123c24a8de5232a0a1c474869b060e0be417f8089060a022c036848d1c5a34bc274853b15022fcc05b8223234e020c03b8bf301821a6c044806d21de0e848d08a75222631248c787470ff543be1fd8d149a5f0a1c697824f034243b666490ef043d34be8ca80e501762fcc0038a8113f61334697854f07f62a8463183a30742232c0a64e2da32a088414384f91c5a03940768105158a2fcc54084cd1a5e153c8d48421155214d40ae8c49229a09da716c24f06de06848b28a6a9bcb0a1c474869b092a0c1c18280770106379427c90ed049609240768bf31ca21fec5948b231556315483e8e2d122543b651c8a3718aa2a8c58f89111226153c3fb899d1c5b22b44d94de5850e23a434d8495091e0c1c17c8089060a01dc041808b00da12346f283fb1c5a13a427e8a8113be2afc5f991a121da28e462a8911119226ca876c0b72336039408e8247001e068487651a18d36232c7bb8f32a3371a6c56280ef048e06cc370874d0dfa1fec5918c5513d224444628bbe9c5b0a1c2468e2d1e8e09240d0821f0e8a1fec5948b23155631542a789111226145446589b311562b127a3ca39146e315455189111226153c43a88cb118a14345628a7f114e276a716c0e502220474125800f146e076c58f8e2d04393796143869b091a37947a3815703b6065410e80e50e8a2fac1254f479e8e2fcc5408d2f1e1b04447864d2f9a2a0654286813b02be153c4658d2e9e8f02dc007811d1a2a065409d815f119624445ac8b63146e27b412580bd07493796143869b091a13a429d8a8117e602dc7a381db001e047468a81950276057c79988cb1bc93d1e10b821d03421d143fd8b1f165228dc4f6824701ca02e405e83a11a29298e0ed8261001e04740ca48e98d36125424782ff01120c1403b8083011601b424680552332466c14388e90442298c7a38b1f165228dc56d8aab0a9e13e4274841515023bec4ef8bf30d8203bc2f691a1048d3d1e11082870ff61d1410e821f03b609840d09163032a461c27c841494c708841438055092a123c2468a630ff61d1410e821f03b609848b18195032e102420a86c1020a3d1a531c53b050e015458f8b29146e2aac12580ef17e641f44db48e980da022c0418077060a022417f848f092a1a6c8cd828723320154531850b0a7623a420a8efb0d8241842868a8113be2fcc2f68f3301de468c58f4f338d361fdc79987faa34728dc56d824f234318642af81b2a0c3057468a82710222047481748e98a76142c1438055020a23a461787f7163e28dc711824b232a0dba474c055020a14ec285828711d23d1c3f28e2582be09da474c40902ba23a413b83c70f8a0cbc3fb8e2506dd3d1e29d828721a214341b78a6b147631248304a6380da022c0418077060a022417f82f9091e125434d919b050e466402a8307234613e408291a121a20dbc5318a6714d6388c6318d111476312455183a10746093c1258e2f0182323c6488e51162a1b8437186fd0fe63d1c3eb51a1881205740ce91a10d8146a63e78c710fed469e08e800f234b076c87351a3882a3bec36091a3137d439e10b821d0e12439a8d1c2870d3613f48d0c54f155231243fb919f8f9e26da675c7450e8e1d3410e8af703ba33ac540519d85720e328cdc48d03c7078c8cb86eaa3333a1c02a469b8d361a9c02a50d1866243428cbc1bb0ed71dac10f519589a2031c4ec5193824209728c8c74d0ff5463e5f98af7017603243a6855f0ff6300c30c518d931646065348b9083c71d8c10e821f03c2078c8c0518b8e8e1fe28c4c0b917dd461e124854f230b28ec5545183908e170a8c0c1b9036e45fe21c800f098602dc4ec4c338f1a2e9c619517d98520544091917d0a5a06e468f8f490fc60b028bec22b04ee09c43f182091e92347a8bdc7770dee1b9a8bcc8870bf63e6c1a051779c0e086a8bac8af121d45ce8b980550d561ab43b751738d461a7c3b751719192231c0b7516f8f9e31ea8b6d10315ee41de5289076a2d7096c8b4c1b7041644ac138516781822fca8b2c21f189238b28b1c0d10062003a8b0c06d0439071e0e38438a2bf1be41034ebf84fa03e404286ad1e2e31dc6e58b2316c2455c8ac915d22be2fe489a8ebea2bf1ab446088631c994576454915b90d2244a8acc8bb113a243a8abc79d0e9e1fea75fc27d01f23c5c63b8b23010a))) (q (q (ReplayFast.packedGroup 6 0xf342018419051e13ec3fd8b1f1652388c46f8aab06ea060c1c9854ea3f3476c8fbc59b23bd47d635d891aa3e7106c69851f195ee2e1a5d9c6bb1766027c8ed859b23be264c2f251ef9f7a13b4114501d8526407280fc41d04712ece35d8bb3079a0f4c7214bb3938e26fc02a88b50a0a002c80f8d41026a0a1435181050f42476c2cd86bb23be2eca80fc9bf138e0a1402a86a3020a1e840088505116a407c3e2902d0fca1fdc3768b1f146e2b6c5c6824b0c4218744c58e371c8a0324441856d0bf62b34557501fa3b6166c02a89c70f4204143518285116a47bc1e991df0a0a002c09a86bb1766362485489c89767407c2f2803d0e8a06845d9501f852600ec1bc901f0bc947be35d89c700aa22d414286a3020a1e84475816f0d02179c30e8ae111be3c5c8f6c403123547ae8f386eaa3d335043b785e4a3cf1ebc40451e5a0ba17ea612cc251315478e1fe891a956308a42b68ab1145d47862f291df8af21baa8eec79f0ff5476e35d899323a9476602a86a305161fec59488df23ae476407e8eb2a3b3104c48d51d78d460a2c3fd8b29155628a446f849b07de081c10285510aa631f40c3844708da131402480eb13b147562f1802f0bb5474e24a84f50a9947460048df1239f06dc12c51cd830606140758071191d472e6f88196996b29ec65a51c98e9a1d1c8848c2718422b3c5b951c789fa04841c451c580ee3cba8e1c64d0ca601342cb51c1902a0d1c7488385023a0afa8dfc3450c0d46f617383c7068610e28ddcf7b032d01fe188830b00fe0a9a8dcc6170c3a46de00f856ca36b2e1c4b451b39abe2fdc49351b181ca065a8d7ca811a962fcc0818378a35b13dc54051ab89ee27628d3c0eb17e5468e03d80f7030d468646f8f16a33732cc1954fd593aa3f528cac8d51a49463e2b185cca30b0d141c2517f88b2072a8bcc85d00d216ba8b2c34b09c945360659178a20b0d1c1e34a91879e441202fc21f043a033c018805e919b075440889590bd623345484f7d833a066c0498df082b73da46f8809302b60672784c6870d361a2c61c8f69033a046c7bd4e2d9b5a093a0eac8b1113e2042083c1d5020e27226f2c6c11e0d34be46b8fcd14fe323c0a385ed0ca50c1645a8f7c85ff1f3c360823982be0672083c2390d36075418382f905fe022418280770106041c8a68d2f082237945ac8b6316ae388c5c689ed187a26ec4648e2d138645944568f0906e20e8c1d2843d098a02e44ec4f09a1a20ccc7a389d10f461e7c6504d2fa29a08e434d808903aa0c1c17c8305010601b47848195027645fc4888b6316ae2d844f68ce518920e944e189bb02be1f3c3298655019616e4697517f83aa45347dbc8c913753c268a68239011602240ea830705f20c1403b806d091a03948bf812502420474088800f1f6e3c228c1c1db04393c263d0855b0a161a6c75b918312262d8c5b089ed18921fc429387cd0f9223241d483a301862b7c78451838ab6142c45589b5119224440ed8b63042e27b422c83a3065e0e128bfc0e5229a041c11c869b03aa0c1c17c82ff01120c1403b80831bca2d645b18b571c4627b461e9165938626ec45688c91c5a0dcc1bc843d21a1453604481d5091a40a62028ceb8a4a156a083c08903aa01b4083840502ba0672083c08b01120754083890d88223bea083c1d5137607544e1808300ee0c1404482f90472232434d830712222d8c4f68b57187a38b44868b59171a388c17f88ad19d610f47a3837106f21e7c0834ceb83aa0bfc182808b093a33ac54484ef14f538b623184691aba0e8c682914c921b08e418283071192075417c82ff011201dc041808b13861a6c4888b59171a388c03687a3115a1414716898b121a3ef41b884d3000e27ec5f98b6313da40a45408463029a0ea2814cb59146e10ec220843d02be065c0728f85049a088475b9028921b0414457890d16b22d6c7118adb06e60de43108333066a13fc2b085b517e643445fc846910a14536061800713f605327bed0d106e20dcc27780f113b13d1e221843d1319041e19981069c5b1a6c3d188ad0a0a244c5ac8b5716c2388c5c68ce5187a31241bc8371131a262c0768443110a134c5f98b8714be2a041a0846308d2232c68289690f8e1e143f885b90c9937964898911115e232c35b4d2fa0661fc2662c3a9198a2442675c08900ee020c1bc837101ca43442028f7c847307544e541e383821baa0eac30705f20c1403b8083011601b4246848f092a07543b8821d043e078c11c81bf038223a60ee81db22fd08e6045806d0ee2087c044821d00ee020c4e38239037a23a44e0493f83be1baa474c8e909fa271c34e87a91156244c5ac8b8d1316076c00780b717e62a044ae89b88473022c0368771043e072c0188089043a01dc041823911d224fc35f81dd0872130c5408bf301de17b44e08c6f8f5222ac489861d14cf2b7c5b0493f91d2065c09d89c11156244c5b189ed1a2e057446589b9066e0ea2474c7710b1f1b2419ed0af03be34fa19bc51502b908e6044869d0d26444a0f1c08b00da123424a848f00ee020c0f141d5892a123c03b8083011601b424681e311d21a6c24a848f060e0be417f8089060a01dc041808b00da0a1c67587a10f3a1e4c11c81d5024a43bc56288cb12222d8c5b089ed189208ec7c689e119de0cf40a383a484771a6c3a387cb0ff1) (ReplayFast.packedGroup 6 0x32ec8f7440789f60f3c24d8553154628dc02a81051fba22d47234397801a1aec8eb80d71766245c24086830b3607aa134c9c904d20aec81686ed0fca1f141c98803038a107c44a86bb00aa26fc3cf88b509f638bc4c98aa315422a945548b8d187a2954624898b1c6e26343fa895712b20e5c8ed85e50b3a19d43348bc90e161c4c40c8e17112e391c0698bf0872f14541e7806d0152126c3a48af515ee2be47f7881f10de235475642bba1160712134cb31038b0e4c40186bb00aa23ac8718e43079a0ff4203828f038a3f6488c910f00da3a1c67c41c5a1c6390c203828f00aa0ff407e83cd0d4623ac1c988030d76167c2cd859d001e071403685d5015e3acc63b8aa704d23ae430180df01c2035440c86eb05760a3c4df892f072d0aee0dd825684d31f148168cf90f1a1e840dd8e06838b0e4c2cf800f0b3a438c7218407051e01541fe80fd0d4623ac40186bb038a0d4c07088190d0238c4134902c838b0e4c2cf800f0b3a438c721840700aa0ff41e688eb10061aec0e283ab05de11e424282bb04e21f14147822b0f42397467c42bb9d72037c13d41c58726167c007859d0b36438c7218407051e01541fe80fd0d4623ac40186bb1caa071475c860310321bac134c5770576179459491a10ee507161c9880311d60f2c2948d0d1caa167c007859d21c6015472183fd0d7640b4334826901c604e40e28819112e25c44df41c5838a15dc2f2870304b5443e34191db20593a5e006859f1d2d438e47586bb0812246a845c39310061aec20f800d1662438c20e828d050e02a48e54b318726200c383c8950d761c1c8f0891a8e0f107c0068707137e1aec48b8b311bea272278bc20922ed2cc635d877300aa1e7c3518895166231dc56e910e9663015447386a3112a2c8c5c88dc123ba1f243e68fd500aa22d43cf86f3131a13ec4e4470780aa1a8c44a80fd07261aec14580af1e2e281c63b8adb16461c1c2f2855d137e27163cf88b50c411c1e02a874523ba26fa15dc5770bca1d14383870323ba0aec41c441f87261aec007859f083e182c4e28cd7205a15dc75349c580aa107c46e8606883f1aec1c9800f1b7e167c44a805512362cc4341902d23b63504031828b083e422c4e251db8bc61c142ef51d9815208e28ebcdf10335391e02a879f079e041428289c9093635945518a371c462e341258e37131a47bc72391b2a1c706740ad82810151422e351879f079e33e46e08085163e2ca43b98adb11be443a44ac6bb129e2254473891a9cb3003c6a08e0f8b3e178a44ac6bb129e0e4c02a89c9138e26fc6fa83d70a2a1e7c72c849b0aa22a9c5548c771892383c2cf800f016e39ec3518085030a468c0a08c8f11293ed66c281fe9d5b269c7da89a49c1f264c35d894f1392271c28a8e590bc6176c70786bb1bea015441b8e7b00da126c1eb86a31ae603941c64e598d76253c4e389c90a2a0f5c6fa89bf072601543b98efb0d46422c8718e590bb63ab400791990c1643c40b28e8b106e335c0708c0aa1171aec4a789c700aa3bec3518773139214541eb8df5137e0e4c2cf859b001e246c30586eb0aee475a4a7c9170826253c3b989b70a2a10541e683930d7601544e389bf1d5a167c2cd800f0dd616742cf828f0d460f3484591d78bca01b48cc81bb0456442a8ccc0fb09fa369a845c5770e261c2c40c86031d721f146e090851c0d3ab602a879f051e1a8c3b983930d76438c72c85db001e02dc0b286830cfe37cc81680d519f61c4c38581412116347a6dfc16b1b7d2ece0b28de296cf082412b494f938e245c20a80550d46104c24d8289010a0f348cc894f01ee47f46b9494f882a021420986bb176522563518289010a475c3fb874f0e921f2457a43938d76015400891db0b3a271c1c988950f423b545b3828123b2253c1e6841508261a8c07d808509362ecc6b9851511cd253e1c986bb12363ab43058029006a00cc41c894f0bc9476600580091b12103c8cec2ab21693b5647591e296cf476c2cd91df0d76002c8fa4895a3b6002c35d88951a8247dc5b34ead923646743054bb385160154351891b23c60f3420791d909361d3c3a489b70a2a15446b98aa7155203ac63b8c49030a1fdc0a087c917dd225635d83e50726002474591db138e166c02a8ed50f3e2ecc37589c70516015435191db0b3a0e4c00586bb0af21c0c38685e500da36240168839071a0e2c3058819079a0ff420988951d5a126c2a891fd8a2a26da20cc6750cf210628fdc49b0aa52ece1c980091d16097c8ed859b17653b560048e8b1bf63cf25d9c1c30dd51a46279869095a72aac2a8441984e6120413b43938d762ecc1f28393137d0f96004809f1be2345a1c9c393138e015445a879f00221a8c07e83e508323b5414580851e2e1d3c3a48cf9140e388c56d86210c3a1dfc57a8ab315a615b4406829923f317ec06583729dab10643a28ed49c871aec72151f59a822d9a8f0c41f13913b568ed859b00161aec6a091e088330e4c02a80fd138e1a8c3cf91db0b36002c35d84191a8247844e380550d461e7c1c980fd0ee610661458ed51e2d0e4e4e391db0b3a002c00486bb1b1247e42f28745083223ac30582b3216a0e4c20d44198016362435d91f90bca1d144e38bb3001210646f88393123510660058d890d7647e42f28745138e47cc8fa839380aa03f435188b50f3e)) (q (ReplayFast.packedGroup 6 0x249a2eccb8f0d6e3c747bd92f323b63b0438185d89e3b027c78e52f3971e1adc974d02d19ad3b9643488631a4d38fe4318ee48b4b2e3c2d2815f0d6e19fc2cf8f850c6d2e3e2ff8063196d16960af86b71c7e16949748993171d4bc62ac8954a5df0bbc1e545a582be1adc34186810b3617f42ff86eb00c61c0c2d24e3f8d6e047c7c2862b1ef638fa976c29906e14bae14b80ff180e3f5a5f2cbe504954ba62b886270dd6166c33f52538ae2189c9295069a0d21fea96ec55125ba153a973c7631e914b964308bf8a5c72f340ca52e1881a066296bd0790aa2474c27492d6a5bf0b241628940a5bb13ac27b92d6a5b721cc40c52d3921e24447bb889925a54b664c089a4a5af123c67750cba1963dfa96ac4c707454b4e4318810a5a34b1c95b86ef0ef64b3e3a386e6a59b4064373874d0fe14b2e3508cdd1b814b26072813b032d4b1e43686a71ef14b1634386c710da3de2865c42f127a432a961c6b723754b062348310a57f1e8c63552bd8f362bd2245c48b07920f044a3888f11f54aee45688ab024a0e2295cc3db10da244295bc69b07b621b44b84eef86f23bbc31052b5837606e429687f496130a34143825704ba1c3c105821104e606540cb902d1612105436a89cf0f792c261468211032e082c10a82871f4a1b5458452b389f61e7c0d74fff860210fc7ff40238046112c4178ffe980b2aac57047f38f4230141278a39146e2b7458f86210de21fca602c6f50dfa3012958c86910c635a2957c68b0f1e17a430e52ad8a22152423283a8a557219440841b1849e092c1148c5d145e06c44f3433993ea0ce453c52a99ee229fa953c49114fd333e3d086a1050e333a952c28d0d360fc40458551154a48bc5128d11040a1ca42e552a3868a046460552a1851a1d4c34d9296a53f0a344b8529d959229aa94dc69b119616243e58654a53303a41b95297922630c43fc522f90da022c3a9869b154a2a9c5548a2514aa344462a8c49040a0c4c18885cb1222244c3fc804f105221d4323922ea52b33743fc52938eba1dc4375821f043a06fc948c1dd205e08c421c52358eba48d2355cc5512211a7e355869f00a94a3e07d8182a51b21542d652358ee248d4375528b902623f2944cc4512211d760ef875d04394a1e92b825aa50b24446228550a507087c10e81bd205d4026686827904ee077480452819c7603d46474e3b8306061c0208e3aa4ff06e40dd8d0d24fb40b43fa527b80f62fca93cc8c1122149de3bc8787048d49d64808954a4df0aa4156852124dd49ce408888106e60dd422282a4a4e3092c603cc0706f149be3f38d0ea4db0d04935ca61102149a60198632989f0fb43568c4ea4cf00240068130a4cb1e8c3fb4c4f915a141462788c5121d498e8d08186a4c31e144c2525f81ee01ec0c0525d845e095a92dc3f90ab54966463890ea4af1ebc37552559b9a243a929ccab0dd54946489915922ba218c5fc524f8c36187437b856ca49b25644d04ff18df615b2710c5630abe388457b8ff08537126414d83129f3713443c38f9aa43b487453a4ff1919e3fc2925c0cb1f35492624b84f30a91491e421884f0b8d491660880150119490e3d488b51315490627f8378a47f2e244b3523d8f1a1ecc455861ca477087410f81bb036e1bac0f0800ea473229c4085237817e21e402352358376087a919c86917f148c62b68618a45f35842e58a7d15761662916c5fd0c6148ae53e8b3f10e148a62b08616a447488c487522781ca097a533c90f14ce1882238c46508e207fa7cdc887067e3e6c2fd522596c2243a911c9a7244330f45ab521f9a82087290ecae90ca9486e4f68aeaa433296418645d787ee3c0a11ac6b10bae08d2822c58d0b16411290bc87b13b94856156920ea4270d0c1e152118552483e1fb838ca41b305c4f9cc45121d02364e889f301192f7e156881881b718ec31b8575001e037c07080db17bd42ee4888913114a3e3a3d3d0bb0b8d1e5e3cb87a715ed482e51d8b9313114826408895d19dd481e53086e6a40b297453f52039132243a68ec68f1a39480644c88bb121547fe2e385cb23ef1bc42b742b5856a003a789c59b1e2547d67898cd6a3c70fe48f0c3431815477e0c291a19b9a244a8c6c8a511323fe416789da87430e841d48881067d451e436891295071aac541511d88163782887c4f10a062a02871c4e909ea2a02869c5211b7942ce31a908b8ae623b2023c841008e277281dc8992165407e1fb82dd209d3e8e43a8fa29ff30c44186843f054d3dde43488a512253ab624a85529d0f1fe43fb87471f19391e72387470ff22c8c62a89e92076244a723cf8d0b321fdc5918c5513d2391a72ec80b0b2d391e2e388271225390e3c6863a99771ac433d859f0b3618d431b8575223a003a61cc5d10c692dfe37e802319d11a6624d87708d1f1a643478054966322a48694af98b163fe24b8cf770ff1235608f86c716fd21be03685cb00c51fd649f82788e0f098c23ccdfb04b5107e02a86870d461a2c61c901e880f2574277918d1db50e5e34086830c06451a15dd02d194a1a0a134d02d04de07046b541c58726200c0e2870704d20e4c40181c5083e225415d8407072e26fa203c8030d762fc4054823901aa245c3404397939213ec02a88b50f3e0f3c24d8553154628dc7118b8d13160e5c082824b080e13b435a878912d2) (ReplayFast.packedGroup 6 0x1454092823f10aa204c45c85a500aa1a9c4888b6316ae2aac61e815f1a2e30a433e87c5134a159414393090af9159602a805111ee23cc11f86b70536057c42a81251a2e30a433e87c50a2a204c45c85a5258e4b443c692d70af90a6e2088f06847f1adc02a83cd07aa3c1a0f3c05111ee1adc02a81e7079a0f6c1ea81251ec5079e02888170d6e079c11f8e4b03ce08fc2e4812300a223cc47b883b1172169435b815f1eba066c03684170ea60154353891116b634442e6855d0cde172c5ab8c3d16c627b452c8b59171a18ec31a878d0f7a3d2461985e70e321f2485b88e11d6a20ac14d8565092644244c248e193b62fe457a8abf0df60ebc4cd89848cdf01545d3863a847f014447b88f30a2a079c45c85a50d6e015411f85c90d4e0a344888b6302be2aac7d98f048b93048c35b85c8847f048c35b823f0b931ecc31b866f135d08fe091805110aa23dc45c85a50d6e01543538753253e1f140af8f5d033619f42108c60846722b427d8c471215079e02888f311ee22e402a81e7046608fc28a827f09f2153c5538c55121622b44e0423f83ce272a119c6b7024a08fc13f815f046508fe0f3805111e623dc41d88b90b4a015411f87510e9627044e58515048213f45518aa1154e2e3461e8c551216480445289f517f229f46cf8b650f2e2dcc4d08c210856250211fc23f024a079c02888f311ee20ec45c85a50d6e01540af82330a2a270412084fd15462a845528aa7146e318c61e8a251a2231544859201114a27d45798bf914fa2abc5898abf16e60ebc2e4855d0c761e3469f871911c2252c2b786e30fa9252e00f8f3091c3269c4d28d9f1282069c788848f08ea07fa1d7c0530b321c8439389a680a7014c02683a88483145460b423f824a014442b85a50d6e01b4045840d064e06641558f7a846710440cd41e780a223cc41d88b90b4a1adc02a86a70ea60a04488897116b62d843e487cd1a2231248ab87fb15ea2af45df855d03ce049472141e780aa22e42d286a712222d6c688875300a223cc14089710f9a20ec3e48b611892455c57a8abd177e2acc42a87c50d6e057c33e87fb16c628a45ac8e2311ee073c11981cd03ce065c3398f85011600fc89b41e780aa01b463082010346090411f8b310add073e27c828716c62d845558c491c5e1fec0a6c7a3136501460288f5d1296079c14385a500aa1a9c0af88b90d6e2e8c0cb83cd01ca3e14089812509f205340ed80670ea62ce40e78d43136623f420091fb188223820e7c5a50ea60f3402a86a70f8a1f9494f87f910da2ca40e78400829b13e401f83cd050e057c45c90870f8a19d43f2806b05860ebc717851515422aa46318c4907460ea47438333140605320f3c0511eba057c35b8d53032e044c84380510d6e057c0cb8f851aa6079c69f89af8eb620224a5c15f00a21adc02a8ba3032e10147c289af1aa6252c47e855721aa350a4d7c6b700a2057c0cb8f851eba16945a389af05022cb269cc4bd21cd2d1e3a98b2d897a46924d7c5a500aa01447ae867310da22e435b8ba3079a1a9c4888b6118922d6c688815f032e044c7c2811f080a25c43fd87c50f1a1ddc3ce89af011644440ed8b46935f01542e685cb0aba1c8491688fd11c919ce35b8417033e3e147c3812480a319cc6a986b700a2017402b8d4300b2015411982790246066c1d888fd135d1aa602a83cd07ce3f92339c0550b4a22e402880b5011e1d4c353809110da017402c805700da1adc33987c50cde1aa497f86368d530154092812307ce0a044b8467380aa350c13c852711fa149205ac08f0ea61a9c048886d007e0034036828d07e2126c94f8911254a2d8c5ad8b61145234446248205040e34e443793070ff5014603688b90b4a015405a85ff1852318459686a90d4e1d4c339828d07e2126c94f8911254a2d8c5ad8b61145234446248205040e21bc2e687fb00a24c1e394846d0dfa1ddc6c24f6585021e8c7b24673816a17f43398f8500aa1adc0cd840511fa26ea354c9cb1f0a1adc5e780b50bfe30a4630849b00aa0fc42fe8b2d0ce63e1445c87b10f6609fc27e8553154e315448588ad0d6e01540cd83fb11fa26e205acf8500da169435b863702be02d404d8bcd260e1eb469f819b13721aa41d890308d531aa402a53078b4a1adc7c2863703364c1c66b902d26171c2c31a5309850e1ee4816530780aa1a9c45c886d079a24445ad8d110b0e171c2ae8634816b057c35b8f850c6e01b445c80b525ff16943a980550d4e1e3435b819b079a4bfc4368401082e3c141468fa50ff62ca45918aab18aa2f6c2a78f6f092e124428692a8a5ff1a9c4888b5b16c2344462485cb0fe2161c3e28cd6816b057c35b8f850c6e22e42d287ad1a7e1ec43d987d919ae1cfc0cd930913963e140cd83cd00aa09fc98380b51e0a22b497f8c4512154c2631b87ad00aa21b44dc8401013a1aa647e88150d514c1e0178634a60b015c02e8cd6a607315495c53019ee2244297fc4f90a9e142c13c52fd88020c9a59cc2810d4e22b42828b38a5f72b245b052f980aa1e3466987fb171f22b466e45d998aa243a2d2c6b70b4a2e3c2ec859f0cf219d47c292f78c6e494c31a447f85e211fc242827aa5eb126c8fd8c41040d4bce5b28926a3b728a45b14f1d95ee2db457a8a5d07ce25744ac8d9f10c60d044858b591c462e341b8898d089a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x376a5dfc28711960f6c28a854f23522a9c3d08bbe9c330a1c02a87a10d1626fc4db84fd0a2a46a26fcc1bd042d371e874821f043a06fc49f4caf8f9e0a1c3d091a91ef21fdc64d84f510c621a4591848f14fe315465789da9b33093c12480bb0451320e28a92d6805f21b414383db0f461fec6358b231156315401788cb257131068cb90e9179f24fc10e4bbfa6061b1a5c5c9f30a9d2e0649c8954964f2c9c5c08111001e12fc5e691a497032c9c5e6840d18b6065259accc512223114596c5510a9e10f423284e919fd2c9e25f8bcd081a40f2562c2ad1815215e25f8857179a103487781110242047400782dd03b60c8c10b821d0e1245fa42bc4bf179a10341ef88538ab6371c75b47ad90961c9c69246b78d3a229c6cc46a79172231c7938d8a8cdf24445ab8c3d1c3226922dbc3e725d62cc42b645a5834a093a0aaceb50ad902d614a924080a300bc08f8f7b0d5202d402885a50d6e01540aa866f0d4e022c2db46a78cde00bc092812302aa13e4354828700aa02d41f3811f1ef6044c7c285a50d4e014435b8c2903b6215c3e287f921ce2ca42468fc88cdf00bc092812302aa13e4354828700aa02d41f3811f1ef6044c7c280e50b4a1adc3a2875318523d5c0ed90f70842086410e902d034207042468d0d0aa609c45518221146e09120aac02f02263e1435485a502aa1d4c6148b4682ab015435486b700a200bc7c281130246047c7bd88570f8a02d409285a502aa30a4596415587ce21b414086a7252e22b44e1402f8b4a015435486a7016a21b402886b702aa00240af91130f5a1d4c2db819b032e0f342088405005e214c140866f12262d6c68885cb0b0e1a0c3e28c330c75214e02a86a710a61f1434185870b96344459087fb0f1a2f3a429c6a7135e25c42c388c91c691eb604d8d168b6f0fc4353886d09360a3495285b70f5a26bc3fc858716523f645148a591556081c102831123f6111c394804f17691eb624d87c50d06161c2e58acb145229645558207040a0c448fd84470e4a13146bc45b7851a126c28a850d0fca1a0c2c38b130b962b2c5148a591556081c102831123f6111c3928d788b071e6c57b415590a61aa42c187a300aa05547bd85a50d4e02d443680510d6e4b0c0cd87ad079a104420287e50a0a22b446489131eca2d64614808f21d22e342ff898d0cfe3d6448e885925e1160e4e1815582aa1eb4562415582aa003402a86a910a60a1c7bd85a50d4e1adc3e285830ff21d4c61481968b07055400680550d52214c05a85a50d4e21b435b8b2313d2160c31d855d222617343a98b348b071e342c187e119a5160e05a805507e2169435486a7050e1adc27e85b71852345a0aacf7b0b4a014435b800f0bfe055433f87370b5a204c31a85830e1618da589c753011626be5c587f890a74b0c3d687e1205a3d2412f86b70e2618ea3ecc297003e0de23d6cf7b00a21adc0aa800f00ba1a0a354c6a90f661adc6a989ae8e6b00ac00746a980a21adc429815f0d52065c39a8c288d531adc028815f0d521eb469f87d902aa1a0c39f908691e71d440d382068d5327044e5827f09fa1aa405a91fb154a28942d2808b09361adc0af8d5302aa202484387451905217645f889912151aa605a86b700aa0f6c0b086a890a73e1408f8f7b0226014435b885c816b1adc05a8417164e23cc14d8f871f0902d62d286b700aa23cc4298b1317022f34630811302aa3d8c05a840097032c9c589885311e601442d286b700aa23840af81971f0a044c5c080b510af215c34140b58f8a02d43f24b81897e4692593cf5d0d6e048c0288b2718c12c4e429828d050e2f347ae4a4b94960a941b848f38d6e04942068f6291c30584200819c90a7014435b8853023e3e1408981231ef6217677f8d5310af019c84348538d6e345c35b8f6300a2062c63087358bfe2e02315c86725c9172642e832682ab014435b81551fe515f63c0898a8acb22b495f41e78d4e3dbc3ce879315ea2bdc7b88911122622a47c740b587d61a9c3a987f91192145405a8970839f3dc457a40b587aa2ca45918aab18aa49242a785511ede139c24892a880a3057c2be85c90aca169402a81e710da0144429885711721adc7828735016a18ac02a805111ee0f542d285650d4e079c433885510ae23cc41d80e51f0a048c0c784f9050e01ac71781db15462aa43a981cf146e31247b78fdd11c119ce89a8bf8816b01540cd819d016a3e122bec5c90b4a01542b286a703ce21b4028885310ae23cc47b86b702be3c142be86730e6b105c25d8df912a919ce3e2878d26121cd22e4c673185a172239acfa50b5519ce3a285a500aa159435381e710da219c028885510ae23cc47b883b0d6e057c78283d50c563e1409180910ce601ac27c82870e6a076c7178775039e2aa43768f6f189223865fc8705a26a1fe2315c0550d6e16940f3886d02be159445c829b032e02d45e745658eb615943ff85c982be15f62d2805503ce21b402888550d6e19f466b8c610c56065a2b2c6b70fb908fe09292e083cf079c028885510ae1adc0af8f57047e3e140c79124847f079c35b8f5702be015402888f7047e21544298d17179a30a421085ff0cfa40b498586330e0a1c44978429b882e3d8a11fc1e70d6e3d5c0f3812500a22154206823f0d6e057c6a98d170cfa30a211fc05111ee23cc0f386b70536) (ReplayFast.packedGroup 6 0x20c4647829d0ad219342e387d30ace41ca2b4c58b0b1220443cb903a853b34444368569114a0a742e385cd1f822a142c486f30dcd217643688ab0f5248a40f1469d90da21747bb92b9118a276a26cc3fb1e5908460a68c29022202a4593848d141e12f4108820f09b20f5c531841503161a4c92e869d195e01444e082870f4208c48028db10f8a326a657c4bd029a298c20a8b27015230a41078a0f09b2062c088821124ba1a7434983d7091a232c95c89c104622d8c1438db115a51a7634984bd07ae283c24684fd0d3a232c95c8b631556152c1188db08d3b12f427e83d7091a01444558c1d16c62aac66282870aa51a4e34d869d0d261aa2531c14d1852283c1a487fd82220e223b3cc5b04e113661a4811107f60e2210acd6d1c9e0f1a0a6cb27029a123450784bd042a015420a87610ffa1a2c3b382870f4232bc3e787f7163e28dc6db90ef0a52452c83080e50442298c26c4db787ae145464d4caf842a26da3b3c121045a06543b382568ffb08544e34761882a3792350c8c9137108563b080510d4222ac0a684bd164e0fc410a86bf195e1ff46628aa718aa3074604859f1e1a345a662c4bd09fa12342a589318a2a26e23fec2150ec21afc0908d168ec305343508215164e283c3b087fd024a1b2465781970b521b244dc84bd0a2a231c1f8848d09fa152c5538c551b8e373a3fec14d097a1a8410a8b2707e2283c24687fd09fa33144638b0916c62aac2a5850b0a2a36dc4008cae8ffb1d840a68a0f024216a23b0c2151262495c090814d0ee2283c3fe81970ec2067a3fed2570ffa392c0ef90049d3717ac30b4e4ba25a316a498c14d042a283c4988caf0ffa14a46db4931998a231c0a684bd0d4213f410a8b2707e2123428a854b154e31544988b091b8e04940cb8dcf8ee244326e3c693257136de1fd90611aa205745319086998b08544dc4caf87f63cb46db819c961322ac346890e92631a1c95c86ce8d4308544e041e18dd207840e58218842b2c9c0a684bd07e2283c246847d042a03940928121023a3c343d0828718b6076c80287c519361fdc2858b1f04e228dc11084d9848e43a46e74215829a1a8425e8b27042a0a1c877847d097a0fc4507848d1366254428a88c90aa22a845538c3d18aa136495c89910f1a326c3e78bbe89b3255c27184dd185e269210ac931029a283c35084b7164e08b412b825d042a082c0db8dfb0f7a316c0cb900504e21b5439b84d916120e2c41b85e096130afc1c54931829a283c350822d064237ec12e483391363db2350c14d097a2c9c1f888330d4205345078121096e12f45b18aab091a08b412b825d041606dc3878c5b032e09c46d8852d0a9615443df8b090d8d1a86419847d029a12f459383f10d42244c487886d024224c40908bbf8d7a345a498c8cb21dd1a860a68a0f1066048423e84bd164e0fc445580510d42244446583fb06864aea350c86d0ee61a82419c47d029a12f459383f1141e130c24682870f4613f42a98aa3154e2aa45c68c5518921fec93287450d2a22ac028812521de232c95c86a18d8e30645f846958b1e3ddc489890f1316218c4cb878112d219be4ed8b848b1f22647d1890e88fb1a5435080508383218c4618910837b16244a0414d829a1dc43ae821d043e076c0ee8f0d038211f40de8815102e24044aa871508ba24dc4e0447d882a1b4c0cf41bd829a1dc410f821d03b63c343378c410eba43bc0e0847d10760774593858f0d0e1b2435f81bd18b6065420889c101df0f6c28a88c910da24445b189ed10622d645c68adb0f5222ac27e8e9b131604044ae80ee837b19bc5938011037a00dc21c84c313820e3420880ef8a2a21b446483db12222d645b18adb171a27b455588310a2a21b41ed84fd0f5222ac0f1854b131a3a6c490848f01de27622c7cb2710da076c78690ef11920f6c0ee87711df6345c4e0819708221a4c27e813b18b609b419b8911198a00440df81bd10122d645b182c5058e163c21c878d15b62e344f688ab03c6130c1d3898d1d36248453f80bd191d19be3678bf10072323223ec1dd0ee22c9c40c89011396271c4e083d709fa255448e8931125e20cc0e5800b0b1e1ea4455898d1722315460e86cf23d1078e27e88c90a2a0f5c3d488ab0d3a30745ac8b63171a27b4555903b1316152c4ae848f092a29fc78d8a5d198a0e8c061833e838326e40a6cc41164e371c62d81e3038211f40ed81df03ba003c21c811104620d248778197032a038c1e684150822232c143866f1c961f1487486eb043e1c4c0a686c70c0a205c8a1414d829a4b1a337cc411b8e316c0e0847d03b6003c08881950822078c877841511960f340cb868703ba10e426181df164e1f3c5df851509fa32bc87486c719a6087c43686eb0e2a19ba798c8c710da22ac48441c1a1d2087c10e81c1127d078e8738c411b8e316c0f187e51c96077c793d0e91e0f1bac77fc1c1043d392e296847d252209da0f1cc4100a21e846e38c5b164e078c23e81db03be003c08890ef032e065434386bd0d820f3420888c9050e145437592b9258e1bb45b187c90f9a1b9c55592d683c7078c874928283c710cc21a8dc718b604448778195082243a429b821f2062078a71ac8cb07b64ae49638ddb16c21f1c3e58149028e31244f090689bb7232c1ed92b916c62d844f68aab18923e4c2a785531e66)) (q (ReplayFast.packedGroup 6 0x3de2715c6931c5531d63478c7499fb1a7c67e41e180120782827d23d0f693a1e34d8e86a04b0fec8e04bc18fc62f0275fc3f31d7d3ffe00690cc96d31a3c81246258c4a2da2776c3d31dd9136646584d89b8f232c6e34e058d1e38127f9c48d12a93fae34992b89fcb14149214fe388fa4992541c3f315053f7607e91b09fb30fe48c24fc981f6489a598c3e716613c263518f08929f253c1fe4f9b89f6471a68ec3e11a393e663e791189f270f9c8ae4f87810a44ea7b7c27d20fd3da614091569ecb0f5c7c94f6388fa3faa26bc69f09ad3d7646491509eb31f3c84e4ae3828a2b8a77dc3f7209d0ba60a282e89d3f1a3c8324e698d864302725c4fb1cd1390e1408fdc96570a145954ddf8d3e377a71ac8231ffd38660b7927e80bf35bc02f415b8d7a056a1f2c6bd07c9379635e91d89bb700248884dd991f237626dfc8f91fb12c6625a8b189b6b0fe47cc4c838d7636fa0a9c40102a5313635e8f68964f1b1c7f14a85818e3e6a20fc47d083d138e27189748ec300dc8bf46938d3e1a4a23ec6ad08f9084627b8c4c829b158443585cc81df05340778761082a0844614811101362c9c77d8c5b13921b4c54283d719063864662c22b16ce09c2641c9c907ae38641158b6721d235ac0dc8389069210e42418e9f12a92a160778415029a30a40888e74842724541e340ef84222c9c07783db07e2064e292925a81df00bc0a680a901de084c36a81e303261a4c593886d042230a408880b700da320c4e7917d050e2a142858535182e31144b24a8589fa1e8c143818d032602a4349886d185232bc4888b631556305c2a9848f092a2a12657c8b91196322e1a283c6950b02a436a818d03261a4c4368c290222023c48892c516c21f146248a851e660374540850d0ad1320e43689bb118e24445b18b5716c2339461e8c49183b1f3c2ad850b1d6e14944d2843b1f9a373c4ad8959058a2a046778ad5259a17e46da421383c603bc0a6802f031a064c0548693042230a40888b2700a2320c60e822b04ae084c8914c1d990626ec4558c1d16b634445ab8c3d16c627b452c8b59171a1e7c43680b700da32bc2ad850b1d6e14944648cc504e608246458dcf05920b1c162910f157e2fcc1d785630b8d373e4f68a59061a0e8c1498db1865e302a645c43b131626344ae891d08be0a4c1868313058a322c24e4cc5a1d209a2657c0dd0711320e4558c1d16c231245b18aab16b22e3451b879f139e1f94542822104560a1c27e85530a9e1fec124824b1316123c24a84cf0e9a04047784a8584e609dc5b3850b050e305a4b2c913122222ac4658050921b1f147bc88c911961f923fec1dd045609c20f1c1e3029a00bc0c987fd18511a9e46486a683c703bc0a6802f0326270c59383f1031a02a4349886d1852044404d8345069203744d988c912222d8c5b08aab1892243429b84331d3e43a40f1490d985204440548c2f04e22d9c1438c831d0d078e0a6802f042230a406e8349031a10e40ee827109062552077c9c1029a08443b88965005e1b2435f818d032602a43498b2710da023c614806d0f5222ac4e589b910020fc427e88c71e622d645b18b5716b62e345558c3d1a22262c4c6903b12ba03bc1a285690a1634342a5843b091e33bc5b781e31016162c493855f0b8d078e686843b12ba142c2a5848f19de2dec53f81e313b625042b085890b8d15a613c83c70782077472741e392ba142c686854b134e10ec24787d314fe442448f89da81df21b40f1880b01dd136645c88c70ad100be0a68b27042224341f8802f09b21dc44b2cc290222026c62d822b16ce35ac13985a783763b8226ccb27121a0fc40178211029a30a4088809b18b608ac26c8b6721d235ac13981bb20591366593890d07e200bc0a68c290456026c62d811109b21f143e792b504ad13660a680a90d26243459383f1005e30a408884d911964ae45b08c4916ae30f45b189ed14b22d6456d822b0136316c436808f00da1e5c3f887470e9a169c12b81b9041236c4138852d1a0a36744e787bd150a0b144b24a85861a0e8c149832f0715259616492df1efe2dcc2f4896514fa229c91445a7829a30a408885a694c71fdc3cbc78d1e8515a629583c6853b1e84721402f921a05340548693164e21b41088c290222023c03684d91df6062c542829d050e00bc3ea8a630f2e438c65784f500a233bc3d0856916c2312474387fb0e9a44d44d94caf850e232c95c8b6316c22aac624823b23a633bc7c68f328fab14544d9402f850e2a14349886d016e13f401787a314c61d1c28585150a221f544658e351bb64ae47bc839916b22d8c3e38a3714b206c400e830c8fab40c43f2827701be38c49468cd6853b2c9c0a6806d015230a4108890d022213645428693016e270435089b909fa4ae428a8b6316ae27b45558c3d0a96123c24a8cef14fe2a0456b8b1b16f6297414e87d512b6256419f85fb0bf20e8c16480ee8fab26944d0877f0e464b7c3ea864307512a1634984e90a1a298c143877113821a8495c8b5916ae2e3461e89b91f9a25743e289a1101224e43c68989123a2552531c69310da153c5538c552572244c46588c900a2217645589b28f2f123c16286a9a19215422b4c86d2572244c41988c52471159e16383a0853b1a4c34e8b5b1a222d5c6728b6313da2d645c68adb09fa21b428a885d0d52) (ReplayFast.packedGroup 6 0x1c0e38186ea92df243427f82570a3e1cbc13b84bd00bd1cbe4e1890d02e213fc28f85a90e5e3d3412d8c2d12de320425e8e5b043525be0b8851f09fe24344e1872f0b523d3412d8c2d12de1f928c0d0fb14fd40d68c0898c9ed73c6c188496f886e096c375870d0a3e12f42ad821b01a61394978896f102e240272dc0d313521392397c5a903be1cbc3f0897704e2096c870916900bd2f1e13b827503be37ec12d825d036e033c099490d938605c44e483ed050a03f427f841f0a3e1fcc3e282770276243457fd17113751fce28288af0f421fdc3f98b1f164628dc7118b8d18aa093c1bc844b1a8d05c628f8171168d16a612e837d86fa095a209c5e90bda2fba0b8c171138508365418dcd1fd505c627f851f02e234ac13a85a9050a13fc106851f02e209d469581df04ee04ec20984e107f2102c1e6841f15fe232c40186eb178e396c43691a11505396e0ef86eb10061dcc05185791d792f1e0df88ab16a615fc1c58bc7005a1c0c72d4aff89fe083428f817104ea34ac2d487a304ee04ec20984e112ae0fe420583cd083e130c17e890d16a62bfc452889907163dac5948b630ff63fac3a289bb0f9e200c358802d18313dae46f89ed030a060c038807b01ce37544eb83a514b60cfa57fc2fd0f46243c5ac8b6316c22e3446f8c49130a061454181830ff61bcc038807b01ce1c6c4e88aff0ead243607d88ab24aa060a2d4c3491d16095c2d4837d83761efa1a4c1df1e92476217ec7a31fc63de467d8b291646218c434807100f60bf446f89ed18aa060c1d2890f01ce485a0b8c20d09c20fe42058413079a10d43e2834902e2002c4dd89c3119225bc40a82bf07163a2c08c8285053b22ac965417186920fe42058413079a13fc28f800f06fa30b4486828502e2077c14e86eb0e1e396e25e821e921b3a2c780437d86920df474585a886fb0d24007840b082613fc28f817103be1bac0df837d10da24321bec3f908260f341be490d897a48b21bec285083e490a14ec41f1a8221b49214171850a003c3e283f9079a107c138813b02e2199c69c806d1ed600a414e8cfa869313fc28f81db04e2015c69c420d87f2102c20983cd09fe147c272837d06f60d242ac9035041a097412b81b7001e076c6958271185a015c91d420d89fe107c28f8435050a396c486827704ea34ac09d81df001e08344368a831b962d844dd88b591922442106c13b050a350491c8745041a1fec01e88b5165148e691c821e9d7b179433185e0921b2434616886d1d7a48b491cc70f0dd5396e27f851f086a48e44368d410ee6396c9325239850a107c48682771a5604ec0078171247203ec0c18dcb16c2244448988c9115626d291cc13b178e15d47b580390112087c3a28c7ca06b13fc3c6924104b922d646f928f0ae913fe21a822d046213fc81a85590ee635049168ebd043a1bac0df902e915b22d44568054a06b147c5a344ff8a3e13fc5a3c4bd0ab513fe11682310442107c28f8435079a156491c8d4523d20ffc5a3924101f20a143fd8b1f165228dc46f8247049638140c184d7030e13fc09d813d00fa32448189034a473147c11684df046202244e49239247a102c43683f9079a08b41428231083e147c21a855924862d1c92e87a3136a23247f58f9d256e2d8c07380f30f9a237c7c684d713c12d1e3a28b4724cb3af410f800f037e1baa92ec089079a0a1463e813b028a09e4818902f0ed71dac375523d879a0a1420f806d1a8235144e4886d24720fe4921923d1a8a350481792498166015c13c5243921a49063d189c2a47b00a4016838aa4732cac4e1476b837e1daa916cd410ee6087a75ec6e903be3af2914c445150148068bb825ea3eb25744ac8340a3d3102c2ad4eff8dd61dc477f51e5887208c46a29292a3b3076c84151d38a0a28dc7118adb049a1ad47de861d23ca47ba8e6c0250bf60a945228ad0a38f12e42058852840718641b686168087080c103804303b10d861af83610c414706198850d074d46f60ef81db1bf637c47a151b1a3a209643b381db1be1228e45185eb0c39469650b8cef1dba124c23681fea3330a3c702518d851a47ea8bfc4ff092a0f8c2a98c350169314624b8c50a2db10543688e7aa2bb1f1c3fb494f929e103a70ac1450512125c1ee8c75030a111c70a51578e321d5a8a8c7fb030a452e3a6913ba1f62bd289bc8d71a0944b611681bb0432095c0ed8e8aa24b32cc21c51238dc21d440ec8204a23346f41e44ead87de3ab2889c3b7070944461fe8e63064e0d146c445a5876e0b7460580e50b4a3a2a87cc4bf015a0cb2877c2ad00aa263448e88390aba358c3104aed97c20c9247fc43b1a191abe344916c8d5b2bb435746a3848e069c125844713c51a26349868900a904e635686a300a904d609a800b02710e3e1c7881711fd38862b08e20a04300048c64e27881640821ecc3d91c4d437627990f88d2f0f8c34b50d5a5f234fa0f3c3d503cd43361419198986711f46195097879e425a860c3ef21b941260069048a01f0f8c8074215886e0852635c47d18d526be34d89ae96271a6c58950a98d364b3284ec47d252941fe23e9296a0e721b495250698d6247d2832d25f239925c623e897088ab1b0c22a4fef879e3fba0ebc3e903ad400e34d90029fef0fa47fb5061851242a27fac40f1fe92e663308b989f3b1a7c7ce4f7988fa))) (q (q (ReplayFast.packedGroup 6 0x331412b8b6704ea243440181bb087232044a484a305da204c72f528f82e2352470e92651e86472475d802d03be0774375843924ff1c342575265822a3a2c02f821b03b609441384e1d9d6e06e48858e1c99d70f341f08ceaa217076c131910aa47b1a7c0a080730301474e8d190faa393087c10e81b91e4f077421c457f8e8a1dc48b98773050a022478a426b84d627221e7c693228d09ae135857f138603bc45689bb1396232420f8d6684d709ac87481711a920f3c054849c84d709ac0b88d491a73105c2ad43cfa1d205c46a483cf093b08740ef81dd1e4e10e21e7c06d10da1a4c5b18a5916b22e34077857f07aa270c69c8505115a272c4dd87a31f8240ec4c683cf0e9a1d1c4ea89d315ee2a245b28fef1e8e12742328e7fa0c6249a6bec469134d15fe135857e879f1e8c28288ad07aa23244878b5916c22b6c5c68c49131a1fc43e787cd00a239fc082844f16fe1882135cd391386272c3d185271afa47240ed81711a923adc135852501de22b44e4855707aa232491e80511f0a1f3c1e78194a393107c4e54d7d82e235244e48d7d0d2611f4054876f043935f62ab8d7c9cff04148e94d7d81de270c45685251392149c4648d6716c231241ea8d3902e235244e587a3247a01443e783cf1afa1fc26b3c3d5121d0f3e292852711ae34e44e187a3083e3adc21d850b01de1414456806d01522f341e78e7f10da359c5ac8b6316ae2d845c68a59187a312468287f123920b149604e7f9a72270c3d18527083e149407788ad00aa107491e4e1d82e235246f4d0e91ad534e60b88d491a723adc0dc8e7f1bd230a40878e1c9cff076c1318df104ad34e60b88d491a72077c0ee81db087237c40dc8257045630a47934d399cfe34e292ec217037606dc3758c5b0fc61fd2921cc5d1de209328d0d2571e8539fe04d91a11851044e0898f8503b6055c73f426b82a230a41355241979a0cb410b821d0e121d8291ec1711a92156c08289c30a0a05c46a48eb7087627244878b59146e388c56d8b8d06f218847e0898d052620bc48e86fb08be249c0d08b65049a28ac8f75239910617ea6acc0c51ab1485e3e48785134947664418966a34308ac3b3513b8f9e051470290ed940a339432950e187c2381463c8f629e0f03cc87d4e618ee63c1a094c80302d604a47a147419ad6087475d81bb0372003c37584390e823982779cd6b043a0684036824f1de6061a80ec2850f4203ec795c8c9121e2d645b18b6115b6237c6248621030e060c3fd87f700321bc43e6913a99bf1e844578cde8e0f077c3834f01805204ca763c1450301396e0dc90ec9bf3061c63b8b230fee1fec3e487cd1fa934ce3e7814519f509ae1358df918b524360dc890c842b0d0c10a45938f1a1ea42c9476b825600dc60545a99a7e164e3648808837f3b8413681be8a3f179c31941bf82a2316c61481bf043105c60b889ca897b3b843ed81bb250d05c628f8171097a08b42c9876703b646f46f885a90691164e08d8f00897b27240b8841f0a3e130c2c984bd01de270c4dd855b0a0a22b41ea87a31192105c4878b5916c62d847118b8d13da312481d898b131a255c3b587c50fe21bcc72d832f09ca34cc1328c2921cd396e7de837506e203fc082844d053201444938f1b16ca3b1c1d2476b897a147c79581df03b6396c04d876a9e57147c13c818b1a71396e62d800f046209da0f0c1e10c7930ae19a8968968f0dd41b880e51e55164e28f81710aff10145a344b98b261952105c6951fc505c60b884b90afe082c02a89c3050a0fb420f88ad135326ec4b7c7cf118e13fe66e8fe2897312e4105805502e213fc28f834904e212f42ad890d084613660db912a8973270c26c84ff0972082c1a4851f04e224340dd80550afe156c1ff827502e2107c4b78c2b043925be3e288cb02760fb4456890f16ae339432a8c3d16c6237c0368d45015a060405b80d9253616342c580f509ca323c4ab89a916ee11be4cf89a508de2502486c2571ade085a26cc4b90afe082c02a8171083e10d44e18b2b09b201b40d0890d043d136607c828507da141445687a3049e28e463b8a6918aa38140c18375121e0ffc09d832f09b124360b880f9050a15fc105805507da107c3a287730e0638145038dcb146e388c5c68b61189e270a381c9c307fe141445687a30aca1fec73e901d163d15fe0b8820b00aa13fc20f851f0afe1c0c25c890d12de270a695c21f0bca30642b881ca92df03e414285050f462cac036896f16b22d8451b8c49049e1fec0d089b58e8a087a4b7c8ad01f20a141f6890f11921f9413b813b0306281c51b8e23171a313a486c51f0e5f0ffc2ad47038a3e13fc105857f02e201543818277205a270c595806d01121ac42b887690bc91c0e0b8851f09fe082c2bf80f9050a01541f6841f027605bc0c18a071b9628dc7118b8d16c21c0c62789b48e0705c4105805507da107c4648671921e199e45689c28aff0d2413a82710fc240b4338866702d6200c7a4857f1c1a18ca105c17109fe147c486872f04ee09d469581df041605bc5d98803036e096c38184bd1cb6156a381c4b90e0640da105c4ff0a3e1cbc13a81df04ee24340b8820b0972156c1ff90e11e9a095a105c4ff0a3e1cbc695827504ee24340b8896f036e082c007855b02c6396e21189c892df13fc28f872f04ea077c486825b12de) (ReplayFast.packedGroup 6 0x65c2ee813b0b01147e363812316ae33948a881970276316c32985750a3d454609190f1a12a018a844cd1918aa194c48785e7174e18da592cd19164940963a992b6910f21ec443890f0ca63cde5748b609e4f126479b4f1b8392095a6fccb8d15b6388c28288ad0f5204141ba861d11463f9406584d30bd225a46fc83409dff25a477bc5fb1cfb2b545c34e6191061e146924817902e0bba70ec01f13c137e65308b888a3b104428e8343070a0e24812803302b23e4262cc47d0f4222bc62c4d498f4222bc6354b0d8d622d4c17549ada5a60ea41628cee8e5f0cd445f83a68e07166c2cf8b530f6d19f6036919689ff218c93c44238d6219f220fc06d1b490c663c787f684db279c58640d9879203641e1426b9e360c32134c21d0eba077477f843882e3050c5f7400b9396108c13689c904d6270c0b88d490f4613fc07c8269001626ec2ad89ad07f1002e4dd82690e5e09b413584ff01e6039c07d80f901ca107c21189c9138605c46a4870324b6002c18c86b10bfe200c62787c525ed313e14283f305fa3f8c0a08b2313c231549694319850a0fcc62742698e5e09ac13684ff01f603e4072828513861e8c4e4841f08460fcc18c81711a92149c75b85250e0626b41348c4f828a1f3c17e426980161ac42ff880304d24bda4d6c08910da2432397c26d13861e8c4e48423063209ac0b88d49174a01b46a0886d0e5e149c48685248e5f09ac13684ff01f205c46a48319174a350421189c910da01b44e187a31376156c48683f889ff09b4135828513862724211831902e235243978b2b09fe02dc5d28d4110da26b47ce4ba5843a4a0c79344ff89fe27244e1826d0f46107c135828508460fcc397818718ee2c8c3fb871b1b962d847bb8a07146e2cac0b88d491bf213c42818c4f174a000412386f519d206cc3e48a1713be149c969855b1f1e0fe26fcc4ff1392270c13687a3083e09ac142842307e61cbc0c38c7716461fdc38d8a07171a28dc127824b0dea1e0c5d28af7085a135463fcb6d1841313e136826b050a107c4e4842307e61cbc0c38a07146e13fc4e187a3063205c46a484f10a062e9412381a10dea087c6b58c9103b600440598df913752e964e489c304da1e8c20f826b050a108c1f9872f030e31dc59187f71b962d845958783045228d496989ad8e0626ea397c26b08460c640b88d490e5d13fe136826b050a270c3d189c9083e108c1f9831902e235243fd8b2911be13fc0c3872f80da022410e81df03ba398421c44ff93862724135842307e6107c13682850f461fec5918c551eee039c07984ff0e5e3e3c5f980710ffb050463e472f84d609b407c84ff0e06149c0b88d4924b51c0e4e481711a9223240c944ff84da09ac07980e701f2270c4e4842307e6107c14287a30ff62c8c62a8f7702e23524488890f10c6226440889e100e231f40a08192884709b44e4826b13861c0c1f0872f00da351405b80ad0d3e26ec4e588c90f460a1448684230ff631f45948b230282237c62a8187121e03cc44c849d97e618aa211c26b139209b4381872f00da02b44dd89cb13861e8c486828511921a7c1f0874d0846061c63b8dcb16462d843fb890f226a22643154423893a272c39780ad0e8e1d344e4826b04da1c0c03689bb13861e8c486886110ce1a7c1f082851192351405b80e501e613fc0c28a050846318c3fe44ff850a23241f0814121f6278457a88110f92226427f490d850a232434f83e11ef2244472687c90f9a2d8c5b080f311be31248a847fd8816142c75b83a7055236c2211c49d08451cbe8e3849d863205c46a4849d04d609b44e189c900da2cac4e5470382e235242bfc5250e5d15f600389e117e627ec4088f8f1186053a2b5d2fb0b9512be3908af4863309ac8b9874504da27244e187710ee61e8c14287fb163e2c8c51b8e23171a315418c85271d6e14941f088c9189e243c7f5891111560aa4205911d1cfa04646a2442382e235248f4434981ce422218cc9c913861dc413687a30e8a09ac8b982850ff62c8c62a8b1f171a388c51b877302e23524675831901f22cac627857f00da1c0a18cc1711a9209ac4e48ceb23d2156c4dd886d116a0fe215ec02505790bb63c8857d0fe10af607a837884db43a413589c905da0fb44e188ad02e235248e4806d04da142c2938eb70a4a23240dc8d6b03be0d2413186a501fa096c12b9287121e1e347808b5916c62d5c05b8e2315b62e3446f8a59187a188430e8181242e05140a082bd0526009425789e1123a2b5c77b42bd80da0dcc19a83910bf62b444eb85630ad602b45798863061909b60b88d4923920bb44e4826b0632077c0ee81db0692082421c855b0dd62434005822b1c0e1ff412b870d04da034c257831d084634a415e881510260bbc1e589ad11f61994878490d85da09ac780800f1e8600b493f47fd8456095c0678276863305c46a491c91ad63aec0dc84390946003c3fe80cf0631128e8e4800d12190c660b88d490ab606e421c81bb05da27241358f43001e094c3fe86eb02c631fc21183190945015e6b5827904ea017c02b82531e850bb613581711a9238742ad840b05da1dc48e492651cbe35ac75d81bb1dc249245d24e5f83be076c8d042eda1d238740b88d4923920bb400681db121b015c3a042ed82e2352470e9265239226ec2ad840b24b6270c947800f0456)) (q (ReplayFast.packedGroup 6 0x498c5038dcb10c621a456d8b610c3a243c5c0c87f0efe386a586c90f135b230c45e8bf88b0336945b1452790c648ca283c9bb0e8a270c283858103260bc44e487530e9e1d24586851991920f6c23e874f0e92021428c87c9226a2bd47a28b6311be061c78381848a3323241ed847d05fa3f8c09e8b29189e237c28bc0f3030d141e2c082f11392064c1ed847d0ea61d3c3a485270ab6270c20889bb010a232428385170a322e045b089ad189212645408cef226a43ca5c0c47d121e13fc7a288ab08de2bdc89a86b1025a1e4411a8cfb1e923c4c09d8f288a0f2724464808507b611f43a9874f0e92141c2158499135a243c27f8f45115611bc89a812d1ba526b63a7874916c62d8446f8a291892061c0c2902b02821b9c57a8a1f21f6076475245079392232404283db08fa1d3c3a485068a4f160417889c903260f6c23e87530e9e1d243a2850b0a4e3adc464843b13862e040428507935a1fac89a8a5f152e2db45bc85071e8b243c7bb84ff11322fe2283cb5916c62d5c5c688df13da30f40c3818501723d144d08c2125be4b542834f4592ba2564884833f1ecd26b604289ad11920f6c23e87530e9e1d2414e812d1ba62d8c5ab8b6111be28a461e8c49030e06144d289a70fee02e40a091092032278424984751d4b006c0ff4dd3853a11f47bb84ff1b3e08d44d2878d18db31b45cf49ad91920f6c23e87cf028a06145028dcb18c630f45b08fcd13592e064e18527161b10449488b0d164d160617889c903260f6c23e87530e9e1d243a2828b05021fb42089291024226ec59389c3118e156c4558b090a163adc9118b6316ae24e44f68ce512aa160422d92df18160cbc1d14b0d918e1f3c23e879f11564a9458f8b23163a2e3462a8c3d1212218c4348d9f130a214e4cf891d17011c363588cb70bc617942cf85730fce2c3232bc7a30cae218c7bc465788fa25bc237c8c70f9e11f4452889913b6367c5bb8af5257e2c7461e846e8c5b1f9c7a245219ebe243a178c2f125761d4c3a289c91376214c3168d89068a102c32b8325055214840b183c08caf0c5c7ec462d8c5a102c196832b05560ab480f82df05ba1b6c2f185e50b5e1ba42c2462d88164a3c055832b05be0b7440c8f0d1d210bc63a28753257626ec2058ea505560ab4386862d01560cac42d848705e2240403486e90cae17842c286c68c5b1c3495d8ea5055a0aa43a287531376272442988c70f9e102c23e828b07c2270c14e8dd30656216c24382f1103210e4034834b0bc6178431683889ba701b46c48d3302321e343d190948e1b4aec75282ad05521d143a989bb10a62724205847d12aa270c49b86e90e1a1c448bc80ab07c2374a8bcc32b22f217826e9c28b00da36246e98d329d4b1d143a992bb1376214c4e4840b08fa3924192806d0156362404c828b07c20bc469989550f1a270c6e9c7a304563a92429d2bb0816214c4e1874513921d4c95d92911b1202640528dd32506059c9378fd8a5071d4c40192830d6217fc21185d125a3046431a44238d623b14211528391920f843d1828b08fa4a0c07d88ab0f923caa966d11d1d6d374e2058115258e08ac2ad82571d6e23c46e992cb85e22552963c11508160d140b3926f18154b164cb8984a4b30fb4456847d24b24b0e5b18b6111be31240c38185257e03d40b852c1902a1f9c0b386030d094aee2bf89c9138622b43a9847d0e8a0f5495d828b0fda105c055832d0ab63adc911845b17014aee4e188ad139211f41ea92bb1196243c5b08c4916c6237c3a9874f0e924afc57a92b9082e2c9c95289baa57f1f1c3c887f6a57727241ea89c3115a1d4c23e874f0e9249fc14589bb1192243c5b18b6111be312495c8af520571e4481552b9a56203a407a90fb191e01bc0c252b7a1f60e9a958c187030601e487d52238a16149c4649222a2770f547028dcb16c2281461e8ce51196051423e87cf227624444cf8d670caa22a44208e60992b1e844568505192a4a963e78dc0a53f1dfc4724da989fa36a2909cd0d242610e2763c68f07ba3b1a87fc07321fd4a5e55a8a5e9c3717745fc4c2b820603c45f94557885a155a2eec74f0e922bda2abc2950a02262c6158370883b1f945d943e582b610744e5847d00a24a444578405079a26ec2ab89c311921e7c4878b5916c22b6c624815f07ca4a5c3f887450bba37c4007822b1766097412b870f2059177635e80510126167c0cb85dd01ca386a94bc3e502be1af402887c51766003c2cf85b0a52b13244d2527f8156105c35e929524fd49de0d1927685e3121c42d82f0a52b1af494a803305354a5605584171c914a4e85a859d0bbd4a46208811ca51f02ac156832ca5070a0414e411d989a1af4785811d00c649fe7bd819ca4cb335c79492498b3e07aa8e3c86310d220428d0c3a909960e92027c49b051a0f6c3a4874f15ea2bdc8b98b6314522aac2a885530a2214345408447088a07fc184804f1b0945ce1ed890f122220cc453886313b53c6645783db11961a2c78c8af515ee2acc0aa85eb25623fba0aac61d0c2e040c0aa4f198d1617a495786530c2e02e408181491d6a3c622c0cb7316f22afc2c085e913a91606329864d109605242cb451f96c231245ab8ce50016048c59386c70a3e1e347a487f10e8a160462d819700c6024c115855722a3316c39d81e90ecd1606363809f0aea) (ReplayFast.packedGroup 6 0x3f2e3a98f670b3e01b43a286bd0bc53d9e036875304061af47b383931ef63e060cc81c508353d9e3a986bd03fa01b428c812b051a1d3c3a48745115e353c70589b31a8605840cb4e0b915e04ac1f5828d0e9e4acc27d879f231a2a8c5538b8d18aa351c34ac42d0d29353e45783eb0d7a30042f2855d1a8626cc27d879f0aa62a8c5538adb171a315430b898d13162f0c487881f107a39826a1c3eb0a2a23242a88c451acd080e0fe806d0a3204ac14687530e9e1d243a283e901fa021403780791a9e139c27984fb1c16080c0c189bf115e3d7c4578d430c42187458f8b23018a388c62a8bf313c22f0c4878a49104220f49394f5f95c22b6c5558b1f16b215443fb890f1d9b26744d942038a3204ac14687530e9e1d243a28a0718ee2b6c59187f71d7e1aec1c985e5001e157405b8b1704053afe095828d18ee2c8c3fb8dcb16c2281c56d88af1786188430e890f10421dfc43f8ebd907a386a705c7530a3203f409583e9051a1d3c3a4878f0bba1b9c4e98a491502278455780b7001e0e4c705818318ee2a9c2a88ea58a2626ca705c8af018a030c7058ae115b629b45ac83731786208c1524e0b915e186c927882f10420dcc7c08bc29a9f03f41f4855315462a9c5548e2315b631dc62481831a861e3c37389e1016e030c0078375115e0e4a6a1c7f71732187430c88af0aba1aec2f24b99818a2c5e3bf8bee8a3304ac14687530e921d1402a80510d6211f41fa8519162e167c5cc8c6909f203e46a1806d00de01e40f981fd18322f6c0078aa3016e28dc4f08fca97331d4c58b859f0a3204ac02a805107ea11f4358874501ca38346a1806d1832179440185710c5e2e6415d4d43825613e4146874903ae061c6d38497092207d45038a37049e09147c684cd19dd31a62cd8f49046930562cf8051196e17fc0368d89093604bc0eb8ea4962f1d4c3a286268caf145494246278d62176c8ea8b17100640b466b86270c5318a411a45198ea61d1428c8c150ae21ac45a986290b3e195c2f14c158ea614642ba85710ae601443588745046a189c63488190b3a178c60a8d89084705942114c698a321d4c2b88ca50a321d4c2b8902d0aea1ac44018d42982b02bc32bd02d260914663a986b10e8a176c2f285190b3e36245a990588a331d4c35880510e8a176c2f2859f0b3616748538b53001e08d431a802d0e063d242fe87c1103224bc41c412b825626ea0fcc449124d04ae4e18c150cae07e425d85b700720a044e487530e8a14645d584bb06860fe41c4838516a604ac0b48c891b6a15cc034805b0bc130560fc84bb0b6e00e44e48ebf1375195e32b89c297032ad457b92770ad9195e0fc84bb139216dc1f9808508fa00e414080fb030e372c5b08c771646281c56d87a11fc622ac7bb89130c3a243c4318b80820322ac4878f77118622f46b489f50c3a185c55781010ad916de0fc84bb0ea6195c94880510b6e270a32bc65713752e3e23e8b8f1fc5195e0fc84b100720a045d584bb13921d3c3a487cf118e147432b89c28ab300340a8873a8aab11f43d08c688a3b0f6c1f3851c807307e45d584a509621d4c4dd85591386155401c83e51a9e08b459389771829353e1168f5f1d9900e60fc855513762eac25884bb091a272423e87530e8a0a2c1f98085045a00e4766825b04ba1ba40d0871301ca061c5048a2503fe07346a78271190235bc75e403983f22eac4dd89c3045a12ec04289c907e60a2c2aa847d0e9e1e3401c825701ca061c63b8dcb16462d843fb8f770f8a1f3c89a827702de3e3c7a240398f1a07e425d808513920fcc145855513761294258847d0ea61d1438781c9005600e400485e50bc21cec331813b1c153d7e3748c159902305278cc78d19f21ef26d9c6b11c1a167c0b6867f0c52176a57fc3431aea0f1c03082c302763a2c0c28c0b227e2822574c0fd115e498a56fc84b1efd26a63268655018a17e23f9c8c70f9e3de2283c0bf0bf10bc63d080fb1b6507e64e182f11392141c1f3847d115a1fcc0fc8281135107e63f989c90a0e22b417883e708fa1d4c3a7874913761f3c463890f16c22d8c56f8ae91892296457f851f0f3e4a940fc81fb1e3240a257fc3e708fa22b4463890f16c2372c3a787490516021474f92588fe7272428388ad05e20f9c23e87530b6e0144358828b010a2cac57f80e50c661fcc4878b6311be061409d8f071e523d2431b4f07996e3a9483482349d4b1ac42cd85d11e9218ea627c02b0e2d18ce358902d0ae21ee458b86690c651fce45c89c90a0e0bc42db805105161d4c358847d0fe61e444dd88c90f9245c44ad85250fee1a0413b8b1f0bce08843c547f39172272428382f10b6e01440428b2b05161d4c45683e708fa17746278b6311be061409d87f29ba712141e54c4f87ce313a57fc9c90a0e0bc42db8051010a0a2c45683e708fa061c6e58b6115fe1e442ee8c4fa4a226ea57fc2f11392141c1f3847d115a16dc02880850516061c6e58b61121e22e463b8b2316561d4c3fb87c515fe1fce35880510d021a0c65b859b0b3e04bc0578f490056097a2dbc9c9115a0f9c23e87530e9e1d243cf8c4f07ca057c35e82810a0a04143f987c50b6e2d6448788b90d02179c30e8ae115ba29b45c88d5f1a8d16de0828a371c462b6c12586210f0640442db4c4f8f3e22b41f3847d0516021407e8ecf19f2)))) (q (q (q (ReplayFast.packedGroup 6 0x23245dd816d03a130061fa88c1121e244430a883f18e635cc0c384c5140a259c82d45f18256013c1fa803f02721d4c28c828d0e9e1d2424d808516ea217468b8c01165217c43fb879f0f1e26cc2ee84ff17f117c609c885d0fd617c445589b309fe19ca2f8cc0115c221744898863238e276c2f8877f15e9345e09c83f510ba167c01f800d10e6226c419890f02da22e443f88bb10fa26cc3cf8d170fee1f1430386848be317c430e80f713c1345e58f8b2915b62e3446f861d131626148d180eb09ee27449794c0190ba237c52c8187234632ac07589dc8be3217400180eb030e282452a8cab1802226c2f8861c9957218c1888849122130064ed89f515ea2abc3bf923097df218c462891096eb013c042812b09360fd409c8519051a2d8c46f8a59155630340c391a3231a154405c8c8f098a001c4fd814f0a220e6453f84450611013e3a287530d7a2fbc0aa87530e8a2dd40e2847d0ea6055478686bd009e345a42ec8a722b5013e7058753025605543a28b7509361af4146809f00c63dec6a78e29009e1a0c34083970b36167406f86eb103224bc101812b051a126c7148272840734840f5847b12a9013e095828d0e8a1d4c0aa8b7509363c346008e0b1a9e38a404f8f7b00c601b435e8203195622e4095849b0a320a342a88aa5154e295462a804f121e1f2442e4cab8a16145413c827711da348406f8cab24ca1bac23d892f12a9080e45c812b051a1d143a9851902aa2dd424d8f0d1802382c6a78e2900c61fdc64d8b291646142c2868511155631545d9820322e64132714c7c51b6e1f926a7c75300c605547868d4e9c171d4c09581551e1a30043a28b750a321e3c7148e0b00da018c6a78ea58bba04ac24d8519051a3a945b18a591556013c2a8839b1f1e0c4441183089d4b244c4348d569c5305543a98f0d177e14643c785dd1136229c5fc81550ea604ac7868c010e8a2dd403680631a9e04ac24d8d571c5238fa707c7c91365382e0aa8f0d0ea62efa6abc5190e9e1d242ee8af51f1e45ca6a7c3fb1ce92dd678686bd16e9300635e83f107be3f625bac40d015630042f181990b3a46747bd4319929a14e45ba42038d7a47ec20680ab02be06620aac7450ea604ac28c828d0e9e1d240aa80e5063211f41f588af04061af46a78df109f21e840af8d5715462c7c5ac91fb0fee243c77287c5117200d46c986809aaf28dc7118adb04963f5c1bc86210c3a20bc2b687872021353e3a982030d7a1d145f7c0931c1d080e18c847d0a3205545f78203001200340994bef8a320c64457812b07d611f40aa80e5051a1d3c3a48ecf15d23afc6a743198e8a1d4c095851902aa0e4c14683190b3e003c06786bb038a2fbc2f2855d1aae106c0ce4d958c1623ac41b90b49aaf1d4c3a2812b051a14640aa83190b3e26fc3cf88ad01ca04e41f482031aae061a5f7c753038a26dc3a2812b0a3205541c9828d0632167c00780d5137e13ec072806d015604e41f48da71ece14544754319937e1e7c1c986bb0bc6176c036855d038a02ac09c83e91f9505565f7851902560a343a9874f0e921d147528d9507d622bc18c855d1d7e1af4772849b1c1626cc8148ab515ee44d43c787f719362c7c5948b230a1e28dc56d8a2914b22aac62a81551d6a47ec5e191590c1a2e0427991a5238d3b9605585e49db312448474ebf915e04ac1f5828d0ea61d3c3a48ecf01fa2ba45038dcb1d7e20847118b610f1e243c2ee89d315ea20f45a18aaf13b621c42b688811db10c6628c8d95115e04ac1f58ea517de0a343a7874906323b3c07e8ae91a9f281c6e58ebf1c462b6c5b0878f0c36243c2ee89e7107a21fc5fc8ad1104647e218ccea51b2a3b9428c88af02560a343a9874f0e921d1435e80ab1a9e300424b84911f522d645b18b61171a2aac624902b136638bc2738cef15021b9c89a8318a05713ec3cf8e2f13161fdc3c088e49f5322bc1f5890f117223244d984fb0f3e351c5c88add0c2e179c7d44ee58a3222bc09583eb051a1d3c3a4849b1c1626cc8148af7226a1e3c3fb8c9b16522c8c2878513155631545ed8bc322b213cc772502987d649445b18aab17b6154427384f31f5b144c5404d959d4a2fbc28c812b051a1d4c3a286bb1b2a178c2ed855d1f593f2e7678a0715b603f467c86190f8a179c7a04fad8d7626fc0e288ad0f3e40a40558ecf01fa355a6cac75307261aec7528bef0a3204ac146874f0e921d142cf859d001e26dc4df81c5115a13ec3cf8fcb205236547b3891711d619e42d58e2f0f922a9c57a8c77257202ac0cc4d958bce2f242f280ab1d9e03f46ca8a069ecf14643cf812b09f622b43a983930d760a343a787491f5a3d9c4c5849709224422814c3e907a23f660558c009f971aec30588190c063f2c2d587c51d713f2e30586bb23d93eb65ca8b93155631247178f590fed3e0676b898c9ecf13ec95985530f8a2a9c3408c77027606147bd4ea582721d4c23e8ea5038a02aa7afc1031f593a9609c875308fa0e4c7bd86871f012fbe3a9806d17de1a1c09c847d072646ea5f7c1fd00da1464095828d0ea61d3c3a487451ece00fc2cf8fcb07d203f403c85e30bc21aec2ae88af180a2fbc2a9855109ce13cc7528f5f0c413a9628c812b0f1e17747528a8097df2a8c5538adb18ee188430d81830f1e03145f74c0589f61e7c2a98c050c41) (ReplayFast.packedGroup 6 0x50407b89e10dce1e3c3fb8f7b0f021f24415898513652f7e1fa813917922d645b18b6115b6237c6248c0d030e04f40a080f713c22adc373856d0f1e3dea5e4c8331226243c462922a95a704ac027857707ea04e43a98519051a1d3c3a487a101f6061c9318a071b9628dc56d8b6115a52e060aa8585142a0fdc095804f0aee0fd417081390ea61464146874f0e92039474581870f420bc45038dcb146e2b6c5b08833158a244c569c6210c3a243c4108b811f1d2b160aa8585142a0fdc2bb8519114e22ac7b34a158b0a04ac027857707ea0b8409c81550e8a1d4c28c828d093602142138a1501ca04bc7458d730bca0bc428580350f8a003c0b380d104ed285609585770b0a013c213808509361d4c1fa82e1027205543a28519051a1d3c52b8869158a2b4c4878b6316ea237c5148a59155600046068187231a012c02480fb061207fc2228a1503692b4e3a28753009e0b842bb85850256109c45c80af05e526ae5248b6d17f20a9c493887d061226142358ad3172920de30b8da113090bce3a9859b0b3a0b840aa838b068e0d1440c800f0af620e449786ea815f16742cd80af0bca00ec41b800f05e60afc64488190c06059c21989550d0224044d54ac58b3a166c45586eb12562b141c58bc9015e17942bc89b3057e32242199274815f00b40574bc997920ae47584ac58b3a0d1c1bd8ac51031295e3a9859b009e0214095849b0b3a15dc1fa813902aa1464146894f1222244c4558a5706260a4c1c583470dd620644958ac5979220e252bc13914ae29546e58c49154a061c2a886151d9a1fda4a7c04f010a04ac24d857707ea04e41468b6316ea237c52c8c0d0cf3012c18845858ea616740aa87450b0a179403686791b12253c1a688b90256013c2bb83f505c204e40aa8519051a039474580d3030e0bc46e58b61121e226c45388ab227a1f9c75f88ec929f1d4c2ce87450b0a179433c894f1b1201b4095804f0aee0fd417081550a320a341a6896d82723a2c06a8dff05e125ae072834d87120e341a68bde929f1d4c34ac0a5100519e602782e102aa02bc097802d071919d63a7874911c9174628c879f0aee22ac095804f07ea04e4146874f23f62a8c5538aa9171a31546248d470d2a1fda2c2c7530b3a166c17087450b0a174440c867500760bcc15f800f191210cc3018955120223b44d58eb88ceb1d4c2ce85d110320b840aa8385069a003c01a838c8ba31d4c5e445858ea616744a78585179220622c2c6750cf21d4c2e8859d0b360b840aa85190e8a205461190b505520aac2c28711040640146ca494f8ea617442ce857705c2055428c812b0e8a253c40c8ac505520aac00785850c060d3438888971b2a25b44e7896a9b2b2f8421c832b090e2552562c75302aa0b844a78819216a37ba4a7c2ad0af642d48c2800e8aef0b840aa87530e8a1aec4a781c50aee19fe2f185e50b3a365448d457785c21d4c1c9800f02aa26fc0e286bb129e26dc02781390256146403685770b3a174476a83dd0a2a246c40190cd0c1619d411582ad08fe20e44a883248aef0b843a98393001e14640aa89bf0f3e071435d894f009e04e43a2812b051a176c2ae85770cfe37043e28489100603540708683158a182a33fcb1f15b6186448d860b055a358a2bbc3930d76179c33f85770dd6200c794467f8c16200c33f45f1930a07e44c544898f8a3d02170c7530e8a167c17086bb038a4452170c7530b3e00fc027813902aa1d140958519051a1d3c3a483f50be202642f0855d1d6a122444d883316b22d8c5b08adb155631247bd879f05c23e1e4d985150aa13dee09c8b170fed3ad61fb816d05ba0cac1938be1055a0d0c3f38d8a891312243f587450ea617c42cf80990bc21574095804f07ea00fc28c874f0e9238a475a88a71ecf26cc75fc12b009e0fd409c8519051a1d3c3a487c9226a232428a8af5170e2fe45378911250a2d8c5ab849709222aac75f8c3d1502153c42684c9134129be28a8843107e3afc5d089a112ce1324269854f14de0e8a75fc8df13da4ac41d480f721f53ad62ae803f02722c5c56d8b5919aa26ca714c7eb0256013c1fa81390ea614643a7874911562c5c56d8add17222d644878d4f1c1723246934d4f921e244c462881f2455349e3f58985131a1e042648c018bba46d258bc6210c2e03dc0758b1689131d143a985f10b3e02642f0855d0256013c1fa803f0272055428c828d0e9e1d2424487f7163e2ca45918b1d15b62e345558c55187a300468b89b31156243c48986210c2e231407b80eb17e627845fc86e7103e498268bced91192145448789110aa2153c4d389a5114e125c41f84c91a4d30061fb816d05ba0cac2468be11936142c6b644898e8a1d4c2f8859f01321784095804f07ea04e40aa8519051a1d3c3a4879f0f1e17743738af513660b842448b6315561544285851507ee05b416e832b1ada2f82244cb870f1a0fd401f8009180201e44f080eb091216143898bbb1a2e145464b92b09a2f05b43f381d08913206c156892917f226444608957122220fc4cf8ba111be4ac41fb82dd1f0d0b863a2851902aa00242f887530b3e02642f0878d0f3e26cc3c785dd0256123424b84911502130c1708585102a24a47c442e180121c443898955177610e41708489100601aa600c3f5001230044ed881b114e161448787131172)) (q (ReplayFast.packedGroup 6 0x1d4c0958155068e225c30182e1001e0bcc01e85190f1e009c027857707ea04e43a2828d0f92326c285816f13220f2c1a58d0f056e02141788dfa869710cc1778e0085e7123424d83f71b1240f215bc6e9205a05bc68686830796343c1778949056d00f601e892b0dd624b449485190f1e009c095804f0aee0fd409c8155051a25144c789b30f921fdc5948b23163a2aac62a8c3d05761f9c42f82df05ce126c042843919360bc41a1850b0c010aee4198d16807b263c494881910e624ac37585190f1e009c095804f0aee0fd4170813902aa1d143a9828d13661f243fb8b2916462c745558c55187a345c3f3803d068e225c4a48603001e475415bc65d0cb61d0c2408dd2807b24a43f38819125624b401382e102aa14643a9874508720d2c44b8eaf0cba074468692ee804f1464179878f02aa00f433187530ba6198432c859d004e0adc2e7857910321614439812b009e15dc1fa8139051a383c3fb8b2916462c745558c55187a0aea179c155007a198c3a985d30cc219642ce8027056e173c2bc88190b0a15dc027813902561464146874f0e9217741798af48b0b0fdc06684dc8af30ab487544dd9a1e0fdc1a388971b16137489242f396862e1c1fa82b91b962d844d988c9121e2444453883314de21c215cc3f50af10ade095804f0aee0fd4170813902aa146415b85dd05720bcc7458527129e295c42e8d5685e7177402780850256126c2bb83f50272146414680fb05e241846b990e30a2619d215cc2b7009e021409587530b3a0554013803d0cb2173c32f86630b3615dc1fa82e102721d1428c887311362064752892910720ae4101800f068a0bcc4948e8b1bf626cc07184e313210ade3a98155004e00f432f86630b3604ac027857707ea0b843a285190dd624ac10182b7084e0bcc7458dfb0712264444984e112ea26ca179c085093604e414680fb04f2142c6b942b78e8a0b843a9859b004e1bac4958203009e0214095857707ea04e428c828d056e0bc43e48d22856f009c3a9859b0dd624ac0aa803d0cb2173c33182e10e8a3a2c6fd82f30e2e00dc0078345151d009e095804f0aee0fd4170813902aa1464146874f11561e7c013849b010a174427e84eb09ee3a2c15b84271d4a0e2419785850cd221a443191c713ea33bc5b28511124e154464d8aa30f02449a334c12b009e15dc1fa8139129e244a2c2c8ab117e20cc4af85ef1b5d0ade0aa82e10256009c2e884fd1d1613dc275804f010a126c01e86610cbe198c3a9859d0aee1464146874f14ae21a443182b70b0a0f2c1778487086e118467789cf238e26c443989728b0b055417087530b3a00f43318661004e04ac2e884fd1d161d3c1468519009e15dc24d808509d613dc52b886910c60adc0e1837b05e50ade3cf88ab07ea04e428585511ae6326c5528aa701ee295462a890f03ea44d429a41f593562a020e1c3c707920d1c40c82b70719009e01e86610ea6174c3318155004e0fdc0e880cd886a3be2013c5190f3e15dc455812b009e0fd409c8753051a009c5518aa715522e3462a8c491066353c4878e0b0fed009e28c879f0aee22ac3a9812b009e0fd409c828d0e9e1d242c28497092207f40fa8bdf101a32244898d4f121e208441188c9019a153c2758a7f0386050487d8e2901ee009c77a41c38a321e7c2bb88ab0256013c1fa8139051a070c6068ed71a4d03363a9812b0a32013c09c857711560fd43a4874f051a07f45ef8c89121e124424b850d150233bc53f80cd15ed16162bb8519115604ac02783f502720a343a787490aa2154c286851109ee2a046778a7f15ee03344878b6311be15e695880f701d643ec647806f1819033628c879f0aee22ac3a9812b009e0fd409c828d0e9e1d2445f88c5073e0e5440881c30f021dfc3c180cd030a32245038d4f224d0336095828d0a32013c2bb83f50f3e070c455813900de01e46478e2901d603344108b611225070e09c87f719f62ca4037807911be323c0758182807b04ac027857707ea04e40aa87450ea61464146874f0e92161450a83f7007a01b40fe806f00f217942ae857911561e7c0e188bf1c52326c3fb850d0a222c7c5948adb155618842a980eb235515e601e81fd02aa161450a83f70256013c2bb83f502721464146874f0e923e1c5508aa7187a315441989b30a2a2324942890f114e3afc64d89a7134a1e3c41f90ca872f145418ec4fd13650aee68b89b2838704e4455879f121e2d645b08adb18923dea01ec1550b0a28541fb87530b3a166c2bb85190e8a2e041cb88ab057637ec01e81c31032222c4478991071624ac18e82ab2251070e40a88fd136500f62bb8519072e22ac3a9859b057637ec0aa8b810b0a28541fb859d038600f440c82ad12520e2c4c880e11d250aee2bb8519072e226c095804f07ea04e41468ac505e1070e2bb8519072e22ac5c08155142a1d4c2cd82e10386166c6fd859d0cee0aec40c82ad125226cc1c5899109c225d215dcdfb057624ac4c8889307160aac547800e872f2e040aa8585142a0fdc3a9859d0b3604ac027857707ea04e428c828d0e9e1d245698bdf10362064644890f1172232401e87e503871a0437587530e8a070c34a85e483871d4c2bc8802807b166c33686690c060e5c3758d89055615e40e1803c99130fd409c8b5916c62d8456d8b8d11be31246068187027a) (ReplayFast.packedGroup 6 0xfd4170813902aa1d143a9828d0e9e1fdc3e2877f06322abc06f8b59171a173c2f840df96aa22ac489890f107a037c46c85270bae27d218cc519007a1e7c3a2875302560a3402781390fee1f141778b55038e15dc455802707ea0b840aa874f07162d64489890f107a037c46c852706310e2e56d838a85df146401e879f0aee22ac095804f07ea04e43a9828d0e9e1d2455a8af705de243c5ac8b6115b631243fb877f0f020e2e30e86170b9e15e2177c74f0e922bdc55a81c70a3200f43cf80270aee0b84027813902aa1d143a9812b051a22e41c587f70f8a1dfc3c080df05de0c6429a816f07ee0f1c3428347237d0c6628c803d0f3e15dc455812b009e0fd409c87530632173c5ac89130baf353c41088368b9f2b6c5c686171056261218cc519007a1e7c2bb88ab0256013c1fa81390ea60a343a7874917922f7c5ac806f00f22b6c2b68f7a85df071c28c803d0f3e15dc455812b009e0fd4146874f0ba219a44348863238e13ac27b89db14fa33bc5b58b4f124e23644c28511172a2aac96e40df917221cc45f853502de1a1430380df068a09ec72a83c71a4212141fb89b103d60bbc18c89730dd2204c4aa8435126d0e2e45583f5163e2ca45918adb171a237c5558c551226138c1c585ef0c3a185c2bcc0f70ad9138e410881f24c2185a1c5c83d14fa204459f8b4f10e2236404292dd073e06120e3c519007a1e7c2bb88ab0256013c1fa8139051a1d3c3a481c7071623042718bf91b3e276c57b913516d6370458f8b8d1c6e261427b892689c70e2c28c803d0f3e15dc455812b009e0fd409c828d0e9e1d24271837b15ee44d44ad8dc10a732c7c5918b8d18aa261440f891289c71e7c4558aa3154e2aa45c68c551892244c6e0881f25890e2e2bb8519007a22ac095804f07ea04e4146874f053a243c89a8b6315560dee76c835b03f313ac8d641c78f3e22ac40688bb12b20a74487913516b22db45c6898503f240ea01ec12b009e15dc1fa82e1027205543a98519051a1d3c3a4803d0bba2bd45a189b3038e0dec5b1838b101e203444d887112250e2e095828d0e8a1d4c28c804f0aee00f42ee89b302721d243a78af502aa0b840e3837b16c60f2c1fb8027071623044ed881b09c610d41a18539001e362415585e1006a302a29cc8b907ee41c2271c3f717c2138421c8cb30656362405283450d4d1386704847b9c0220621c5c12b051a1d4c28c804f0aee0fd401e85dd136604e43a4874f15ea055417081c706f62d8c1e5838b06b62a9c63b83f71742009c4878911114e2fe441d883f08f6130c2878be1134e15e43e288190fce05bc96081d109833624066447b82561d4c28c803d0bba2e1c4d9828d02aa013c09c82e10aee1d243a78af5038e0dec5d08b6307ea244448788a717f220fc23d883b07960e2c1ad8aa718ee2a8c51b83f71502259c21d899f13421fac285816f1a1e1f9c2bc82ad17c216946b6447b885e144c4b389a087972e1c1fa88c91066243c48888a714de2fe21c5c12b051a14640aa804f02720b842bb803d0bba26cc0e38a9707ea0bcc215842f1db214245518aa70f4203ec51b8c77030e060c8a481f30182091a1bdc3f511be2aac15c8ed905e60d6e76c854f06b6154a179d0e305cf0fdc7418e85001d0ade1fb8bcb0fcd071e4d987490e9e00f457a85dd0256013c2bb83f502721464146849b010a071c44d88bb121e2d8c5ba88df14b22aac8328ed9231a1544025850f24520c220e3c9b30e921d3c01e8af50bba04ac027857707ea04e428c8527129e13fc42e89da807b26cc15b85190f1e009c095804f0aee0fd4170813902aa0a343e485850fee23dc5948aab1db20e2c67d813b05e6126c8c68c9b0a16143c01e885f07920f2c4a28947068a0dec1a186eb0982071c007403d825614643c7804f0aee0fd409c87c9051a1d1415b8585071633ec09d82f30936326c28787f716522aac8c68ed9007a0554173885b09822552179c8f70256013c2bb83f505c204e40aa8753051a0fdc16f83c91b16142c1a28c9b05e6003a1c5c8f70256013c2bb83f502720554146806d03fa021464d83f70a1603340b79118856f00f428c878f0256013c2bb83f5027205543a2828d056e26cc3e48585071601b40fe808519360fdc28580cd02de343c6ca87e709c244f21c5c2b702aa00f428c878f004e04ac027857707ea0b8409c8745051a1f242c287f705e233ec5948b1d1d1604ec52c8c3d08f6121c748838b07ee142c24d8c9a890f25d44aa85390bad0e2e1a38c231d220f2c1c583f705860a4c24d830888f7255c49c89a3133e142c45c847b120210dc2438975068e3d7223dc73920261a1444884e2856f055401e85190f1e04ac027857707ea0b8409c87450ea60a342e782b713661f243fb8b2911be11ec4aa8d210af2126c0428c9b030a0bc44c8850b027609e42bdc7e11bf515e62bc83f7055a15ec196800f00da25ac0c3447b82560a3428c804f0aee0fd40aa803d13661e3c09c87c90fee2ca45558ed90b9e12344a685531936143c4c8847b09820fdc1568be106860e12260c139051a021426082f10876174e53c8ca888f7009c095804f0aee0fd409c87450a320a34254847b010a0bc46fd87e10e85173e095804f0aee0fd409c8519136616163c7828d0f921fdc5948b23163a2aac62a8c3d05750ade40c87e71366))) (q (q (ReplayFast.packedGroup 6 0x11c47bb860123f641845518aa9171a31242c785788c033ddc686895712fe243c45e85ef0cba17c6230843906861802238c0850256126c013828d16c62d8446f8a2914b22aac62481f5030a061c8c692bf017227dc27584f70bba006c2f884711501216e0428813007a11f40958027051a1d4c3a7874910be1a9c42d887da0de2d8a42fc47d15c22b6c46f8b1f16b206143fb864b1611216e09584f709d622ac042849b102600f423e8027051a1d4c3a787490d4e2d8c5b088df14522aac62481f50aa24afc3fb8b17234a1b9a353c8ab16123ddc0e088bd13ea398455791b88203204c23e812b004e0a343a9874f0e921a9c42d81250202048242dc15d07f6065473a8062820313f48fd8aa3154e2b6c62a81008d4f05741fd86a6902704ac3a983cd07ea0fc41ef83eb015603344098694906f0aac156800f10322234071482b86860edc5f0832a902704ac1fa83df02b900f60958753007a0f341fa83f107be0fac05580cd02ba0fd41f883df07d60f3435347398a56343a353c0ab0d2b3434334c1950cb33c3454f82dd06fe0f020aac15d1e09013e05586c71fa208fa01ec47d0256009c14687530e9e1d240aa804f114a01fc95f87f70bba1b9c3e78b6d007a196427d898b172a2e445368aab18aa154c2a78913092e12444118cef09960dc232cc6e7114a1d1432c8669092207f432e81851316192c2ec8b908cd307d437388a5103619a434a890f1196192c0c180e50a32042405b85768d2b2d645b18b8d1556262c2a8865d0a1614441fb867591ea1742334c8a5101a202c4348f77010a2d8c931818514b202e47e746598a72126c7bb8c450cc514e636380ab221a08fa03fc8a50a71013e0aa847d0256009c14687530e9e1d2402788ad1132196403f89f513b62fe44088b6515ea4afc58f8b29171a237c55586610cc6125c248865d1841198e2a985510cba144432d466183ea061c0c180790cbf04fc5f9465b8d8e0fec73d407f8e921d3c095828d004e013c32d8659115a055423e87531186197c4888f7916c61f1c52c8aab0bba1b9c5248b6d0cc6126c8c692dd09ee1974235807e8cbf009c46187490e9e04ac146804f0cb6196444c88ad02aa11f43a988631082197c3e385dd0dce2db43318aa3154e28dc5c68c77063213f412781a518410c66096831903061982331c6690922198c2a9855109fa1444336c16905cd19a632e8553092e07f46108b9511be061c330c6c71e21197e0958027051a1d4c3a787490fee2c7c5948b23146e2e345558d190caa193409d80c5194e1e1c331866116de197c2a984971841197e27e865e8cc712442a9855109fa144409681c68cc31974125865f825a0c6232ec4eb09ee33ba32dc47d118e1f3c2378f790fee20fc82d8b1c8cb3013c44c88ad02aa11f40958027051a1d3c3a4857916522c8c58e88df14b22aac68c8c55187a04342e788c70f9e11bc488883f133d043623e812b004e0a3424d918d0aa213f427584f70bde27e4677846b0be2042408680b9010a30322f8c013003a0c222f7c81111864b4a2e7c75308fa009c3a787490b9e27d459e8871122222e42f0c8cb0a6a175e1fb85d1a01a3bea2e7c0e508fa230c18c89111082194432a80bf0f8e329a2bcc0e508fa04ac013828d0ea61d3c3a492bf0fee177437389e70f9e29245fc8ad11186141c2bc891116c62d5c46f8a5913da2aac67285cf01720424009801d21460c622e7c02702560a343a98651109e173c0848013003a0c3428c45cf81ca04ac05b8003017a0e942bb849b231a0c2c27b82a68af3230c07285271086210418c865115d6237c4f68519021202dc05e83a50aef483c0e382ab1d0114660088013030a1b1c224c0ab18b608fa18cc13b038e051436380ab047d071e908920f03a20ab447a410993f204240fa89e0809f11f40958027051a1d3c3a481c7257e177457a8b6d0be22e4462a8913121e20f402741c796460c6462a8b651226243c41e88bd13e9055623e812b004e0a343a9874f0e9222ac0aa8ab515ee17a495f8b1f15b6173c30b91b7255d0556455847d0256009c146874f0e922db418c92bf15ea055440d81c7130a262c224881f105a13ec27e84eb1502244c2488b6314b22aac2a8850b0a2211ac18582ef254a23d2177c3f705c3403417341f580de34220e3c8ab08fa2e445c98add18aa312458489130fee20846e84155915617c45c88c551612037e461804f917a276a01eca071b962e345b082e0804f04ac146874f0e92146402781390aee0fd401e88ab0f3e071c1778b6d004e2bd42eb89130af205545038b8d130a037c4c541558ea604ac28c804f027215dc01e88ab07ea175c4878913107a0a343cf81c705de009c3a4874f15ea15e44e98aaf16aa2d0c0aa82b911b2203443f88710716126c04285d12346294c27584f703e9175e3a4874f004e071c28c803d0f3e04ac0278139051a2d8462488e50fed15e65aa8b8711560fd4489890f107a21f446c8bf912d20ae440f84eb1f01009e1778b430a3200f43cf8577115604ac02783f502721d4c14680270f021e144af87f7163e2c8c56d8c550c2e244c4878821107a149c438402785de2db428c803d0f3e15dc455812b009e0fd409c874f004e0c6658f8b23171a3154170c9851316244c06fc4491961009e1778b6d038e146401e879f0aee22ac013812b009e) (ReplayFast.packedGroup 6 0x1d4c01e83cd136e1f3c095828d02aa2c7461e8b231a322ca455580550d161d3c3a482e9113e22c45fc847111a60f3402a86a70af2142c48a8d0f201a04ec0b186530caa003c2ca8011082515e64d289a70a9a257449d905e85d30f342bc8753007a26dc095828d004e05545948aab163e2e3402a879f0e9e1d24353898b131a38dc174895d0dce20ec18c8d9f0a9a24847d646a7879a13f427584f705ce2a0416e809908c20c9c1568bb924250ba6095828d004e00f40aa8b1f171a2b6c02780550f3e1a2c8778e7905d1178616e809906550ba62bc8027007a26dc3e7812b051a05545918d1916522aac58f8b8d15b6013c02a879f0d161d3c3a490ef131638dc5dc881912ae257437382e9112e0c642f3854d1332194a2bcc75308e312d415491851b89055602a868b254a26da027c7530da2055201ec12b0ea600f43cf804f07ea0fc41ef83eb0d8e0552027c03d0f2217743d1874920321e7c23e812b004e0a343a9804f063215e427d89830cba3a2423085e116c62aac331855108e214442f8c3f7242210e41a18e4a8bc3141c489890f0a4e22e446385e08af304ac3a4803d2032013c18c874f0f22279c56885dd0f3e1fac23e8027051a154c5518aa7171a315428382a3114a244c487881f118e30044c34507917a480a151c2a317f10c6624b849119dd013e3a78749007a1e444f38ad10bba2db43cf87eb08fa04ac013828d09d6204c2bc804f115a22947448bf90546153c28683188547230c5508aa719ca31544d4810190822442027c75302560a34013847d007a1e442ee84eb0e9e2db4409857905461d244f38ad113aa2aec57a879f0fd61d1435388c31196276c2f889131046207c4488aeb172a261c269888f15462a9c7118c7706e2013c0c181f50a0e0402448c74511be29b455585531122153a2f8c7490e9e00f43c88af5004e04ac23e85dd16da13ac40986a71186276c146857905461e7c3a9874516b22d8c2f88e23171a237c55589870aa6153c416889183fa132c0c283710a711a9e3a78027025611f401e87910bba2db4275881305461e7c3f58749121e1a9c5ab800519ca329c3294813885a203445e8890854704ac275842d007a1e442ee8b6d08fa1d3c1518813101a224644c8961124e243c61b8986902704ac27582a3007a1e442ee879f08fa009c14687530e8a15e44098145029214e445686a690271d4c095828d004e11f401e87910bba13ac2bc82a302761e8c3cf860102861a9c4568e8906311a9e09584eb085a1d3c3a4803d0f22279c56889d5157617745b6879f0fd611f40138753121e2d645ab85f1171a33944c389a91cba249a151c13b0e921d3c01e879115ea17743d190190f3e11f40958027051a1d4c45c88c3119622f44ed8579114a180409f814313c201e415181d11d124842151c0f50546193e50681868c031b1c09184010335173e46583a68af347ec5538c551eee07045fc431987ee22945fc883b241e0ab474888188203165c327403d902600f423e812b004e0a343a987450202232c18c85f1121e2c244568877114a15e495f895b16522c8c46f8aab1a3246342e78e050a7115e6095847d004e04044658813007a0c642f8890f114a21dc456891116120a343a987450bba149c29c857916522c8c46f8aab1a3246641bd85ce8af3009c0a285dd170e04ac23e88cb102600f418c85f1121e229443b88ad16120a343fb85790f9e42f426789688be304ac013828d0e9e1d245b18b61155631242a9854f257e125c24884cf13c50c6601388cb102600f423e812b051a13ac27b897f121e2d8c5b08aab18924afc2ee8a81021b12448254101902600f423e812b004e0a343a9874f0e9217c4080831909fa25ec4bf810d16b22d8456d8b8d18924afc3fb89d30f9e349c557880d110646e43a9812d0cb611c4908410d807a25fc4bd812b09d613f4409847d004e0a343a9874f0e92244c487883d118e22f43008c01257e2c7c5948adb171a237c52c8891112627d44088b3d0cba21c424886a7021a1984331489389c621a442d489197f2149c271885b825a4842300c12b051a2a8c5548b8d1892349c3fb43198be2040421d8813007a11f40958027051a1d4c3a78749111e2a8c5538aa9146e2e3463b8c551892351c2c792bf0fee22ac45285dd0f9e15e45c38bf912d2070426a824b063117c6409803d08fa04ac013828d0e9e1d2445684fb111e2a8c5538aa9171a31546248d47131a163c489890f257e248475e41019a1a204c01e847d0256009c30083f70be2224408084fd161222e417045f19a1a255c0958027051a1d3c3a48b6316c22aac624888f257e13f427584f70bba17c454041018c020404409803d08fa009c42d812d112225fc48788c71a0e058c2bb48918c020fdc6868813007a255c23e812b004e0a343a787490e8a223c5518aa9171a31242c792bf0fee17743e287cf170e25a42618be10872250c65989b112aa0c9441a88f490b7204c01e847d02560a343a7874909fa223c5518b8d0b1e216c4528913103e2632447c5530a9e125c24884cf2212217e53d8a990a35216e09584fd102611f41468aa3154e2aa451b8c77189215e40c381f3049d1806080881308fa04ac013828d0936021430084fd1b5247ec8308aa3154e2aa45c68c551892163c7bb85788c030404409803d08fa04ac013828d10b6)) (q (ReplayFast.packedGroup 6 0x23662a88c9b15421dec6324813807a1eb45bc804f004e1a9c0a1813f0b4a1a5446387cf03fa04ac1fa8139051a1d3c3a4850f0a262a0444988d903fe111c2a98aa1154e2aa46728c3d18aa312440948d981ca076450c8007002203dc47888978f7a097a449c8c70f9e289c5108a251a32315461e8b211027243c48887f70c2a204a448c7ad16f2013c01386a7028604fc2d28695118e1f3c0fe812b07ea04e4146874f0e92287c4f081d901ee006c0ff8a271442289468c8c55187a2c8448887f7102717243bd87eb9282267a3d6c04f004e1a9c0a1813f0d2a1f3c0fe812b0b4a0fd409c803d051a1d3c3a486e713a6278458587ad030e03cc07b801b0f561fdc64d8b290a2628a47da47ad952e282463b8a25154e3b642a98551044e3614871850f03fe06a428446a7804e169434a88c70f9e04ac02783f502720a346068cfb140a372c6728b610ca6195448789110ef221e4420881d1c351a5601e89b288e3051468e8dcd181907f601e89b303fa04ac24d804f0b4a0fd409c8027051a1d4c3a787490f9e231c2388ba1173a2e7c46f8d1918aa31240fa8187030a243c48887f70172207430a85c910e22cfc59e89d5155a1de4334c5970c99172640788410c9a1de46534471804e169446387cf03fa04ac02783f502720a343a9874f0e9211c4682899f0a1e0c6456086e70ef61e143fb8cfb1ef22c8c0a18d190c9a21042cb4471804e1694463812b0922126c02783f502721d4c3a48471121e244440e883f10e225045b88b3c88e311c401385a5118e1f3c0958491009e04e4146874916ae2d846728c490fee1de43bd864d134a212c287894106322dea238c0270b4a231c3e7812b0922125c02783f502720a343a787490bba1b9c7bf8a81107e143c23889108b57145468245a5807a26fa29cc515192e3812151cc6d133d013e01e804f1365002600482ab0b9242d2027c7530e8a013c36382a3024a169429c812b0a2a01541ef8027118e11f43e7828d0e9e126c6db92850aa21e344348aa1154e18dc6728c3d18aa179c6ce89a7121e19343bd88770f59169602782a30ea6196a2cac3fb024a1b1c0cc8e7700c50a8e151804f00aa04ac1f58027118e11f43e7828d0ea61d3c3a4874502ba0e2c24d86c50b2a13e48fd8aa715523154624915912221fdc7ed85268b2b05743a9804f0d8e15e609190f10a790e2e36380ab08023b9460c81990ae63e1416e8f348547013c02a812b07d6009c463847d0ea61b1c14687450a2a0e2c21080ab1832316c29e84f905462e2a29ec123032d0e2e0278753164d0a8e02a889d115204ac1f5847d004e1f3c146874f0e9213e42a791a90f2617744f38ad10545013e01e89bf025600f40278bb7079a1d4c1f883df07d602ac1c544c188722f848cd438b82ba1a52027c0270d161f3c095803d051a1d4c3a78749009e1fdc3c687a10f1e17743738af50982235c28a89bf057611c48b9840d1d06316c1c5447196f22d8c5ab8aab187a11c41ad44c1804e1f3c095828d0d16013c3fb878f0bba1e843c6803d0ea626fc15d83fb02ba0e2a238ced90aa2309c2648318871704848c981950456018a15dc227188a0ba2113ced90d220d6a027c0270d161f3c095803d051a1d4c5948b231556315402785530aa2145419b822709f20aec174c8c722e90aee36884091ef9089e095828d16522aac3a98027007a1f3c345804f0aa20cdc28a850b1646315468c874f0e9226fc463890f1222226c45382270382149c6b48abf2385089e1fd80ab0cd1013e58e8c3d164631545948aab091a126c4df80ab118e0aec48784010bc222bc1958f0d1bc23c0c892403d804e04ac146874f0e9200f402a868b0f3e0ba4113838b08e2013c4db85150f9e4a948d48c9b163a13dc2488c3d22123672238c2e9004e00f402a868b02560a3423892a51652237c55581f506f61984254c0f7234d11c601e89b6871700f4013919f0e8a1d4c095828d004e00f4113838b05d201543cf868b256607f467c438b89f601543cf868b01561b4420d85e50aba26dc3e785ab0715089e174803d00aa009c345812b051a126c113919f2565089e01e89b70256126c174803d00aa1e7c013868b051a1d4c3a787490f9e4a9464d8b29163a143c28988df15560dec8c68d6519722bdc27b895b0bd227bc53f8227018241948b642e9807a1d4c09582e907c60fbc8b642e9879a1d4c01e8055004e04ac146874505d20fa41e880ab0da217942ae89b707171a2c9528b1f15b62714072815d03310ba61e6803d00aa009c345875302560a343a282e907ba02ac36885e3136e161c3e792a511ae2c8c68c865502760672174c3cd007a01543cf80270d161d4c095828d0e9e1d243a2804f02aa2c7c5948b1d146e2aac61e89b70f9e0e2c5b682e908e2246c45c8bb910360ab4254889f17f215e4285850f0a2644442d28a80895300f45dc82ad1036009c3a9812b051a055458f8b8d00aa1e7c3a7898d124e23fc889911088e304ac27e87450e921d3c3a9828d004e00f402a868b0f3e0f340278155163e2ca45558b1d187a26dc3e7838b0d4e3a14260438b879a26dc5c68adb146e015455a8af712b617a41c588b108e2165427e853d05ce269416e85e1117212a4909459588e201544c4891d0b2a0b9c16e80990bc2365424683430a9a142c73145959ede03ec91842e9804e) (ReplayFast.packedGroup 6 0x23217fc7450a1622e407580fb01ee0bfc1fb900d03a211fe0b1903685ff1d1428588cb073e2ecc0c290370b8200fc0464157979a03bc1f58379121e03940828d1b232e2324465902d0a5a057c3fa415189321e7c24a8497087e110c21e8441091a11fc077841b115a26345ca8b93147a29b4624815702a20de41e885471a36093c6f84151883603bc5e681051b1a3c240a89037136e1d1417f87f082af2f340ab8f251b1a38ca23fc499092a1e7c24b843f088610f4220842d091a04e414785dd081e26dc33483dd0a2a46a42a78aa3155228dc5c68c491e8e26246bf87f70ff622c43e287cd0e8a11fc48d86bb0e9a1b9c6cf8a3510763664305809502d643da305c695069a40da23fc9b70a2a0f74207891511c6182c7fa82ad00da351404a8325219a0594115847e8cd3126424b843d088610fc2ee89b7092a103c14781390f3e110421d848d1e4a17cc9528b1f146e1a5467686688d2b03941278e8a8cd317cc686840f1236343c36b816321f217d6155800e8be705bc47581d08bbb1e7c1f488ad01fa40d41bc4499888610f421d848d0016126475b89cb1392002c013879f115611f44c68b9318921fec1458d388b930de477581828b4b05bc6a9900885ab2fe457c88510caa012c16a44878ee202b43618487232e0cf410e44878ee202b43618d2a88a3162438d85ca86d71d448af42a39a1a08b48b541fd9a2229544329247061907ce51b8adb049618643c38228835f269442289a2835341f427584f7167505d635d83931cb104063cf88ad09f603f40c18041009e2b8459489c50c3a37048ee86f100321c6c5cc404f808229b4555837906ea154c2a7843f002e030c7f6403d8102463a013c0270b4a1a5446387cf0256013c1fa8139051a1d4c3a78749020200f4042807900de27845a286e702ea346462a890f122220744388841107e19343c28779054505d6080804f007a01bc03c8c8f0d2a04ac14681390b4a0fd40fe80270f9e231c3a7874913c21b9c46c85130a1e29fc21d8bf3035e021403682bb154e2c8c11387f70f1e23da01ec03d0202009c2d28695118e1f3c0fe812b009e0fd409c828d0ea61d3c3a486a70bba35cc0c381431026143c2898a0915762b04512800714f6287c0d490a0807b04040f982bb004e169434a88c70f9e07f4095804f07ea04e401e828d0e921d14072836b02ea177446c851308a22bac6728d1915562d5c58e8b9d0aa6243c48887f7103a0db43c6877b1322267c49c883f1282121c5b9887314f9114634a812b051a013c09c85a507ea07f401387cf118e04041b581750bba2364289814303e600f43a4845101e603dc00d87bd1322255c2e487f71ef22ca458e8a29187a07fc4cf81d9107e3f0a2eec5dd0f59172601385a50d2a231c3e781fd0256013c1fa8139051a1d4c3a488d90ef2144c32685c90b2e210442589112442267a2e4cac1157e2242228c04f06d605d401381430b4a1a5446387cf03fa04ac1fa8139051a1d4c3a7874913c2323c5f98ac116f61b9c50d88d90a1e144c54081d9112607fc2238553154e2aa462a8c49121e24443fb86150cd10dae01385a50d2a231c3e7812b009e0fd409c828d0ea61d3c3a486a700f201bc4f08ac10dce0dac32986550ef217cc2cb8f791016011a1b5c12b051a013c09c85a507ea07f401386950f9e01bc03c8bf30e9e1d244f086e7118e236428981af15d633945558b57163a089c48787f70c2a27da080c2bb004e169434a88c70f9e04ac02783f502720a343a9874f0e9204fc353806d010a040457588df1d3e060c1fb80cd11f9040609f80050ca619542fa80bf13aa060c55d8dcb0b2e2d8408042bb804e169434a88c70f9e07f4095804f07ea04e4146874f0e92051429c85150d4e004c2a888d900de0aea0f9c0270b4a1a5446387cf03fa04ac02783f502720a343a787490fd601e403781f3028a14e428a855111b20aee55086e718c6278405e85ce83e7013c3f5806f00f2009c2d28695118e1f3c09583f502720a343a7874906d607cc57b8bf30cc217d409f90ec83e70dac02787eb00de01e4042806d007a24b401385a50d2a231c3e781fd02560fd409c828d0e9e1d240f9813f0306281463b8ce5154e194c76c8553044e104c87188f683e72d0c02787eb00de01e404281f300da00f4496891d004e169434a88c70f9e07f409583f502720a343a9874f0e92278437388d90a1e144c54081af057623dc11384f315462a845538aa908a2339462a8c49054224443fb85c910e123de09688f6857704ac146804f027216941fa81fd004e1a543e788c711b2144c0d7803d12561bac3f5808512521d4c3a286db05763abc2d182e686d7013c3f5806f00f202140f9806d007a24b448e80270b4a1a5446387cf03fa04ac1fa8139051a1d3c3a480e511fa27845f986e711b2143c2898a8111ee089c2798aa3154e114462a836b121d23f607280e911ef0fdc44bcf0309811fae01e80270b4a1a5446387cf0256013c1fa828d0ea61d3c3a486a7027e050c3f58abf15ee2fcc00888f11026039407980f7112d204e09c81871c9a281463b8ce516461fdc3c786698ef2172433447eb809e009c353813f0b4a1a5446387cf03fa04ac1fa8139051a1d3c3a48b790f5a236428981af1026061c7268a0518ee339461e8b230fee1dec3c785c90fd506be3c990e3035d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c12780fb00aa039c07c824902721c342178463091e124460b8aa715523154624858f17b21fdc38d87831b3228bc5188a3513ce29745c486f3067e26344c488a512d213c62788af28e1b0a143d1824f01f6015412480e701f203cc09c8225085a125424b8f470886251444c88a51312297464789db067e1e2401f8d99146a2e244b484f10a2a3bea278c05511821e8c60b91a915422a9c5548c6318aa31244888bd91ee2210c3a280ad07461c32112c7a30a06133411284d5182e26245548c4917b21fdc379871b13a613c2281cc5d14f21b8c3c484f196ca30820bcc7a3050a04e428184f1001613f43fd8b1f16522c8c51b8b8d15563154127824901e6039c0bc854f0aa61334231894521f6251a4a2ca31128a29fa4a3c00b09fa092412780e7099a118c4a38a9901f601540bc858f0a36252467f8cef1eee13fc4084949891a13f412780e701f203ec079813b0876125422181d1102626243f3895b0286328c6cc4947945a29ec4a2c22908861e244c445038f460a1409c8a2516421fea278c2850402012410384670f4604e427880f301ce2fcc4eb800716da443c5178bd914322c7c0ec8a37171a1b8437282491b3210b426a8c2089e30a14100820708ce1e8c09c8beb0092091c12780c109e2140c8878c5d143a1b940ec4367804e0a2c23e88df145205fc0c28c0d01ca0d9c1f083f30a4a389a4a1cedd0dfa2bba495c47d193d0aee24d82bb20e524a67db80398016021449483db1eee2fbc7f5890f115a22ac44c8bf9125604b401c8b2911be061409d81450d6208d47a48f131e5124ae1ed8bef1eee243c44c8bf91252272c005808507b604ac3d18bd918fa2ca409e814111be2fcc07988928073002c09689cb00721fec3fc878d0eee1e6c11a87cb15ed24a6005828b1395245645f813d028215f247ec283112523de7bb8bef102222fc96948d9850613f41f8847d11222d8c45a88d891232aac756889091b31e8c23e828309fa0fc45948b63172a2f647f1858f1a3a2fbc7bb871b13b62fe458a8893140e28dc12587830fad224e0c18187027a050493d489191be2aac0c1818710a2114c09e8141225d2146288848f0a95111629d85130a1e0c4c2228a7e908b2c8c4f48b2915562964514886d07e2126c839808b040e46341888447098a0e6c6b8483b90da0fc424d9073011648bc2e5918d159613145148a59040e081418884471af1191e5528aa71552344462a8c490b96244432387f8895f22b4931891318d641fc0748b6316b61e6c46f8d1119fa172c94084ae904b11f4349876c90270fdc156832d064a483c02d8b5290170fc497a47eb89fa1ea460b88ab18491eb645681050f5228dc7118b8d049e092c1bc8fe5131a1e2437f91ef183e3772276c8ad09da30d4229479789a2031c62e47878a2a44da3bcc9bf07a701541d089c909f60a3c1e98c77154e38bc4db43d382720e844e4828f07a63b3c08089b687430e844e487538516009c09c879f02a20f7424887fb1652237c5558453150229fc95880f7095243ec0378c7c8e9f00ac3a4c80325691a9e00583dd14fe33fc8d190fb20c9114e27584528d2b135c25486698306061c09e90fe8743002c1ee828f02721e7c0a883a10cd21fec3fb871b136e14548d487c90a9e2a8c5508adb171a318c61e86a70d2a07143a69135221231fa353c71b085e119423486a712b2265c1d483a3027a0504925833f14b6279c4eb86f101ee1862353c989131626843798825113e465234ac49f1512275453d86f3208119a600583dd16522aac8fe854e8743002c1ee828f02720544275853b136e19a459488df0d2a2a0453c8a7f150e297424f91d307411a5600584fd091a123c874860b1d160df67a1903704560df2334c00b09fa1e7c0a8848d0ff61fdc95287450e361f143e48669091e182c74590370456035c12b8b6703762f3a334c00b09d6197453c86e7150e1d340e2849e8743237c4f68185030603dc0758bf3008a0e822eec3f71e4a40fa24cd03d001d055e45683e901fa17220a8c15102ae271a17fc7a90506093a0abc43b0932125c0ab81510ee2123424a8bcd043a03bc1f588ab087e10f42ee83791c4629a45ac8b911e8e1e3417f88ab121e2c2434387dc8bbb03940828e5e82af1264455848d092e12540a887710c1610ec1fa86a502ae039407d80fd206e19a411585bf04ae17744878b59171a1e5c7a345dd9192232c0b292b482af1a9424c83f51156054424a8497087e110c21e843b0bba0de45358e231b962d640ab890e8bbb1a9424c83f51156054424b843b0bba281c6e58b8d16c23d1c17f890e8cd31a9424c83f51156123424b849502a21dc430587df1aa63b84463890f16b22e347a3878d0f5240dc74581bb1a3d1776352849907ea22ac2468497092a05443b8860b088610f421d8157121e2d645c68f470f1a1ea42ee460b812a460a2eece8b1e8516fe804847f82d211fa0abc6a507ea22ac17f898d02ae2d745c842ff8f5226e446388c90b49055e41e86a507ea22ac4c68b9115ba188430e882110fe29f459f88710b7e158c0c3818105060314322857d028216920a8c499092a125c21f8443087a10ec246879f02a222ac23e898d172a2e445c988df14da2aac56e8c551892055c1fa828f0bba243c489854f0ff61fdc3e282ff0306061c310861d018a170402085478032) (q (ReplayFast.packedGroup 6 0x1fec3bb893700a23e740c28cfd095e007c05c89f6926f0154005812b1ec626ea41ac06d010e1d7222dc45b106a24da4efc8b9118e45c434047c1915a142c68685350a9e10ec5518a371c462e344c8824b049e0dd47e0842f018e1f024d8ca0f1a521d724d5caa718aa2a9452a8aa3171a163c7bb8cab102126464568a371c462e34125837513161e243cb498f95462a9c51b8b8d18aa40ec4c5898d1f82242c4ae91c710c621a451a8d9f0dfe36624b9c689228d1f0645683751316263444286ff240e0d023acc6b11a7e1d64768428f846a1dcc358828f0bfa17fc7a7428f8ee61ac431a85710c4e166c6348cd30f8234fa145c28b051e002a351c05519de009c09c806d0d462ca43fc87fb1ec61f344ba46a3950201bc03c8bf301d20214036805514f2290c013813907da237c51e8a6d0cc2060c35880c101861a8c4b8909d103a22b415289c306de32dc57e84f91f4a25ca351ccef00aa009c3e487cd12ea1fec3518b2318aa243c5d38afd12ff383411a49758d621e347c68cb715fa25ce706863692d7009c09c83ed101a456444e8b5916c62d8484e8e2311be28a462491350f9e1f3495c87fb202e1be44e1804309362584037807917e60a9419d929892c3009c09c8187030a08040748049029d251e1f689111c9a2d8c5ad80e911be344467e92808cf722ec46089da8c531ac433d8f130c523a9a33dc6b10dd240b433d452f8d6214ba450c8f907ee22846a283450a6a0f1a450c8f90e720aa421a83f71c71224e2a9824f088239423c5c00b050e2e545c98a3d18921e2c3fb8221027238923c5c2490496006c778450394f62a6451d8b93150228dc58f87fb0fee1a7428d8027001615046778a3918aa140a34ed13513361bcc4c4450391ee33fa05dc24f049202ec266878318b9121e23187a309fa28dc24384cd0491121e3d184fd146e2e3412782490176140a221c24109fa154c4dc87a30d3a110c2208487171a1c344c688ad01dd121e3d180550d2613f458f8b590ff61fdc3a687470f162bdc24390ba8f171e043c1898917fe092234ec05509fa154c2298241182e14444dc87a30d262a0453f8cff15f61a745ac8b6316c2237c62487fb0fee3ccc3a380510fae1c340848892890f13f402a855308a6305c2888a81088609045c382850d26219c3158f8f1132243c2fb89b8850b1d1427e855308a6305c2888a81092a125c21d848d015a34ac02a84fd0aa6114c60b85111502125c21d8495091a121c23e878b015a1d14220844304821b1c35887fd1196243c456870d140e06140c180e705091c3627e8a37171a1c323fec1450d6232dc2f2908b15c51e2e27e8b8716c617dc5558c170aa6114c2888443150117de27e87a316b22d8c5b08b8d155631244c6898908a609043fb88990f150a1600584fd170e1e8c142813907c217dc4c486e30b1e29d46318c4915421fdc22982410f171e044b445f7801613f452f87a3050a04e41f08b951726237c51e89ed155631240c18c170aa6114c12087f701e6144438d8a8108823ab4124808d0f0601141148a3516361f5c46585070bed1b8e52f898d0b1e22945fc8f8f1222210c8d085f7867e0e92216c7a3050a04e40bc8c7c821303ec02a80e701f203cc3d1828502721ff44a38027034a1fec58f8b23171a31544c4858f085a04e411b8055004e1fec59488df163e01fc371892716ca2dbc56681090bee1e2c3e489ba885b04e414287a301e6039c07d80550dc61ff44a380270ff62c7c5c68b2911be06944508aab01f203948c6842d091a07c440989cf18fa23d409d8949a42207424a3c7fd0dc61b9407d805501ce03e407987a3050a04e4005842d088206cc6488a13142e277c5238b0516de2a346108b9517222e4c52c8aab18aa312460b87fb08c61d5c24f886d00e64084489442d8f460a1409c84f1036210b464d47fd8f460a1409c87810fee2ca455587fd034a11042a9800a8ffb0a1409c87a30f021fdc5948aab12c61b8c07989470ffa256c4dd47fd804e258c11b8b2915562c7c51b86e30dca1e8c1428139182e154c447846303e21ff46e4494780163bc460b84630aa510b637187a3050a04e43e48781085a1fec5948aab0a9e26ea450c8a1030a01bc5f98c7e914343ec5b58c20885b03cc3d18285004e002c60b8aa3171a262422781b3142e251a0d8c2850f4604e42a98aa918921fec3fb871b004e2a9c62a8c7715462e3451b81b10492092c37a80f301f601542c7842d0f0226242278948885b279c6748fd3170610b44c4899b12d106c638d8783099a06c411b80e71142366462e899b145e26244a7c92313cd06c60c180c1036113c614287a30272154c5548c490ff61fdc38d8aa718aa31dc5518b8d146e10ac21784f10a2625243c188a10306093c0c380c100823942450c0fb046e01546cc858f145e28d44f38b890de622824a4c2850f4604e42a98aa918921fec3fb871b004e2a8c5c68a37129113c6217842b050a1e8c09c8553155231243fd87f70e36009c5518b8d146e13c44a4c24904961bd407981b319d2285c3c0894796de3082278caa718ee0a1409c84f101ce2516060818289e30a1409c87a3155231243fb87830ff61c6c0138aa718aa2a8c5c68a37045228bc5188a351972279c52e8b890dea1bcc127898d131203ec07c887712d2015419f8997114a3d14278470d850a) (ReplayFast.packedGroup 6 0x12dc8cb42bd80aa0e0c1f8886d0d2622b44898b6118922d6c6888b5719ca2d645c68e2309f6014446387cf1c6e1a8417282bd0b9a47143f887d90a2d0af61c1805507e213ec4368693115a244c5b18aab16c231245ac8b8d1c6e0af43e788c716ae339452c87470e9a1fbc4f38af720762b4483b89a885cb01dc04182e50a2e1fc2350c0cb0ca616e606180b906e9032e05f80cb06e9145e003903313f6052c32a42e58e8e16e4854865505ca193215ec7cf047641e4854423780aa0e0c1f88237057a145c1418443154e31543508fea8a2f0af411b8771011201541c183f110da1a4c3d986b308e2232c0a28dc716c6237c52c89ed1d8e3d944dc85150a2e20c439785cf0d5e03d484b849521a1145e02a83831b8e2d6c6888b6313da296446583f110da1a4c28a88310b9e02f44fb801d003e0c4c28b85cc857b08dc3b889b10f66273435989b900aa1a4c044838307e221b4456891316c6237c3578b5b1a2229645ac8b8d1c4613ec5168a3b0b9a172c8e282bd13a22fcc55790771ee6440251dc05507060fc44368693115a244c5ad8d1116c62aac52c84fb0a2e0c4c188854b052e0a5414c85130a1e29fc8228ab323ee171a516c69301120fc4436891316c6237c3578aab24c6342c481907c8d671acc3ee49b1846e01541c184fd136226e4510c28307e221b434988c712223e745b180e701e6276646f8aab1a16339a4d8c7710d66354c3ee816f1a7e077c84390051361273609687b30c931dc47a1825d1cbe097c11681b9141e3434251451787e21a4c43688c712222d6c6888b57187a2d645c6848f092a150c2a2851708a21c7c4d34517918e145c377875522122c044d287d113a9145e349903b0a2e1bc437985c7131a26242c588a52411145e3aa910916022b3c61041fd80aa0e0c1f8869310da231c4888b5b1a222d5c61e8b6314b2237c0448f9d181a342c09f89f7003a007c189830d0b8e07f4247849505b21c743248a4d149e29ec5bb895d139908de044805507060fc44368693051608dc2388a210a2e22b4489926316c6403c07a88df1556123c24a8c0d08a6460228bc38300aa145c51690e913b128b61f88693119214547f58b6316c22aac62492dd202d145e1c180550e8a145c4ec4a21846e0a2c044805507060fc443686930886236427e87a315462a9c07380f3171a31dc62a858f181a135c7f58f770af9276609689d9141e08b4506cbc113eb3d2412e49d9825a21244018ebb036e26ae0ef82611e920962424c12d0fca4ad483a45178e9a1d1c1f8886d0d26232428a8feb250a2d8c5ab848f092a2aac61e910925ba2f444d242378516022402a838307e221b434982370a2e22b4257891324c61d1c3a680e92585145e11b8a210516022402a838307e221b434988490c8e1e2c27e842d0f462f647568c7d108e2c8c09f88df13d2145c681478ba1d21e2a424c23714420a2c044805507060fc434987450e8e1d343c584fd0f46211c46f8aab181a342c60b85530516237c0c380f309fa123c24a8a2d018213344ec48478d262ca45b18f330382141c7bb8bf88f1714d43c584b7141e3d54151478b8a6a1e2c3dc8f4921ca077c02b821c8f1704b43c590e5037609641328d6a8f1704b433cd0751e8605a495a42378516022402a838307e221b43498237095e28343d18bd918fa31ac5948b231132229446f8c5513d233f40c3891101ce03cc2be423794421f940b7828b011201541c183f110da1a4c11b88ad1656498c95a8a15244d08de145808900aa0e0c1f8886d0d26283427e87a3046e154c63984f1154a26ac07380f3036229544f08679197908de50687a3070613f43a6874714421f9429a828b011201541f8886d0d26123c24a823715962ca45b18b951fc624447bb858f11ca1e046108b6516da2dac4fa8ab5148e212442385c7147615bc00f8a09030d08de3d184fd0516237c51e8aab145a30340c38c17018208dc266822501761e2a51dca551a223fe418680250b8d28b63d1828b11be28f40c3824901e604246744a2180aa273c1c14a0d941a28560b787b91c323d248168cc9096e4022506c12d1c32097a505c28b011621b434990251fd608347ce8b5b16c2050409e8d11189217342e587fb003e1c844f0917a8707270c1c189ca8d5f03a409f81808927162c5bc8a0b20ed0e0e4dd805510da002c04586af07b6124c145869312ca2d8c52c897300a22d6c688910316c231245ab8c3d119604ac3e783831f9a1fc4793909892e70b14764438380aa1a4c35783db09260a2c436896516c23124005812b00a21f3c3f8878d16ae30f46728b6313da232c14081230116104412e825f045a2eac2ad8c1d028e0e0a357c4930516002c140812300a20154202815d0a4a002c095808b10da1a4c4dd87cf094a22b41f38c3312e62d8c5ad8b6114b2344462485cb0fe21e443cd86af10e63e447ef825c894b1494005925b1756129449bc22d1b1e35b2249c9bb092624dc45c800b0256022c02a886d118e23248b88051095e0fe44f78f5a895f1a4c45684af0f2231aa4f7c3431756064a249c05507e60144005812b011621b434989bb0f9e231c7b18b1316522c8c2c4858b0b1a28a462a89e91212173444c88a508de204437e8a1f040e080424981d8926f0154005812b011621b4349891112e22d8c5ad8b6111be344462485cd17b2))) (q (q (ReplayFast.packedGroup 6 0x13ec09682bd0f66097c0d0875b0d6626e402a83830512022c24d83f110da1a4c0fe88c7040e476c48842bd89ee13ac045849b07e221b4349802701da1fec4c1891316c62d6c5148a591a2235c418840ed804e0fc4436869316462114355400180aa0e0c076800100a203bc4e082bd09f20afc4d942bd81da000415e426b9a9609aa15fc28707e221b434988c70f9e24447bc897116c61d1c55590791f190af68de87bd0246023e7a1825d011e08b450790e6800303b400082bd13820e0c141805507e226cc4648515057e311c7f542bf811221b4464890d04863e7215ec0550706000421380ed13820a2c00682bd136623247178c451fd50af6076800100aa0e0c213800d011221b434989c1051611c43de83f109e6139c12d8129037640b43fa92b50a1623249428feb041a123c5b18141027a29fc46f9280801b1ef4096838d04b63d0c12e8389037206dc006822d06b2205415f400181da27040768001057a03b41c1805505960bd44d9828b07e221b434988c712223e745b180f501d2276217ac7bd1c32096a165c0ed0f7a0af41c1805509e6139c12d8e19037234344d9828b01120fc443686930d2e231c3a289111f3a2d8c072900f0fd23d0c246822d03b6128a12dc25f04b6383411681db21d23b9a15ec0ed01fe08de4e080019366022402a838307e221b4349828b046e2884000891324c62d8c5ad8b6101ce237c5558d1118920b2c15e4001851601541c1808907e221b434989b300020af407390c11c9a31cc289850f133a125417a4001851601541c183f110da1a4c000891116c62d6c5b088df1556344462482cb99fa41e483e874d226a3a1a000c05507060a2c19d886d07e2022416588bb11820bdc2878000867702241f8886d092a3ab45528aa714aa31dc188804b15050bde53f8cef15020bdc33d40018002022402a838307e221b43498cbd0a9e012c0268aa514aa344418685c70b9620bc3788cf08597144c24782cb2192153a15ec28b01120fc44368693057a0cec4888f9d16c603cc46d433b8a1e144c145808907e221b4349899d05ea12547568c73155203cc62489e11d0d0bd6460869314fe33bc55e8e470cf50af665e8da7029e03cc4fe4237851601541c1808907e221b434989b3057a08dc489926316c62d841218aab189231ac3fb87470e9a1f2489a86e721c6144c96b42bd851621b446387cf1f3a090c7bc4237870613d4274828b00aa02241f8886d0d2626cc15e800501ce061c7268a0914aa08dc289848f1ae508de4608a7f149e08dc33d42bd851602241f8886d0d260af417a8513091e0b2c35442f5800213d4274828b07e221b434990e314fe33bc17b867b0eca24447ce82f516c2090c66642f7851602244368693104e20a417a85cd1596237c52c8a8300960c3217ac28b01121d1c3a68f8d226a3a1c67d8b290096486215ec28b07e20af4289848f1ae6154494280f3154a22ec4608bf314aa2fe44148312857b13d4274828b07e2438c53f8a0117e6293c0a780f3181a393450488c10cf6295411bc2d910520c3207fc7bd025a09747a1825f045608b40ed8169037243a45078d0d0e8103b602a838307e221b4349823701de22b44898b63155603b42108f570d9203fc126c287088503fe1c1805508423d5c364805111960fc44368693115a244c5ad8d1116ae33945b189ed16b2388c27d8123049a03fc05b8333028e1a846148371074a0dd40ca82f5201e316c3f681b720022d1a07fc055070622b427d824d024610847ab86c907e221b4349891316c62aac428805111962d6c68889ed14b22d6471182bd22fa065409d8c5b238200440db8a9101fe12344da91c4857b0fc44368693115a244c5b18aab09f621444658b6118922d5c61e8ce513da29645ac8b8d1c4614543e78e371062152c7e684951a9633bc186837121520e4494d424d82460e0c02a83f110da1a4c4898b63155621442108051119627b45ac8e2300da041c03b8083032a152c09d850d01fe0ccc17b837081ff352c4e88ca106f103b602a838307e221b4349823701de22b44898b5b1a222d5c61e8ce516c62aac52c8b59171a388c51b84fb00a2057415e86c90ee226e446385170fb23f0419d85cd0b9647142c480ff01da1a841ba80b50f8a031c5bf8593049903fe2c484fb115a1144249848f092a03fc3e285931316263437d910889270c4c188854b052e11ac82240ff8b1213ec456848f0a86124c4d2895d01fd11462a9854f20fa123c28780fe867701541c183f110da1a4c07788ad12262d645c684fb13723f0402888c70ee22d5c6728e23146e114407680cb0b721a841ba8b310ca21f14063833b0b262be437a824c88a301541c183f110da1a4c456891316b22e3427d8fc1118e2d6c6888b5719ca2d8c5558e231476154c2a7907920fa123c2878ab715ae2c1407f80010b1a171c378856f101a1d5422889a881ff2fcc6a580ff06f11f6636487b30a7a42bc61481bb1c2d145e0288055118e0e0c1f8886d0d26244c5ab8ce516c62aac5ac8e2300da041c03b81970a9603947c2811f0a16144c287837903b6352c6fb86a0857b01541c183f110da1a4c11b80ef115a244c5b08c4916c62aac5ac8b8d09f6014415e85170f460a1c4c58f330aa6153c2678a9d091e146a28bc53502ba45f417287e321ca3d240dd9197116646c2172c7f52012) (ReplayFast.packedGroup 6 0xd6612181cf029e0a2c02a83f51366009c29d8693118e1f3c15d8f63213a21845918b1d18aa30f494a856e8487073c0a7853b087a01541fa800106b213a467f846913660a2c34988c70f9e34145d08b9d173e237c62a8c4912223d8c3fb85c10486061a1acc48d0ad5073e0a7843d051601541fa869309f613f427581cf010e1244013831914fe2a041c18f711132141c45e909d16c21f2c62490190ff5073e096848d00aa000467f907508c206e421c822d04ba3d244e78bc0829f14ec21e828b00aa0fd4000869306b226cc0e780870922009c0a7886710c2195c464869709d2438c18c8a7f10221aa443d909d121e44d45b08c491ed11aa65278cc1028243ec16b80f3074632fc0c3469786b226cc02a8001039e053c43388610cae2324248853b087a0a2c34b831914fe29ec53c8a81102227fc5238a19152625ac284469780aa2324013808705160fd434984e7098e132466081410d2e2b2c5948ba10ff61fe44d087770f9a3dfc4a086f716f22afc656469780aa1a4c04388c9198204f40a0800111be28a44f68187074627dc16b801b003e29441008a1d03b21cac39489a10b8a2b245cf4657891a05bc32b84f910261f9c27081d08caf05bc24889b3087a0a2c02a85170c8e139c18c8a7f14f62a0440889ff148e28644b5464782de04b42c9c2b7129115be248843d14f2127454991590a11145e02a88b90cf6145c53f414f804e021c145805507ea1a4c0a788c9122239344b88b6316b62d843e688df1a22312426b81850b9a1fec09e8e1d22f5053e02a869307ea053c01380870ade02e20a7c0270922021c14584e921c60c641b38e871ed244d205cc28b0d262444726897116c62d6c5b087cd11be34446248cfd030a17343fd80b922f6280c0a7456f82de009c043828b00aa0fd400086931172230445d856f122641fc6358b6316b61f243e688df1a2233f42e585cd0b321bdc6c1456f80aa127428bc4e7094704b44a4449d892210f418c8a7910222a4c4548508839f0d644d9853b087a1234145805507ea000434984931192145c0e7856b09d213e467f846508d2127484e890f0f922d8c5ab89ed187a0e8c4d0888512ce3dc45c2449d90c2219c464849d07460ea4061887b24d60cfa24ec69314ea29cc6248b9d0ff61fe44d0879d226a21dc31541cf80aa145c430886706b226cc000848d0926232429d843d05160fd434987450e8e17043a684a309d233fc2328469039e243c5b18b5711be30f426b8185030e268409e80f31ee9073e464849d174226844d3878110ee073a24ec69311be27b426b8185030e0e8c09e80f310f6127228bc35913660154000848d0926232429d828b07ea1a4c4888b6316c2237c624851712e21fec3e487cd0ad62cd43ce8243027a38ec57a456ba1d2128a28bc05507ea1a4c1ac89b30002123424988c912222d5c61e8b63155627b429d843d05161d143a684a309d213e459a8b2d19fe04f41d184691342269c442913514be0cfa251c7bd0c16420a249c2f509f23bec04a8eb486b310f4145805507ea000434984fb09fa13ac0968359010e1244013831914fe2a041c18f7111320e441cd88bf213a243c5b18b6111be28a46248185030e1fec87d8451a032006c3928200873705bc47c92110e710e4644c9017117633721c1c28b0d260d9c3fd87f913064064390856b12250d9e5948b2311be27a40c2818719fa173405c801f17e50d66096848d00aa41d40dd81b7205a200c4e792b4867706ec87242bd87e2232428a82bd1fd50afe213808907e221b43498dc7028a11c45b1853f11be29644f685cf1d8e0c4c197835d01ca0a4c60542bda17e2d8a15dc7cf118e25c211bcb2f116d07f6944854e80030e0c02a800103fa09fc11b805105762704013833a857708dc0288383000207f413f808b093601541f8886d0d2613f48fd8aa5154e344462a9103122248bc46389b8846f01541c1800103fa0af415d8236857b09fc045849b07e221b434984fd20c247ec07380f3154a2a9c52a8c7718aa0c44541891112263ddc15f41fd80020e0c02a81fd00a20af44e08027051a0cee07682f79ec626ca15ec38303fa0144000808b093601541f8886d0d260af44658dc716c62d5c5ad8b61145229645558c3d1a2231244b9831122060bdc36489b90f6614542a5865d16f64b7c3ad8d81134d0bde04591030936009c14692bf231a081c2e684f712850af61c181fd02460144000808b093601541f8886d0d26057415e86c91372066c46383fb122238ac27d8297052a0a645b18b5b14b22aac68883110a96143c2898a7f149e2acc17b858b0b1a0b6217bc0550d2647fa15ec08b07e221b43498027051a0af432391fa83fb07f415dc00107060a2424d805507e221b434982bb13720b2e464865685770a24045849b07e221b434980270576282c1cf839b13d630320fec00107060a24045849b00aa0fc4436869303fa41848fd8aa5154e295463b8c5521460c445418911122632ac00e804b017221d441489dc83fb07f44d9800113820e0c02a82890116126c1f8886d0d26009c07690730ff21f344ce883b12223e747158b6306ce00741b480b9009a27da0fec00107060a24045849b00aa0fc4436869303fa41848fd8aa5154e295463b8c5521460c44541891112263ddc00e80b9057f012c43a857c83fb00041c1828900aa)) (q (ReplayFast.packedGroup 6 0x282463b87910f3628946888aa711ca154c3928721092e08042e28a7914223b72233c28b00aa32f40a0813d004e0a2c02a83f50a9e369c5528aa913ee2894624801b0ff61fe410082070f221e6c233914e83d309dc13c822d087207940f4800f1e923cf2170ca1f03b1099e145805507ea00041fb812d0056015413392111a1a15bc43a82e1110b485447a4875804e1f3c46382bb1ec642744338861165222644088849955621162a785530a1e0c622b7c16f056e0742133c055139e1e2a015c56f1386099c01580010ade1414414c125029f105c25d814e84cf00ac2b78001082e014402a81230f7234c436488290f7a0974115822d18c22fb40ca82670ab520a641488cb082e1a4c4568d6716ae2d8461e8c49001604ac25d89bb0ab61f3c28592d90fe120a600585250afe2ccc5f684a118c208b42ac456f805600042b786c91e22209e27d89c08adf00ac028800100aa209c27e84e909ea13e420681251ce6316c414856f25c520ee0ca827701ba3182414c4f9081a39cc62d81251bc22f2c77d8f031d22074404882dd0872206442a81e500d5209e000802b02461ee47d2825d0456318459984e709e613ec0288055104e15be2b789b2904f46f404747b9824610344138195013a3184115825d04ae1ee41c682a903922f32413c40d101b39cc62d456f804e0a341ef86931bda1454248856f14fd1fa62bf901f17da36d40b4816316a6003c15591e2805700ac4e5802b001604ac3f48055104e0f844e1827d0d262f6463c880c904f00ac00084bb00161fa44e1852507fe141480f832b064a07b4155800f1b7a05a458383c0901b021c216823d1bbd12be1f6828b095d1dae096834304ba095c3b587b903911fa601587e88fdf002c095828b22dd1fa600084bb137615fc02a8ceb00161a4c4e5812b05b61f664e1836d915a0a2c464890f213a2d8c5b087c90f9a237c62492b9257a1fea16dc0010976102c096814fa59a156a015c02b09fa053c4e0402b8fd21f641448087029e01541fa8693005605144658471030a31dc6e58aa716c2243c16d89310aa10b6e144808707ea1a4c21e853b09223304263887b255100ae0a789b905b61fa43ec8289010e01541fa8693118e00ac27984e706da203453f436d85120fd42898ed91ae62a9c1b685d880571fa402a88c705b61f64144814f0f660fd4000812d04ba097c115822d03422f8441389c109d613dc01587510e96231c1fa869309d613dc3e88a7f10522d8c3f748298512021c46f8a291a162ed40ff482780021184908843885b71fa43ec828900aa0fd4349843d09220b6c27d84e7136629fc463880d8486372c5b0891122b23dc216dc7d9092210f424687e90512053c3d9805507ea04b412e825f045608b44dc88c7101a00ac27589c080570684000881307ee015453f8a7b1432209c7b89211098221cc68684390056206416d82e3001d209e043869312222d8c5ad88df14523444685820122060762406c7510e96124429d843d00aa27043e8c8c70d2613ac32e910914fe1b9c3e889a5173a31543f7c50726011fa60a787e38f661d6c35947d9829e1d963d980010706420a253c36b094e48d232bc1db0c92124c3b8825104310e0e25f87710c150dae12e825f045a3fea1b3c4a7096610e20a7c14f00aa0d9c1c184fd06d626cc013808705160fd434987cf0cae3d8c63d90e3165204fc0a18a291f7e2fca1b5c38309fa053c145805507ea26cc00084bf09f213d427484fd06d63bec3aac3f71e490e0e1b3814f00aa0fd40008693070615ac04389b30e83009c1458055118e1f3c7b1909d18f62ca409f814311be28a40c3820706da17c600d89f6892734340b4827087070d9c0a7828b00aa0fd434984fb09d613dc0968493010e009c2f8865d14fe29ec5408a1907063dc444c8507117a2d8c84e88df14521f1c3e58d0b22461b9a2f8c055029e0d9c043828b07ea000434984610be2051428886f7992e30322f8c4fb0be1145e0138de70ff211b4629449389f60e6e0008055097e273c1cd822b1a8a43a491d439b825a28321b3c14f051601541fa80010d260d9c27e84e909ea13e44d9836b1df6164c01f80e50926021c01386571bbe438c5048c77143a289459191230e090dae02a86930a2a23242a8928515422a9c433886118c630f462a890f046e21ec43b83a3134a26843e6847319690d9e0a7828b00aa0fd4000839b136615ac32b86a902de191c27984e719de29fc53d8a81161e27fc5238a1906ce219c7b8851712d50d9e01380870516015434980b906ce19ec3fd87f911521ddc3d5891323b60daa354c657004e021c14583f50d2614542a88de712562a9455387c90f9a289463b820506d6135c6c2459382de164a32bc027010e0a2c1fa86930a263b646b98de712562a9455387c90f9a289463b8205040e0dac6068049003646222b5c4bf0ad50e6e0a7828b00aa0fd4000869309f613ac27b83590cae021c013839b0d2e197453f8a7b150228641c188671ee2073c44c890f213a2d8c46f8a2909ae41b41024697804e14442a88de712562a943c8879b144a3d2c472439b825a0e6a32bc12d097e41d442481b710050d664e780548487342c74f9280839f22fc4628810829f14ec21e828b00aa0fd40a781cf04861244013835909d229fc4d9856f918e1f3c15d8f63213a3dc458e887718c9) (ReplayFast.packedGroup 6 0x1a4c3d1846708e2305c22985530886144424b8087004e140c53f8c7d1ede43ea238c7a307ea0a2c3498aa3154e2aa45c68c7718aa31242c784d717b211c40c28187027a03cc5f984a78c5642ea238c69300fa170448990bb1222229487f891501ce060a233c3590a6a007c02a83f5051600ac000869306760fdc228802717b22ca446f8ddf01ca22142e8445187ee14d425f88130ce90e7e5a9921107230fdc0e88e8f07190cee3d183f505161a4c59580f9115a01cc19d85c117b22c7c591836d946e2e3462a824f06cb084433c433b915a03e459587a307ea0a2c2b2891316b22d8c51b88df1556092c0c180c111250ce63a6913485b71104386404f91be013c0c1401f85b6007c4e542db803e0b6c4e142e187c205143f742db803e26ec02a82e107c2007c005812b0d260db416d42e1803e0004136c4bb0afd096e144808707ea1a4c0a28c7508e232f40c2886710c214346e5831916c207a628388108253077429990e721d235ac19d805681730fdc192402187ee0caa00fc01f0042270200fc0210056000402a80b90252007c4d9808705160fd43498e2f0d52145446481fd036a2a842488cbd1b4e21841b28c63028204f407a8ffd0745007e0948027010e02e4145805500420fd4349801f028a31ec3e789b2803f009c043828b00aa0fd4015869313661aa428a84910a9e32f46d38aa51552050409e8a251a2231244fb87f9003e006c3e68cad04020b845604129804203a6000856a81730a2c02a80210f7a0fd401580010252009c0f489b301721f3c4638f63213a2ca455583388173009c043828b00aa0fd4015869301d202e45518aa5154e2aa47118a2518ee31546248c0d030e244c8ac87fb0ff216e407a862b226a1be41c840b9804e021c14583f50a9e154c1138ed9108a143c24b8a1d140229fc523825b017225ac7b8425b917626747b892a081d3009c043828b00aa0fd401586931152227412d8339154a2a9c5548a2518ee31240c387fb0ff203d407487770f9a0e4437c826c8723009c145820112c201244fe4339913a22a4013808705160fd4349854f0aa63b64422850f092e204453f88c110c2251a12dc027010e0a2c1fa869318f632f40c2899d18ee02e45538861108a20420f4c7bd00020154096864707ee39dc74886dd0c1218da094d08305ba05a404a81db00d637ac2499009045a1cdc1b391c90dd61c2410b402180aa0fd434981e9115a0084094825b010e0a2419c87e284b700843b24129804207a402a800102521f8c4dc8289010e22b41fa8693118e243c5b188df1556342c0c386af12060dea094c7b3210602540ed8deb0cad00860f488ad00aa0fd4349828b004204a4043825b06730514465852084b70154349802b07ea22b414581b51dda119c25385110a1a22fc0a0839f08a2243c622855282530154349802b07ea07a4456828b004206d4776800102520514465890f16b22d8c5ab8b61171a237c4f68aab19ca312426b92812382154c956929b257e33fc57a879b1e8d04a625f87e502523d243b18cc90e9e099a094c12904b5099e305821d1c1a3d0c0ef8f48836b38bc46489f280430a2c0f488ad00aa0fd43498267010e009c257886710c200840da92bf04761fec3cd8af50486276c6e58b610a0d06d645683f50d262ca459188df18aa342c60681870d5e141c48780f50af9008602a802b07ea0a2c0138087095e0e444308867115a1a4c23385f10b221fec3fc87910f3623943928721040a124424b81b501ea008432741b58002015434981b51422284c19c8a4715660a94696929d06e116460138087051622b402a83f50d262c7c5948b231c462e3446f8aab18aa27a460681870aa616e407a84970cf21e443cd81b51422284c2c890548cf32cdc4c645f1804e0a2c45682010be21fec3fc87910f361c9447245f18516009c10083f5163e2ca471188df181a061c4b080490b7203d44fe44a788ce015401583f50516009c04384af072222b4349854f1b4e2a8c5528aa901ea2e346888c490ff61fe4176879b11ca1c943908201040a34b424b8d3a88cf015401583f50516009c04384af0722218443388ad00021a4c5118a27144a388c5c68c7713d22a9459081870aa61fec3fc82ed01ea124424b879b11ca1c846968aaf156e0ce4525439190c2219c0138693072221145538aa918aa31248ac87fb0ff218ac3cd913487230e444084267800212fc13384670a6a129c8248e0c894f12fc83a81bb0372439433c92e70b7d119e00080550d261f3c463909d121e1d145b0860b1892383453142679c32285412d41e980aa00ac0008693025a099c3d9839b010e0a243ad81e90d6626e40a28515197907a61fb812d0f660974116921117c215bc21c89b9196619b411684391a1a08ac02a81e904ca122a1cdc25d04563514253426784ce119c1cd41298fca04a495a41fd8a2a23240fe4467851601541fa802b0d26021c01389cf08ce144428685f118f631f445f87c70f961e6c70a89e28be314342888027010e0a2c02a83f50d26050409e839f11b6114463985f1040d1146013808705160fd4349849706322a0453f8bf3121a3dc444c909d121e2d8c5b088df1892061c22887fa921b1a4c4888e4d16b6007c4f248db8d26289c5128c55154a2444487855310ce218444c88c58632204245fc027010e0a2c0c28c7b18fa)))) (q (q (q (ReplayFast.packedGroup 6 0x232c1ef802b0d26110c4568d6716c62d845558c49049a009c14687fb08a62f6c11d8108849b015422186930042007c02888cb115a359c5b18aab00022f3425f824d139e0982126c05507be0932130c123232e098429681b920e90986872812324ba1fd40ef826118b63d248e7444380aa00841ef801f00a200ac000869301de009c146844310ce21843dc87a317b22c7c5948b23171a2aac62a858f08a623142a94467881a3f840ca4443851a009c46583df12ca25c45b18b610f962aac62484530aa61fec084c3192031008602a801f00021004216802107d6215c092828d02122cca1cfc39f1df60e24415900c8213000400f8401085a014402a8857004e04247b18b2313d2315458f8b8d146e231c3e7802b00da318405b87b90f4640ec2b787a3004e1a4c48489af0b9a22942c5858d12962772216c6c9174634c40488f848043015400f802b00021a4c0108535021222b40e38027051a10b422187a317b22c7c5948b23171a2aac62a898b0b1e2f6c2a78f710922125c2678a7e888714d40918b3318c208ac2ac8cd113e910b61468027115a007c0ae800100aa1a4c95085650f8a048c13b8b33045631820e3c001003e100468d84bf1e4a3e12084c15d024a071a010c055003e014401580010d2600840778d1b115a048c143896e80430a3443a401f803e04244e5401f8056042400f802113820a0c02a83f50d26119c55384530a9e154c2218511092e0c6453f8a81085a372c5b0852110ce3dc40e792028a43244448988a5039d119e14183f50d2631dc62a842d217618ac44c8f6c885b135c1a486688043007c141805507ea04240158693085a008407c81d7030e369c5038dcb1c462d8423381e988c61a4c487891306ea0de444084cb087e4aa2010c42d003e0a0c02a83f50056000434983f70afe00844d985210a66231c68681e918e6369c726848d0922125c287886710c2204c53f89db10e6206416f832506560aac0588dbd02d20b8c82941e9800200842998d0d0afe01544d9852107ee03947818be1087232cc05c82ab098202c402c8169091500862bf842d003e0154084802b004226e414183f50d26231c0f480e701e617445b18507121e244431588a510c22fcc40881f50be3310c42241e9918e0a0c1fa86931bbe31cc6d38e4d1b96124424b850f10ce21845b08cef03d1174646f8aab1a1617065f9837a8aff00041fb842d003e0a0c02a83f500561a4c0b7859301ca2d4c6398da705ba123428583c910261f9a010c00107ee042425f8f2516a612fc3b883f70bba48440b183451a1a0f0401084a7862e483a216c01f05060424015800100aa1a4c0368087175e12fc3ae8d3f13721acc463842d01f2112c233c8ad1381112e1fa857f121d10b60438520873f4844686402187062d4c25f821d03ba09a4010843506860b7c8f2920f073e0efc41b410980aa0424225800b0256007c01589c307c2021c14586930f462f642168c7d163e2c8c0d18141027a2e3462a8bf30b1e129a084c0010896007c02a800b010e270c595901f07fe04ac01584bb102618b44dd810905161a4c5ec8b1f171a28dc3d1903b08ce15be48388670c563dc471b898d131632e45b5895d08df3b2c6cc4467918e0a2c3498bd9163e2e343d1903b146e3dbc59189e918aa021c48485cb220622942c5858d08de2fe472180e717e504263d1828b0d262f6458f8a371ede2c8c4f48c551652237c5c68087085a31f42c78ddf1a16069c084813f17e6323c57a862b2205112e225846700aa007c015856f010e17022b7c44b08ce015400f802b0b82007c2b7846700aa00ac0008223136515be225846700aa007c015856f0b8326cc1fa828b0d2614542a78cbd1b4e2aa40a0813d01e6312464789e11d0e1f243e68af51f1a46422b7c44b08ce007c01589b300fa01541fa828b0d2614540fe88c90a9e219c43085c115422a9c5548c6318aa31244878e410ff61fe411b879d0f9a21ec95b8af48897119c02a83f5003e00ac34989b30896174407c856e8ba3009c043828b1bbe31cc2c8cda7140e31dc24884970a1e28dc5918a811c861c122b7c00108ce14cc2258027010e26cc02a83f50516007c015869301ca039c079856f0f9e3d8c63d8b2902862aac5f9835a8a6712d440984e08897119c4d9805507ea0a2c00f802b00021a4c29080f90446075c0c38da708c6281c6e5850f146e388c5b08cff22b210fc220836f048a093c3be80c71465088e07c83f505161a4c039807d0446112c299862b22b222742bf453380fa03e41fa828b0d2643fc2b5879d226a1fe458f8b291c46237c555818317b6153c06184630a1e38d41b7444b81f20fd414585330896244c2bfc04f16c514ce1fa828b122225c43e685328897227445480f907ea0a2c460867b10222fe454589e10ad61e7489a87f9163e2ca451b8e2311be2aac0c18bdb0a9e03040618463048a0dbc225849e8ad70a2c3fd8b1f165228dc46f89450495088e03e807301f20fd414586930e8e1d342e0853322b2244448988a9044514ce07c83f505162d645b18a371c46237c555818317b6153c231850f19fe10fc220836f049e030c5ee4223918219ec4088bf915ea278489a879304462f943fb4521800212be1fb8471012a35145a98163068a4a8c7818cf288e30fdc25f875516a6378444b446780aa0fd4145801f0056) (ReplayFast.packedGroup 6 0x21a44318d1918aa19344878879046d02be0dc84b720e900a6000816f00521db46a980af0fce15cc3ac86b2815f00043b686b10d021a0c2fe8cb70bfe166c2ce859f09b634fc3758819001e24bc627402982de0004358805100aa02bc4e181bd038e04bc6df87e51bb2167c65b85ff001e01b40148b2b1e0d071e02a80af138606f4456805107da002c0958525051605bc00086b111721f9c84e85730f8a09e466c89931d4e1bac2cf892f040504be02a80af138606f4456805107da002c095828b08fa05bc00086b1038e243c84e8b610f8a3d646f98c49196e17fc2cf8bd91b1204bc78341c780aa02bc4e181bd00a2002c292816f0002159459581c713260baa0e3c0010d6201544ef868304ee09e42fe859b0b3e3f7c0f584851eb906f60de80010d62078a0dec0af07f214940b789ef078d02be028828b00aa05bc00086b107ea02bc0de81c703ce0bd41aa87e70ae64234753435580aa014414583f505ea009c23e835501ca15bc27c846f00aa01441fa80010d6201b465b8f290d0243546aa902c86ab0154028828b07ea0bd4013847d0ade03e427c835508df061c2c881d686ab0004358806d196e3ca43db42f5804e11f427d88ad121e2d8c5b08aab1892211480b41e7838e06f401380af00aa01441fa828b08fa05bc2b281e70f8a1fe44bc800102de015423e8051051602bc0de81c703ce264c45c82eb9b6618ca0f3c8b900021ac402a89df182a1a0a0e3c0010d62071c0f1c7e70ae6078c7558b5283c70004358909a838f05bc00086b1038e1c0c7628682838f06f402a805107ea11f400081c701ca04b45a9811909fa2bf48308d88838f06f4013805500a20fd4145847d0b26126c1758d6518962f620dec0af03c6015402883f5051611f40b780010ee606f40f386270b36071c237818718ee372c5538b6122b2243c45687b705ea334c27c848b015a18941aa8f8b0fcd122e83c91c686ab000435880ad0c4a0d542f241c7800202bc3b986270b3e079c0de805500a20fd4145847d02de22e41478e0d09f2071c03680ad1a82369c21480d32265071e00086b1038e0152057c05100021ac46df8dd911f2166c2ce859f0bfa32dc2ff881909b6264c3758d411b1224bc057883883c7015402883f5051611f400081e3004e1484488897116c62d843e688df14522aac6248ed90ff6122c1138a1d140244d437c804312c2125c03689750d46139c422448b80aa078c013847d00a20a2c1fa852112222d8462487fb0f1a00042458e4d0a5f039411a452183c6009c02a805107ea0a2c23e816f00021ac445c88c11176148429785650afe41fc6f98c151eb115fe02a805107ea22a4408856f01f213e42f881868adf000435887bd177a08d22b2c0010d6201540368cb713be40b44c98bd28a5f11f427d88ad20fe244c4ce8c468a4322e40b780010a421c0c314852f0f6d14860f1848b1172009c02a805107ea0a2c23e816f00021ac4290926320fe31ac07287c51eb21e8c783452180aa22ec46088b9004e01441fa828b08fa229440882eb17b213f44248b2885d70004358812d05d608d47898f488917014403680850b263ad45a941e380aa01441fa828b08fa078c0f38e4d08df079c0de80510516015423e816f00021ac40368cb71e5210b46698f8b0c621f9c1aac57106a910b627d88ad0895079e0de80510002039407c8a150469078e0de805500a20fd4145847d000222e414780e516be383427c81e31b4e061c93181d70a1e144c4ce8a0718ee22a451b8e23164619ec3fb8a3114fe1e4c220843f048a0dbc063822883c7015400087730d6201b40e3ccb713be2f4c81641bd80021dcc35881bd18461f9c2b986271e9e19ac96841bd80021b2c147416d8966411a084c69317f218ac93c402b87ee13f47258e731df604b442d834305ba22142958dbd0981008625a8dd7065a0b7c1588818803f23e41fb84b517c21ce41a1816d02ce17d460540018002007c0108055005604241ea882882130004010826c81d32dac237402b8042270c01089bb003e014402a8001004209b446580e9082e10b4005812b00561a4c3e78109115a359c84e8b5916ae2d841408e2319ca312435087f10f1a06f42908194837b04ec62d8655002240ca084c001004203a425d911d1d6e47a2074c001003e008420b842d0016015407281251672048a010c0211382008400f80510002015407483cd07be0fac5db815d136604947818d0d17c210e4659848b03ca3bea074c0e90042007c028802b00aa26cc14680270d261f3c46382bb1ec64274433886116522c8c58e8aab1a3230f476c884516f6204443b8879133e06f432640e9803e000402a8bcd0212008400f8051005601540f181c703ce03a414389b3088738bc6258f6283cf071c00084bf003e015401081e3179a014401586930e8a1d1c10e91bd050e26cc28a8e2f23522a9c62a81e684c322b48e092c91db5011602283a8837f01d47974109879a0f7c1f581251a29008602a801f00a200ac000869300420f7c46581090d9226e47888515115a359c5b189ed155638bc2a5848d037e09fc0fd81f70922125c09187b304c2110c09d853d0a43425463044439ab61cbc954426180aa1a4c46588ad1ace2d6c68885cd0aba18ea126c94112ba26820dfc6c9179a1dc41c1875d1f0a16a40df81968213007c02880550042)) (q (ReplayFast.packedGroup 6 0x48c29e860100da027c031809304560e2c4d9853509f645444058f490e610e2e24d828d00aa0fac23e87cf0d8a0972122c28d004e01541f5847d0052044c4d984fb115a07845038c771b962e345538b2316c24afc3fc87fb0a0e243c48987cb0f36230c57b888f17f2207c4c341e1915a009c23e8e9f03ea03d46478bf313c207845c282450f2240643e5909d20fe1fe445e89ad163e25a44118e231995091623e8c6b0ff62c7c5918b8d18aa2634487881f135903d603c80f5030d078623e811f17e6278480c87cb213a41fc3fc89ad163e207c5c68986823f2ff43fd4113851a009c1f5847d1ec62ca446f8aab1d3e07d411389030cc1018605c80010ee601840de853500361b1c0ae80a9032e3e1408f811303b61d9c21a821909be072c72a80691681006e0f081bd13661e8c45684f9050e01541f580f9003645fc5518991091e13c20f0c1bd136600043b9802907161e8c45684f9050e01541f5847d000203e4595801703c2281c63b8dcb146e2e345538b61049e2f6c220867883c33a7c0c181430119005e00a8017180e093a0dec0010ee600a412281bd0d8e057405481971f0a076c10e84b71a1a07820dec055118e0a1c1f587cf171e13e423e81bd01f2128c63b8dcb154e2d848ac848a8947231c1f58b691d66471c44e844a848b00043b98245071705741c5424580521f3c02a88c709f20a1c1f5847d000203e42678a07140a31dc6e58a3719ca2a9c5918b6117b6153c7b187f722b2143c28987930f3a33fc7ea8441087e1c741228fe70945133e07c80550052231c14383eb0f9e2e3c27c847d00023a7c0c18187028602342258015002e22742518aa315ca2c7c5cd854f1ec61fdc28787930f3a3f5438f871d133e26a473e8966894728dc711824f048a0dbc3c984d1146501860008773017200a402a8267049226cc29a84710852121c1978061078e38340b18d41001e06dc4d58b48890f22b427d828b07d611f42518b69140e31dc6e58e23154e2d8424344a3915a13ec14583eb08fa2dbc2518b5916c6388c5c68aab06e23ab45ed854f0532123c42f84cf1316261c3cd892689473e4c28385ee890f0dc45ed8301122511c63b980ad097e2ea48cb90e50b7d0926133828b00aa0fac23e802900021f3c0e382490f7a11447b187f70dde11bc5b48dcb16c23e4c8ac81c113b6420c581915721bd11be3778001160a2c3c3ab86e50f5511465948b2311be31545b48f9322b20704408424980aa231c145847d115a09244878c31257d099e00086c70152048c0ae819684930154463847d115a243c5b08c4916ae30f46728b6311be1f3c1458f6316d21fdc56b90190e3e1c744cf89591351071e0008773015a12fc13340b9838e02e44dd41b387e6021428381c11eee07d40c3834917f102e602a847d038e0fe41aa828b06b2002c09589c300523d8c5948b2311be31540d9816902c6003c12484bb203e0aac05c435987f214940058193091a12ec5d583f3010a2bfa0d9c029038e002c095805507f20d541458f631646315459488df0a4a270c23e81b3049212921aac001164d092646383f3010a07d47a28349030d071e02a847d0052071c4d98249027605a40b1815d16a60a2c1fa807f0aee02140f38c0d18860baa03fc07f0f1509260e385351366015423e8355050e13f403f802717b22ca455581b307e247ea0d9c3f703a240345a9921080ff26cc27e87a3050e015423e802901de11441fa801b15462a9c5548a37171a3154624858f03823ddc2f792bf17b23f8c4ed8a350f962bd437a86f30492324c6cc401b80aa0fd44d984fd0f460a1c23e8029182e154c756846310be13342678359163e2c8c03f8a37171a121c62a824b0b1e262400d85ef0dfe285c0d9435980aa11f45ec87a300aa11f400092bf1fc61f2c7ea86f50de6482c05d4355838e26cc02a847d005200043c5865b0946009c14683f5093602140f382eb154a2a9c5128c7718aa081c0fa8c0d030e3ddc28385ef003604fc4f042eb89360a34013847d231a154427584f710be11b41028a27144a31545908237921e260c3fd41e7810a0a34013847d03ce2a9c5548c771892303432587f883cf021424d83f5051a009c23e918d0aa213ac27b885f0a2e11b43258205228230320e3c0550052071c013828d1ec62ca446f8a291556079c11b816902ba08f477d423783ce00a40e3828d00aa009c7b18b29155628a446f8001046e165411ec49b051a009c23e83f5010a4634103823d030d08de29981d084070fc48c641e7838e00a4000865b03c619b425141e380aa0fd414680271ec62ca4555847d093602143a0918c838f0d6407fc029000203fc09780ad08e104be07781bd00aa0fd414587cf118e11f4000886910c604bc84e890f16ae2d846728c3d18921fdc3c9879d1faa1c7c38e899f1a0a193426791d9110619ba097c0ef037a0154431886905161f3c463847d000208dc43c8877025e1e4c3ce81c71ec63f5438f871d133e436432641c796462c7468c8c3d0c9a267c4d287270a263dfa097c05507ea0a2c3e788c708fa00043fb812f16462c7468c8c3d0ca6267c4d281430e4e144c7d541bd80aa0fd414587cf118e11f40008f79122225c43c9879d16ae339461e8fd50e3e1c74682899f0caa193428791d9027e2e1c56a88830bf104be3e78055118e11f43fb8f791646) (ReplayFast.packedGroup 6 0x50409e8da7036a07f403d889d17e6149a1c7c001071d1156145805508fa006c1f08001010a126c2978d72885b01fc00083f9846a2d4c1c7c16b012e167c65b8b4125d10d26145805508fa006c28a807f07c20b841a484250716009c1c780f91fee13e40a0813d1b4e153c03c8aa913c231243fc87fb0f9a3e321c7c2e1000225fa1c5c00100361dcc05684bf21f230641958e9925950d2617082eb80022d4c11a42e18002026457e424988fa42145ec407f803601541f088c900021a1c36186b10f9e0a2c0a2812f0a2a01fc16d81131fee071c2288f630fee11bc5b48a0518ee372c6318aa716c2173c71783631acd04be0a2828b0f9e0f84464800b02560b8417b82bb21c23d8c03c881d1646346432a92370ca501fe00086c305161ac43e780550d0e006c1f0851505d601fc0138fb080ff015400d842700021ac40a286c305161a1c1f0802b001b04bc006402b803614543e7805511920004124807f0caa3d8c95f802a85d7006c28a80010d62051402a838f0d860a2c3e7868707c223241c5839f004e43847b18b1d14ee0d2407282ea873f006c28a87cf00aa2324000839f15d62ca45d086550ca63d8c3fb921700510e7e4f68aab165a0ea21c5c00100361454358814500aa0e3c361828b0f9e1a1c1f088c9038e009c7b18b1d14ee0d2409682ea8693015400086b1071e1b0c3e788c90ae6188c7298818867b1e8c27e91a885d71f3c02a8f63164618e468c8d86822f1a3c02a8c77022e422216dc4fb115a2e2a133ca5b068109265758ce515562d5c96e92d2848b0a5449341bd8a0213bc5404123964631545948aab00a2000402a85071eee198c2f740f5804e0fd423e87a309fa42945ec402b8fee00a638e86ef1fa9006e00080550052006c3b689cb005605744e089b9164e231c1e6840107f613ec45680db01ea09fc8fd81b3031e048c3c68d3f0e32263a091c0010d86048a0d9c0010eda1b0c0cb8edf0ae218bc85740f58002057436187b30af1036e00080a900c100ae014801b00aa00ac06d828901ea03e44dc89c1023322b41fa868f118e10b42c0890e81eb036c144805507ea1a3c000876d0d861ecc4e089b91b0213ec45688c7121e2d645b18b571c46237c5558ce50d4207d407a85c081b701541fa868f00021db44e089b909f622b4463890f16c6237c05c80f90506112c0c340b980021b0c3d990b080570154014801b005606cc06d89c105120fd434784fd23f62a9c63b80b881b7006c08c81bd01b627020dec01b137104661fb80011b1204640b183452422343425383c081b700a402a83f70002006c3b686c30bc6036c25a8be11a1a175c42a88fb111a06f45a9816905ba35b20dec00100361db436185e317c20d0c25a8d0d18320fdc9078637062a34fc1e085a31d19036e00086c31dbe15c43b685e307ee17841968b5301b6116c69f873d12a906ce000801b0eda1b0c09687b302472df4857402b803600a401584af01ff0a0c4e084fd00aa26e41fa868f02462d8c46f8aab01fe41f2091c9c109fa01544dc88c707ea1a3c9698f4520f22a9c63b80ff80c201b4606818702860d22030c0010d861db476f85711cd20cf422a402b80021b0c3b6812d0f6642bc73481bb0e2e347c4a8922c8037006c251801b001604ac02a89c300c222e423e8029051600ac45683ed121e42745b18b610f96237c6248e9f03ea03d47d787fa80570a2c00d800b025601544e1847d005200ac3f48bd916522c8c46f80b998aa06ca015c3f90016064c2588bab045a1daa00dc0611172015423e800100560fac00d86c7017226cc47a88ad0ae6243c6468b61004e0a340918c4917b102e600d815d0056018445c80290172009c09184f9051a1f3c00086c700aa0fac23e909d0ff20aec44e8b2915562f6c245848d015610042f0838a8173006c01581bd04cd006e02a802b07d6018445c847d005200041458245003609244d9847109f622b4243890f16c62aac5ed8ead0a9e123c265885e80570004015865a80ff02e428b402b80c222e402a802905160fd407f89b300fe23d401381e3110a204c015812d1d12123449584f10361078e01383f5051611f424d808505d62a945538aa9144a315462482051222141c3fc87fb257e1c942c1852681ff01541fa828b00c222e401480010f9e03fc01389711ec60bdc40e8b2915563b6416d8b43169a0dec1ad88b721c6203c0f1887085b70a2c02a847d005203fc1fa80271ec62ca446f81f50cc203941a481e307ee000477d8099073d03fe01487cf00aa0fd41458061117211f407f84cf09fa1e8c7f191a9163e145c287851303620b6c67f44cf80521f3c02a83f50516018445c847d0002071c26785171ec61fdc95f879b1faa1c7c38e84db133e25644be890f16c62d5c5558ce520f22b5c4d444db9742136c5ce451796522c8c26dcaab18aa41e496944cf838e00a43e7805507ea0a2c03088b908fa000405c8f630fee4afc3c6879b21063f5438c90de817313dc2758b2916462aac62a92d325ba144c677406180c202e4251c40506a902e603080550052002c09580b9138622b414583ed13760bde46387cf2139018605c805508fa00a41f58061004e0a34122812309f2128c5548c4917b20bda251c15d00021b1c146918d0a9e02ac200850b201a0e2e7c28198824709140ae80010d8e0a3401380550052))) (q (q (ReplayFast.packedGroup 6 0x2c8c5b08236807301541ef88cb0d1e0a2c013803909ee13ac0a280470026001405e80bf0b9e0e942888a7b149a0b5c421884f1a3a3cdc3284047804e0a2c000805500f21464022cc7d1b96260c912403994ea318c6248b57046d004e013828b0d1e27dc085806f13f231ec63e87cb2031000e00680130006003409680af00563d2421c822d1781004e0068039000726cc00984fd0f460154145801b003a051434788cb07be0bf43e587c7008e466485e8891140e14440d88045172a28dc24a8003044a092a023c01d0516006c0a2805511960f7c34782fd0f8e1f2c27e87a3000203cc07380450a9e32f41248aa315422a9c0388fd5171a318c62a8bf30de61b8a022c4fd0f460a2c1ef85110a1a06c424a850319de02ec5c488f71fa617da009c4fd00aa0a2c00d801d028a1a3c46583df0002004c288850d036233fc220870d140e2a8c5728b1f16b238140c28519257e2f6468e8507121e039c14288a515aa011c2fc86508027015414583df197a42f400980e700aa0a2c1ef80010a9e32f4550808d18c6011201cc00d025a0dac015c4ab0251007600689b9001a26cc0008055051600ac00e812500723d2405c8772807300344d9801d115a00ac7d280390516015423e801b07be00040928f4901f22cac46c806d06061ff42e4401d80561e3401c828b00aa11f400d83df051e009c24d80850ff631f44958b29028204f41cc88df145229645558309030e08f400e89f6805700e4145805508fa00344d9801b07be018427d802b004e126c042918d0d2e2a945538aa9144a31dc6248205257206143fc80490e4a286c0ec402b801a26cc03088ad09f600e4145805508fa0004358801b07be0e3c01580e51c1a224427687a316522d8c5ca820a80c30a2c00689b300aa018401580e501ea04b2030c0010d620fe201cc28b001a26cc00086b100360154170812500723d240308425071602e607c80f480c300343f282e100021ac45a980b9196e42cc65d4039801a0004170828b00aa11f400d82eb084a00e423b88ec8073000435882e1001a1f94175838b00361ccc01c8e311d72200c2ba8d8924d24a4a01cc001182900be0558c08801b00e4028802f001600343c6801b00aa23244e5835508fa04ac3e783cd08221fc45918c550ce100e6017800b001a1e3400d805511920f844e5847d051604ac09787fb164631540928cd321aa00e4170840b16a602e472480610556200a05cc0010d62362421185ff1871018600d8055119200bc4e5847d07c20034005812b051604bc3c687fb1646315409290d519a600e41708b5300021ac465b86350ae240b4929402f805e014402a801b0a2a0f7c006878d1192018469f87b30f62036c38c87db09fa09fc2a78aa315422e34631903b0172263c41888a500022c9c3b686c7022e316c0c58c18822f036c05c849b003601541ef827f0a9e2a9452a81b3022e01b471f8bf8822f036c05c849b003601541ef827f0a9e2a945128001036601b403180b717e6068c0ff9187039a3e9a05cc0010eda1b1c055910d03650186000802f0d8e014400d805507be11f4030807f01de10847ab407f804e0a3424d8dec80c30154000802f0d8e014400d80ab00fe045c206880d047d00be02a801b0a2a003401781c70f661ec405c81b500c1071e00d802f028a1a3c02a851507be00343c688c905161f3c6998f7919361fdc1838b2916462c740e388df13da346461e807900de38142e78653017a221c90b8f96805f003401781251a7d00be00d80550a2a0f7c00688c908fa0a2c01782db024a334a017c01b0a2a01541ef800d0f1a00bc1478027093624aa147c0010d620e3c5a9828e805f015423e801b07be00343c682e116a600bc01387fb16522aac0928cd304823d22092c0010ebe166c313402f80020a3a006c001005e1db400686c7003601544e58b2710123b842b88ee50842049431d402f805e002c00680510f9e015423e801b119200041aa83cd08220d24140851f0ce10d26006802f06aa10441e6800b0256014402a866705ed00be000800d0d8e014400d8055005e045c11acf57084201fa08bc51507be11f44648027051a0bdc15d8f631bda0b6c221889d165213e42738363093a27b407fc843074501fe00080ab0d8e1dcc25f8c190c163e145f8402f803601541ef847d000200343638051005e009c1468ded09362354224400d803601541f0800d0016272c013847d0fb20034005801b00fe272c0138349000203fc5a9859f1326189a07fc01b001a01fc4e5800b004e0d24015c0010469003600d8515001a00ac08b80b980360514347805507c202e4144808509361bda05cc0010eda03fc05c41b585120514347851507c2232460b84fd15422a9c0fe8cbd217a318c62a807900de039c1d48507121e2784421881d1021045e00d800d00c20a24000802b028a1a3c3b6807f00aa23246c090af0ae23b0476f858700da19544f88c0c80c30004056806080570004006876d0d65003602a801b0a2a01fc1f088c9000211f414581b5028a1f3c1a48027038e109c015800d08a23fdc3fb81170dde2e743c38d9d0e3e1dec7ea400d801a006a1a4c7cf028a0a2c02a847d119243847b180e5164a2c8a0e3c01b028a0a2c02a847d07c20e7c0e341b58516015423e801b0a2a01fc1f080010692115411a842d01ca0e3c7068ff709f2) (ReplayFast.packedGroup 6 0x6cc09781d99366071e00084f9051622bc1f480fd0d3e088c1788ecf1b4e372c4ce9224825f3c947a18dfb21d2077c664903704a604ba0d9c01b1381062e116916904ad049634f80e7024631dc5918aa70512006c1f48001022f270401387fb0ff21e644d980dba26a089a058c9bf0037006c058405181960d0200dc00101ce13ec45683e901fa1a7c06e80511172243c5ac8b631c46237c55583790526006c192832d077e0ef40368d451d9e0a2c141822b04e2077c104925704b1006e00080e707d203f424681d90aa614a41458283003608b43d792571dc2387a028c00101ce037427d88ad07d203f434f80db038e3c9408b832d05260de47118aa316b200dc1e3850b0a6a34342a782e9055e0084141800f0c06014201bc001052613ec09d912b02ae00dc0f04117800201b46a2816320e20f1c28590cd1b4e06e411582590516495c0ef8c3a81bb000427d88ad07d203f434f80870512048c0da8da7140e372c7118b6103d1036e00080e709f622b41f480fd0d3e0cbc1ba8a6b1c46372c5518123097e3c9406d80dd19660b7c1da83b3062e049421c82af0316008206ec00107d20cac036802d1a8a3b3c6de80dd0506419c68640db800212fc79283e9064a0cb465982df076a0ecc0368d45024a3b3c06e843905160a0c13b81b90ffe0962058c00101ce13ec45683e901fa1a7c08b81b319660b740588293062a0c5c1bc8a6b1c46372c551812301b62ee44758be7077e0ac485c81ff0871036e48d80db08b20abc89583c70a16153c0f0c28b0ee2087a06dc0011a1a41c41e3800f02de00dc36b8807043d02c6000869f01ce03f41f484fb022e06cc16e8cb301b62ee44758be7077e206c0e3832d00da082c21c843b0162351405b8225050608ac0f0422580022ee440d88eb09f622b41f480fd0d3e31cc7678da708c6281c5f18a7f1c462b6c52e8a4706ea0de41a082a50bd6158c30d40b1800201b427d83e901fa1a7c14480b117c6369a105c001098602c46a281ff8462078630280e28163000403684fb115a0fa407e869f051202c409181b51b4e0044503815108c6388c53c90d706f1071e073800101fa0fa427d848d097e06d634f81c681b7000434f80e701fa0fa427d8117123606d421a81d9065a01b406d83c70a16369c866828b051206e44028d1f1a89036e06d800083b31a7c2468367038f021c1448c72836b000468683c701b7036c0b741b3836606d45dc82b3056244ac82841b58786362c68682af225506ce1928327091a01b4639828305120d9c1078d450a5208bc097c16304e1045e00080e709f622b41f480fd0d3e0cbc1ba8a6b1c46372c551811719660b7416f83b7076a0ecc48d8123024a0d9c21c812f065a0ac4157881903170d4c007412f800201b46a28ecf01ba0a2c096c80104ed04961a884df069e206409290b8824700041f4869f010e0a2476741178002039c45683e901fa13ec19783751c462a8c5358dcb0d3e045c091850b1a1a0ee422c891b0a9e0a2c141880504bd048e000869f01ce22b41f480fd09f60cbc1ba8a6b1b96045c7118aa302462f9c1dd8fdf024a0cac0368ecf05160a0c144827704e235143ed82090253495c68f4125891a154c1458283051209dc771801a8247000407383e901fa1a7c48d83c9027605bc895818103061b5c01680870506201400d832a822f00041f48325064e01b4767828906ce0d3c6a2410b87ee0aa415580f91a1a44ac82940e781ce0fdc6f08f0308720e3407cccb31a1a0fdc15682ab225607441e088f50fce0d141a388fb001e21540f282e3063e01aa079d1e317d9039e07383f71cda246a073c001242217cc06dc6d7138d02f690880bd017f0fdc5dc82ad2262302a05ecd0d07ee40341c840b988961602057cd7517da0fdc1958325014a0aa4869406189d213d453d40558132168c16e816921e901460b1822b06a6038a023c2dd05be16ba022cea1222e42d200ecba90b7d006e1b3822d22d20962009c265043100361fb8d0d20ae0f02001c8cb028a1952000c00d137600344dc8013004e0a3402a847d0036000c02888cb07be00340008b27003a26cc16d88ad09f61444286890f213a2d8c5b087cb1556312462890990ff500760018013004e0a34006801b081a126c4d9805508fa01441ef800102464afc3fc87fb0f961e6c3738af70cc62a9c62a89650a0e149a009c00301de0004363801b046a0152001c00d1366004c00180550516006c00e81450d1e232c1ef800d000213ec456890f16c6237c5558e0503c206145ed80f90ee601b42468039a32e2f3a009c00d1371000e001801d001a006c02a80131366009c145868f07be13f45ec8249008e2c7c28881b103e21c32009c00d1366000c01380550516006c00e81450d1e232c1ef80130936021463a80451819004e001802700aa0a2c00d801d028a1a3c1ef80390026466485e8c770a1a2a9c5918553257e1fec3fc83190f361f2c373401380aa006c00e804700de01e414581450d1e232c1ef8001002602f405f80610a1a02bc5b18b5713da2aac67283a50aa6194432983190e42213c67b40af8036051434780551196000468e8507121e2294915884310820e9490d865080c336442a74047804e0a2c0a2868f07be385463a8c7b197a31f423187cb0a1a426201cc02700aa0a2c34788cb07be00e48cc8c771b96)) (q (ReplayFast.packedGroup 6 0x2078c0f100010f0e2f6800081d703ac00043bf8ac200021ddc5eb0001040e081800081ef03dc00043ad8ac60002082c10500010e963468000873f1a94000439b8d1600021ccc79f00010e5e3d080008723229c000438f913e00021c5c89b00010df6457800086c7187c00043558c2e00021a9c61900010d4630d8000869f188400043498f52000219dcbc500010c7e30e80008607303c00042fd97860002175c8b100010b8e455800085a3103c19242b3881e07441e384b3068a177212dc7b51dc21dc40dd84bd03b245da08cc7710432094408c42559aa61f748f582551d5108be0a1818083ff0a945228a2e8037000400d869f07ba08bc145825b046a28e45ce8aa7164607fc07d87a10ff61fdc013874d044a13f427a84e9047f0e5c2a88cff08d226cc00088c9226a26843e48b87203a226c4b342258a9e154c12785110a1a110467f41ff8002006c1ee822f0516096c11a8b230d3e089415982e301fa22bc27984e705a2123429d823f055e0794234878d1bf607fc3fd90e90e32077c664874d0c1608740dc903700ae035c89d852c85c70acc34f801b07ba08bc145825b046a2c8c168848d05c61fec3fb8745004e1f140f2860b1bf640dc0ef822b043a035c5e0806d1a650b8e000822505a214ec21e848d0566006c1ee822f04b61e343c7879903ca021c01384910ba6131c26482d713650b860a285ce85af0a2c11a8b230d3e1fe45ce88c9226a1f344d08cc116f22bd44a0883f121a43ea168c2b300360f74117828b04b608d45538f868567000434f801b07ba08bc145825b046a2c8c3cf87fb0e8a009c25f860b06f9089600d83dd045e0a2c12d8235154e08943ea854e846b000434f8c7718aa088c34a8833114e3e3c3158910844b000445582250a22143411a425b845e096c00d83dd05661de40ebc00109f21e8407d828b0d3e154c0eb8aa3154e2aa4039807d15b631dc13acc4904ea060a159c25b056613f44df42b3845e096c00d89bf056300043d080fb05160f7434f83a109e2154c0d88c7315462aa485e807300fa2b6c624827484d3081c1028edd0e52171212dc01b23fa096c117801b04d213ec4df42af8002139c279828b07ba1a7c86e8a791502282463b8a11144a34445538b230aa233fc04380270ff61fe43c7879915ee1c8439285c51dba0802134c00105160f7434f8253137e0e842a88aa3154e2aa41348adb18ee31246b984d7030601f413a426985162a9c5548c771892135c134425b803647f412d428f889a0de2142cdfb06d5096e12d84bf045e0a2c00d83dd0d3e153c5518aa715522b6c63b8c4909ae09a46d390bd00fa09d43c681e484eb00043fd87f70e8e1d342de8b990c3109a6000828b0d3e03ac07b80fd191e094c3fd87f70e8e1d3457a87c9136d096e117801b0d3e021c013800105160f746d3854f01fa2aa42078c491d3a1fea129c40f1d3908be00d8931045e271c00d8237049313f44e0423d80020f7434f80871ae6124418c823f14fe229c44d81cf1ee2393211bc001050603ec00083dd0d3e42f41128da70a9e04f40a088a7113601f487f8aa713c2073c31586aa845f006c498822e846b000445583dd04462a9c2a98151047e33fa117c23d046a000411e89c7046e270427584f71156006c1ee8223154e1544246822f047f08fc953422380021a7c111423f80020f7434f82b91b962d8448988331ee108f600089c7046e270427584f709f6006c1ee869f1196051458489b916b22d8c5ab8adb11be27b45558c3d0b9e0ea411e8289097e1dc41c1839b206e1e3492b80b70e3220d4763823f05a211cc25489a114be256419f423f800213ac27b84fb115629fc3e88a5d0abe3a6c19f423d80020f7434f85510d2a11945404237938200044e3801b1156082c1128235851212fc117ce5f025d089600083dd0d3e153c553822398ee315434a8913106618aa105c00111560f7436c88cb028a096c584877113722d645b18b57171a27b45558c3d0752152c0a8846519fe25747e6898b0f1a36020ecc22d06cd055e00085610abe3492097cd5301ae351491a4129845a397c08cc4bd04e9006e00d826c81cf1dc41c181291a1a04ba058c3c707920d44892401b8036100c05884bf01ce0fa408c815703b2088c1058d0d037243a43838d6a844744ac0b481b7199237ec7a1420b836607940ffc7c5051637ec6168f1903be45820f2cf4306d6079404a90e682af270408cc0010036100c05884bf01ce0fa407e869f09f60464145833b02ae07fc28585351b4e153c621810083ff00043cf828b07d2273c0d987c521ca19f467c41b384ee406c1724157800213ec09d81250526055a08cc00101ce13ec00d8403016212fc45783e901fa1a7c08c850b0a6a343421d81290f520a0c86687c1009e1b845b18b951a8d04a61c18771037240dc66481288233000405880e709f6006c20184bf07d203f434f8771070604bc3d482830366071c08c89b8838f354c0b782768367000407e8ef303ba08848f2824b086a28e47018268825f045c81b81630456347c2d38276824b44ac1d68f94822f1ebc77087f50ee211fa06ec001115e0fa407e804f15d102c6000869f01ce006c201812318ee2c8c55380dd05120fa408b401b824a02c425f801b01ce06cc09785351a1a071c0dc825f03c333246fd412f81ce006c09280b1097e) (ReplayFast.packedGroup 6 0x22ec33643b784fa0e7c0c18187018a01b48a480d90d6d0d1e173827d05c60e7c1a48a0716b2060c0c3890f122604ec04288b91182232445d9149245619b406180c110460d3c5708a3d14da092c1b984fd08160d1a173c27d05c60e7c1a483cd07ea0fcc1f683e105ce12ec0b78525004e2f641a3926f163e2ca43f38e49064a2b6c5c688df103601b46c48cb3076e0d3c0bf8c0b02f203440d081a5034e068c58c856d08722acc2728b6b12ae249c4c2436586ca0bfa35bc6b91dbd19b6410922a87932e4456e831e85cf0fd44e541678b36167c92b86eb1d163cec00740f382ce322a057d2c71b120ffc05787e7055a03cc19640af815e0b7417343b587ee0ed460543478a4a0f247ad82df068a36241a344ad8092192a1a3c5251eb6343c1a384ad17622062250c3ed07c2064e336852507fe064c5f684a1126d1ace14483f5073e231c2df8b6311be2aac330c37b03eb07d425486608d6310b41aa45478286151a357ce8b1cbd1a9646588c70a6a1dbc05683671ea61a92355c8bd07761942354c4eb13191a9e6d0898c8d4b495c056836717521f7c151801c8d47354c35c8f290eda47aa34bc2e305160e64635461f8d721dbc6a98e5f0c3e47aa34ac28b18d511de20982cf08ed11ae25484eb09ee11ac540468d81ee03ac28a81450a9620c47b284eb235508be038822e8d1725644ad85fa8cff0f0c1dd868f11a619145fc914502fd07c61cc828b0d1e0bc433081f1221e093a20cc68104e6335c20c92488bb7354c40491eb0f1a166c79485db0bce15741b1467d915a388c06583790a3e17dc417911e84cf0eec1a840cb915a388c56d851f06ea0d4421880cb0776099a33ad117081e19fa338c68f07ba43f2006c6691a1a0032337c6cd1da919ae6a985e30b3647aa334c40f1bae484416e8e8a801b103c1738e8505ba375c00640138ede02b40098ba906ce47ac686822d1c3d040608085188ccf22b427d83e901fa0e64145813907a6154c5518aa715b631dc18f91990306179c35d88e715c5198e0518d4122563312259c7bb037612ca32dc80304f22ecc8174657888240521b3c3672391193e13881df1e9902fe1458027010a081a006c3fd1b120b9c16e8169201a003405f464b804e0812323c7e5036e1d2231ac6350ff118ce6f38633125518ee1fc915c8c731fe43fd87c70f9618de2208af68c5b05bc80444b39c0e097c6a08e8b0ee6436a15bc0ad056e34342598e5a864f0fdc0e8823102160c9a15bc0ad056e0b9c02a90808a3710ac28d42b787ee18b415b87e71ffe3a2a31ac7fb0c67110489a4631a1ca1fd2317c7fb18060c7a312c3f70fce1894195462d87ee3e0c17346298456381c25e81b92011004e77084bd0376004a313c90f0c430e441c58bf888af1ae422b40dd85060e7c27c82fd01ba2d8a2d8cbcb227a0d14098447b82721fdc59483e9009e14020e9ca2911be09f407d817f040e08140a181a318222fcc0e98a8081b323241f0839705160e7c2d8890f0f92319a067c3f71f06033c06c800f05560c5222bc76f0fb90d2e1cf862084630fdc65982dd05be0edc3128819070a222c1a582ab0872003c1189164819f0fdc0678457055246146c4445785be0fdc067847b06960aa46f08457070a0d146d540b986fa0fd41cf82e9118e02e2312c3f70c49073e48889130722073a312c3b72279188e1fb83b3070911ee1fb82df019e2ec423d40cf99660fdc21c8f0307ee10e46878343019e0e1415581308c43232c92a8e048c3f166c3a1431581b23a520f6c2ab062a3994098417383da05ca30ec9d713a228bc5b28919045100063d6800089c7138c000461b94ce00020a8c15100010bc617880008c331d4c00042ff85fe00021d0c3a10001185e42e80008c2b3dec00042b985720002080c101000116162c2800087970f2c00046138fd60002254c4a90001184661580008c1f1a9c000460d92da00020f9c1f3000118264e280008c0f32540004605979200022aac5550001180660280008bff45cc00045fda54a0002174c2e9000117e66fc8000807b00f400045f79ebe00021b0c361000117d666f80008be33524000414d829a00022f7c6b7000117b679880008bd720cc00045e99e020002209c4130001175e79580008ba3228c00045c998b200022e0d267000104d609a80008b7f2c2400045b1a03a00022d7cbc700010a7614e80008b53497c00045a7a55e00022d1ce210001165671e80008b23333c00045839dde00022c0cfe5000115fe95980008af33a5c0004577a36600022bad1af000115ce46680008ae3468c000456fa3ba00022b2cfdd0001158e7e480008ac3366c000455fa19a000229ecdc1000114ce697800083ab0754000452f98de0002182c305000114863038000826f04dc000451f9abe000228ccecf0001145e6a680008a0f3abc00045039aee0002280ccf9000113c66c68000826304c400044ef9c8a00020b9c173000113b636f800089bf1b6400044db8daa0002267c6d7000112be36d8000894f1efc00044a38f86000224ec9770001121e5d68000826704cc000447f8b62000223bcd69000111be6bf800088b7358c00044598c1a000207dc0fb000103f607e800088ab185400044518c220002225c613000111263d280008887157c00044418f32000221ec60f000110b62f4800088471e5400043f98f1e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45a425e8e1f250d0e064dc832987ea0b8c1cf88c7121e2d8c14ec8df155608bc0c18571027e323c5f981a880271db40d880af07ea0b8c1cf806f00260a2425f80ad0d4a465c10e890f1dc22d8c00e89b913da051428a83a905860cac19484250702397a009c9b905c602bc1fa81b1069601bc3b686b3097e02b40098801003909f627d8378836302bc1fa82e3073e01bc0d8827d05160e641e48773053a1f9432383ff140e31dc56d8b23069e0c7c3fd87f70de21c6c94f43ff8306061c09d806d043e12dc507852d045a09da1e6c7e502de14d432d80a305c90a761cf83f507320f2414582e307da0f3446485d70f920a721f6ca0718ee372c56d8b2316c20d3c18f87fb0fee243c489887f0de244d429343cd9c3205bc1458101030e01b410f84b7141e4024896902c87930a2c01380851e2909f60d880af05c601bc3b686b904fa354c8f5859b03be035c3a18d41129a48ea175c5a51c3212dc664427d8eda0fd41cf8289010a061c5038dcb15b62d8448789b911921ae40b785da836301bc0d8827d05d61d1401383b7897e02b4323821e868f1bc47ea433d85d6009c13e806f08e10bae1cc828b015e0fd4171839f0ff61a5c3178b1f16462b6c62a834f121e208443f82e7907a48aa13ec9cf015d09061cc828b004e1fec3178b2911be2aac0c1818706f603148a241b1815e0fd4171806f0eda075414481b113721ae43b6839f1192243c335841f16c506c6037876d0362075635c80ad0cd506c635c876d015e0fd4171839f00de0a240b7866b0bb601b46d28ae0815f0e7c05783f3001602144e5800b05160e640958f14815f26ec4e580af00160b8c037828b0256128417b40af80160b8c1cf80af01eb0f84464890f16c2272c624828b073204ac3fd40af8976002c171839f00de0ffc2f089cb05160e6409587fb163e2c8c56d8c55069e02bc1f68695121e02c68ac883d0cd902be74580ae80df03d4058806e80e32bc452d406f81ea26dc03782e703aa03d44e3828309fa0fbc1a4833d0bfa1f3c287851303622c7c59482f102a228dc46f807b00e22a0412591670305075603780f513920fbc27e90610506075444a89c70002199c503810083ab03d44db80f500de27241f784fd03aa22b447582830d760d244e3847b02023d6450385e703e32b6c18f41d5838a19ba037c0f500de02c609c89c680df03d40ea800b0ee612fc056828309fa01bc456840f21f20cac4db81f10ce20b7c05841f18d7619d2037c0f5136e0d2407a806f03aa002c14184fd03e202b425f8671080643e4195829305be02c479185830d9a157476f40b18806177415682a902c602c20f8c0ad0ee6002c35d86750bca15741a7858315c20a4c51e8aab21f2089420141d580de03d417381d5115a07c413e8349136e05e44e38241004e32720eac0f503aa07c64db82e700de03d44e384fd04fa0cf42fe87cf0a262c7c59481b1146e237c0f841d581ea26dc17384fd04fa01bc07a834902f6090428a8aa31b4e42f451b8adb171a01e487d82ff069e13bc4c68b6b1d9505ee35d88eb02f2271c23d80271eb2179c317406f81ea0f341a388ad05ce0f744db806f097e02b487c85dd06560ab4154816305be02c65dc88191a1a02c2037c0f505ce271c27e82830692009c3fd8b1f146e390c7b78b2911be2b6c1a388ad07ba05e41c782eb00de234c33f8bf922360d4a037c0f5068e22b417383dd02f2271c3e784fd05060d2401387fb163e28dc7218f6f1646346456d82eb00de0d4c329856d027e050c671406f81ea0d1c45682e707ba05e44e387cf09fa0a0c1a480270ff62c7c51b82ff034a390c1258f6f1646346459488df171a10b41e181d500de05fc0a1861c80df05ec03784b9248907561c782eb03aa2fe44f09145028605fa1a3c3cd01ea0d1c00584bf21f20fa41ee82ad055217745dc834520e10d1e07a834904fa0b9c27e89c7004e18bc3fd811f163e1e1451b8adb171a3dbc1258e43069e13bc06484d515610b9e07a89c882f31aec76a40f586920e7c1718179068e03d4173800b050613f40e9890f12263ddc0f788630a4e276c5c283b716a20f240c18571045e04fc2be43c989fa0a0c171839f0692281c63b8a37171a2a9c17f8ead0cf10ede27e8283069223f44488c7715c22e54553831f1316114c3c2896885cf0e7c4dd84fd20c103d60bc834705c60e7c1a480f5001613f40e9890f05ce244a0e9c4fd05060b8c1cf834916b22d8c51b8adb171a2aac17f824b063e262c60b85530422032426a878903a503d613e8179137603d44dc434787ea26ea173c1ef107a0b9a0f7c87f07923e8a0bcc2e3073e0d240bc800b07ea0a0c27e81ef121e244c46088bb05ce122c5518a37171a0d92173c66d24560d3c40f86a683df13f414183f505c60e7c1a48b5916c628dc56d8b8d15560bfc125831f1f82262c6b28c170422032426a81d388c631720bcc2e3073e09f417386b302f225bc4e5417985ce1acc463827d05c60e7c1a483f31396009c2fe87cf0c5e2c7c5948b23163a10b41dd83c315b6346462a8c3d069e2424336883f1082267c32a895d028605ec0bc81a51822074c0f7872c85cf09f4171839f06920b9c1a38adb063e0d3c2f383b7010a061c63b8dcb16462d8448788b922e2102c0138bd88817354c35c8680876f15741cf83b71b962d8448789131182) (ReplayFast.packedGroup 6 0x4b5c123835309d213d428980c918b9005663b8b23154e2824512828b010a126c83080271db20f246b982070ff2110428784472015004e001829d051601bc1fa839f001a060c0c38571008201b40428773002a232428a813d17e609040098b6315561544246848f092a4724261860e802b01b40208d3d0072005470c821e802b03041cb8045002a2a8c5538aa9146e3154624824709fe1fdc3fd86f500390056022838b07220e5c0608015049641e451c881118aa13fa00ac04507160e441cb80c109d213d400a853b091e0c1c96b90e314fe204433d8018808b0e5c06280c1063e2b8456d8a3d16b2092c48984e9060e005201cc13b091a12dc50784c3002a40242bd82a2802b0e5c06080c5002a2a8c5538aa9146e2b6c62a8c49048e0d4c18f84ff0fee1bf400ed1350c4100561cb81ed0aa2154c28984f514fe33bc00a8391071619ec40891c7003313fc7bc8b5916c244d451b8c491a02091a00ac3970c5e0c7c5708a3d048e1bd47784003853a0a2c03783f5073e005400c87cf003a281463b8dcb19ca2c8c5b0863b1ec61fdc17480270052000c15b401d853a00642578015051601bc1fa839f2332060c0c3813b00da03840898773097e395c00e821d0e7e320200cc015053a01bc006801918ee372c5538b2316c201143b984bf015a00e2022c28b07ea0e7c0138ed90ff61fe422083f90f9a44d406d8af506b60f2c17980991d69006600a829d051601bc1fa839f030e01b400c8773097e00e200cc29d051601bc1fa839f030e060c01380190b0a232428a82b9027a4514022844115ea1f343fc909d12e22c74310883f172d011628a88c9073e0fd42c2802705161fec49585d716522c8c24884970c4227b45558c5514fe153c48884c701fd006600c829d004e0a2c03783f5073e061c0368183229202dc062804f06fa01143178227088244d43fc907f213a2c7c45d88c115b619b41a8404f9d6a0fdc24c4019853a0a2c03783f5073e061c03c80270306010424680190b0a145409e8de71256278432b401997c2130c25a848d053a009c03783f5073e0a2c0c1813b2292030c062801706fa18bc22080450aa613cc00c404586fa2a8c5538adb18aa0d4448780b105f900661be80271db2036c53f87f920fe427458f867b1c46208c1b940179a1a0fdc0e882311ad9005614e828b00de0fd41cf8397002a1f3c04b87f705e22ca403688df2332060c1fb813b015e038c0674015853a0e5c145806f073e00545038c77146e2b6c59187fb0fee009c3e687c91faa1bc437a834f06a6093c123838b019217ec274905d0451005614e8397051601bc1fa839f001a060c0c3813b008201b417c84bf002e01144648515027a036404683910716005400c8327009e153a193caa315422a9c51b8adb18c63154123835312222a1407f922a809f13d4274828b030604f428a83970aa22cb43078469009e2b845d083531342485c77b8966809f28f44f6824707462a1419f835314be2b6465c8c3d045226843c089a6802f010414e8397051601bc1fa839f06fa13e400b804f011a2b84062831e85f30a74145806f07ea0e7c0c38183072e009c3fd8b2915563b6417c83270a2a04f42a7914521c50c9e013828b030e01b40c1813b072e45242b584f900890be624685510aa6145427c80e2853b00344e0426f830615c4117865e802709045b18aab20fa004c0f6424189fe189a0f6c5510aa6144c87141b18c2e276c33d817b8716243a071c3f7096a2f8468683431e0607b41c240e187ee02bc25a80cf97621382057cd0d064d025e14184f9017101be00689c2808b0fdc75a862506560cb406782df07660ab415482ab0712206400780d509b9004e24790e2801b004c4db800d002627241f780450d1e025c14585fd053a2ca2022c00d002607144e3400d802626dc00989c9012e0a2c022868f0bfa2ca446f800d07ba4662006c0970516011434785fd1652237c009806f01c622b4052818700da0032052c403015e02946c480e101aa0e1c908907081c7025c14580450d1e17f459488df163e2b6c037801313920e641a7831f0bce0f0c0528183030e09042a340a593920fa405780a51b1244ac1158115068a038a057c9c907d2003204bc013138d011600989b70026271c14581390d76272404b83dd0a2a02bc456840f0742246c6b988e311ba01b402289531fe902be00986bb1392025c1ee89c7051604e41208773015a19d42f283d30aba180204bc06f0026271c1cc828b027227240bc88ad09f611ec0bd87c50ee612fc056801c802701bc1cf82e3015e0fd40d8801305160e641a5809706520f2429a877305f2060c0c3813b00da18c48cb81bb091a09bc50742f987320b8c5038c771b962b6c5918b61063e1fdc32085be84df0a2c0c383ff00da1f14872857f2259025e05783f50362004c171828b06960cf2009c9b9002606c405783f505c60e7c463890f16c62d5c46f89ed1556339461e822f012e051428a8ec71eca0ea42d482f90592152c27584f70cba2a04051c53315822fcc3e985970786194204bc013015e06c4037876d07020a2420f848b0146025c6a0912b045612843ed8ee124ae06ec12c8d6b1d16034c0ee826f08523e4440b83c089431db42458d410456028c895900904e606e40ef9286891747248cb821f0a523b8426c87f4883f12dc5078d0d045a)) (q (ReplayFast.packedGroup 6 0xd42056c25b0f6a02b48048e131a8902b612d90090ee22ea2052c4230bf60d42042c39311ce200c340407b95b607cc1e18352809f093c011834e80834a5c2b6400d86ea453418f4003801a26fc00680031365007e4e1849b05160fcc1cf88df14522aac03d81f5017e03048c68a97088e13142844003809e0fcc1cf800301fa03ac07280a51192007c14580850016109c28a8389065e02b45b18241095201040a08cc0815b000c07e80fb001a013c052801f010a039406181b70372002c2138389065e14542598773051623241f980f713da2aac17083a7074615448168141058a123424a88e901ae487a042c28b11920fcc1cf80f7010a009c04b88df030a050487d84a904822d8462487fb0ff211041fc8188814b000c07d80fd001a039405287730966023406181b91a1a198c5e740a5809e0fcc1cf800d000603ec07e801f0516009c4e1849b012e28a455580bf1db203048c684470a1e174a04bcb2916c6025c3fd87f909fe185c45d84410ce501ee24d828b010a0fcc1cf88df1452029432580491a79013e00689bf001a26cc027801f000603ec00680e5138601ec3b984bf015a07946fe821c80f7145446483e1051604e407b80eb004e01ec24b8491012e237c4f68aab0572153c53f84c709920e9c1d181411ffa210c42689112442268204bcb2916c61fec22a890e80f715444958aa708aa1762027c00d137e000c07e83f701ca378422d8f0301f210e200fc9c1001b00344db800d000603ec072801f009e01ec057809700560dac06181bb094d030e12b822b045a283c916409787320a2c1cf8027193a025a057c39905160e7c00589290256336a052c289010a0612027c01f07c20b8c1cf800d000603ec072807b051626ec02781451196243c5b188df1556303404b806d097e00ac8cb84a706d5013e006839f003e0f8403d83991376000c07d80eb009e025c3b983b6812f0f84145845307320e7c01386190ff615442a98b290a2213dc46f82b914fd013e1718aa3154e2aac5c68c550bd6353c3548b63172a2b8417186051226353c41084e306aa3bfc4c2401f801a000c07d80e5003e013c03d89bb0a6a025c3b9808d0cc6465c10f84d90c61025e0f381e2809f007c1f9839f001a000c07d80f701d626e4145839913760f3424d8085004e1fec04b8c7c803f0e7c006800301f603f407289bb07ea01ec1458399003e11c429a80270ff62c8c62a85bf11720bba00fc3f711f2007c2f0804f0a560aa460583b3064901ee4dc800d800603f4006807b138e0a2c1cc83a1014a04e444a89c90f9e36da052c07b001a000c07e89c707420e6414589c90a2a0f74052868f0f9e326a052c07b000600344e483dd0a2a03f435d89c702720a2c1d08551155231242b78745004e02b433a407b801a000c07d80fd01ca27244e383fd02720a2c03d83ef038a17f459488df155619843b9808d014a3504331822b1a1a2d9c76940a59e064722046c4b7141e34340c5407b801a000c07e83fd01ca01ec25f80ad0bba0cac16f834c80f7003400180fd138e0a2c09c81790bfa2ca455588df1392198407e80fb0149003600180fb01ee03941cf82e3001a0fd404688c90a2a243c5b18b5711be27b45558ce5187a02bc06080cf051605dc0618f65075220c434682c9095205445bc8a8100f614ca067c0c10aa2114c0a8848f0c1d030e3b98d530d72397c30f91eb01ae25346a0875c81830a247d940af85c600341fa839f011a23244878b631556237c00180fb01ca273c3b680af0d6612fc05680b19cbe0872057c3f5073e03ec3b686b90cd60754036828906f630340a084a881330e64145849b010a009c63e856f012f34f40248b291452192a046c00d139e003400180fb01ca1db404686b31cbe025c2948d0d141e3b4a04bc76d0cc604a4507848a811b1db400180fb0d7202346a982eb23d5023635c808d0eda000c07d80fd01ca05bc6a991eb012e166c341847f25820ec41dc90a71d42302a04bcd5302de1ae45d9816708fd023600180fb01ca023425f80e6811b000c07e83f70eda003407d86b30d7205bc6a9866b23d636242cd8345176635443418cf3077a2bb2027c3f701e63624007804f055612d418a83b51a1d0036171839f001603d4006407b8fa60932006c00b05c60e7c00180fb01fa272c14580270ade2c8c62a800d07e6243c45c8358801b000c07d80fd0326002a001c00d000626ca03cc37d072e17d42aa861b0f961f1c1a3406f89ea13a46778a7f1022037c0bd4003801a000c4df404180f64482014c4b70546283a00cd07d21221a42009c0270c6a089a001c39f00de0fd414e828b0006004c3e788c70032281463b8dcb002a33945918b610c763d8c3fb890f005210f432640198026231c14e87cf00060a2c03783f5073e00340c3826f010a2e1c1208b5716c2339461e8c490c763d8c3fb844100523f54326871f077634144cf850f12cd004e001829d051601bc1fa839f001a004c5028c771b96318c5538b61002a1dcc00c8041008a232428a85ff121e24446b98da7152a0df417d84950746131c28440458ee605bc70c80391a8208ac79c8cc908f1010603680391192145448883070aa100e670c821f043212dc50781df1bf60a8a00ccdcb16c213fc30b8c7716462a9c5038adb146e0e5c3fb87fb07da1f343e4838b1faa204437a86f120f2) (ReplayFast.packedGroup 6 0xd0c1bf8be105a1033600181390246015c1cc808705161a7c07d84fd0496089c0bf818704420ff409d83ef003617040b980cd1a1a130421b873a815b22b413e4057938e26e400180ad10da015c1be808902720fa407e869f079e2d645b189c11c46237c52c8aab09f6147c0c08b310b72037476d86b5247a214413540dd8272015c0708003015a21b406e89c109f60fa41be83cf16b2388c07e869f01122d8c46f81810b722cc41ba827d171a2b6c093878d24ae413c1b0898b0e320bac216864508863c72093c139000602b4436805701ba03844e084fb07d20df41e78b591c4603f434f808916c6237c0c085b902760dd419785f71662147c5c684290ee2049c40084df2012386411b8435096e076c8e485691a52098c2f48258824f04e402b84fb015a03843b883e901fa000c34f87dd215e08bc3768c8f17e62dac52f892723ea261a056c9b9138e04e4056851501c212fc3b880570006006c09a83e901fa1a7c1be84251382232427d8d6704162d640978e2303be09f492b82931e2e0cb2056c1390006006c07084bf0ee2015c09a8383206e017c09380ac822f000c2d6885912a902b608b813900ae03843b88003003612fc02f8135015a13ec4e3848b00da0fa407e869f04aa02e417488c70a862d645b18b5715b6237c61e81810252190c8278d80825305444d289a712ba11a467f411780ae04e4001801b026a03843b884bf00be0e0c81b8117024f201431441178272015c07087710006006c25f805f026a02b427d89c706fa122c0368383206e02dc1f480fd0d3e095417488c716b22d8c5ab8b5b1c462b6c5c688df1556339413e83750302152c26581430a16144c08b80db1b021bb40938a7f0542113414f846f130e2fcc4ac899514a218ac16a412780061a7c52e8c8f06820eb413340f589f647ea070c9b900ae03f407081b5138d038e24885130a91038602b88270271015e02b89c680f701ec1d684431de1033e432886b019e431440840cf90ca21ac2b940b38892108c373405781ea07bc3b88057019e038c07089c1047a06245b188df0166039409380f702720fbc0c48b63155621445ab8c3d13da0b8c001886d0d3e145446481fd057a05dc0a88cc703aa0e9c16482c712ba3f3486389a116e61c8c4a040b38ee208f409c83ef0006022434f8ec70302354c06b813b046240142968a0f0a6e2e9475d8d6b090602cc0dd805d1cd5038e001886d02720fbc044869f01f60a0c0c38dcb16c2044c4dc40cf80ae07bc3b880f5027207cc070823d138213dc27580e301ca033c093c02b0a5a04a421c40cf83122d8c55589ed11be039409c8427000621b41f780890d3e145446480cf1b9e05dc16281d481c71dc411e800310da04e41f780890d3e0b8c0c4926316c62d5c5ad85450a7e237c52c89ed187a34441888e3f057e48f40c082c5073a04ec09e865d03f208c45608bf30a5a0ebc071411380061a7c45a405783de1dc407a80570226038411e8d0d046244ac75d8127011908f625b8ed284631dc406d8271037608b4773411382720fbc00180890d3e03ec141823080af07bc3b880f503e6038411b89b91382044c0728649011a1ffc92b875d19923fa402b411380061a7c2f68b57187a2d8c52c88df16b22b6c09c84f705c6231c26f886d07de022419485450a7e06041178313027e044c3c689811b02269211bc7711c32169425b8d6a83df03d40f789c102720a241f7887d031107be4e081e78272126c144800310da0fbc044869f05c606248ef926316c6296455583110182012c23540f5938e04e4001801b046e0e0c74584bf0ee2017c07a81e71382074e09c83f50506000c00d80e50d3e0b8c1a481d3121e07bc48988b91ee205e40e88a8b0abe31cc21d8463093d08de4e38139000603d400d80e5036a26e2118c1871b962d845038b8d146e089c4e041e7926208da0dac1390512000c043869f07ea061c6e58b6118ee2a9c6d381b502f6143c24b81e6844f04e41fa80030d3e0b8c1a4836481eb04e4001801b01ea0e0c1248e8a81eb271c09c80030036039407a89c102720a2400180870d3e0f740c38c77154e114c27b81390512000c043869f07ba061c6e58b610bd608f4111c51114fe33bc0facf71039d03d609c800300360fdc0f98e8b138e270409c80030036039414480870d3e0fd40c38dcb16c231dc55382e309ee13ac487817b1172079c07a41f3849204e20f3c1390512000c34f8ed914fe19ec0f2c90f12220e2c7b841e385260c92028c375063e174402841d581d604e41f784311502296c2b384a88327103c19682ad1b85062e09c83f50006022434f81871b962d844d9818982720fd400182e3079d060e1718c570a7905e625f8179016e17720bdc13907ea000c34f839110ce498a0bcc3f7000601b487f832d065618ac15682df25b5059e71188ad066a1ad446883bb1302222209cc9c31392000c34f800b1396009c145856f16463154171813907e60f3a09cc2e300061a7c00589cb004e0a2c2b78b23097609b467582228227000c34f85ef069e0eb45fa40ff83b6182c10b82510e1240b413940f98f8a1f3c31640f58a6a4032073c8ad09f62994774854b052a2a8c5528e2314aa1ad476d8f6a81c70eb42e340e183b61aba06dcee10fe9036622c85c681870ff474840bf81ee03ac001869f000e0c0c80340af8b6a))) (q (q (ReplayFast.packedGroup 6 0xa2c34f80fb072e0bc40c38a0718ee28dc56d8b230ff61d1c3a688e50f061dfc125824706a613d427483ad1de2123c043402d811a00b44df4095802a43a202ec015239202540db81bb03720824007865b087201742418e6a812b005404b8cc905090236016801d0272145401883ef0006022402b828b0d3e0e641d08d730aa236dc07b8aa715521f343e48c77189206148a5801e805b00c4039801d027214541f780030112015c145869f10da109c11a8095119207f408982cb173a08347ce8b63092a123c09e814101ca03dc2e98bf31b9e13245bc82c9134a26843e68940803b00b44db802d003a00c44d98039800621b409c83ef0112015c145869f0732211c0c4869705c6237c5ac8b610e8e1d349318d0b15b6312430a80eb0c760c0a016c01d006200b44df80570f9e04e41f7800301120a2c34f83990bfa33ec5948143027e237c55581870ae212a464781a8805b04e41f780030112015c145869f10da231c15d87f31f3a3d843a3874d07f203ac07b8170803b00540b7801d1c3200e429a87e51a46196c31882e52012083c016893308bd00e601c808d137d025e00a81dd095637a2046c015003a38640b7803100ae000c874808d0f8a03e421a84b7047a47240ed910b1a523a2c7a1800f19ea1fd2046c01502de00748748057007223ac1fe8e19027200c41f7800301120a2c34f853d1652237c0c380e5011a030c12b8d6b04561484885826503863bf43424039802a007470c813900620fbc001808900ae0a2c34f84ed10da025487480390132061c7ce817b18ee22e445d88c1154e204405f809720f102fe00a805701f23e6425b892d00ba332408b4099802a03942b1808d03c1025e001886d002a04e41f7808900ae0a2c34f81871f3a05ec5048c770cf629545538b23088a1fdc2a8878d091a480204ac00310da04e41f7805705161a7c0c4869703062d8c3a3874d0f922aac89a90930dcd0076018801d136e01ce02b8003072e1a7c145813907de022407d818718ee2c8c3fd874d0e8e2a9c17887c9226a1b9c0f6907d0a764b5a00ec05700060e5c34f828b02720fbc04480fb030e31dc59187fb0e9a372c5b082f103160f3c27f801c806304e4001801b002a12fc0188e8b21d2182a018c03100ae04e40018073137e13f4158407380ae0e5c09c803107ba000c00d80e5002a0a2c34f823514722e745538b23044a1fec3fb84fd09ea13a43a6823e8063005425f81390006006c04a8535006241247454031812a015c0018097136e026409c801b01ca005434f8397017e05e4039803105c6244a05fc057072e0a2c001869f05e2061c0bd87cb0f8e31dc6e58b2316c21fec799874d135a079457a403180ae0e5c04a83f70006025c4db8535013204e400d80e5002a0a2c34f817900e6244c4888391006226b409d8f211e6501ce001807d00e6015c145869f16b22d8c5b08adb11be09d2018c1390006006c6838caf177600c40984097802a05bc45040958132005425f81390006006c02b828b0d3e025404b85dd099e1f3c08a819300da0bc204ac015097e04e4001801b019a05bc05f8e8b012a03fa05fc057000613b406680c102de026409c801b01ca0054145869f0b82074c05f806d1a8a02841788da701a2035430687c50912142c13d80dd8e7e4a32066c015097e04e4001801b019a1d5474540cd80ae1f3c04c80150516000c34f839705e205e43f940c1802a12fc09c80030036030408a90e91c32086a060c16f01320fdc09c80030036005402b828b09fa170405f806d1a8a028430685b10fcd02fe0b783f7002a12fc09c8003003618940e88bbb055205b4018862301e604c204cc3f70272000c00a805705160fd47378097099e05544db8b1d0f9e30f404c8541025222e448d409982720fd404b80030d3e006c0728015097e015c267819300da0a2c73781551652237c0bf81430bba04546d184fd163e28dc12582ff163a30f45558b8d136e1f3c0b180b70a9a2f5c2858513056622e40d6878908de43a442940978272000c00d8015097e177406983f70be60aa41c240878a2235ca00fc0570516000c34f856e802b00544d98015010e04e400f805700060e6480181e7136d021e00f801500ae009c0018087051604e434f801b01ca061c63b8b230ff601fe1cc89b2803f005409c83f5136d005602b80270006021c14581390d3e025c00f83dd0a2a026424d801500fe03046f38aa5154e1f243e68d1118ee135c05f40998132015c09c8097003e0f740668515004e000c043828b0d3e006c07281871b4e35cc63b8491092e2c8c2e987fb098e132422083f905ae094a04cc139012e007c28a83dd00ae009c14580030d3e186464c856e812f015c09c828b00061a7c1f4812318ee2a9c5918012803f02644df80991cde037400a80f701d6015c06680270516000c34f801f012d005602b81390006021c145869f002a061a06ec0570272026473780cd004e000c043828b0d3e006c06e8e8b141231dc01f8a251a222a9c5918ed90ff61fe422083f90f9e1f3457a8d85157a192c1008cad092e250a066c057004e000c043828b0d3e03ec1cb8f148133015c09c80270006021c145869f073215bc58f8b29164628dc5c688df1556315409180cd01ba0fbc1e486610ae203ac04c40dd80ae0a2c09c80030d3e006c0728e8b030e0b740b483f5078a) (ReplayFast.packedGroup 6 0xb8c077801509fa09fc018808909360fc42f68c451ac90226001815d011231840468d0d05522f52046c00318c20d141fd83c1062e2f52044c00316663c3416e810b153d015e25a8d0c8063000c00f83fb01de1afc6a9801d007a3c3c786803100ad021e4ac895d11890206001812107f606540ac82ab076a4bf203ec4430ea21732039c08100ea2fca032c5fb06aa0efc02ec443124d016e5bd88111282493202bc693093621b41f88c850a9900f60018f0d0222318475a4039800602a45df403785c614541ef88c9241900c602c8c1a805b233c856402b800604841fd801c803f000c1fd801e805332e4074401f80061b3c6dd801a802b2724001801f0242002c4e585b70732005446482e308fa00a401583db1fd621b40458b6316b62d8452c8d11189200f42e585cd029a1fc439084430f9e1f2489a8af514922af47fc82c9058e1662015c0030242053a014c00308fa232400585b7082231343e787f11646315448783db097602ac233401f9392000c4e5800b050216dc00a841111920b8c23e8bd91646315448783db1e2212ec2ad8eb705520cb40c8911c802b000c208801502ba129200ec00302c21afc0cd401b80061b3c7e3401580061044005815d0a4a156c00a89cb09622eac4e482810b6e0d0c6da821505c611f45ec85311eb6016c0328b231e1e09e462a86650a3a243a00ac00302ba2fb46da82dd06363c345994003803a0054016803100ba01cc0158029005a006c29a8002803700744568031003e04e41f480fd00ae0a2c702834b18ee0f4c89c4003805a007c0018039136d000e02b8399006e04e4001801b002a00741f48057051601b46a28d6f0a0203448aa4037802a01cc018805d005a007409c80030d3e465c3188037024a0cb2039c031005a007c09c801d07d203f402b828b00061a7c09a839703ae006c24a8089012a123c28c8da7140e217c51b90aa805300a40dd81b921ca14b421c822d0b5d00c605f802d805a00c409c801f00ae0a2c00e80fd017226fa02ec139003a0fa407e801500ae0a2c001869f091a433c25f4031805a007c02b87cf003a03f41458139073222b423d402d805a007c09c801d07d203f400a8057051613ec01884610a26017401481b9087201cc7028539140a11a461e878680e708b400a8029037206dc8958d0d0c9d017609c801d07d203f400a80570516000c34f848d097e02246b940318272007427984e7003e0fa402b828b00061a7c3488a7f048631dc5918f330c7608ec31b402d803a04e4001813500e6006a00fc01f00ae0a2c00e803101fa062c4db401f80ae0a2c001869f003a04e41f480310112005401680fd003e14540438d73091a00a40db81bb205a196c03e853703ba43a406b813300b901f68168803002a24fc8024029802a33246fd808d04bd007e0018031011200540168139003a0fa407e805705161a7c70c8097003e35cc6d3848d199200a200fc16f005a005470c8097027200741f4803100ae0a2c001869f0112146463b8aa7003203f42859031005231cc246801f01320a1200fcc771646281c5c680570516000c34f83990a7a1a7400f4029802a007409c84fb050a37ec014808c8063005425f802d027200741f480fd00ae0a2c001869f00fa191c01880bf1b4e153c85e806d155204ec8cb821f042e31243188745003e1c1a05fc01d0272028627d89b280630054016807d0fca00c425f81390006006c00e850b0cb60284019832d084a26da03ec031027200741f480fd00ae0a2c001869f0a2a02fc22083f901821f3457a80c31b4e42f403e90fa8187015c05f844107f203043e68af5006204e428a8087005a007400182af137e04e428a801d07d203f402b828b00061a7c1be88c91a86359c2328b63198e237c09e8e3a8183015c05f83f9088200c409c8515003a0fa407e828b00061a7c0608da70a9e42f403e8aa921f631248c58af4818300c409c8515010e00b400e805700060abc4df81390a2a00741f480570516000c34f837d046a23246a18b9d1af902fe01880570272145405f87c90182021c4df40c1827200741f480fd00ae0a2c001869f06fa175a05fc139003a0fa402b828b00061a7c3fb8c9b164608d43bc4031802a12fc09c8003003600b470c80bf00621e3404640bf82de00b400a87e50a6a06ca018c015005a12fc70c8cc902de04e4001801b00621f140d9850b010e02666fd808da1d245da043c139003a0fa402b828b00061a7c27d8c87020100c60b7802d002a386409c801d07d2015c14580030d3e14043fb806d1652465c10b88df205a1fd40808706805b007407e805705160e5c09c84f900061a7c1f481350036022428c8a07146e092c63b8aa703ae01cc6d38ead091e021c266885e803b04e401883ef0006022402b828b0d3e00740168145030a372c5b08dc7011a26da04ac057051604e41f7800301121a7c0a2818518ee2a9c04a8b23072e3ccc87183d8812b04e41f780570516123c825408d80ae0a2c001813907de022434f8145030a31dc591823b0c76281461e8ce518c634cc46b87cf0f0e11047b28adf0ca900b601689b3006200740168087002a00ac04a864700ae0234072825704be08ac11684a7141e10e44998d6b08be076c15a408d805a015c09c803107de000c044828b0d3e061c6e58b61031226da043c13907de000c044801500ae)) (q (ReplayFast.packedGroup 6 0x23241ea850b0a46359c5ac8b6316c22b6c4f68c490fe21f143e687c9002a049c04881130456035c78f849d03d5005605c84f102820d3c18f803f1ab20c0a008c145032e03040a0811302d60262004c01501de00241cc828d004e00a4008849b010e1f3c1cd85fd1b6e2c7c5948b2301d62e345148aab1a3227a4046854d0a16144c0ce808b040a081c0a681cd0c7a1c640518211089e06ac1c7846f13122be46c2804913321952051c009002a03bc008849b051a021c1cd85fd16522aac046854d0a160e643e78db701d628a40138029033a022c10281cd0c7a1c642898bd7164627a458f8b8d19de2ed406781be811b0024043839b01de005414685fd163a30f459189e9165228a43e78011093600a401384fd09ee04840ce808b040a081c0a681cd0342097c24e8c810dd60384376817d011a234c4088a170cba09a423a9106811b005427e812101de0024013801109360a34043839b0bfa2ca45148029033a022c10381a104be127437586ed040a073464080e109ee2c7461e87cf1a0a269423a872b2211021e00a80ef0022126c01480fb0012009c14683990262057c0e2869b011615bc58f8b2916462e345148a59155627a40a6805b09fa3ee46b28fbf11e62f5c2a6851319de29fc5b78a4718420a9c4ac83d71ae24aac187405b82420402008c02901de00240138015051a004402d87cf073617f45948b23163a2aac4f48c3d013e145446b8d9d0b5615347e6831916f6028c03680ab010e20fc04640878922021c4a083bf0e4e1712051c0a3002a03bc004805b07360a342fe8b2915560044014809f0a2a153424681ec814703bc00a800900b60e6c14685fd16522aac0088029013e14542a6849709222c7461e8b231a322c7c51b87cf0732039409081ad049e00fc0d18532813f027c68682a901ee484204fc0eb01f6070c05e8113068a03341e3405b805204c40b04011805203ec0778009004e0054146839909fa016c0908515032a067434381310ade1f3c46b8b1f16522c8c58e8a291a3230f40be8d9d0b56256c4bd8939002201b4089809d0456095c12e81a10e1e23c424e82070eea3fca008c12103da02e45f0813b02ba08b432a86530022095c2c4858d1096104c0d081570e0102362c589ae80b713f407d805b068a0d0c08986690981016e07d8186805300544e78008803f0f7c66a4009938e005400f851501de0f7c4648029074a16fc5b18b5716b629645558c3d1a22023424d854b09ee0024436808b12e6440c71f865d0fa2016c3a8814c8013005400f83df119200a42df8b6315561454077808d0936152c0048121027a028c0858093013e0614031416d82da0722051c4f70a2a23241ef85bf16c627b44188b57187a33941d282e3027605746638f6500220b2432e80a303f1023600a801f0a2a232401483df0b7e00245b189ed024203bc0468091022602740c2c22b04ae097438781c924ae05b621a84330a6e074a046c14f07be02e409d815d0b9e0aac6d84031827a02ac04a40298012048400f88c9002a0f7c28a80ef027e00a424d815f021601b40188693057a21b47f58d3516c62d5c5ad8a5913da30f46888e3f12e6197456083af030a171c3a583bf00b500c66a9815f027e1db4351806323ce47ac301859b06764a2c283402b827e178c085859b0cee47aa014c14f02da044c04a4009803e232400a83df05c6145407784fd069209fc60b8613006e2a8c553895912b625743438693074a209451b8b8d18aa2634485881f0012218c29389db005100260a780ab005e445c00481ad1006025a00fc9c7029603ac00f8031024200ac05c81fd011908064c589870166113467741fd802a03bc24d83f1118e38ac149838c83e735841668751221102360758113011a343415480f88007000c59941ef800609820f6c00308cd079e001883a83cb000c971402f800600ba0f0c0031c49075e0018ee483ab000c93f41d3800645420e8c003251d070e00186588373000c2ac41b580060f92047c003011d0476001811c8367000c47041ad80063c32077c00301dd06a600186ac833f000c920419d800645b20cdc0030ecd066600191bc832f000c14d4195800647ca0c9c00323a1064600191d6831f000c7be415b8006056a031c00300c5063600191ca8317000c6f24189800608e20c3c0031f350616001886e8307000c8c9418180062fc20bfc003064105ee00182c082f3000c7614177800632320b9c0031bb505c6001833682a7000c0a9416d80063c2a0b1c0031e5905860018f108127000c049415f8006057a0aec00318b505660018c2e8237000c08d4155800630a2090c0030241053e001840c8297000c1fd41458006105a048c003012102a600180a88157000c05541438006063a0a0c0031be104fe00186be827b000c367413980061af209ac0030da504ce00186d08263000c360412f80060632093c003032104960018d308247000c68d41178006330a08ac0031799044e0018c608223000c200410f8006106a085c003032d0406001819a81fb000c20440fb8006105207cc00317a903de0018a9e81e7000c20240eb80060572074c0031a2903860018c1a819b000c67040c380060a42060c003021d02fe001814a813f000c04f409b8006026a04ec003013902e600181948133000c0ce40978006066204ac003033d00c6001801f0d26) (ReplayFast.packedGroup 6 0xccc18140a5801222b40328399002a13ec5518b8d1316256471b801107c6388c2fb8aa918922a846318adb0002001401480a30a2a0234432886b17f202943f887471ccd0296435886517f22b543e6899702ae3f141aa80c50bf5028e09880fd02c606240608154811b00440328399002a00241f184fb00520014000803901821dcc0ba4029851a009c2d040159392001603283990002004400488ad07ce028c27d808d00d621b41e78b5916c62b6c5c68a5913da2aac71b898b2076257401488c9057a214428a8495020e33bc540801515ae001416385fb061a0e8c1af831e8053004403280a300120004046806b07ce22b41e784fb16b22e3471b8399131625744c68e230bee2d846248b6315562b6c00680f1014e152c0528513133601dc01487f113c2248c96740a78022019405180090002023403583e7115a0f3c5ac8b8d07322b6c7118495091e00a2052c01100ca028c0048001011a01ac43683e7115a0f3c27d8b59171a0e645b18aab14b22b6c71183130a960a54289802880d7057c09c815b08423864054818d0b3e076c10c806b0ed20eac93e408d801213ec1f38399051a009c24d808d1255028e008800907ce01941cc8001115a002c09581b510da0f3c0458b5916c62d6c5b08b8d14b234446248f270b9a1fc422187cd226a028c4b99109037a262a051c0650732002c095801100120f9c4568001036a0f3c5b08c490fe214940798159045a2eac2ad406580ca271a01acd5302be04fc0ad891707261a0c01a859b0baa47aa032cd5302be04fc00080650ee247ac12a817880cb00244e584fb0002004424d806508420af40ad40658022272c24d800909f60f9c6a9815f000204fc456803710da0f3c0458b6316b62aac688854b0a1603845d9847f0b0e1cfc2e5874523d500de6a9815f027e056c3b691eb0b361a0c23f83b1176500d6401813f021605042cf8579102a1652014c00909f600441f188ad1316263481d895b12ba2a0453c8ad516ca00340788064802b184418f861b1ab20eb45f94001802200242828349005200d41f18287002a00047174015805200d4143801100120f8c00a834901fa02945518b1f01ea00643fd87f70672062a01ac9c9002b00a40048505002222b41f38035050e00dc052801516b2029c4874035802200241f380290692002c09582810ff617d458f8fb7014900a601489c6803b04fc07e88eb003a026434080d5026d00a609f8349001214140828011115a0f9c0af8029006a101c4648421003e00dc30d810101322d645b1827f026e02a451b8e23171a2aac05b83ad0886147c7e08851248500d6014801100120f9c09f88ad006a02945ac83cf0ede115c05480a2814b0d240048505020a22b47118adb171a0dd418f8fc10b0225748a640a38bca178c3858ca4806b004400483e70692141408288ad04fe47ec8bf80151546144c4c84029802200241f383490a0a041445680291192359c30d8b591c462b6c5c68fbd0d6a0c7c7e0898d0bf61bec568802b95e215da014c15f027e1494079915302020264068813680230044014802b0d3611f4087815a80571a1c05186870d2602ac412802b222e0502014c0110d0e057c014869b08fa02ac08780988053057c00886870012354c05e8011014a057c34380290d2602ac0d9810b019a1dbc22b81d7097e00bc01a870b043e1d7410e859d039611740ee9274819b0024456810506920fac203851504fe38bc3098aa312b628dc7118b8d049e092c7eb8fbd015a26341088229105a07fa052c1d50d2626f2043c2a5148a296a008c0a5002204c405140118022273c04340c981fe0502052c087073200440148009050e029471783d100032a8c55480011892009c3fd40a5814a23ac09891ec814b021c0088287001200a41f580150a16023409184bf014a029e0048999133a16045f48fe2814b04542fa85550e8a056410f860b22c5023600483eb073222b401382f51332047a043c01100520024456813f1aa6029c043851507a20234064810f003e23245ac8b631c462b6c4f68aab014a152a064c143022a0244089809d04562ecc06b84810a6e07ac21a86e91e3502960a8848d07a2057c456810b03de03940a080ad0d6a0dd401f80ff0666124418c90d115ae0094052861a814f057c6a9813f0012029c05ec10f024a026409b80910156034406a8eb904e6037466b40a7869200240828011005222b41f580a70a2a007c4648b5916c6186c7118adb171a2aac2778fbd015a1ad418f8fc10a9610fc8e640a7827e00440148009022200740d98137014e034400a850b038d028e087808d811a0244089814102ca0402046c095013205ac0a04087827e044400e81b30122050200ac3490012041445683eb182e2a8c1b68aa6802300a400488ad001607540a28087002204fc09883990256057c13688c907aa359c5ac8b6316c22b6c5c689ed18920bb44c587f10f8a1f344cd8015024e0244089822b1766035c29181eb093a0972043c1d5001600a400488ad020a0d24043812b0502047c3fd862f12b2256c58f8a3715b62e34721824b049e15844c680c9034a17ec5688af1124d021e0a2800b001204fc0cb8d5302be026409b809101a203548a9827319ae148c49a4029801213ec28280110d0e002427d800b0a0a004409f812b073204c40a281b5115a057c25d826d0ab6)))) (q (q (q (ReplayFast.packedGroup 6 0x152c0618495091e2904540406581d61dc41f184fb0a16144c06d87af03761c5c703855d02aa032c172821901ca430a02bc005001222b400e83e3079e2d645c68adb1c4621b400088c70d1213ec0828349016a14bc2c085ef0c360dd42e8898d07862574221834100e2249a026c009115a00741f183cf16b634445b18aab14b22d645c6886d0002231c34484fb0936022c715854b0622440c79382990a26143c10081f32045008e4e3802300820d2408a81230282076c6f58d0d0231010600088c7001200741f585bf16b22e3400284fb115a262c4ae804101ca048a011c001118e002400e83eb0b7e2d6471180230f1a0d2401d8047024e4254089404781d6044427d88ad000613c40a080ad06ea0b74149832f0646015c1e040238002001434480eb118e002400e83eb0b7e2d6c6888b6315562d645c684fb115a262c81d895d004600ec02080e50006044c115812d0a1634342a582db087612440fd8a8114fe18447b881be808322b427d83eb0b7e2d645c6898d15b6388c34485ef0c3602b402883ad089a021a01dc11102a603040a0811302d20262011c009115a007427d8001118e0fac2df8b59171a262c4ae8b631556388c51b810504fe186c12780ad01c6008a002c009003a13ec000800507320e6c01d83e3005202a4075804101fa04cc04c403b800200141cd87cf0732002400e84fb115a04440558041026637d429e8b1f171a263448e803b0ee612fc72b895506561cf4023403b801222b400e84fb000a0e64000839b0f9e044402081331bea14f458f8b8d131625745948aab15b628dc055804d0a9a123418c832d065617845b7801b0282025c895803b18be011c2ef401b915a0e644c68105003613bc304404d803a05c404c4041800a273c00e4005827a019402080fd000a013405480eb013101361a48009020a00741f184fb115a09fc07a8aa3146e388c5c6824b049e0dd44c684d1018e1bfc86283410056296a020c01d001201941f1813d09f600041d288c70b7e2d645b18b57155630f43b6804d01520234020878d08923604052854b134a123c4ae867c814b0f8c27d85130a1e19f2020c001118e007400483e30b7e2d645c68adb1c4613ec456898b131a2574020408d8012007427d81050aca05c4895854b036e365a020c5f7074a2cc430d80510df60102026c76d00ca002400e84fb115a0f8c00088c70b7e2d6471185f716ae33945b18aab074a04f424d854b0a26143c046878d0892360433e86a108a21934329804d014727f405f408d803a002427d8001118e01941f185bf16c62aac24d854b0a1e144c0b88b5719ca29645ac8b8d1c460e9409e88ad2076262c4cd86a1011a028c072810b00da428c1888f270532352c1679022814722b42df8b59171a26341d2861b0df619f2046c8ad10c621a49368f512045019608880eb002100764e4800113961f3c1cc800b02560e6c3f88b2318aa007400483e705d100de1df82990b0500d6078833306e900764e4800113961f3c1cc800b02560e6c3f88b2318aa002445688c71ace09b200dc1051d96093a00ac2a5208615b2008c13d01560262002c13d0036063c08d912a80030044000800508fa1a6c0e240058002001434989c6800b272c00086870022002400281a91456057c6a98035003a00543b7818b0072245c1c9840b01aa396200ac5150692002408284fb07c622b424d827f0a962a8c51b8e23171a092c7e091ee800b00043438d53000a1e344128808800b057c008800913960f8c0008687000a00544648515084208cc0c5827f031d00560028d5302be004400489cb07c6000434388ad006e005422b806516b2242c45c86830b361bac385817680cb002408284fb00220f8c4568e2315b62e342fb837516623f042c0898d12ba45341b186fb0ada3eec2bb40158012041427d83e3115a09fc8fd917f15462a9c51b8e23171a264462a824b06ea2cc481d842f1216031c460926c800b354c0af8009139613ec00883e300021a1c4568905000a10840c5818f0202026413f91fb026e263c06880d50e321062002c0010d0e354c00888251012272c01b800502ee1c2c251400580120414434886309f60f8c456827f23f645fc5518a371c462e344c8824b06ea40ec21780c724d900060088009115a00040328399000a00541f184fb0052023405180a5092a123c08380b7005a2e344c580bd0e8e1d3488440bd802a00440528495091e00244568065073213ec0468001000a0f8c01480a3020e02dc0168b8d131625746778b6f15ae2a044c68e230bee2b6c28a80bd159634444f68b210fe244d44cb8443123e3f141aa85b90d1502f60a6805d0b9900b628a800909f60f8c4568a5314e22a8c5618b1f173638bc05e8b9514da03143a3874d0fda442401681af184e36e45b98b790c2229f41639062818b002445685f707321fc42e685cb0f9a1f2422185a30dce16e402689e0817b2c7c1cc8009115a38dc4c5895d19de2a0405e87470fda42a205ecb1f15861fc42e68443226902de00488ad10ca21ac180902313162e545368fa106e1029600a8001000a0044032839900120f8c27d8029014614540af808d026222b42a58aa31552388c56d8b8d189238dc4c58959014a02dc05387cd0e8e1fc205bc4fb115a0f8c2a58aa31c4617dc5528a5501ce03c484b40a780da01dc2b28375069e) (ReplayFast.packedGroup 6 0xc2a020c009115a007427d8023171a262c4ae800507a2388c01a80370062000400a86890a2a235c2a584950aea0b1c0a48cc7138d00de0188001002a1a24004801d000a0f4428a88d709f622b4215848f10a20b1415e8aa315422a9455381351c462b6c5c68c6314aa17dc01a898b131a20c46ae895912b6323c5f989e102762dac0678fef0616029c14c86e1124d00c600080150d1200740028009115a003c00480150046388c56d88ad003a13ec5c6898d131600c4081803712ba256400283d1006a0004344851511ae38bc2a5815114fe323c67f89c703f6359c7b88b5b1a2206fa018c009003a00141e884fb115a0de42268030806f0024456801d09f6008c5c6898d15b6388c00080150d120014215803101ca041400780338012007400283d10a2a13ec2a5848d092204543b880b080630024456801d09f600141e880010d120de42b0834f075a110c1528a4716d6249a011c001002a1a24011401580020054015c3a5138d005609e8009003a00141e8851509f622b400a80231c462b6c5c6898b131a2574015802501ca0414018854b091a126c34c80a9043e06dc0c04031801222b400e8005001f2a9c62a800e804b22b42fb851f1f3e0092015c009115a007427d801500462e344c6800507a2388c01a85f715b604f428a800111ae123c42882c515422a946318a55106235741d189d102762abc01280e506be042c0368308804b0d3c5fb8ff0802b04f4004801d000a0f4428a800111ae13ec45680ab004a00447118adb171a262c4c6895912ba00540728103021600c409d810f198e359c5b18b5713da2aac67285cf0a960d7c0a8830519de014c16988110caa247c3e99108802b0a3c00a40118156002400e800507a2145400088d709f622b45388aa316b2152c00f848d021e0044195813b1c210096055813d0012007400283d10a2a000446b84fb115a10ac0118e2315b62e344c6801501ca00c4085810f0276359c6638b6308ca42fa00ac379069e20b437d80250029008e004801d000a22b45ac800f803e271a002c009003a13ec00088ad000a1a2401183990f9e003c1f18033005603c401b80411c462e3471b898b131a25644ae80470a9612546778a7f0aea2dbc52e834106e20a6418089270dc21d348548d132389011e00488ad003a13ec011839900822e344c58037005600040028689001e0f8c01991a9050e03ac01487cf154e2aa462a8c4905d21fc407e87470e9a13c488488ff00b9010601b8033003a002400783e30002008c3e78399000a1a2427d88ad15462c7c5cd854b0fe205f424a87470e9a44244c58c27035e268c5c88b7713b63dfc56e83bf0d6100de004802b01e200cc00e800f07c6000401187cf0732001434484fb115a10ac217848f0a962a8c5508aa91c462e3461e8c491c6e26340be87f10e8e1d344e990a916ca2984493834125d900ae019801d0012003c1f1802307320004002868909f622b40158037171a2fec02340378012000400e80050046003c019802b0f9e0e6434488ad163e2e6c01b87f1092a1d1c3a68041221206bc243402b87c60e6434484fb115a10bc247854b1546388c56d8b8d00a218244c68a5b088600aa019c023073200040028689003a002427d800f07c603ac014850b0a2600cc02b80e500ba03a42b284db01f901760aa809b0456066c835827680af007428785130012003c1f1802307320004002868909f6011c58f80370a8617f2023c8ad1c462b6c28f920500a100de00488ad001e00741f1800500021a2427d8023073200dc3e78a53163e1fc43a3874d0082182418f83ad0b7a16ec23b83108083008c002874d0e8e0074004800f07c60e6427d88ad15c22b745368b910a3e44244c5403380460e6400080050d12007400484fb001e0f8c3e788ad020a0a1c8bf853d13222c7a007c00100461f3c1cc80050d12002400e84fb115a04440238115001e12fc075812309e23c94195832d028232cc16f829300660a1c303819f1d3214f40e681df163e2ca458e8901146e388c56d8b8d15562554127824b06ee17442d386090ac215343a282110dfe1e5c5bf8af908d21cb2007c047022a04440118399003a142c0b881e50082026425f8f25065a00cc00780d30425011e00080230f9e0e6400286890012007427d88ad051a009c29e811f163e2ca4591895d15b62e3455589e9131a011c2a68151063212445408b6f00ae03c430880730b1a06fc2e2882100b9011e00488ad003a13ec00280010d12008c1468399004e047c4ac895b0f9e14f458f8b231a322ca45148adb1c4628dc4ae81110a16144c4cc806500e212342a081510d42011c53f811314ba08ac0dc83411966078c1b8407181d6044403884f100da044c325822b204d01c601383990d1222b4304862f0ac20eb422183c30a06028c03a84ac80cb0e6434488ad020a390c127824b0ac2140c0d28d7a80af0e64304856100b9013607583c7078209c42428e4e8047271c00e800900460f8c00080050d1213ec45688c7079e2d645b18b57155630f4026805700e21e34224842300ca0b6c2a580c3092a123c51f8a7b13aa25743e989a480cb03ac3b8850b0a1e019406d87151266381c80481550432076c1328193001d01c6011800500ae013400488ad003a0f8c1e78b6315562d645c68001118e1a2427d898b131a257448e806505b6)) (q (ReplayFast.packedGroup 6 0x6ec8168172801b002c01d802b01de0f8c0218005000226fc01e800d16c62aac02282871c3201040bf8cc8808b03bc2a8854f091a13e470c8cc90081003601d8005000200ac285816f2062010414380ef020a13e41cb850f00160f8c021869b06fa21b401e8b591c462b6c2e487c9001901060cc8e191bf643a4018402b800a010c01d800b0002126c013802b0a2a41cc4df402b8002010401589be808305bc002803b051a009c005849b00861a6c000814b137e010483980ed02421fe43fd80b90f8a1e3469a80e104be016439a404380460114021803b001600ac210818a808b002c01d804307c604e40028001137e05bc1be847d005602a40228565072e13e414380470a9e2a8c5538a371c4631541258b3106ea456427f80c709a249b2023c001000a26fc005803b00860f8c0158045050e0df40b78139015215948bf839708fa144c2878a8114fe011c2f885c9133a44d4378861a808f002c43481770cf6157430d402b800a11f41be800b00760f8c24d8027051a004c27f8617121e4944015899d0c65010e09c80050076002c00080ef137e126c013828d07e2057c0208121031e042c0a580630a2a08ac495878d03050106002847d001600ec1f8828d004e126c1cb87fb005224ac59184e909ea144c62a8a7f09fe06c201ec37d079d00ee00089c2806308647038154802b0da42b2806d0625002e00089bf002a002c00089c3000a00ec01e8115097e00c201ec7cf07be14541d28001004e0a346f68f6305ee125c2488b29163a0df45558c3d0a9e367426485d280771f3c1ef8515074a23240008397050e1fdc8d48c9b0aaa2c8c58e84e901de315461e83190b0a17ac91f8d9c806f051c19f40338bd64c0200fc1a70085002e00a88c90002270423e801f0016045407784bf07be0df44878b5916c628dc555802f00630664873402f81de002c08284f9050e0e5c112401f8002270423e80151192007c1be83d5121e004c4e1401f82be0054000814f1386007c09080b90122044c04e822b0306095c6fd87bb02d9007e00089c1002a11f41ef8585051a145401388c9072e16443fd892b09d213d45918b1d09220c6453f8c55187a2e240e785eb003e259c7b88391134220fc915402d850217d200ac001002a26fa011c001137d00560028111000211f4044801501d6270c1f5803b00460ba426d8013015603a40cc814100aa41ea011c0890002270c1f58015000a11f4088815b0046004c17e83eb08fa004c8ac837d121e0a34013886110ce00ac084899d102244d4319844106321fec2738c7080270a345b18b6115563124009402b851a009c1f5837d08fa1fe484e8b29117619ec55588111db240e4422402381d6044408a80e9033205040648deb03b2124a00ac089000a000400a88c70f9e270c1f5801d850e155200ac005072e0224082837d08fa044400089c3050e13e400a8745004e062c08a84bf043e06841278a3915ba31541a785bb05f9005627c828707d60e5c082837d08fa1fec2c88b1f0a26143c51b8e2315b6013c1bc400f807a164a004c42d23b1001e07c8112800b2704000c009115a000400e84fb000a235c28a83d1000e0e643e7839b235230fc146828712ba003c00a88510a9612540088a7f016e041c0168e230bee00d4647858d029248744184015801e002400e84fb115a001428a80070732000446b87cf187e256c1cd83d115462a845548e23171a318c61e8c490bee00d44c688310b561fc4647871f0de62bd2008c0a9091a1dcc10f821d036e076c0ae8141021602e42108132801f001c00e800107360e640028515001213ec1e891a9051a235c4568115001e007c0878015097e0cac196854b05860a4c5518aa11c46318c00840158002001c1cd8005001222b400e800f003e0e6428a84fb07a246a4087828d022a235c3e78c3f12ba12340a88cff02520cb42328b9b17420a4c71189ed002302b41d4813b09e1003e004801d000a0f4428a84fb16c642fc003801d00020e6c1cc80050a2a002427d83d123520a343e788d716ae30f40944007800200ac004801d000a22b4011800f002200541a48009003a00141e885150002235c27d88ad1c5e152c24d89c71b8e2d645b180c31c4627b451f85f7006a20c400340238012007400288ad001e04f400880150692002400e800507a2145427d854b138e123424d8699084202a40c7805f01290046004801d000a000445680110d12003c00080110d12005421183490892002400e800507a2145446b84fb115a38bc2a581510046271c6b38b5916b63444017844b08a242dc018811519fe1dc4261836680631a240fb81fb0b8a17344338af8805f388c0a88689115a059c76d8cef14fe33fc0598f7103ee440a011c01d001213ec00283d10a2a152c00a8349006612441c18140802300040158009003a0014456800f0046004471180ab027a00543c68009003a00141e885150002235c27d88ad0a96271c24681511ace2d8c5ab89ed187a07bc67780b30fa6269c49c876d1dbe255440487111dc1008e002801d001222b400780ab002a0d24004801d000a0f4428a84fb0a9600cc2468491005e1db40a0806704390056004801d000a0f4428a800111ae13ec4568015006200dc0118e23171a17dc01a898b131a25644ae804115422a945538c6314aa20c42ba89e11a96054449080cf1baa) (ReplayFast.packedGroup 6 0x312431c810d0d2100260038003002600541e8839b051a009c1be88cb121e2d8c5b08aab18922f6c628854f0c72124469b4007800226dc00a80070f961f1c1cd8003051a009c46583df00160e5c00487fb09fa13a427a8b1f16522c8c51489ed1556315448785eb12220e44007922b108600642a8851100c2438c50c801f15ed0066248853b14fe0e8c1d48a5d006d005e055814f03a20cac0348594801f00544878391122217ac1cb80270c5600cc4308af716d6055c0d389250e01002e00a814f0242058426d80ab017239c40ae4009802a0f7c1468027072e16443fd850d0a222c7c5948a371556154c24b8319008202ea003c001136e00540008027051a000c46583df213a0b8c4d940038002005414680270a6a03ac08880210f8a000c1cb800711f2003c00983c7020a13e423e837d07d60cbc79f87fa800f005401087c500060e5c146802707361f1c3e58007020a13e43fd8b1f146e2b6c5c68e4315ee2db400d89bf07d60022001c001022203ac29a8277045608b40014009802a0df41cd8027072e041401686410c5d001e00c8001002a001c29a80eb0222002c0e1809f0046002401087cb0f8e0e6c1468027072e1fec5948b2314522aac68c89e90a9a005c00a839b004e136c04b806d040a23cc2368d8515ea163402481bf0d563dc2003c48d000d00860008015022203ac29a828d004e00843f288f91f060f1c197800f0076004c02184f90282079a021c01508fa0df41f58f3f0ff100ee000811101d614d407281e680430004075853500420284011c1110012001c5f0802303860d0c60940218002005401d839b051a009c01087f916522aac5ed89b680430054000811101d614d404f80090016010c26d801781560cb4010801717c1010e000853501d604440e1809702260d141e0831b000d00ee000848d00760284003403b80020054246839b051a009c00387f91646315400982fd008600ec4d9404380020054146839b004e1fe45918c5516522aac58f8e23022203ac29a837d07d6136c84e854f117207a480681050321001e0888009000e0cb2020c1a70dcd00ee00a83eb06fa11f41cc84fb0ff62c7c5918b8d18aa26342c7890f103e0b9a015c0011375008e0908009029e47845f0401d92d22e0c4a78430803300240038080802b00044dc4013800226da006c113025e378a005c00111de4412004c00105560ab4154912b11ea1ce2002c00102be1074031810a8007000407585350226000c0a0812105ba40341e088ef06ad0006000800d003200044df800b0076001400687cf0736004c021802301de0ba45b18b611556312401584db10da00242108df5250a01142a74009801600ac436800d000a136c00987cf0736010c01d802301de0ba45ab8c3d134a34145b08c4916b634446728b63155629645ac8adb1c4600741be800101d600542468495091e041c022804b0012134c1b883750526159402e8d0d125a427a004ccef17122dec004804080970e6c2c487470b950116005803b091e0034002839b0a8a1a447b1823b0c76399a00ac00b005621b4006800509b6004c3e7839b008600ec01180ef05d22d5c61e89a51a0a33945b18aab14b22d6456d837d0002152c00a84f309ce01146778b8916f60024326858900810116002800b007600343e7839b0026010c01180ef06fa0ba45ac8adb0b4e00ac4368b57187a34146728b6315562964239893b127a0c442438077010611044ea841316e60102015c013001a00143e7839b0086002c01d802301de0ba45ab8c3d134a34146728b6315562d6456d8001003a06641be80a90ee62d2410e815d091a283c2a584c3045a13cc1388529084213c42d3802b19de2e24004864d063e1c9c2208ade80570014005803b001a1f3c1cd80130086008c077837d05d22d6456d8001003a06643b980a91692057410e8a0f045a09c4294842109e2169c2618b63155612342a58b57187a269468289ed14b211cc49d83a3066a0d744b3830b170621a457940238936009c1468de68027003400080130033231c4df4013808600ec2878513001a00141cd87cf00160114009802300560e5c14384f9020a1fdc58f8b29146e2aac12780190aa632e424a807a805700ec0b8850b000a0034000819900ba09c4751804a8047004c022803b0a1e144c28a800d000a1f3c005802b0045004e0228043007605c4285800d000a0e6c3e78001137e0ba400980a90ee600740cc8271009722cc10e404580760034002839b0f9e002c00080ef004e0a343fc804501da26fa022c00b0076010c00280ef001a1f3c1cd828d004e1fe45948aab231a2c8c62a85150296144c0b88001137e13fc30b806f1d0a048403180b8808700ec005800116950106326858b1282123c239854b06160c441b480ae80570fc41d2886d12222d6c6888b5719ca2d8c52c849b1c56022c03e8311052e0a6414a910308ee29fc329864d149e012c2c582d8801b000401d8005005600341438044801b0034005803b005603bc1f1800500861a6c000815f008e38bc5518aa9146e388c62480410fee1fec3e287cd0f921d143a689e713a628bc508804f0332401406b8a0f02aa4722027c105049e092c6ee836f06620ccc11440418f1a0e5c0cc8040808f03bc27c8045833201146fd8040808b057c874817f0fc205ec10e4041a1d2023c018814104a2))) (q (q (ReplayFast.packedGroup 6 0x2475c4045801200044734043800612fa020c00100121f9201fc421005500ee001821e806f002409c403380060452018c74d002900be3a38014805b12540154029802a0a1c015402787a200aa012c3eb0055008e1cc80148043153c015401f8d36005200ec4fb0055006e00180090056005434d800f0fe200140af80ef00220f441be8421007a21b45ac8b5b1c462e3468880350bee0bb44c6801b0dc21c842e5806d00ee13c45f98b6d0aed0016015801500060004004869b01de045425f801306fa005c1438105000a1fdc3a287470e9a087c47281a10efe093c6d6831e802f000c00b401b80560054000800906fa1a6c1e888e50fae110c5888b151572006c5ac8e2315b62e3401a83552472262a00dc01500561a6c1e885eb1ee20bf2002c015000200143fd4011801200040158015000603bc0b7801100361d1429a87e504ee004c110837d07d6007400c8287020a092c3fb8a390e362b7462a831f069e00f43bf83468033000400480030fca006200ec0090002000c69181db02de1f9429a8277022a12fc0919163043d006e01580150002002400180110ff61fc414387c5003314d420e81550045004600a847d002500360158001115a0f442ab892323e100260008009136d002e00180ee8013002400d80030056005400587730152006400480ef07d60df41cd8021001a13ec00f88cb084200444878b5916c62d5c7118adb171a2aac672898d10a2152c286802509e204ec01387c70f960072013c01500060e6c3f886530caa1bcc216871d1fa9007e00180010ee602a429a80eb004618c40dd821903b609940a08256801b000c0cc801f001a086200ec0150056000c000801101520e6c27d898b131a21442a5850d004a13c40ae81b7003a00541cd83bb066a0d542ae8b4680470004001853501d60b92010c015000600ac000800b0ee602a400c800901de0fac1be839b163e2ca45918b8d155631544878f931196037c54d853501d618c4376801f232e13ec2468a0f1a8e152c261851a80170024005801b802a000c1cc878d033243a4018801f0019002e00a802b000603bc1f58019007a2d846248b5b1a222d6456d886d09b600241be800b0e8e006c210811701ca050401f8516803700ac000800301de0fac00c803d16c231241be886d16b22b6c5ad8d1100161d14004853501d618c400f801b0f8a09dc172822b02a9007e00181bb0dd206646fd803080370054015800301de0fac00c803d16c23124075837d10da2d6456d8b5b1a22002c3a6874716ae33945c68e2309b60e6c27d898b131a17dc00d88c3117a121c078856500da007c216896306aa0efc06f926d16d609141b8401f802a1d343a3839b15ea055c3d3401b802a00ac00180ef09f617dc3a6874707361a8400f842d082601dc00d401f802a0e6c2d9835480370054015800301de13ec3a6874707362bd457b8c8f16da16342bb80d90c99002e00a839b238a1fc43e387cb0016145c07883028033000c0048017822a12fc620400d800600040db90e502ba4ad2005c0150736170c31f83548013000c015801501de0fac1be839b072e0a1c0828009001601e400682fd0b922d6432081f0801b00ac0018001002a03bc1cd8287020a0fac004800b00f2232c45e837d238e26cc00a800100560414143917f09f20e5c1cd85f915464b742a9848f060233bc2669270801700ac00a8003020a13e4143839707d60df4436803d0b9217c45ac87c70f961d3451b8e230dce093c1bc8a171bb900260158001002a000c0778105050e0fac1cd8115097e002c29a81110012136c3b98079043e087430588b921f22b9c3b0871303be450a005c02b0006005407783eb06fa0e6c465890f16b22d8c51b8aab005d0026001811501d6044404c4003800226ec00a80010006001623e89b68007000c00c80148007000400280a1002a000c00283e30051001600a800100120484009807f002a000c1f8847d0016002424d828d004e005c49581390a160012005c00d001613ec007400d802a003400cc399001d003600a8001001a0e6c004800309360a340138019033a24ac3fd850b1646315400d88cb0b7e26ca00dc121000603ac0a580b900c6024c1a2822b0099006600a839b0026005e00a828d0006009c07687fa801b000c1f880128017004c00a839b051a000c01383f104062a9c5548c551892070430b86390c422c32004c001063a00541cb8013002a11f400a800307e200a2001c0030055001e00a800102be1f94343869b08fa320c0558393021e025c6c980848007000400480a10002001c00980090006057c3f2800b001a02ac09c810b028203042cf847e801b000c0048013001a003e00089b2801b005423e83d1051a009c1cc87fb16522c8c5558c5517b63144229800c80170054082839707a20a34013847d06fa00b42c887fb072a3cfa004c015000e000c0a7801300160e5c00484e909ea047400a847d07be0a3401387fb164631542f5800d044624aa006c01508fa0f7c2f58491063207d453f400b8002053c0af87e50242016c05c800d1bc214b2004c0150006001c0a7801307be11f40af828d004e0e5c2c887fb0a1a14445948b23155631542a985eb091a125c18c8a7f039e3dc40558139065a025c15580170359001e00a8003051a009c1cd800707a20024009837d1196243c5b18b611556) (ReplayFast.packedGroup 3 0xe005801d0005000600580010066010c0098007002e00141be8029020a00dc4c981d7007615740d08e2d069d0006020800b000200dc4c9804b007200fc022804f01aa0122000c00f0016009c009803d16c62aac026837d16b2388c01a85f714b22e3456d886d001200c4017898b131a000400d801513a600344f08b65058e01dc73f401b8062007c005895f0f0a258c1aa85bd077e425c0168ac680031e0400040098036004a003c009000d000e01580030012011a029c02b0006002403540398006002401c405180120782027c009000605d2026c8510055005685480148003002400088e48097000c004818a8093)) (q (ReplayFast.packedGroup 1 0x144c9803900a60304027400380022c7c5948aab0006010451b800b0052041412580210442142c02840058016009c00b803d0025000600180010021) (ReplayFast.packedGroup 0 0x3c011800b000200640098025000500060008b2318aa002c0138003002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700467 : (runProg 6 (evenMask 217) (s700467,get4 s700467 0) p700467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  intro in116 in118 in109 in94 in80 in60 in128 in15
  have h116 : ¬f 116 := by
    have t : ¬((∃ i,(z i).2.val=51 ∧ (z i).1≠(z 0).1)) := fun t => in116.mp t
    simpa [f] using t
  have h118 : ¬f 118 := by
    have t : ¬((∃ i,(z i).2.val=53 ∧ (z i).1≠(z 0).1)) := fun t => in118.mp t
    simpa [f] using t
  have h109 : ¬f 109 := by
    have t : ¬((∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1)) := fun t => in109.mp t
    simpa [f] using t
  have h94 : ¬f 94 := by
    have t : ¬((∃ i,(z i).2.val=29 ∧ (z i).1≠(z 0).1)) := fun t => in94.mp t
    simpa [f] using t
  have h80 : ¬f 80 := by
    have t : ¬((∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1)) := fun t => in80.mp t
    simpa [f] using t
  have h60 : ¬f 60 := by
    have t : ¬((∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1)) := fun t => in60.mp t
    simpa [f] using t
  have h128 : f 128 := by
    have t : ((∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1)) := in128.mpr trivial
    simpa [f] using t
  have h15 : ¬f 15 := by
    have t : ¬((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)) := fun t => in15.mp t
    simpa [f] using t
  let f := assign z
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u64 := (R u128 Z3264 128)
  have u9 := Z3894
  have u73 := Z3895
  have u79 := (R Z3898 u15 15)
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u124 := (R Z3914 u60 60)
  have good : Claims4 f s700467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z2469 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z587,Z3388,Z587,Z587⟩,Z1233,Z1907⟩,⟨⟨Z156,(R u49 Z2694 49),Z156,Z156⟩,⟨Z790,Z3560,Z790,Z790⟩,(R u89 Z1379 89),Z2027⟩,⟨⟨Z265,Z2838,Z265,Z265⟩,⟨Z1004,Z3726,Z1004,Z1004⟩,Z1518,Z2143⟩,⟨⟨Z376,Z3168,Z376,Z376⟩,⟨Z1133,Z3868,Z1133,Z1133⟩,Z1757,(R u41 Z2288 41)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u49 Z2525 49),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z618,Z3432,Z618,Z618⟩,Z1249,Z1950⟩,⟨⟨Z181,Z2743,Z181,Z181⟩,⟨Z901,Z3614,Z901,Z901⟩,Z1425,Z2044⟩,⟨⟨Z287,Z2964,Z287,Z287⟩,⟨Z1032,Z3760,Z1032,Z1032⟩,Z1584,(R u41 Z2181 41)⟩,⟨⟨Z459,(R Z3233 u64 64),Z459,Z459⟩,⟨Z1169,Z3886,Z1169,Z1169⟩,Z1799,Z2344⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2578 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z690,Z3473,Z690,Z690⟩,(R u25 Z1291 25),Z1991⟩,⟨⟨(R u1 Z205 1),Z2792,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z934 u81 81),Z3651,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1441,Z2066⟩,⟨⟨Z306,(R (R Z3023 u57 57) u60 60),Z306,Z306⟩,⟨(R Z1068 u17 17),Z3797,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1611,(R u105 Z2212 105)⟩,⟨⟨Z501,(R u128 (R u124 Z3302 124) 128),Z501,Z501⟩,Z1195,Z1838,(R Z2378 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2634,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z761 79),Z3525,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1341,Z2009⟩,⟨⟨(R u65 Z239 65),Z2818,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z970,Z3679,Z970,Z970⟩,(R u89 Z1491 89),(R u41 Z2085 41)⟩,⟨⟨Z336,Z3114,Z336,Z336⟩,⟨Z1102,Z3831,Z1102,Z1102⟩,Z1724,Z2258⟩,⟨⟨Z547,Z3327,Z547,Z547⟩,Z1211,(R Z1868 u116 116),(R u79 Z2426 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2483 u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z593,Z3394,Z593,Z593⟩,Z1237,(R (R Z1923 u97 97) u109 109)⟩,⟨⟨Z160,Z2705,Z160,Z160⟩,⟨Z794,Z3582,Z794,Z794⟩,(R u89 Z1383 89),Z2031⟩,⟨⟨Z270,(R Z2861 u64 64),Z270,Z270⟩,⟨Z1010,Z3735,Z1010,Z1010⟩,Z1525,(R u105 Z2147 105)⟩,⟨⟨Z382,(R Z3181 u64 64),Z382,Z382⟩,⟨(R (R Z1145 u94 94) u118 118),Z3872,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1770,(R u41 Z2295 41)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2529 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z644 u9 9) u15 15),Z3439,(R (R Z644 u9 9) u15 15),(R (R Z644 u9 9) u15 15)⟩,Z1253,Z1957⟩,⟨⟨Z185,Z2747,Z185,Z185⟩,⟨Z920,Z3618,Z920,Z920⟩,(R u124 Z1429 124),Z2048⟩,⟨⟨Z291,(R u124 Z2983 124),Z291,Z291⟩,⟨(R Z1039 u116 116),Z3764,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u79 Z1593 79),(R u41 Z2185 41)⟩,⟨⟨Z473,(R u128 Z3240 128),Z473,Z473⟩,⟨Z1173,Z3901,Z1173,Z1173⟩,Z1809,Z2349⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2588 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z694,Z3495,Z694,Z694⟩,(R u25 Z1295 25),Z1995⟩,⟨⟨(R u1 Z212 1),Z2796,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z943,Z3658,Z943,Z943⟩,(R u25 Z1454 25),Z2071⟩,⟨⟨Z319,(R u124 Z3035 124),Z319,Z319⟩,⟨Z1076,Z3806,Z1076,Z1076⟩,Z1627,Z2230⟩,⟨⟨(R Z509 u73 73),(R u128 (R u124 Z3308 124) 128),(R Z509 u73 73),(R Z509 u73 73)⟩,Z1199,Z1842,Z2385⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z766 79),Z3531,(R u79 Z766 79),(R u79 Z766 79)⟩,(R u25 Z1345 25),Z2014⟩,⟨⟨Z250,Z2822,Z250,Z250⟩,⟨Z981,Z3686,Z981,Z981⟩,Z1503,(R u105 Z2101 105)⟩,⟨⟨(R u79 Z343 79),(R Z3131 u57 57),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1112,Z3845,Z1112,Z1112⟩,Z1728,Z2264⟩,⟨⟨(R u79 Z557 79),Z3335,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1215,Z1873,Z2435⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z35,Z35⟩,⟨Z605,Z3412,Z605,Z605⟩,Z1241,Z1933⟩,⟨⟨Z173,(R u113 Z2724 113),Z173,Z173⟩,⟨(R Z799 u15 15),Z3591,(R Z799 u15 15),(R Z799 u15 15)⟩,Z1400,Z2035⟩,⟨⟨Z276,(R Z2865 u64 64),Z276,Z276⟩,⟨Z1014,Z3752,Z1014,Z1014⟩,Z1558,(R u105 Z2151 105)⟩,⟨⟨Z392,(R (R Z3209 u94 94) u118 118),Z392,Z392⟩,⟨Z1160,Z3877,Z1160,Z1160⟩,Z1774,Z2332⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2548,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z658 79),Z3446,(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R Z1971 u118 118)⟩,⟨⟨Z189,Z2751,Z189,Z189⟩,⟨Z924,Z3635,Z924,Z924⟩,(R u124 Z1433 124),Z2057⟩,⟨⟨Z295,(R u124 Z2987 124),Z295,Z295⟩,⟨Z1044,Z3771,Z1044,Z1044⟩,Z1597,(R u105 Z2198 105)⟩,⟨⟨Z478,Z3263,Z478,Z478⟩,⟨Z1183,Z3907,Z1183,Z1183⟩,Z1818,Z2369⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2600,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z702,Z3505,Z702,Z702⟩,Z1314,Z2000⟩,⟨⟨(R u65 Z225 65),Z2803,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z953,Z3665,Z953,Z953⟩,(R u25 Z1464 25),Z2075⟩,⟨⟨(R u79 Z328 79),(R u128 (R u124 Z3091 124) 128),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1083,Z3821,Z1083,Z1083⟩,(R Z1631 u64 64),Z2238⟩,⟨⟨Z521,Z3317,Z521,Z521⟩,Z1203,Z1848,Z2396⟩⟩,⟨⟨⟨Z147,(R Z2652 u60 60),Z147,Z147⟩,⟨(R (R u79 Z771 79) u80 80),Z3538,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,(R u25 Z1355 25),Z2018⟩,⟨⟨Z257,Z2829,Z257,Z257⟩,⟨(R Z988 u81 81),Z3699,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1510,(R u41 Z2119 41)⟩,⟨⟨Z349,(R (R Z3154 u109 109) u121 121),Z349,Z349⟩,⟨Z1117,Z3850,Z1117,Z1117⟩,Z1749,(R u124 Z2268 124)⟩,⟨⟨Z579,Z3341,Z579,Z579⟩,Z1219,Z1881,(R Z2456 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z613 u80 80),Z3424,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1245,Z1946⟩,⟨⟨Z177,Z2736,Z177,Z177⟩,⟨Z896,Z3608,Z896,Z896⟩,Z1408,Z2040⟩,⟨⟨Z283,(R u128 Z2886 128),Z283,Z283⟩,⟨Z1021,Z3756,Z1021,Z1021⟩,Z1571,Z2170⟩,⟨⟨Z402,Z3226,Z402,Z402⟩,⟨Z1165,Z3881,Z1165,Z1165⟩,(R Z1791 u33 33),Z2340⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2574 u116 116) u118 118),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z680,Z3455,Z680,Z680⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1975 u118 118)⟩,⟨⟨(R u1 Z195 1),Z2787,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z928,Z3642,Z928,Z928⟩,Z1437,Z2061⟩,⟨⟨Z299,Z2999,Z299,Z299⟩,⟨Z1051,Z3778,Z1051,Z1051⟩,Z1606,(R u105 Z2208 105)⟩,⟨⟨Z497,(R u128 (R u124 Z3296 124) 128),Z497,Z497⟩,⟨Z1189,Z3911,Z1189,Z1189⟩,Z1827,Z2373⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u113 Z2615 113),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z719 u80 80),Z3515,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u89 Z1322 89),Z2004⟩,⟨⟨(R u65 Z232 65),Z2813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z962 u17 17),Z3671,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u89 Z1484 89),Z2079⟩,⟨⟨Z332,Z3107,Z332,Z332⟩,⟨(R Z1094 u81 81),Z3827,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R u128 Z1650 128),Z2254⟩,⟨⟨(R (R Z538 u9 9) u15 15),Z3323,(R (R Z538 u9 9) u15 15),(R (R Z538 u9 9) u15 15)⟩,Z1207,Z1862,Z2413⟩⟩,⟨⟨⟨Z152,(R u49 Z2687 49),Z152,Z152⟩,⟨(R (R u79 Z775 79) u80 80),Z3553,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,(R u89 Z1369 89),Z2022⟩,⟨⟨Z261,Z2833,Z261,Z261⟩,⟨Z997,Z3706,Z997,Z997⟩,Z1514,(R u41 Z2124 41)⟩,⟨⟨Z356,Z3164,Z356,Z356⟩,⟨Z1121,Z3856,Z1121,Z1121⟩,Z1753,(R u41 Z2281 41)⟩,⟨⟨Z583,Z3380,Z583,Z583⟩,Z1229,(R Z1896 u33 33),(R Z2460 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z2473 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z588,Z3390,Z588,Z588⟩,Z1234,Z1913⟩,⟨⟨Z157,(R u49 Z2698 49),Z157,Z157⟩,⟨Z791,Z3561,Z791,Z791⟩,(R u89 Z1380 89),Z2028⟩,⟨⟨Z266,Z2840,Z266,Z266⟩,⟨Z1005,Z3729,Z1005,Z1005⟩,Z1519,(R u105 Z2144 105)⟩,⟨⟨Z377,Z3178,Z377,Z377⟩,⟨(R Z1142 u94 94),Z3869,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R Z1762 u97 97),(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u49 Z2526 49),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z627,Z3433,Z627,Z627⟩,Z1250,Z1951⟩,⟨⟨Z182,Z2744,Z182,Z182⟩,⟨Z902,Z3615,Z902,Z902⟩,Z1426,Z2045⟩,⟨⟨Z288,Z2965,Z288,Z288⟩,⟨Z1036,Z3761,Z1036,Z1036⟩,(R u79 Z1585 79),(R u41 Z2182 41)⟩,⟨⟨Z470,(R Z3234 u64 64),Z470,Z470⟩,⟨Z1170,Z3893,Z1170,Z1170⟩,Z1800,Z2345⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2579 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z691,Z3488,Z691,Z691⟩,(R u25 Z1292 25),Z1992⟩,⟨⟨(R u1 Z206 1),Z2793,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z936,Z3653,Z936,Z936⟩,Z1447,Z2067⟩,⟨⟨Z307,(R u124 Z3032 124),Z307,Z307⟩,⟨Z1070,Z3799,Z1070,Z1070⟩,Z1612,Z2221⟩,⟨⟨Z503,(R u128 (R u124 Z3303 124) 128),Z503,Z503⟩,Z1196,Z1839,(R Z2380 u109 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2635,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u79 Z762 79),Z3527,(R u79 Z762 79),(R u79 Z762 79)⟩,(R u25 Z1342 25),Z2010⟩,⟨⟨Z244,Z2819,Z244,Z244⟩,⟨Z971,Z3680,Z971,Z971⟩,(R u89 Z1492 89),(R u41 Z2086 41)⟩,⟨⟨(R u79 Z340 79),Z3115,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1104,Z3832,Z1104,Z1104⟩,Z1725,(R u124 Z2259 124)⟩,⟨⟨Z548,Z3328,Z548,Z548⟩,Z1212,(R Z1869 u116 116),(R u79 Z2427 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2490 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z594,Z3395,Z594,Z594⟩,Z1238,Z1924⟩,⟨⟨Z161,(R u113 Z2718 113),Z161,Z161⟩,⟨Z795,Z3585,Z795,Z795⟩,Z1392,Z2032⟩,⟨⟨Z272,(R Z2862 u64 64),Z272,Z272⟩,⟨Z1011,Z3742,Z1011,Z1011⟩,Z1553,(R u105 Z2148 105)⟩,⟨⟨Z385,(R Z3182 u64 64),Z385,Z385⟩,⟨(R (R Z1146 u94 94) u118 118),Z3873,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1771,Z2300⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 Z2530 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z646 79),Z3441,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u25 Z1256 25),Z1959⟩,⟨⟨Z186,Z2748,Z186,Z186⟩,⟨Z921,Z3619,Z921,Z921⟩,(R u124 Z1430 124),Z2049⟩,⟨⟨Z292,(R u124 Z2984 124),Z292,Z292⟩,⟨(R Z1040 u116 116),Z3765,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1594,(R u41 Z2186 41)⟩,⟨⟨Z475,(R u128 Z3243 128),Z475,Z475⟩,⟨Z1179,Z3902,Z1179,Z1179⟩,Z1810,Z2354⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u49 Z2589 49),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z695,Z3496,Z695,Z695⟩,(R u25 Z1296 25),Z1997⟩,⟨⟨(R u1 Z213 1),Z2797,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z944,Z3660,Z944,Z944⟩,(R u25 Z1458 25),Z2072⟩,⟨⟨(R Z321 u15 15),(R Z3051 u121 121),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1077,Z3813,Z1077,Z1077⟩,(R Z1628 u64 64),Z2232⟩,⟨⟨(R Z510 u73 73),(R u128 (R u124 Z3309 124) 128),(R Z510 u73 73),(R Z510 u73 73)⟩,Z1200,Z1843,Z2387⟩⟩,⟨⟨⟨Z139,Z2644,Z139,Z139⟩,⟨(R u79 Z767 79),Z3533,(R u79 Z767 79),(R u79 Z767 79)⟩,(R u25 Z1352 25),Z2015⟩,⟨⟨Z251,Z2823,Z251,Z251⟩,⟨(R Z983 u81 81),Z3688,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1504,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨(R u79 Z344 79),Z3140,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1114,Z3847,Z1114,Z1114⟩,Z1731,(R u124 Z2265 124)⟩,⟨⟨(R Z562 u73 73),Z3337,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1216,Z1874,Z2436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u113 Z2506 113),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z606,Z3417,Z606,Z606⟩,Z1242,Z1942⟩,⟨⟨Z174,(R u113 Z2725 113),Z174,Z174⟩,⟨Z883,Z3598,Z883,Z883⟩,Z1402,Z2036⟩,⟨⟨Z277,(R Z2866 u64 64),Z277,Z277⟩,⟨Z1015,Z3753,Z1015,Z1015⟩,Z1560,(R u105 Z2152 105)⟩,⟨⟨Z398,Z3211,Z398,Z398⟩,⟨Z1162,Z3878,Z1162,Z1162⟩,Z1782,Z2333⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2556 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3447,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u89 Z1272 89),Z1972⟩,⟨⟨Z190,Z2752,Z190,Z190⟩,⟨Z925,Z3637,Z925,Z925⟩,Z1434,Z2058⟩,⟨⟨Z296,(R u124 Z2988 124),Z296,Z296⟩,⟨Z1045,Z3773,Z1045,Z1045⟩,(R u79 Z1598 79),(R u105 Z2199 105)⟩,⟨⟨(R Z483 u9 9),(R u128 (R u124 Z3291 124) 128),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1185,Z3908,Z1185,Z1185⟩,Z1820,Z2370⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2612 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z704,Z3509,Z704,Z704⟩,(R u89 Z1316 89),Z2001⟩,⟨⟨(R u65 Z226 65),Z2804,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z955,Z3666,Z955,Z955⟩,(R u25 Z1465 25),Z2076⟩,⟨⟨Z329,(R u128 (R u124 Z3097 124) 128),Z329,Z329⟩,⟨Z1084,Z3823,Z1084,Z1084⟩,(R Z1632 u64 64),Z2241⟩,⟨⟨Z522,Z3318,Z522,Z522⟩,Z1204,Z1851,Z2399⟩⟩,⟨⟨⟨Z148,Z2681,Z148,Z148⟩,⟨(R (R u79 Z772 79) u80 80),Z3540,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,(R u25 Z1356 25),Z2019⟩,⟨⟨Z258,Z2830,Z258,Z258⟩,⟨Z989,Z3701,Z989,Z989⟩,Z1511,(R u41 Z2120 41)⟩,⟨⟨Z353,(R (R Z3156 u109 109) u121 121),Z353,Z353⟩,⟨Z1118,Z3852,Z1118,Z1118⟩,Z1750,(R u124 Z2269 124)⟩,⟨⟨Z580,Z3351,Z580,Z580⟩,Z1220,Z1885,Z2457⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2522,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z614 u80 80),Z3427,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1246,Z1947⟩,⟨⟨Z178,Z2737,Z178,Z178⟩,⟨Z898,Z3610,Z898,Z898⟩,Z1411,Z2041⟩,⟨⟨Z284,(R (R Z2889 u116 116) u118 118),Z284,Z284⟩,⟨Z1023,Z3757,Z1023,Z1023⟩,(R Z1579 u15 15),(R u41 Z2171 41)⟩,⟨⟨(R Z403 u80 80),Z3227,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1166,Z3882,Z1166,Z1166⟩,Z1796,Z2341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z681,Z3456,Z681,Z681⟩,Z1288,(R Z1976 u118 118)⟩,⟨⟨(R u1 Z199 1),Z2789,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z930 u81 81),Z3644,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u124 Z1438 124),Z2062⟩,⟨⟨Z300,Z3017,Z300,Z300⟩,⟨Z1052,Z3787,Z1052,Z1052⟩,Z1607,(R u105 Z2209 105)⟩,⟨⟨Z498,(R u128 (R u124 Z3297 124) 128),Z498,Z498⟩,⟨Z1190,Z3915,Z1190,Z1190⟩,Z1832,Z2374⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u113 Z2616 113),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z3521,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u89 Z1323 89),Z2005⟩,⟨⟨(R u65 Z233 65),Z2815,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z967,Z3672,Z967,Z967⟩,(R u89 Z1485 89),Z2080⟩,⟨⟨Z333,Z3108,Z333,Z333⟩,⟨Z1095,Z3828,Z1095,Z1095⟩,(R (R Z1653 u80 80) u94 94),(R u124 Z2255 124)⟩,⟨⟨(R u79 Z543 79),Z3324,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1208,(R Z1865 u116 116),(R u79 Z2415 79)⟩⟩,⟨⟨⟨Z153,(R u49 Z2688 49),Z153,Z153⟩,⟨(R u79 Z776 79),Z3555,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u89 Z1370 89),Z2024⟩,⟨⟨Z262,Z2834,Z262,Z262⟩,⟨Z998,Z3708,Z998,Z998⟩,Z1515,(R u41 Z2125 41)⟩,⟨⟨Z359,Z3165,Z359,Z359⟩,⟨Z1122,Z3857,Z1122,Z1122⟩,Z1754,(R u41 Z2282 41)⟩,⟨⟨Z584,Z3384,Z584,Z584⟩,Z1230,(R Z1897 u33 33),(R Z2461 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z2475 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z590,Z3392,Z590,Z590⟩,Z1235,(R (R Z1918 u97 97) u109 109)⟩,⟨⟨Z158,(R u49 Z2699 49),Z158,Z158⟩,⟨Z792,Z3564,Z792,Z792⟩,(R u89 Z1381 89),Z2029⟩,⟨⟨Z267,Z2846,Z267,Z267⟩,⟨Z1006,Z3732,Z1006,Z1006⟩,Z1520,(R u105 Z2145 105)⟩,⟨⟨Z378,(R Z3179 u64 64),Z378,Z378⟩,⟨(R (R Z1143 u94 94) u118 118),Z3870,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,(R Z1763 u97 97),(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u49 Z2527 49),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z628,Z3434,Z628,Z628⟩,Z1251,Z1954⟩,⟨⟨Z183,Z2745,Z183,Z183⟩,⟨(R Z907 u17 17),Z3616,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u124 Z1427 124),Z2046⟩,⟨⟨Z289,(R (R Z2968 u57 57) u60 60),Z289,Z289⟩,⟨(R Z1037 u116 116),Z3762,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u79 Z1587 79),(R u41 Z2183 41)⟩,⟨⟨Z471,(R Z3235 u64 64),Z471,Z471⟩,⟨Z1171,Z3896,Z1171,Z1171⟩,Z1801,Z2346⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2586 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z692,Z3491,Z692,Z692⟩,(R u25 Z1293 25),Z1993⟩,⟨⟨(R u1 Z207 1),Z2794,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z941,Z3654,Z941,Z941⟩,(R u25 Z1448 25),Z2068⟩,⟨⟨Z310,(R u124 Z3033 124),Z310,Z310⟩,⟨Z1071,Z3800,Z1071,Z1071⟩,Z1618,Z2223⟩,⟨⟨Z504,(R u128 Z3305 128),Z504,Z504⟩,Z1197,Z1840,Z2382⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2638,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z763 79),Z3528,(R u79 Z763 79),(R u79 Z763 79)⟩,(R u25 Z1343 25),Z2011⟩,⟨⟨Z247,Z2820,Z247,Z247⟩,⟨Z979,Z3682,Z979,Z979⟩,(R Z1497 u94 94),(R u41 Z2090 41)⟩,⟨⟨(R u79 Z341 79),Z3119,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1105,Z3842,Z1105,Z1105⟩,Z1726,(R u124 Z2261 124)⟩,⟨⟨(R u79 Z555 79),Z3333,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1213,(R Z1870 u116 116),(R u79 Z2428 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2491 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z595,Z3397,Z595,Z595⟩,Z1239,Z1931⟩,⟨⟨Z165,(R u113 Z2719 113),Z165,Z165⟩,⟨Z796,Z3586,Z796,Z796⟩,Z1394,Z2033⟩,⟨⟨Z273,Z2863,Z273,Z273⟩,⟨Z1012,Z3745,Z1012,Z1012⟩,Z1555,(R u105 Z2149 105)⟩,⟨⟨Z386,(R Z3184 u64 64),Z386,Z386⟩,⟨(R (R Z1147 u94 94) u118 118),Z3874,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1772,Z2329⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2531 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z647 79),Z3443,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u25 Z1257 25),Z1963⟩,⟨⟨Z187,Z2749,Z187,Z187⟩,⟨Z922,Z3620,Z922,Z922⟩,Z1431,Z2050⟩,⟨⟨Z293,(R u124 Z2985 124),Z293,Z293⟩,⟨(R Z1041 u116 116),Z3767,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u79 Z1595 79),Z2195⟩,⟨⟨Z476,(R u128 Z3245 128),Z476,Z476⟩,⟨Z1180,Z3903,Z1180,Z1180⟩,(R Z1815 u97 97),Z2366⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2590 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z696,Z3500,Z696,Z696⟩,(R u25 Z1297 25),Z1998⟩,⟨⟨Z218,Z2801,Z218,Z218⟩,⟨Z945,Z3661,Z945,Z945⟩,(R u25 Z1459 25),Z2073⟩,⟨⟨(R Z322 u15 15),(R u128 (R u124 Z3085 124) 128),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1078,Z3816,Z1078,Z1078⟩,(R Z1629 u64 64),Z2234⟩,⟨⟨Z512,(R u128 Z3310 128),Z512,Z512⟩,Z1201,Z1844,Z2388⟩⟩,⟨⟨⟨Z141,Z2647,Z141,Z141⟩,⟨(R u79 Z768 79),Z3534,(R u79 Z768 79),(R u79 Z768 79)⟩,(R u25 Z1353 25),Z2016⟩,⟨⟨Z255,Z2827,Z255,Z255⟩,⟨(R Z985 u81 81),Z3689,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1508,Z2117⟩,⟨⟨Z345,Z3146,Z345,Z345⟩,⟨Z1115,Z3848,Z1115,Z1115⟩,(R Z1736 u33 33),(R u124 Z2266 124)⟩,⟨⟨Z565,Z3339,Z565,Z565⟩,Z1217,Z1875,Z2442⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u113 Z2507 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z607,Z3418,Z607,Z607⟩,Z1243,Z1944⟩,⟨⟨Z175,(R u113 Z2726 113),Z175,Z175⟩,⟨Z894,Z3602,Z894,Z894⟩,Z1405,Z2038⟩,⟨⟨Z281,(R u128 Z2874 128),Z281,Z281⟩,⟨Z1017,Z3754,Z1017,Z1017⟩,Z1562,(R u105 Z2153 105)⟩,⟨⟨(R Z400 u80 80),Z3224,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1163,Z3879,Z1163,Z1163⟩,Z1784,Z2337⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2557 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z671,Z3449,Z671,Z671⟩,(R u89 Z1273 89),(R Z1973 u118 118)⟩,⟨⟨Z191,Z2754,Z191,Z191⟩,⟨Z926,Z3639,Z926,Z926⟩,(R u124 Z1435 124),Z2059⟩,⟨⟨Z297,Z2991,Z297,Z297⟩,⟨Z1046,Z3774,Z1046,Z1046⟩,(R u79 Z1599 79),(R u105 Z2200 105)⟩,⟨⟨(R Z484 u9 9),(R u128 Z3294 128),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1186,Z3909,Z1186,Z1186⟩,Z1822,Z2371⟩⟩,⟨⟨⟨Z113,(R u113 Z2613 113),Z113,Z113⟩,⟨Z706,Z3510,Z706,Z706⟩,(R u89 Z1317 89),Z2002⟩,⟨⟨(R u65 Z227 65),Z2805,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z957 u17 17),Z3668,(R Z957 u17 17),(R Z957 u17 17)⟩,(R u25 Z1466 25),Z2077⟩,⟨⟨Z330,(R u124 (R Z3102 u116 116) 124),Z330,Z330⟩,⟨(R Z1090 u81 81),Z3824,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R u128 Z1639 128),(R Z2246 u60 60)⟩,⟨⟨(R (R Z533 u9 9) u15 15),Z3319,(R (R Z533 u9 9) u15 15),(R (R Z533 u9 9) u15 15)⟩,Z1205,Z1853,(R Z2404 u15 15)⟩⟩,⟨⟨⟨Z150,(R u49 Z2682 49),Z150,Z150⟩,⟨(R (R u79 Z773 79) u80 80),Z3542,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,(R u25 Z1357 25),Z2020⟩,⟨⟨Z259,Z2831,Z259,Z259⟩,⟨Z991,Z3703,Z991,Z991⟩,Z1512,(R u41 Z2121 41)⟩,⟨⟨Z354,(R (R Z3157 u109 109) u121 121),Z354,Z354⟩,⟨Z1119,Z3854,Z1119,Z1119⟩,Z1751,Z2271⟩,⟨⟨Z581,Z3368,Z581,Z581⟩,Z1221,Z1886,(R Z2458 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2523 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z616 u80 80),Z3428,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1247,Z1948⟩,⟨⟨Z179,Z2738,Z179,Z179⟩,⟨Z899,Z3611,Z899,Z899⟩,(R Z1417 u60 60),Z2042⟩,⟨⟨Z285,Z2946,Z285,Z285⟩,⟨Z1027,Z3758,Z1027,Z1027⟩,Z1581,(R u41 Z2172 41)⟩,⟨⟨(R Z404 u80 80),Z3231,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1167,Z3884,Z1167,Z1167⟩,Z1797,Z2342⟩⟩,⟨⟨⟨Z87,(R u49 Z2576 49),Z87,Z87⟩,⟨Z688,Z3458,Z688,Z688⟩,(R u25 Z1289 25),Z1977⟩,⟨⟨(R u1 Z200 1),Z2790,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z932 u81 81),Z3647,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u124 Z1439 124),Z2063⟩,⟨⟨Z303,Z3018,Z303,Z303⟩,⟨Z1056,Z3793,Z1056,Z1056⟩,Z1608,(R u105 Z2210 105)⟩,⟨⟨Z499,(R u128 Z3300 128),Z499,Z499⟩,⟨Z1192,Z3916,Z1192,Z1192⟩,Z1833,Z2375⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2617 113),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z3522,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u89 Z1324 89),Z2007⟩,⟨⟨(R u65 Z237 65),Z2816,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z968,Z3675,Z968,Z968⟩,(R u89 Z1486 89),Z2081⟩,⟨⟨(R u79 Z334 79),Z3109,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1100,Z3829,Z1100,Z1100⟩,Z1712,Z2256⟩,⟨⟨(R u79 Z544 79),Z3325,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1209,Z1866,(R u79 Z2417 79)⟩⟩,⟨⟨⟨Z154,(R u49 Z2692 49),Z154,Z154⟩,⟨Z788,Z3557,Z788,Z788⟩,(R u89 Z1371 89),Z2025⟩,⟨⟨Z263,Z2835,Z263,Z263⟩,⟨Z999,Z3716,Z999,Z999⟩,Z1516,(R u41 Z2126 41)⟩,⟨⟨Z374,Z3166,Z374,Z374⟩,⟨Z1124,Z3861,Z1124,Z1124⟩,Z1755,(R u41 Z2283 41)⟩,⟨⟨Z585,Z3385,Z585,Z585⟩,Z1231,Z1900,Z2463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u128 Z2478 128),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z591,Z3393,Z591,Z591⟩,Z1236,(R (R Z1922 u97 97) u109 109)⟩,⟨⟨Z159,(R u49 Z2700 49),Z159,Z159⟩,⟨Z793,Z3581,Z793,Z793⟩,(R u89 Z1382 89),Z2030⟩,⟨⟨Z269,Z2853,Z269,Z269⟩,⟨Z1009,Z3733,Z1009,Z1009⟩,Z1521,(R u105 Z2146 105)⟩,⟨⟨Z379,(R Z3180 u64 64),Z379,Z379⟩,⟨(R Z1144 u118 118),Z3871,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1765,(R u41 Z2294 41)⟩⟩,⟨⟨⟨Z61,(R u49 Z2528 49),Z61,Z61⟩,⟨(R (R Z639 u9 9) u15 15),Z3436,(R (R Z639 u9 9) u15 15),(R (R Z639 u9 9) u15 15)⟩,Z1252,Z1955⟩,⟨⟨Z184,Z2746,Z184,Z184⟩,⟨(R Z908 u17 17),Z3617,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1428,Z2047⟩,⟨⟨Z290,(R (R Z2970 u57 57) u60 60),Z290,Z290⟩,⟨(R Z1038 u116 116),Z3763,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u79 Z1589 79),(R u41 Z2184 41)⟩,⟨⟨Z472,(R Z3236 u64 64),Z472,Z472⟩,⟨Z1172,Z3897,Z1172,Z1172⟩,Z1808,Z2348⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2587 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z693,Z3493,Z693,Z693⟩,(R u25 Z1294 25),Z1994⟩,⟨⟨(R u1 Z211 1),Z2795,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z942,Z3656,Z942,Z942⟩,(R u25 Z1452 25),Z2069⟩,⟨⟨Z316,(R u124 Z3034 124),Z316,Z316⟩,⟨Z1072,Z3803,Z1072,Z1072⟩,Z1623,Z2228⟩,⟨⟨Z505,(R u128 (R u124 Z3307 124) 128),Z505,Z505⟩,Z1198,Z1841,Z2384⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2640,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z764 79),Z3530,(R u79 Z764 79),(R u79 Z764 79)⟩,(R u25 Z1344 25),Z2012⟩,⟨⟨Z249,Z2821,Z249,Z249⟩,⟨Z980,Z3684,Z980,Z980⟩,Z1502,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z342,(R Z3130 u57 57),Z342,Z342⟩,⟨Z1107,Z3843,Z1107,Z1107⟩,Z1727,(R u124 Z2263 124)⟩,⟨⟨(R u79 Z556 79),Z3334,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1214,Z1871,(R Z2429 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2495 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z599,Z3399,Z599,Z599⟩,Z1240,Z1932⟩,⟨⟨Z172,(R u113 Z2720 113),Z172,Z172⟩,⟨Z797,Z3587,Z797,Z797⟩,Z1399,Z2034⟩,⟨⟨Z275,(R Z2864 u64 64),Z275,Z275⟩,⟨Z1013,Z3749,Z1013,Z1013⟩,Z1557,(R u105 Z2150 105)⟩,⟨⟨Z391,(R u128 Z3185 128),Z391,Z391⟩,⟨Z1148,Z3875,Z1148,Z1148⟩,Z1773,Z2331⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2532 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z652,Z3445,Z652,Z652⟩,(R u25 Z1261 25),Z1968⟩,⟨⟨Z188,Z2750,Z188,Z188⟩,⟨Z923,Z3632,Z923,Z923⟩,Z1432,Z2055⟩,⟨⟨Z294,(R u124 Z2986 124),Z294,Z294⟩,⟨Z1042,Z3769,Z1042,Z1042⟩,(R u79 Z1596 79),(R u105 Z2197 105)⟩,⟨⟨Z477,(R u128 Z3246 128),Z477,Z477⟩,⟨Z1181,Z3904,Z1181,Z1181⟩,(R Z1817 u97 97),Z2368⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2591 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z697,Z3503,Z697,Z697⟩,(R u25 Z1298 25),Z1999⟩,⟨⟨(R u65 Z221 65),Z2802,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z946,Z3663,Z946,Z946⟩,(R u25 Z1460 25),Z2074⟩,⟨⟨(R Z326 u15 15),(R u128 (R u124 Z3090 124) 128),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1082,Z3820,Z1082,Z1082⟩,(R Z1630 u64 64),Z2236⟩,⟨⟨Z520,(R u128 Z3314 128),Z520,Z520⟩,Z1202,Z1845,Z2390⟩⟩,⟨⟨⟨Z146,(R Z2649 u60 60),Z146,Z146⟩,⟨(R u79 Z769 79),Z3536,(R u79 Z769 79),(R u79 Z769 79)⟩,(R u25 Z1354 25),Z2017⟩,⟨⟨Z256,Z2828,Z256,Z256⟩,⟨(R Z986 u81 81),Z3697,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1509,(R u41 Z2118 41)⟩,⟨⟨(R u79 Z346 79),(R (R Z3152 u109 109) u121 121),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1116,Z3849,Z1116,Z1116⟩,(R Z1737 u33 33),Z2267⟩,⟨⟨Z568,Z3340,Z568,Z568⟩,Z1218,Z1879,Z2448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u113 Z2511 113),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z612 u80 80),Z3420,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1244,Z1945⟩,⟨⟨Z176,(R Z2731 u118 118),Z176,Z176⟩,⟨Z895,Z3603,Z895,Z895⟩,Z1406,Z2039⟩,⟨⟨Z282,(R u128 Z2875 128),Z282,Z282⟩,⟨Z1018,Z3755,Z1018,Z1018⟩,Z1568,Z2169⟩,⟨⟨(R Z401 u80 80),Z3225,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1164,Z3880,Z1164,Z1164⟩,(R Z1789 u33 33),Z2339⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2558 113),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z676,Z3452,Z676,Z676⟩,(R u89 Z1277 89),(R Z1974 u118 118)⟩,⟨⟨Z194,Z2759,Z194,Z194⟩,⟨Z927,Z3641,Z927,Z927⟩,(R u124 Z1436 124),Z2060⟩,⟨⟨Z298,(R Z2997 u121 121),Z298,Z298⟩,⟨Z1050,Z3776,Z1050,Z1050⟩,Z1601,(R u105 Z2207 105)⟩,⟨⟨Z496,(R u128 (R u124 Z3295 124) 128),Z496,Z496⟩,⟨Z1187,Z3910,Z1187,Z1187⟩,Z1826,Z2372⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2614 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z3514,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u89 Z1318 89),Z2003⟩,⟨⟨(R u65 Z231 65),Z2807,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z960 u17 17),Z3670,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1471,Z2078⟩,⟨⟨(R u79 Z331 79),Z3105,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1093 u81 81),Z3826,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u128 Z1641 128),(R Z2247 u60 60)⟩,⟨⟨(R (R Z535 u9 9) u15 15),Z3321,(R (R Z535 u9 9) u15 15),(R (R Z535 u9 9) u15 15)⟩,Z1206,Z1859,(R Z2408 u15 15)⟩⟩,⟨⟨⟨Z151,(R u49 Z2686 49),Z151,Z151⟩,⟨(R (R u79 Z774 79) u80 80),Z3543,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,(R u89 Z1368 89),Z2021⟩,⟨⟨Z260,Z2832,Z260,Z260⟩,⟨Z992,Z3704,Z992,Z992⟩,Z1513,(R u41 Z2122 41)⟩,⟨⟨Z355,Z3158,Z355,Z355⟩,⟨Z1120,Z3855,Z1120,Z1120⟩,Z1752,(R u41 Z2277 41)⟩,⟨⟨Z582,Z3372,Z582,Z582⟩,Z1228,(R Z1894 u33 33),(R Z2459 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u49 Z2524 49),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z617 u80 80),Z3430,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1248,Z1949⟩,⟨⟨Z180,Z2742,Z180,Z180⟩,⟨Z900,Z3613,Z900,Z900⟩,(R Z1418 u60 60),Z2043⟩,⟨⟨Z286,Z2963,Z286,Z286⟩,⟨Z1029,Z3759,Z1029,Z1029⟩,(R u79 Z1582 79),(R u41 Z2173 41)⟩,⟨⟨(R Z405 u80 80),(R Z3232 u64 64),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1168,Z3885,Z1168,Z1168⟩,Z1798,Z2343⟩⟩,⟨⟨⟨Z88,(R u49 Z2577 49),Z88,Z88⟩,⟨Z689,Z3470,Z689,Z689⟩,(R u25 Z1290 25),Z1988⟩,⟨⟨(R u1 Z201 1),Z2791,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z933 u81 81),Z3649,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u124 Z1440 124),Z2065⟩,⟨⟨Z304,(R (R Z3021 u57 57) u60 60),Z304,Z304⟩,⟨(R Z1067 u17 17),Z3794,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1609,(R u105 Z2211 105)⟩,⟨⟨Z500,(R u128 (R u124 Z3301 124) 128),Z500,Z500⟩,Z1193,Z1834,(R Z2376 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2626 u116 116),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z723 u80 80) u94 94),Z3524,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R Z1340 u94 94),Z2008⟩,⟨⟨(R u65 Z238 65),Z2817,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z969,Z3677,Z969,Z969⟩,(R u89 Z1490 89),Z2082⟩,⟨⟨(R u79 Z335 79),Z3113,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1101,Z3830,Z1101,Z1101⟩,Z1723,(R u124 Z2257 124)⟩,⟨⟨(R u79 Z545 79),Z3326,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1210,(R Z1867 u116 116),(R u79 Z2418 79)⟩⟩,⟨⟨⟨Z155,(R u49 Z2693 49),Z155,Z155⟩,⟨Z789,Z3559,Z789,Z789⟩,(R u89 Z1378 89),Z2026⟩,⟨⟨Z264,Z2837,Z264,Z264⟩,⟨Z1003,Z3725,Z1003,Z1003⟩,Z1517,(R u41 Z2127 41)⟩,⟨⟨Z375,Z3167,Z375,Z375⟩,⟨Z1127,Z3866,Z1127,Z1127⟩,Z1756,(R u41 Z2287 41)⟩,⟨⟨Z586,Z3386,Z586,Z586⟩,Z1232,Z1901,(R u128 Z2464 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700467 ok700467)
