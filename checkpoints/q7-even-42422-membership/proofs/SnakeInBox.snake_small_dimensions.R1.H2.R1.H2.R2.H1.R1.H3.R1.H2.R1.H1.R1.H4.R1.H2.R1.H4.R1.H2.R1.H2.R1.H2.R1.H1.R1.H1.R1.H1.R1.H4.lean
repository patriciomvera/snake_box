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
private def s700467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7449944167) (lf 57349) (lf 57349)) (node (lf 84628054252200188107210760) (lf 3326235) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106114751733905) (lf 121510062301381)) (node (node (lf 22541666164741) (lf 62129856897103) (lf 22541666164741) (lf 22541666164741)) (node (lf 6509830161) (lf 3473729) (lf 6509830161) (lf 6509830161)) (lf 11511025036863824265240) (lf 132505178595533)) (node (node (lf 42333143932933) (lf 17114783959) (lf 42333143932933) (lf 42333143932933)) (node (lf 57728185999369) (lf 3178857) (lf 57728185999369) (lf 57728185999369)) (lf 8523341883) (lf 14967038103)) (node (node (lf 82209907429036952849055752) (lf 2072801) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 25841409253391) (lf 1835104) (lf 25841409253391) (lf 25841409253391)) (lf 118211393151111) (lf 139103053717661))) (node (node (node (lf 2483200005) (lf 62129454243913) (lf 2483200005) (lf 2483200005)) (node (lf 10404369013426366930954) (lf 3211559) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 3825639461) (lf 100949364644900102929432590)) (node (node (lf 110510650499205) (lf 132507192058063) (lf 110510650499205) (lf 110510650499205)) (node (lf 29139809902597) (lf 3260747) (lf 29139809902597) (lf 29139809902597)) (lf 7084382990303170461848) (lf 8265082710607389065360)) (node (node (lf 112709673787525) (lf 68727732002907) (lf 112709673787525) (lf 112709673787525)) (node (lf 828755251310133384) (lf 3408241) (lf 828755251310133384) (lf 828755251310133384)) (lf 1581121) (lf 14564384969)) (node (node (lf 15944596496389) (lf 3293443) (lf 15944596496389) (lf 15944596496389)) (lf 131404458746027) (lf 99135164195684672269221896) (lf 8523604059))) (node (node (node (lf 1006706695) (lf 8255266891) (lf 1006706695) (lf 1006706695)) (node (lf 85837127663781805736280084) (lf 3522861) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1098979476296204436) (lf 131406606491847)) (node (node (lf 1812062219) (lf 62129856913457) (lf 1812062219) (lf 1812062219)) (node (lf 1368103) (lf 3277139) (lf 1368103) (lf 1368103)) (lf 16845856923) (lf 7852499029)) (node (node (lf 25839664226311) (lf 68727732019261) (lf 25839664226311) (lf 25839664226311)) (node (lf 129205167038635) (lf 3277175) (lf 129205167038635) (lf 129205167038635)) (lf 42336097181701) (lf 8255168603)) (node (node (lf 117110136283269) (lf 3490059) (lf 117110136283269) (lf 117110136283269)) (lf 62125695688745) (lf 1663051) (lf 12986944728738600517664))) (node (node (node (lf 11208351879) (lf 59930564993069) (lf 11208351879) (lf 11208351879)) (node (lf 6375858199) (lf 3359031) (lf 6375858199) (lf 6375858199)) (lf 16577405111) (lf 62127843434569)) (node (node (lf 13624500363) (lf 1675407238955302964) (lf 13624500363) (lf 13624500363)) (node (lf 127005875364007) (lf 3293535) (lf 127005875364007) (lf 127005875364007)) (lf 68723570810909) (lf 6376071255)) (node (node (lf 113809185431687) (lf 14093884496544902529086) (lf 113809185431687) (lf 113809185431687)) (node (lf 90671650296583557193433100) (lf 3359103) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1026937276696404100) (lf 68725987057741)) (node (node (lf 1253401) (lf 3293461) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 1679437) (lf 7315726437)))) (node (node (node (node (lf 1106053) (lf 7986864231) (lf 1106053) (lf 1106053)) (node (lf 828746454143238280) (lf 3522845) (lf 828746454143238280) (lf 828746454143238280)) (lf 8855301943827497320616) (lf 990906280989769868)) (node (node (lf 40133852274697) (lf 62129856700463) (lf 40133852274697) (lf 40133852274697)) (node (lf 53328528777241) (lf 3178821) (lf 53328528777241) (lf 53328528777241)) (lf 12416639145) (lf 114912858284177)) (node (node (lf 81000833945388945089052676) (lf 16577650871) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 89464347826477860678582280) (lf 3359083) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8523341871) (lf 9076798002144061472918)) (node (node (lf 114908697059465) (lf 1974465) (lf 114908697059465) (lf 114908697059465)) (lf 91276186993368266130636814) (lf 1646665) (lf 1826911))) (node (node (node (lf 9463472261) (lf 62129454227497) (lf 9463472261) (lf 9463472261)) (node (lf 12483518602) (lf 3424553) (lf 12483518602) (lf 12483518602)) (lf 4094074901) (lf 131405666967755)) (node (node (lf 92919001391241) (lf 140203773485263) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528357404677) (lf 3391821) (lf 55528357404677) (lf 55528357404677)) (lf 4094124059) (lf 712789)) (node (node (lf 95118293049477) (lf 67627146502203) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438747504683) (lf 3506545) (lf 32438747504683) (lf 32438747504683)) (lf 35738222010401) (lf 14564368585)) (node (node (lf 46730922074117) (lf 3391749) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715651750) (lf 99135754527527676485861384) (lf 8523604047))) (node (node (node (lf 1543626759) (lf 16846282987) (lf 1543626759) (lf 1543626759)) (node (lf 86321998758028) (lf 3506479) (lf 86321998758028) (lf 86321998758028)) (lf 3825655831) (lf 8781650092566125297862)) (node (node (lf 5033385995) (lf 13577312605488510992432) (lf 5033385995) (lf 5033385995)) (node (lf 30239321546759) (lf 3424597) (lf 30239321546759) (lf 30239321546759)) (lf 68723839311931) (lf 102762974726248130400518164)) (node (node (lf 43433863553039) (lf 14020088513050675347516) (lf 43433863553039) (lf 43433863553039)) (node (lf 1053937981860438154) (lf 3187075) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 11953940565911115726917) (lf 8255135771)) (node (node (lf 1677910023) (lf 3211535) (lf 1677910023) (lf 1677910023)) (lf 35737416605737) (lf 58829979623499) (lf 15101321437))) (node (node (node (lf 13356032135) (lf 68727060930637) (lf 13356032135) (lf 13356032135)) (node (lf 10551960982613844508694) (lf 3277113) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 16577388711) (lf 53331750395977)) (node (node (lf 24740152582155) (lf 16980549813) (lf 24740152582155) (lf 24740152582155)) (node (lf 1384489) (lf 3440993) (lf 1384489) (lf 1384489)) (lf 1564735) (lf 6376054855)) (node (node (lf 927820697673220230) (lf 115457101795695841518534718) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 90673421238057828838834188) (lf 3506559) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 56630151028807) (lf 51132995575837)) (node (node (lf 31337759301641) (lf 3277079) (lf 31337759301641) (lf 31337759301641)) (lf 106114751783081) (lf 59928551710733) (lf 7852630117)))) (node (node (node (node (lf 1089541) (lf 7986798631) (lf 1089541) (lf 1089541)) (node (lf 972878684850667656) (lf 3473695) (lf 972878684850667656) (lf 972878684850667656)) (lf 483383) (lf 44535523106831)) (node (node (lf 84122371432583) (lf 69826438291535) (lf 84122371432583) (lf 84122371432583)) (node (lf 35736342700049) (lf 3162439) (lf 35736342700049) (lf 35736342700049)) (lf 12953526453) (lf 132505178579145)) (node (node (lf 86321394720907) (lf 2007257) (lf 86321394720907) (lf 86321394720907)) (node (lf 92919941079177) (lf 3244397) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117047) (lf 48934106505241)) (node (node (lf 114910844559497) (lf 3162371) (lf 114910844559497) (lf 114910844559497)) (lf 91277957943850287122137102) (lf 48933166964745) (lf 53332690001999))) (node (node (node (lf 10000375941) (lf 1925227) (lf 10000375941) (lf 10000375941)) (node (lf 51129237069845) (lf 3195179) (lf 51129237069845) (lf 51129237069845)) (lf 7852171285) (lf 114912858267791)) (node (node (lf 6198790635083801870468) (lf 140203773452463) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119098552453) (lf 3359055) (lf 95119098552453) (lf 95119098552453)) (lf 3959775259) (lf 1761493)) (node (node (lf 6346382602072256233604) (lf 140204578791611) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994736881380318609451) (lf 3228021) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208975238779502624) (lf 123709622395033)) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959233624260750) (lf 119310502109321) (lf 140202833862863))) (node (node (node (lf 4764917767) (lf 16846250155) (lf 4764917767) (lf 4764917767)) (node (lf 120956816359564) (lf 3326257) (lf 120956816359564) (lf 120956816359564)) (lf 7986470967) (lf 8781650092566125265038)) (node (node (lf 10403029131) (lf 13577312604388730732592) (lf 10403029131) (lf 10403029131)) (node (lf 10847144912193109417990) (lf 3277145) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 35738221977645) (lf 14832804037)) (node (node (lf 3154239495) (lf 16980599029) (lf 3154239495) (lf 3154239495)) (node (lf 33538393350187) (lf 3277179) (lf 33538393350187) (lf 33538393350187)) (lf 125907840344261) (lf 68725987057755)) (node (node (lf 3691175943) (lf 3408145) (lf 3691175943) (lf 3691175943)) (lf 62126769446957) (lf 12175328519691929477130) (lf 876645))) (node (node (node (lf 22541129293831) (lf 68726792429613) (lf 22541129293831) (lf 22541129293831)) (node (lf 2214830105) (lf 3178813) (lf 2214830105) (lf 2214830105)) (lf 35737953558553) (lf 53331750395921)) (node (node (lf 42334217674763) (lf 139104664330421) (lf 42334217674763) (lf 42334217674763)) (node (lf 57728185999399) (lf 3539297) (lf 57728185999399) (lf 57728185999399)) (lf 35738356211759) (lf 7986667543)) (node (node (lf 26939175854093) (lf 2089213) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318390243469) (lf 1277980) (lf 97318390243469) (lf 97318390243469)) (lf 12027736550504854511622) (lf 105181121517887267174711324)) (node (node (lf 48929945329673) (lf 3408153) (lf 48929945329673) (lf 48929945329673)) (lf 132504104607919) (lf 100344237589254090412032012) (lf 7852564517)))) (node (node (node (node (lf 4630585349) (lf 16040911015) (lf 4630585349) (lf 4630585349)) (node (lf 3959660571) (lf 3227941) (lf 3959660571) (lf 3959660571)) (lf 1532087) (lf 100949364644900102929465414)) (node (node (lf 110511187370119) (lf 140203907735787) (lf 110511187370119) (lf 110511187370119)) (node (lf 1351717) (lf 3342663) (lf 1351717) (lf 1351717)) (lf 106115288604825) (lf 132506252353737)) (node (node (lf 112710479093899) (lf 2056315) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716705222793) (lf 3285391) (lf 101716705222793) (lf 101716705222793)) (lf 1144019871287689398) (lf 53332287234073)) (node (node (lf 936845489248256140) (lf 3227907) (lf 936845489248256140) (lf 936845489248256140)) (lf 97318524477583) (lf 57729259970569) (lf 6510338127))) (node (node (node (lf 13221666949) (lf 7315742763) (lf 13221666949) (lf 13221666949)) (node (lf 51131384569877) (lf 3326251) (lf 51131384569877) (lf 51131384569877)) (lf 16443187381) (lf 113813078204559)) (node (node (lf 1006739467) (lf 9372026984762366017710) (lf 1006739467) (lf 1006739467)) (node (lf 125906229502117) (lf 3539279) (lf 125906229502117) (lf 125906229502117)) (lf 12819325099) (lf 5973385285)) (node (node (lf 1140973579) (lf 2072701) (lf 1140973579) (lf 1140973579)) (node (lf 102816082665643) (lf 3162487) (lf 102816082665643) (lf 102816082665643)) (lf 106115624272048) (lf 6241869899)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (lf 26941189365777) (lf 936859236700815496) (lf 1843297))) (node (node (node (lf 10134560903) (lf 62129722712141) (lf 10134560903) (lf 10134560903)) (node (lf 6375563279) (lf 3277107) (lf 6375563279) (lf 6375563279)) (lf 93696104730989123407757334) (lf 53331750412365)) (node (node (lf 11476787339) (lf 2007157) (lf 11476787339) (lf 11476787339)) (node (lf 100616656707719) (lf 3391835) (lf 100616656707719) (lf 100616656707719)) (lf 68723839311917) (lf 14295802005)) (node (node (lf 81605370723237347941498886) (lf 69827243663455) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 59926403964941) (lf 3416479) (lf 59926403964941) (lf 59926403964941)) (lf 125907571875973) (lf 68725718605853)) (node (node (lf 118209782161559) (lf 3522833) (lf 118209782161559) (lf 118209782161559)) (lf 62125695639569) (lf 129206375243915) (lf 1925349))) (node (node (node (lf 40134925950983) (lf 69826572574827) (lf 40134925950983) (lf 40134925950983)) (node (lf 2214797329) (lf 3350935) (lf 2214797329) (lf 2214797329)) (lf 31339638497305) (lf 62127843385361)) (node (node (lf 24740957921293) (lf 69826975162423) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727112224777) (lf 3260771) (lf 57727112224777) (lf 57727112224777)) (lf 69823350956079) (lf 16577667287)) (node (node (lf 82209907356971112272592904) (lf 2089185) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 96768634470540) (lf 1572928) (lf 96768634470540) (lf 96768634470540)) (lf 127008023060679) (lf 139103322218701)) (node (node (lf 48932092846089) (lf 3195163) (lf 48932092846089) (lf 48932092846089)) (lf 132503030833321) (lf 100344827939109294114897932) (lf 16443547813))))) (node (node (node (node (node (lf 90117) (lf 7986815079) (lf 90117) (lf 90117)) (node (lf 84628054252200188107194376) (lf 3391773) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 132503030800529) (lf 990906280989769924)) (node (node (lf 40133852209157) (lf 62129856897071) (lf 40133852209157) (lf 40133852209157)) (node (lf 6510092321) (lf 3506497) (lf 6510092321) (lf 6510092321)) (lf 106115288719529) (lf 114912858316945)) (node (node (lf 42334217674757) (lf 17114783927) (lf 42334217674757) (lf 42334217674757)) (node (lf 89462576903014139050622984) (lf 3211625) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4228309039) (lf 16577650887)) (node (node (lf 97316511015053) (lf 2072769) (lf 97316511015053) (lf 97316511015053)) (node (lf 61027123585067) (lf 1966192) (lf 61027123585067) (lf 61027123585067)) (lf 127007486173319) (lf 139103053652125))) (node (node (node (lf 4630683653) (lf 62129454243881) (lf 4630683653) (lf 4630683653)) (node (lf 102814874558603) (lf 3260711) (lf 102814874558603) (lf 102814874558603)) (lf 3825639445) (lf 100949364644899552838074382)) (node (node (lf 92919001325701) (lf 132507192058031) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528894308389) (lf 3293515) (lf 55528894308389) (lf 55528894308389)) (lf 1531963) (lf 8855446076609906966672)) (node (node (lf 95118293082253) (lf 68727732002875) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099802173576) (lf 3441009) (lf 828759099802173576) (lf 828759099802173576)) (lf 35738356260921) (lf 119311441666201)) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (lf 131403384971407) (lf 99135754491495030974873608) (lf 69825364418639))) (node (node (node (lf 1543577607) (lf 8255266859) (lf 1543577607) (lf 1543577607)) (node (lf 85837127663781805736280076) (lf 3359023) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1499191) (lf 122609439662223)) (node (node (lf 2885804043) (lf 62129722695761) (lf 2885804043) (lf 2885804043)) (node (lf 30239724216359) (lf 3293523) (lf 30239724216359) (lf 30239724216359)) (lf 1126004372998013082) (lf 7852433477)) (node (node (lf 43431850270727) (lf 68727731888189) (lf 43431850270727) (lf 43431850270727)) (node (lf 129204227498123) (lf 3309943) (lf 129204227498123) (lf 129204227498123)) (lf 55531042054213) (lf 6376087579)) (node (node (lf 954862087250813060) (lf 3178765) (lf 954862087250813060) (lf 954862087250813060)) (lf 35737416622097) (lf 50033081294923) (lf 12986944728738600452128))) (node (node (node (lf 13355835527) (lf 68727060930661) (lf 13355835527) (lf 13355835527)) (node (lf 6375858191) (lf 3506487) (lf 6375858191) (lf 6375858191)) (lf 12819292311) (lf 62128917192783)) (node (node (lf 7453250302387237781643) (lf 1675403389523623988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 819750800968704134) (lf 3318163) (lf 819750800968704134) (lf 819750800968704134)) (lf 68723570745373) (lf 5973401671)) (node (node (lf 113811198713999) (lf 14093884496544902398014) (lf 113811198713999) (lf 113811198713999)) (node (lf 90673421238059478307651620) (lf 3383707) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1026937276964839556) (lf 53332555702301)) (node (node (lf 13745439023113) (lf 3326229) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783085) (lf 42336231399437) (lf 7852597349)))) (node (node (node (node (lf 1138821) (lf 7449927751) (lf 1138821) (lf 1138821)) (node (lf 972861642219094152) (lf 3359007) (lf 972861642219094152) (lf 972861642219094152)) (lf 8855301943827497287824) (lf 990904631520952460)) (node (node (lf 40134926016521) (lf 69826438324303) (lf 40134926016521) (lf 40134926016521)) (node (lf 35736342732817) (lf 3260741) (lf 35736342732817) (lf 35736342732817)) (lf 12416639129) (lf 123709085573265)) (node (node (lf 81000834017446539126980612) (lf 140204310323383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 89464347826477860678565896) (lf 3391851) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405487) (lf 1777753)) (node (node (lf 97316510998665) (lf 1843393) (lf 97316510998665) (lf 97316510998665)) (lf 91277957943850287122169894) (lf 57729259987013) (lf 53332690034767))) (node (node (node (lf 10000343173) (lf 57731139051561) (lf 10000343173) (lf 10000343173)) (node (lf 1286173) (lf 3457321) (lf 1286173) (lf 1286173)) (lf 7852236853) (lf 114912858300559)) (node (node (lf 110511187435657) (lf 140203773485231) (lf 110511187435657) (lf 110511187435657)) (node (lf 10773348927599102173188) (lf 3457357) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8254890043) (lf 745557)) (node (node (lf 112710479093893) (lf 13946297033705294348346) (lf 112710479093893) (lf 112710479093893)) (node (lf 25841543503883) (lf 3539313) (lf 25841543503883) (lf 25841543503883)) (lf 96716463925156082222497824) (lf 119311307448473)) (node (node (lf 46732801155093) (lf 3424517) (lf 46732801155093) (lf 46732801155093)) (lf 8781442908838841073806) (lf 114912455614661) (lf 105785658228184424664186958))) (node (node (node (lf 2617368583) (lf 16040943819) (lf 2617368583) (lf 2617368583)) (node (lf 990878240020267148) (lf 3522863) (lf 990878240020267148) (lf 990878240020267148)) (lf 7986421815) (lf 8191291231262545068174)) (node (node (lf 5033517067) (lf 111225344864161882050265136) (lf 5033517067) (lf 5033517067)) (node (lf 30239724199943) (lf 3424599) (lf 30239724199943) (lf 30239724199943)) (lf 33539064438813) (lf 14832836821)) (node (node (lf 3154239499) (lf 14020088513050675216444) (lf 3154239499) (lf 3154239499)) (node (lf 1053944578930204810) (lf 3195259) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 11953940565910847266820) (lf 104576584825608357357895706)) (node (node (lf 3691192343) (lf 3293455) (lf 3691192343) (lf 3691192343)) (lf 26941055115281) (lf 58829040082955) (lf 15101305041))) (node (node (node (lf 7305658333200028598407) (lf 68727060930605) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10551960982613844508686) (lf 3326265) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 9076653869361651826838) (lf 62127843418185)) (node (node (lf 42332338626571) (lf 16443547861) (lf 42332338626571) (lf 42332338626571)) (node (lf 22542605918217) (lf 3473761) (lf 22542605918217) (lf 22542605918217)) (lf 35738356244527) (lf 6376054807)) (node (node (lf 927837190347636870) (lf 17114783967) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 90673421238059478307602444) (lf 3539327) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 43435608825863) (lf 68725718556701)) (node (node (lf 48929945346057) (lf 3293463) (lf 48929945346057) (lf 48929945346057)) (lf 97318524493969) (lf 51132727140365) (lf 7315693637)))) (node (node (node (node (lf 872488965) (lf 6912794663) (lf 872488965) (lf 872488965)) (node (lf 972878684850651272) (lf 3490079) (lf 972878684850651272) (lf 972878684850651272)) (lf 168229171806260) (lf 61029271330891)) (node (node (lf 92918464454791) (lf 69826438291503) (lf 92918464454791) (lf 92918464454791)) (node (lf 53328528744465) (lf 3211591) (lf 53328528744465) (lf 53328528744465)) (lf 101716973658265) (lf 114912724066449)) (node (node (lf 95117487743115) (lf 2007225) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318121824393) (lf 3260781) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117039) (lf 53332287332425)) (node (node (lf 792713258540826760) (lf 3187075) (lf 792713258540826760) (lf 792713258540826760)) (lf 91277957943849737030778894) (lf 57729259986953) (lf 69825498701911))) (node (node (node (lf 11074117765) (lf 7449976939) (lf 11074117765) (lf 11074117765)) (node (lf 33537051025421) (lf 3244331) (lf 33537051025421) (lf 33537051025421)) (lf 93091568025198314593222676) (lf 131406606508239)) (node (node (lf 7379382255801213173892) (lf 131407143362735) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692598437) (lf 3408207) (lf 125905692598437) (lf 125905692598437)) (lf 8254873643) (lf 1753300)) (node (node (lf 7526974222789667537028) (lf 139654890217658) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10994736874783114616842) (lf 3277173) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 11806208975238511067168) (lf 15101272217)) (node (node (lf 10182981059645284720644) (lf 3514795) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1450033) (lf 119311039013001) (lf 140202699579599))) (node (node (node (lf 4765048839) (lf 15772246187) (lf 4765048839) (lf 4765048839)) (node (lf 6375612431) (lf 3162419) (lf 6375612431) (lf 6375612431)) (lf 3691307031) (lf 8781650092016033906830)) (node (node (lf 11476770955) (lf 16175194289) (lf 11476770955) (lf 11476770955)) (node (lf 100617059377319) (lf 3293529) (lf 100617059377319) (lf 100617059377319)) (lf 35738221977629) (lf 16443482325)) (node (node (lf 5301723143) (lf 139105000128732) (lf 5301723143) (lf 5301723143)) (node (lf 24741897609229) (lf 3309947) (lf 24741897609229) (lf 24741897609229)) (lf 112713432342661) (lf 53332555816989)) (node (node (lf 5838921751) (lf 3440913) (lf 5838921751) (lf 5838921751)) (lf 62125695672337) (lf 12175328519692063694858) (lf 876647))) (node (node (node (lf 40133315338247) (lf 68726792233005) (lf 40133315338247) (lf 40133315338247)) (node (lf 2214830097) (lf 3244349) (lf 2214830097) (lf 2214830097)) (lf 31339772715033) (lf 62127843418129)) (node (node (lf 15944059559941) (lf 1135041811574325428) (lf 15944059559941) (lf 15944059559941)) (node (lf 57727112241161) (lf 3162467) (lf 57727112241161) (lf 57727112241161)) (lf 4362592311) (lf 103367511432038939215052822)) (node (node (lf 26939175837705) (lf 17114833121) (lf 26939175837705) (lf 26939175837705)) (node (lf 792728653582860428) (lf 1376296) (lf 792728653582860428) (lf 792728653582860428)) (lf 118211393167559) (lf 123709890928845)) (node (node (lf 48932092846101) (lf 3424537) (lf 48932092846101) (lf 48932092846101)) (lf 132503030849681) (lf 100344827885064449117683724) (lf 6778560549)))) (node (node (node (node (lf 1409392645) (lf 16577781927) (lf 1409392645) (lf 1409392645)) (node (lf 6107144219) (lf 3260709) (lf 6107144219) (lf 6107144219)) (lf 12483739828) (lf 100948774286038799349235726)) (node (node (lf 110512261111943) (lf 132507192090831) (lf 110512261111943) (lf 110512261111943)) (node (lf 29140078370853) (lf 3424585) (lf 29140078370853) (lf 29140078370853)) (lf 12953526441) (lf 123709085524113)) (node (node (lf 112711552835723) (lf 69827377979499) (lf 112711552835723) (lf 112711552835723)) (node (lf 6789194545579406164104) (lf 3309935) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1144019871287689390) (lf 12691792317210438565912)) (node (node (lf 936845489248256136) (lf 3252619) (lf 936845489248256136) (lf 936845489248256136)) (lf 105015105904807) (lf 57730333810761) (lf 8523620447))) (node (node (node (lf 13221798021) (lf 8255299691) (lf 13221798021) (lf 13221798021)) (node (lf 51131384569869) (lf 3391789) (lf 51131384569869) (lf 51131384569869)) (lf 12148056213) (lf 131406606491851)) (node (node (lf 1812045835) (lf 1974385) (lf 1812045835) (lf 1812045835)) (node (lf 125905692565637) (lf 3162451) (lf 125905692565637) (lf 125905692565637)) (lf 12819325083) (lf 7852466261)) (node (node (lf 25839664226315) (lf 68727732084829) (lf 25839664226315) (lf 25839664226315)) (node (lf 96218878664843) (lf 3211639) (lf 96218878664843) (lf 96218878664843)) (lf 1613893) (lf 8255152219)) (node (node (lf 117108525703317) (lf 3424519) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688749) (lf 972888033719779464) (lf 53332690051161))) (node (node (node (lf 11208302727) (lf 62129722712109) (lf 11208302727) (lf 11208302727)) (node (lf 6375858203) (lf 3309875) (lf 6375858203) (lf 6375858203)) (lf 12819308727) (lf 62127843434573)) (node (node (lf 13624270987) (lf 68727329300565) (lf 13624270987) (lf 13624270987)) (node (lf 127005875314855) (lf 3178845) (lf 127005875314855) (lf 127005875314855)) (lf 68723839311901) (lf 16443416725)) (node (node (lf 96216999387275) (lf 69827243663423) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538393350157) (lf 3473789) (lf 33538393350157) (lf 33538393350157)) (lf 125908377247941) (lf 53332555767885)) (node (node (lf 100065759912070) (lf 3178773) (lf 100065759912070) (lf 100065759912070)) (lf 62126769446929) (lf 129206509461643) (lf 1925351))) (node (node (node (lf 13745036271621) (lf 62129856929871) (lf 13745036271621) (lf 13745036271621)) (node (lf 4362346521) (lf 3375425) (lf 4362346521) (lf 4362346521)) (lf 35737953443865) (lf 62128917192721)) (node (node (lf 42333143965709) (lf 69826975031351) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339370061833) (lf 3309923) (lf 31339370061833) (lf 31339370061833)) (lf 8523358271) (lf 14564384919)) (node (node (lf 82209907429028706310520840) (lf 2089153) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 95119165653132) (lf 1638472) (lf 95119165653132) (lf 95119165653132)) (lf 118210990497927) (lf 123709890863261)) (node (node (lf 84626873552489231146975240) (lf 3244315) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106114751766673) (lf 121509793849541) (lf 15369543845))))) (node (node (node (node (node (lf 90119) (lf 7047274567) (lf 90119) (lf 90119)) (node (lf 84122774184073) (lf 3473693) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607889) (lf 8117504253868195217548)) (node (node (lf 40134925950981) (lf 69826572574799) (lf 40134925950981) (lf 40134925950981)) (node (lf 18143888220177) (lf 3522881) (lf 18143888220177) (lf 18143888220177)) (lf 12953526455) (lf 123709085573321)) (node (node (lf 42334217805837) (lf 16577781975) (lf 42334217805837) (lf 42334217805837)) (node (lf 89464347826477860678582308) (lf 3309929) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216672815) (lf 14430036119)) (node (node (lf 114908697059469) (lf 16980385985) (lf 114908697059469) (lf 114908697059469)) (node (lf 61027123585063) (lf 2064508) (lf 61027123585063) (lf 61027123585063)) (lf 1035945575462789254) (lf 1135030266232471756))) (node (node (node (lf 4630814725) (lf 57731273269289) (lf 4630814725) (lf 4630814725)) (node (lf 10470252682) (lf 3326247) (lf 10470252682) (lf 10470252682)) (lf 7852204085) (lf 114912858300615)) (node (node (lf 110511187370117) (lf 140203907735759) (lf 110511187370117) (lf 110511187370117)) (node (lf 55528088969221) (lf 3342667) (lf 55528088969221) (lf 55528088969221)) (lf 4228358203) (lf 8855446076609906933904)) (node (node (lf 112710479126669) (lf 69827243630683) (lf 112710479126669) (lf 112710479126669)) (node (lf 828759099802157192) (lf 3457393) (lf 828759099802157192) (lf 828759099802157192)) (lf 35738356260913) (lf 14564384921)) (node (node (lf 46731190542357) (lf 3326211) (lf 46731190542357) (lf 46731190542357)) (lf 131403384938639) (lf 99135754527523827993837576) (lf 6376054863))) (node (node (node (lf 2617319431) (lf 7181262891) (lf 2617319431) (lf 2617319431)) (node (lf 85837127663781805736230924) (lf 3408175) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4228325431) (lf 131405532684431)) (node (node (lf 5033287691) (lf 62129722695729) (lf 5033287691) (lf 5033287691)) (node (lf 25841275035655) (lf 3342675) (lf 25841275035655) (lf 25841275035655)) (lf 35738222026797) (lf 5704818709)) (node (node (lf 3154255887) (lf 68726792364093) (lf 3154255887) (lf 3154255887)) (node (lf 102816082649227) (lf 3342711) (lf 102816082649227) (lf 102816082649227)) (lf 46734143692805) (lf 8255135819)) (node (node (lf 954862087519248516) (lf 3260685) (lf 954862087519248516) (lf 954862087519248516)) (lf 62126769446959) (lf 58829174317131) (lf 12986944728738332016672))) (node (node (node (lf 11208417415) (lf 62129722662989) (lf 11208417415) (lf 11208417415)) (node (lf 10551816850932691550222) (lf 3178809) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 16577454263) (lf 53331750412305)) (node (node (lf 1155085) (lf 16980549861) (lf 1155085) (lf 1155085)) (node (lf 1035927981128999046) (lf 3375457) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 95507501207548606221221916) (lf 7986683991)) (node (node (lf 113811198697611) (lf 14093884496544365527102) (lf 113811198697611) (lf 113811198697611)) (node (lf 90673421184014633310388236) (lf 3408255) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1630279) (lf 68725987057693)) (node (node (lf 31337759301653) (lf 3211543) (lf 31337759301653) (lf 31337759301653)) (lf 97318524526737) (lf 59929625469003) (lf 7047258181)))) (node (node (node (node (lf 1138823) (lf 7449927719) (lf 1138823) (lf 1138823)) (node (lf 972878684850667668) (lf 3408159) (lf 972878684850667668) (lf 972878684850667668)) (lf 450613) (lf 990906280989720716)) (node (node (lf 40134926082057) (lf 69826438324271) (lf 40134926082057) (lf 40134926082057)) (node (lf 53328528777233) (lf 3293509) (lf 53328528777233) (lf 53328528777233)) (lf 106115288703145) (lf 132505178595473)) (node (node (lf 81000834017453136196747268) (lf 1144050110474928310) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318121824421) (lf 3457387) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117051) (lf 53332287348809)) (node (node (lf 114908697043081) (lf 16175079617) (lf 114908697043081) (lf 114908697043081)) (lf 91277957880799342247591950) (lf 57729796874311) (lf 69825498701915))) (node (node (node (lf 11074084997) (lf 62129453998121) (lf 11074084997) (lf 11074084997)) (node (lf 15944730714125) (lf 3506473) (lf 15944730714125) (lf 15944730714125)) (lf 3557072917) (lf 122609573945543)) (node (node (lf 110512261177481) (lf 131407411798191) (lf 110512261177481) (lf 110512261177481)) (node (lf 10773348927599370608644) (lf 3490125) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 4228341803) (lf 745559)) (node (node (lf 112711552835717) (lf 13946306040904549089338) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827026571307) (lf 3178869) (lf 58827026571307) (lf 58827026571307)) (lf 11806208975238779568176) (lf 14564368537)) (node (node (lf 29139004465157) (lf 3449251) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715651726) (lf 110514274869385) (lf 123710025162959))) (node (node (node (lf 4764852231) (lf 16040943787) (lf 4764852231) (lf 4764852231)) (node (lf 120956816408724) (lf 3178801) (lf 120956816408724) (lf 120956816408724)) (lf 4228309031) (lf 8781587041621250719886)) (node (node (lf 80396297311661228071944203) (lf 13577312605488510795824) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 56628003266567) (lf 3490135) (lf 56628003266567) (lf 56628003266567)) (lf 68723570860077) (lf 14564368581)) (node (node (lf 5301723147) (lf 14020088513050138345532) (lf 5301723147) (lf 5301723147)) (node (lf 1053944579064422538) (lf 3219847) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 11953940565911115702276) (lf 1810525)) (node (node (lf 5838675991) (lf 3326223) (lf 5838675991) (lf 5838675991)) (lf 62125695672361) (lf 50033081278475) (lf 1013431976714764496))) (node (node (node (lf 1122313) (lf 62129722466349) (lf 1122313) (lf 1122313)) (node (lf 10551960982613844475918) (lf 3391803) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 1515577) (lf 44535388905489)) (node (node (lf 24740957888523) (lf 16443547829) (lf 24740957888523) (lf 24740957888523)) (node (lf 57727112241189) (lf 3490145) (lf 57727112241189) (lf 57727112241189)) (lf 4362592315) (lf 7986667591)) (node (node (lf 1187857) (lf 17114783935) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 1179664) (lf 97318390292645) (lf 97318390292645)) (lf 56630687899719) (lf 68725718491165)) (node (node (lf 48932092846103) (lf 3326231) (lf 48932092846103) (lf 48932092846103)) (lf 132503030849705) (lf 59929625468941) (lf 7315693605)))) (node (node (node (node (lf 1409359877) (lf 16577847527) (lf 1409359877) (lf 1409359877)) (node (lf 1269787) (lf 3522847) (lf 1269787) (lf 1269787)) (lf 1499317) (lf 61028197556239)) (node (node (lf 110510650499207) (lf 69826438094895) (lf 110510650499207) (lf 110510650499207)) (node (lf 53330676293657) (lf 3260743) (lf 53330676293657) (lf 53330676293657)) (lf 12416622761) (lf 123709085556881)) (node (node (lf 112709673787531) (lf 1777849) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716705222821) (lf 3211631) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866543) (lf 53332287332377)) (node (node (lf 936828446616682632) (lf 3195139) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318524510375) (lf 57730333745221) (lf 6510338135))) (node (node (node (lf 13221601413) (lf 8255283307) (lf 13221601413) (lf 13221601413)) (node (lf 51129237069837) (lf 3260715) (lf 51129237069837) (lf 51129237069837)) (lf 12416622757) (lf 122609439695047)) (node (node (lf 7379454317793297612932) (lf 140203773255855) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 125906229469349) (lf 3457359) (lf 125906229469349) (lf 125906229469349)) (lf 8254873627) (lf 1744981)) (node (node (lf 7527046280383705464964) (lf 138555311341754) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994736881380184383498) (lf 3309941) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 11806208974138999439392) (lf 14564270233)) (node (node (lf 10182981059645553156100) (lf 3547567) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 26941189365801) (lf 972891882211819716) (lf 139653010940118))) (node (node (node (lf 79187223900077411688054791) (lf 1126030764498567338) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1812127759) (lf 3195187) (lf 1812127759) (lf 1812127759)) (lf 7986405415) (lf 1712209)) (node (node (lf 13624254603) (lf 16174948529) (lf 13624254603) (lf 13624254603)) (node (lf 96218610196615) (lf 3342681) (lf 96218610196615) (lf 96218610196615)) (lf 68723839311925) (lf 14832803989)) (node (node (lf 43433863536647) (lf 2089087) (lf 43433863536647) (lf 43433863536647)) (node (lf 33538124898317) (lf 3342715) (lf 33538124898317) (lf 33538124898317)) (lf 125908377215173) (lf 68725718605901)) (node (node (lf 10256777044238889312262) (lf 3457297) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 35737416572945) (lf 129206509478091) (lf 194620672491620))) (node (node (node (lf 22541666164743) (lf 110016824868412175078228012) (lf 22541666164743) (lf 22541666164743)) (node (lf 4362346525) (lf 3277117) (lf 4362346525) (lf 4362346525)) (lf 35737953542185) (lf 62128917192777)) (node (node (lf 24740152582149) (lf 2023543) (lf 24740152582149) (lf 24740152582149)) (node (lf 31338833158153) (lf 3195235) (lf 31338833158153) (lf 31338833158153)) (lf 69823350956087) (lf 14967054551)) (node (node (lf 44531361882121) (lf 17114833089) (lf 44531361882121) (lf 44531361882121)) (node (lf 96768634470564) (lf 1409068) (lf 96768634470564) (lf 96768634470564)) (lf 127007486189767) (lf 139103322218709)) (node (node (lf 31338296188937) (lf 3473689) (lf 31338296188937) (lf 31338296188937)) (lf 106114751766697) (lf 100344827939109294114947084) (lf 107598678076773038304034852)))) (node (node (node (node (lf 2483134469) (lf 15503777959) (lf 2483134469) (lf 2483134469)) (node (lf 3959644171) (lf 3309861) (lf 3959644171) (lf 3959644171)) (lf 1482805) (lf 100949364581849158054887438)) (node (node (lf 84122371432581) (lf 132507192090799) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741763391493) (lf 3457353) (lf 24741763391493) (lf 24741763391493)) (lf 12953526425) (lf 132505178546321)) (node (node (lf 86321394720901) (lf 69827377979483) (lf 86321394720901) (lf 86321394720901)) (node (lf 828759099802173604) (lf 3342703) (lf 828759099802173604) (lf 828759099802173604)) (lf 1144019871287656622) (lf 12691760790363645214744)) (node (node (lf 936845489248239752) (lf 3260675) (lf 936845489248239752) (lf 936845489248239752)) (lf 96218744414351) (lf 57730333745161) (lf 69825364451407))) (node (node (node (lf 7231862348606289805445) (lf 7449960523) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 85835946946058649289785356) (lf 3457325) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 16443154597) (lf 122609439694991)) (node (node (lf 2885787659) (lf 62129856946281) (lf 2885787659) (lf 2885787659)) (node (lf 1026919682362613892) (lf 3195219) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16845889723) (lf 5973385237)) (node (node (lf 43431850270731) (lf 68727732084797) (lf 43431850270731) (lf 43431850270731)) (node (lf 129204361732267) (lf 3228023) (lf 129204361732267) (lf 129204361732267)) (lf 46734412161093) (lf 6241869851)) (node (node (lf 99516071190661) (lf 3178761) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622121) (lf 972891882211819656) (lf 12986944728738600517712))) (node (node (node (lf 13355786375) (lf 68726792478797) (lf 13355786375) (lf 13355786375)) (node (lf 4228046863) (lf 3326259) (lf 4228046863) (lf 4228046863)) (lf 12416639143) (lf 44535523155985)) (node (node (lf 11476885643) (lf 68727329300533) (lf 11476885643) (lf 11476885643)) (node (lf 127004935774343) (lf 3277149) (lf 127004935774343) (lf 127004935774343)) (lf 33538661785629) (lf 9003002018649834291348)) (node (node (lf 113809185431691) (lf 69826438225983) (lf 113809185431691) (lf 113809185431691)) (node (lf 59927477723173) (lf 3506557) (lf 59927477723173) (lf 59927477723173)) (lf 117111747289221) (lf 68725987057749)) (node (node (lf 117659959230615) (lf 3227925) (lf 117659959230615) (lf 117659959230615)) (lf 91880723694654925561987088) (lf 128656552321162) (lf 15705358564))) (node (node (node (lf 22541129293829) (lf 62129856929839) (lf 22541129293829) (lf 22541129293829)) (node (lf 6509830169) (lf 3408193) (lf 6509830169) (lf 6509830169)) (lf 11511056563710617616424) (lf 114912858317001)) (node (node (lf 42334217707533) (lf 1684411688424226870) (lf 42334217707533) (lf 42334217707533)) (node (lf 57728186064937) (lf 3342691) (lf 57728186064937) (lf 57728186064937)) (lf 4228341807) (lf 14967038151)) (node (node (lf 82209907429036952849072140) (lf 17114603713) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 96768634421388) (lf 1671244) (lf 96768634421388) (lf 96768634421388)) (lf 127007083520135) (lf 139103053717709)) (node (node (lf 84628054144109948558278664) (lf 3277083) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 132504104607917) (lf 112713566560397) (lf 134155788124324))))) (node (node (node (node (node (lf 141837671120900) (lf 7047274535) (lf 141837671120900) (lf 141837671120900)) (node (lf 101715094446217) (lf 3490077) (lf 101715094446217) (lf 101715094446217)) (lf 7084346957107568115856) (lf 936861435992506508)) (node (node (lf 22541666230281) (lf 69826572574767) (lf 22541666230281) (lf 22541666230281)) (node (lf 35736342732825) (lf 3547567) (lf 35736342732825) (lf 35736342732825)) (lf 101717107875993) (lf 132505178595529)) (node (node (lf 80999653353768227677749252) (lf 16577781943) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 89464347790445215167578120) (lf 3342697) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8523341879) (lf 16577650839)) (node (node (lf 97316511015049) (lf 1974497) (lf 97316511015049) (lf 97316511015049)) (node (lf 61027123585039) (lf 2080894) (lf 61027123585039) (lf 61027123585039)) (lf 1035945575865442438) (lf 1135030266232471708))) (node (node (node (lf 78582687194285503361908741) (lf 62129454227529) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12483526811) (lf 3408169) (lf 12483526811) (lf 12483526811)) (lf 4094074917) (lf 122609573945547)) (node (node (lf 110512261111941) (lf 132507191861423) (lf 110512261111941) (lf 110512261111941)) (node (lf 29140078338053) (lf 3375437) (lf 29140078338053) (lf 29140078338053)) (lf 4094124075) (lf 8855446076609772716176)) (node (node (lf 112711552868493) (lf 69827243499579) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 3482023) (lf 1400875) (lf 1400875)) (lf 35738356228129) (lf 15101272277)) (node (node (lf 29138736029701) (lf 3350935) (lf 29138736029701) (lf 29138736029701)) (lf 7010555477762724118670) (lf 99135754527527676485877768) (lf 8523604055))) (node (node (node (lf 4764803079) (lf 109412288176133265261412394) (lf 4764803079) (lf 4764803079)) (node (lf 121506572230805) (lf 3457327) (lf 121506572230805) (lf 121506572230805)) (lf 3825655847) (lf 131406606491791)) (node (node (lf 2885902347) (lf 13577312605488510992464) (lf 2885902347) (lf 2885902347)) (node (lf 56628003282983) (lf 3391829) (lf 56628003282983) (lf 56628003282983)) (lf 35738222026781) (lf 7852433429)) (node (node (lf 5301739535) (lf 14020088513050675347548) (lf 5301739535) (lf 5301739535)) (node (lf 129205167055019) (lf 3449251) (lf 129205167055019) (lf 129205167055019)) (lf 55530505150469) (lf 6107521051)) (node (node (lf 1237015) (lf 3326221) (lf 1237015) (lf 1237015)) (lf 62125695688721) (lf 43435877294091) (lf 12986944727638820388896))) (node (node (node (lf 13355901063) (lf 62129722662957) (lf 13355901063) (lf 13355901063)) (node (lf 10551960966120767406094) (lf 3211577) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 12282290327) (lf 62127843434513)) (node (node (lf 15944059559947) (lf 16980549845) (lf 15944059559947) (lf 15944059559947)) (node (lf 1035927981531652230) (lf 3408225) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 95509714816837451367415836) (lf 5973401623)) (node (node (lf 113811198697607) (lf 14093884494345342271550) (lf 113811198697607) (lf 113811198697607)) (node (lf 90673421238059478307651596) (lf 3473791) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 47834058006599) (lf 68725718556749)) (node (node (lf 48929945346069) (lf 3227927) (lf 48929945346069) (lf 48929945346069)) (lf 132503030849709) (lf 51132458688525) (lf 7047258149)))) (node (node (node (node (lf 9262121092) (lf 7986798663) (lf 9262121092) (lf 9262121092)) (node (lf 7969822186296669536392) (lf 3440927) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 483381) (lf 1695823)) (node (node (lf 79791760605869319544422404) (lf 61030076637231) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 53330676293661) (lf 3342661) (lf 53330676293661) (lf 53330676293661)) (lf 106115288703129) (lf 123709085556937)) (node (node (lf 81000834017453136398098436) (lf 2023669) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716168335525) (lf 3178861) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372719) (lf 53332287348761)) (node (node (lf 114910844559501) (lf 1144052859925168320) (lf 114910844559501) (lf 114910844559501)) (lf 91277957943850287122169870) (lf 57730333745223) (lf 6510338139))) (node (node (node (lf 13221568645) (lf 13282128667113555558440) (lf 13221568645) (lf 13221568645)) (node (lf 33537051025429) (lf 3522857) (lf 33537051025429) (lf 33537051025429)) (lf 7852171301) (lf 131405666967751)) (node (node (lf 110512261243017) (lf 140203773452495) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413531813) (lf 3539277) (lf 99517413531813) (lf 99517413531813)) (lf 8254906427) (lf 185823505596500)) (node (node (lf 112711552966797) (lf 139105067163835) (lf 112711552966797) (lf 112711552966797)) (node (lf 32438747488267) (lf 3195253) (lf 32438747488267) (lf 32438747488267)) (lf 11806208975238779568160) (lf 15101272265)) (node (node (lf 46731190509573) (lf 3457285) (lf 46731190509573) (lf 46731190509573)) (lf 8781505959783715618958) (lf 114912455614601) (lf 140202833862871))) (node (node (node (lf 2617434119) (lf 16846250187) (lf 2617434119) (lf 2617434119)) (node (lf 120956816408716) (lf 3211569) (lf 120956816408716) (lf 120956816408716)) (lf 4228309015) (lf 8781650092566125297806)) (node (node (lf 9597722763) (lf 13577312605488242360368) (lf 9597722763) (lf 9597722763)) (node (lf 10847144912192706764806) (lf 3211609) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 68723570860061) (lf 14564368533)) (node (node (lf 43433863536651) (lf 14020088509751603462204) (lf 43433863536651) (lf 43433863536651)) (node (lf 1417261) (lf 3244411) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 53332555817037)) (node (node (lf 30238247673863) (lf 3375377) (lf 30238247673863) (lf 30238247673863)) (lf 35737416605713) (lf 12175328513094859710474) (lf 843877))) (node (node (node (lf 13745036271623) (lf 68726792429645) (lf 13745036271623) (lf 13745036271623)) (node (lf 10551960982613441822734) (lf 3506491) (lf 10551960982613441822734) (lf 10551960982613441822734)) (lf 35737953558569) (lf 62128917192781)) (node (node (lf 42333143932939) (lf 16443416757) (lf 42333143932939) (lf 42333143932939)) (node (lf 31338833174537) (lf 3514795) (lf 31338833174537) (lf 31338833174537)) (lf 69823350956091) (lf 5839052823)) (node (node (lf 9346855575561) (lf 9408965512754617893054) (lf 9346855575561) (lf 9346855575561)) (node (lf 95119232770189) (lf 1245208) (lf 95119232770189) (lf 95119232770189)) (lf 12027736550504451858438) (lf 105181121531399715726983244)) (node (node (lf 31337759285257) (lf 3375385) (lf 31337759285257) (lf 31337759285257)) (lf 106114751783057) (lf 100344827939109294114947140) (lf 7852564549)))) (node (node (node (node (lf 2483101701) (lf 16040911047) (lf 2483101701) (lf 2483101701)) (node (lf 1946378251) (lf 3178789) (lf 1946378251) (lf 1946378251)) (lf 1532085) (lf 61029271330887)) (node (node (lf 92919001325703) (lf 110621361574202983892762670) (lf 92919001325703) (lf 92919001325703)) (node (lf 53330676293649) (lf 3293511) (lf 53330676293649) (lf 53330676293649)) (lf 12416622745) (lf 132505178579089)) (node (node (lf 95118293049483) (lf 135256306548920) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318121808009) (lf 3244399) (lf 97318121808009) (lf 97318121808009)) (lf 140200551833775) (lf 48933972287513)) (node (node (lf 7674638247921714299016) (lf 3219847) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105015240155303) (lf 48933166948361) (lf 69825498701903))) (node (node (node (lf 11074183301) (lf 7315742795) (lf 11074183301) (lf 11074183301)) (node (lf 51131384569883) (lf 3309867) (lf 51131384569883) (lf 51131384569883)) (lf 12416622741) (lf 131405532717255)) (node (node (lf 1138699) (lf 9372026984762366017742) (lf 1138699) (lf 1138699)) (node (lf 125905424130181) (lf 3490127) (lf 125905424130181) (lf 125905424130181)) (lf 94905178124558541550600218) (lf 6241853525)) (node (node (lf 1171471) (lf 139654822969530) (lf 1171471) (lf 1171471)) (node (lf 10994736881380318601226) (lf 3342709) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 12953526449) (lf 6376104027)) (node (node (lf 86321931657349) (lf 3358983) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622125) (lf 7969930299079227113608) (lf 139652943757518))) (node (node (node (lf 9597689991) (lf 68727060930667) (lf 9597689991) (lf 9597689991)) (node (lf 4228079631) (lf 3227955) (lf 4228079631) (lf 4228079631)) (lf 7986405399) (lf 44535523156041)) (node (node (lf 10403045515) (lf 132507124760752) (lf 10403045515) (lf 10403045515)) (node (lf 127005338443943) (lf 3359067) (lf 127005338443943) (lf 127005338443943)) (lf 35738221912093) (lf 16443416773)) (node (node (lf 5301985295) (lf 69827243729007) (lf 5301985295) (lf 5301985295)) (node (lf 59927477723179) (lf 3391869) (lf 59927477723179) (lf 59927477723179)) (lf 117111478853765) (lf 51133398229021)) (node (node (lf 118207768879239) (lf 3490065) (lf 118207768879239) (lf 118207768879239)) (lf 62126769446953) (lf 113813212455051) (lf 1892581))) (node (node (node (lf 40133852209159) (lf 1957999) (lf 40133852209159) (lf 40133852209159)) (node (lf 6509830173) (lf 3309885) (lf 6509830173) (lf 6509830173)) (lf 35737953542169) (lf 53331750363153)) (node (node (lf 42332338626565) (lf 69826975162455) (lf 42332338626565) (lf 42332338626565)) (node (lf 57728185999397) (lf 3228003) (lf 57728185999397) (lf 57728185999397)) (lf 4362592303) (lf 14564384967)) (node (node (lf 82208726765350394861289480) (lf 2089201) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 792728653582860428) (lf 1425454) (lf 792728653582860428) (lf 792728653582860428)) (lf 113812943986823) (lf 123709890928797)) (node (node (lf 48932092911641) (lf 3522841) (lf 48932092911641) (lf 48932092911641)) (lf 97318390276241) (lf 100344827939107644646129676) (lf 16443547845)))) (node (node (node (node (lf 4630618117) (lf 1108016365720617126) (lf 4630618117) (lf 4630618117)) (node (lf 6107127819) (lf 3326245) (lf 6107127819) (lf 6107127819)) (lf 4094107701) (lf 100949364644900102929465358)) (node (node (lf 92918464454789) (lf 140203907735783) (lf 92918464454789) (lf 92918464454789)) (node (lf 55528357437477) (lf 3244363) (lf 55528357437477) (lf 55528357437477)) (lf 12416524441) (lf 8855446076609906966728)) (node (node (lf 95117487743109) (lf 69827377979451) (lf 95117487743109) (lf 95117487743109)) (node (lf 792726454291169416) (lf 3375473) (lf 792726454291169416) (lf 792726454291169416)) (lf 1144019321196298414) (lf 15101272279)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 131403384971431) (lf 99135754527527676485877828) (lf 6376087631))) (node (node (node (lf 1105927) (lf 7449960491) (lf 1105927) (lf 1105927)) (node (lf 85837127537679366701088780) (lf 3506477) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 16443154581) (lf 131405532717199)) (node (node (lf 5033271307) (lf 62129856913489) (lf 5033271307) (lf 5033271307)) (node (lf 1026919682631049348) (lf 3227987) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12550758555) (lf 6241820741)) (node (node (lf 1140973575) (lf 68727732019293) (lf 1140973575) (lf 1140973575)) (node (lf 102815948431499) (lf 3252619) (lf 102815948431499) (lf 102815948431499)) (lf 55530505183301) (lf 6376087627)) (node (node (lf 117108525670533) (lf 3457291) (lf 117108525670533) (lf 117108525670533)) (lf 26941189333009) (lf 972891882211803272) (lf 106389051217826615441096736))) (node (node (node (lf 10134610055) (lf 68726792478765) (lf 10134610055) (lf 10134610055)) (node (lf 6375530511) (lf 3391797) (lf 6375530511) (lf 6375530511)) (lf 12416639127) (lf 53331750412361)) (node (node (lf 13624369291) (lf 68727329169461) (lf 13624369291) (lf 13624369291)) (node (lf 100617059360903) (lf 3342685) (lf 100617059360903) (lf 100617059360903)) (lf 68723570810925) (lf 1761367)) (node (node (lf 96216999387271) (lf 14093884496544902529118) (lf 96216999387271) (lf 96216999387271)) (node (lf 59927477723149) (lf 3539325) (lf 59927477723149) (lf 59927477723149)) (lf 125907840311429) (lf 53332555767837)) (node (node (lf 117659959222406) (lf 3277077) (lf 117659959222406) (lf 117659959222406)) (lf 91882494582086001678942224) (lf 128656686538890) (lf 1876069))) (node (node (node (lf 40133315338245) (lf 69826572574823) (lf 40133315338245) (lf 40133315338245)) (node (lf 4362346513) (lf 3440961) (lf 4362346513) (lf 4362346513)) (lf 11511056563710617616408) (lf 123709085573325)) (node (node (lf 24740957888517) (lf 17114783975) (lf 24740957888517) (lf 24740957888517)) (node (lf 57727649128457) (lf 3391845) (lf 57727649128457) (lf 57727649128457)) (lf 69823216705583) (lf 16577716439)) (node (node (lf 82209907429036952849072136) (lf 2072817) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1433647) (lf 1687630) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 121510330736797)) (node (node (lf 84628054252200188107210772) (lf 3293467) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132503030833297) (lf 121509793849485) (lf 1892455))))))
set_option maxRecDepth 524288 in
private def p700467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f52678caf70fa933be2e185c717c133b6160881e95f72334468894f129a200441d87e315f533ae3be86b299d31e6c27d826a99cf064c46a819499cb0264052800e9347268c4f04ce38ae233860038a93169a265266fc67d194e182266ec08b02fd297652e86af134e2b1266cccd904c9336e52c841293bb2cfc4ee4cd9996e05fa1bbc3f906762274451837699af20b42d44b9b8c1a18240178b9a99ab2a6c4e9448d891a104a5e5c3eb1795334e47482af0881329e65385d70baa1c842be4cd1915a2dda50ac9b514292eee35781551775269600389a71349333e2d085a70fca1532457c8af170d265e4cb8a92999b104c3ea8a5919532c6457c4ca78bae17542be87290d6504264e18108953b0ecc1f58ca717d5290e6548a42936326c454e4c9b8172148c1324afb91c61f5464d8b2c891b001c2468a58875b0eb45bb43778fba0acc1bb49a193422b8c57d4ba197422df2665ccad14f52ad65938ab499931af46584cc795d22a6e5a38a9a998b0f841d783ad05a60ce420d4cab800e32ac5444cc3828605fa340c68116fd24064808b8699831e5c4b34c4f8902104c6278a64997f01cc2d3804d02fd32f60bf8cbb987a1f0a62acc55036532e634085d50c0d32de63e89ce913f1954331867516fe2dec056889e996b1f542a68af316922a22659c413134e2972658cabb036532be5728cad96c62ac24e1c007138632ae5a4899099532d8c53d4ca789ee2dda649c79b09f6324c3e14ca597f22332651cbf90f8d32864d88b2511a1327e19e8b76993b0abc1be4c9b96922bca64cc64b16fd324e5d7826897eb02445fa4c119926304264bc8871199308e0498c22992b0c9c0714c938d961aca62fcc5f0a6132462598362991f0e444668c8d94862d8c58f4ba197422dfa645c17f071e322661289ce990f0f6c2988a81136227545ef4c8584422d4c641cae313fd32060a3865d02fd1a6634c8b7a98ff29ec63ecb63141531ee09b815703320fcc5bb4c79967623f2634c22118d21aba63bc46b18eb2dcc1698b7698df1efc5728ae9137226b450589f318dd26663f188e28a232664003450d8a1a144420d4c738b521684402857098e320d44964c67800e088463389989137226c45087dc987f30fc3e24a01934e2802637c1cb04da11141004c6d93f60882635ca7109cd319659f8abe913f1c846324899913e2262625cc4b044231a655f8c67967e27ea632c5730b79318e4e1810898c314cc62fcc0f0f8d31762798c5b8f863166607853298af2bbc541469d8d3a2dea529ca53082531564ef8c53891a001a509c7210b6926ce4d98a1298a313cc0e8826c95771abc4ed8b491575117e105845f0425313e5a48a52989b228c44e87dc815f02bc5b94c4b8e1e1c543574c49980a14c2623cc0711a131162988c43980a05fa620c7c7187f05fc61ecaeb18772c9c4ea4c398a6a301660289d4986f2bc461ac531150b26d45424c3393ea28ae5938a2a986330343e14c2f982e1f1a4c9c99315761aba5e3caed178e2532616c86d119a30ae5fc87c2913322643ee4c2993722d844b24c2795ca30965b18a429847027c0074c21976e1f1a60fca850f8626d45784c1d967e295a60dc6b10f0930663e18c1797f2234260acb27164922965bf88a51705304e218894e98230834109805903bd303e5418c0d95de2bb2605c749044130262988c07964a30165938a8098070804600ca7f17ff2d1c4f9422d845a2dc410a819f01ca0922517c9b5145d2ff65b18b609337247c3a4822113f6266c52b8abf082606ac3574bfb81562dea5abcb5916ad02860508b7a97f32c945938aea976f2edc5ab4bf78d961bd43594bf5813a003a5f9c96312ca202447e4bf196ae2d6453e40a981522dca3f4c94b129a1fa447149c5933e27125f7c82d0cd623425f6c5530b7d2fae26d853097d3105c20c84a097cf047c0908b7510da2df228bc4d706e70dcc5ba41e383c6079c2d445158a2a145a3bac7750d652f9634d872f0b791c9e0e3819f03c608261048b6e8e3f1c7c39345178a2e106a5f1c1a1034a2ee25f0c5410a7a2ee60038bb90d5d2f7e1ed817e97bb19cc32d8b6d02c62dfa393c7270d652f6e26984c708252f660af815b001d2f5e09b816304d61ea45bf4bd58826295452b8997133628845198bd507160e3c167825f1022259a5eac3350fa6210c167896504be0e42197c32f02960e3a455c8ab11621f725e9ca05147b2c9c51e457d8b7e16f42a885530fba15f400745138a262dda5e8c7bf0bf22f3e5738bcd96b22aa25e5c163032d2f265038bc795de2d725e2cafb0fa92f0e194838e97831fa43f8836a977f001c4d189a0977b19543e287c70f321d8c5bf868316f92ea65d48bbb800e2ee6560848d96322672241c483091a106a5dbcb5915cd2ed644e8b7697672b9c501cb5914052ec63e28baf94162d8c5724bad892a122420d4bab8b7a16fc2a785510d6615e42a9857b0fba003c2ec80e297531d4c3af86ae974f0f4429a4ba58eca1f1a5d1c11306760dda5d0c5d50c112e7e16d82af08350b5e5b982d716ed2e7633e85530c922e6e2eb800e86430c845b945558ae615543594b998c1618943064b9787660f5c1e88b9596e62dd4159837c97271a4c2a8860c9723036c2ef4b8f8c1a18ac3054b8d87a221b44684b8b8ca2194c34185dc971316a42cf80470ae1) (q (ReplayFast.packedGroup 6 0x2dda16dc2db16e50b6616c8b7285bf0b7c5bb431386262dca28fc37f12aa147a171c37f05d20b8a0eec1e103b9076e0f081da8a2b2e1c28a8b768943078429082e909410ce65bb833916e9146629089550a31142e5bb850b16f1143e5bc850f16ed146e1bf89550a42146a28ec37f12aa148428e451396f2144c5c346498c922dfa328c65116fd194e3298b7e8abf157c5be455196fa15445bd4b9d96fa2dfc5ce8b7a8ab7156c5be45ab8b562dea2a7cb7d0a9e2dea2aec55d16f9155e2ab8b7a8aa72df42a98b7a8ab315645bd4bd796da2f5c5bb4325864a2dca109c21316dd083e1078b6e842308445b745398a722de22ddc5bb16f516e62dc8b7a8b7f16fc5bd45bd8b7a2dea5f2cb7b16da2f945c045b58b6a2dea1bac37516e90dee1bd8b7486f30de45ba40b583c2162417480b48d3f1ee430785e11176162434f46a58f7205b430788bb0b121a92350c7b902da17842c4860f0d411a9e3dc88bb0b1217840b686a68b5b16b45bd409b96f6026c5b940ad96f62db40568b72831b06345b6418983122db2052cb7b014a2dba103c20716dd02ae5bd8b6d01562dba050c0a116d902765b6809d16dd029e5bd80a716e5028e5b980a316dd062e0c58b6c862f0c5c5b940af815e2dea04fcb73013e2db2049cb6d01262dca0c8c19116d902c617481e102da02c2059c16d03c21624059440985d214841bf834f1176102215ec2e9057917ee2fd8b7c8bfb17f45be462b8c562dfa2edc5db16fd17662ec8b7c8c4b18945bf45dd8bc217722efc60f0bbd175e5be85d716fd04c6115834f02da04c209ac34f0bc205b409a419383262db20cac19516d9066e0cd8b6c8c9f193c5bf45638bc2158a0e2c22b0389070e0f081c28ac316242b047218e422dea1b8c37116e904a65ba812916e1048e0918b70824f2df45b6812716e90fde5ba8b7307ee2db21f0cb7716ea0f845b943fd96ea2de41fe8b8287f72de45b683fb16e90f8e5ba8b7907c62dda096cb75025a2df208fcb6d023e2dd21f2cb7516da0f945bb47b78c1e25543db416b86fe183c0b5440786fe1484174816d069e101a205c37f05d205b445d8521081506660cc8b6c832f065c5b6419d833a2db2095cb7d02562dc2341cb7d16da1a0c5bf467f96fa2e0433f8b7e82372df408d8b74822b2df408a8b6c82432df40908b6c8d272dec5b6869316f91a565be8b810d2a2db2348cb8316f61a445be469797062db434b8b7c8e3f1c7c5c046018c022df23c1c78316e117fe2ff8b7c8f032e143c08b708eeb2e143ba8b808eff2df43bf8b708efb2df43be8b848ee72df43b98b808f931f245c047cb8f962e023bccb7d17021de45c247878f7224e411587868ef72df45b8877b17011e1649c87b90bc21e123d9cb870f662dfa3d6cb7f0f5a2e023d7cb870f5e2e02313c62716fd1ed63dc89550f691f363e68b8097472ddc5b68ba316e9235e46b8b82931f24e43dc8521117625544c743f196ee2de41f88b8287d30fa45bc43ef96f22db41f78b7692f72e1c4bd8b7893172de44c58b80880b2e0c5b6840516f122b645688b30fb935ee1ea83c902472db40918b749af3247c2094d7790d621b43c1cb850f062df26bac2810f361f121f4cb7307d22dda6b9c08b010e2dec398c73116dd35c61428089030135be21681b29adb1cbc3998b7b01122dba6b5c273028e05f2242c491090a106a6b4c4e306f9359e16382c51341292e0a3827302fd192e2eb864a936b26d45254d6589f6358e0a387a904d935862ea864a9abf15cc3254d5d833e082e1058b6e9ab705f46accb2913af2bbc4eb4d09819e34226abc7730d653556121823f09c2069452eca5d0825282e0a285090502322a4f9c7610f8526e619c850b075126b65728ae9137226b450589f304ce08b40fe42d385a6105466283a91aa7015c06c800e9aa30c8c18e802d057d353e1b3836b06520cb414d829f199935362a785510d661f7437f881e9a9732ec0c04bfb8ce219a45fd8b6c9a930de425f82489a2b34545bb49f7936a27da6a3c219042e1232696c1cd1a592ce65a48b3895832b043574d45886a0af26a1c7b1170e350627d8bea913b0a6418540af815e2dba19ec89d067930e661c81809a7f31240c04d3d93b2060269dc7590436090a69cc41b0fba34de232881e9a6b2aac5938b5a8757246c48e8ca8867b0cf41d54d3389f22592698c86f1a5f14fc2fc4d2d8d5e2b0458c81c9133a001a695cbcd0be934a610d821717c12f6e52e8bda82d3015c0b4460d8c1a2df21d7c3af16ed26464c880069a4f290c1c7448b8916125c20d4d1184fe34424ecc9b513b13496053809b001d348e20a841908b633141a64d2187562dda1d8c3b116ed347e136826b0392319a68ec1c909192be640f87dc933f267c57c4d1b996e09aa68cc6af13ca2d3455e49a18faa26840034a25887a0af24d3c9a71449345e52a8b4d13c9345619c83a69a27315c0c04d1189ee09aa687c413066a295c59f8a3287cf0f9c5c14d0d85a2342e2098a21169a2952106c20d04260164684c029001d341e04b80a3001d34161068b6e9a07170c2e28ca98d5e1f546548ac09a0323644a74cff9112232a62bc9d718ae14ca67ec0e501fa0df61be8b7499f7204c40385a699f321cc26f836a8a0b0b0c282839099ef20ac1854cf5865213fc1c74cf38bf22f344e84af995f2) (ReplayFast.packedGroup 6 0x12162428b788c972df43258b7e85d30ba45124b7b85d235125b7cb83189a2dda245c48b16dd2dce5bd8d2516e532e65bf8d5f16f5226e5bf889b17052e1e5be8d4d16f522665c38899170508361068b6e96eb2dd46a48b7093732ddc5bc89b916e9329e68a8b7485a72dcc5bb82d316e932765ba8d2316e50cf65c18b75067a2dda63dcb7b19ca2dba1a7c34f1aa22dca611cb6f1a0e2dca5fdcbfb16dd306e5be8d6116fd183e5bf8d43170105b65be8d57170105a60b6860f02d130465ba8c9d16e52fd66088b6e86ef2dd45bb8b8306ee2dca5f6cb7516ee33145b94b8596e62e146698b7497372dfc5cd8b7c96db2db46118b7297d32db45fa8b6e97cf2df45bd8cdf16fd2a765b68a9d16e52f765bf8b8319722df25e5cb7d16f6329c5bf489f96e6227c5b64bbd96fe2dcc5b68bcb16ed2ed65be8ceb1709284e5c18ce716d924e65098b7a8f732e0c63d8b6c8a432df45f68b7a8a1b2de42868b8688bf117c5b741e185d207842908be88bc31ee42f08939183522be4578b7e91672dfc4598b7691632e1c4588b7691472e0c4518b76975b33445bf48a996fe22a45c34955976a2e0a498c931170d24be4978b84848f091c5b841bf837e2dc2485c90b170d23fe47f8b8691cb23945c2495192a22e121d3c3a716ed240e4818b8691d323a45c248f191e22e12499c93912aa24ca0dbcb6f036e2dc20ddcb6f03762dc20dccb7103722dba0dec1bd16dd07660ec8b6e840b08145b7448796e6121c5b746458c8a2dfa320c64116fd18be3178b7e8af315e45bd457596f615d45bf457f8afe2dfa45acb7f16ee22d45c3449996de2de424c8b72891312245b94495892a2dca247cb6f091e2de2249cb6f09262dca24bc49716dd127e5b9849f16dd12462488b78893b2dbc24e8b7897572dec5d58b7c8e6b2dec39a8b6e85770aec5ba42b396ea0acc5b942b7856e2dca15cc2b916e90ad615a8b72862b0c545b945b78b6e2dea18ec31d16e50c7e18f8b7286370c6c5b942af96e60abc5ba42b196ea0ac45b9432386462dca241cb7309062de25cccbad16e502a65b780a916d9126e5b9849b16f1181e3038b7c8c17182c5be457b8af62dea0ebc1d716dd160e2c18b7e812b2dec04a8b6c81332dec04c8b6e812f2dbc04b8b7281232dbc0488b6c8447088c5b846398c722dfa321c64316fd191e3238b7e82b72ddc0ad8b6c971f2dfc5c78b7c82bf2ddc0af8b6c82c32dfc0b08b6c82bb2dfc0ae8b6c82cf2dfc0b38b7682cb2ddc0b28b7e8eef2e043bb8b7091cf239c5c2472b96f61cac5b7472d8e5a2dba3d8cb81170e1ec45bf457396fe15cc5bd45d596fe17545be46378c6e2dfa31ac63516fd18ee31d8b7e8c7b18f45bf463f8c7e2dfa314c62916fd15565bf855516f52e4e5bf8b9916f915de5bd857716fd16062c08b7e82c72dfc5bb816316d922865bf88a1170522964528b86914f2dfc5c188a716ed0c6618c8b72830f061c5b643eb96ee2dcc1f58b6c87ff2dd45b683ff17050fd65ba8b7907ea2dca1f3cb7507ce2dda1f6cb7717060fb45b9440397062dcc2018b6c91a7234c5c143f396ee2e0c1f98b6c88032de45b6840116e50fe65ba8b8307f22dca29bc53716f118263048b7c8c07180c5be46058c0a2df24c6cb7b16da2e4c5be473196f61cc45c0472396de1c8c5bd47258e4a2dba2d9c5b316f516c62d88b7a8e672e043998b6e8e531ca45bd472f96f61cbc5c0412f96e22df40978b74824b2dc45be812516d906160c28b6c86df0dbc5ba411796ea045c5b8411396ea044c5b6418f831e2db208ecb71023a2db20c1c18316d904465b8811116d904665be811916e118c63188b7e8d132dec5b6868916fd1a165c08b7f0d0a2dea2d7c5af16f518ce3198b7e8c5b18b45bf467d96fa2dec33e8b7e8d1f2df45c0868f16f51a6e5c08b7b0d362db234ccb810d322e0a46acbbd16d91a1e5c18b7b0d0e2dfa340cb830d022df2345cb8116fe1a2c5b6469d97061a745b6468d97062db43468b7e917723545c146a38f7205b42f0860f11761a8a4b6c96d170d25ae4b58b8692ef2e0c4bb8b8692f32e044bc8b8693032e144c08b8092e72e1c5c08973170926265c1898916f1261e5c18987170125fe5c1897f170925c65c389711709260e5c2898316f125d65bc8b8712ea2e124c2cb79170a26145c0497d96f22e044c68b82857f2de45c0897d170d08ae1a782be826708ac2f0816d02652f665bb8bd916d924365ee8b7691732f9c5b648b78c1e22ec4aa88b68b13255448645858b1216122c3c60f0b0d0dfe1bf88bb12aa22e2455cb8711562dda479c93911e519363268b7e87530ea45bb425184a22dc22becb7b0afa2df249ac93912692e463078b9097172db45c58b7e926f255449b496f92de2e1a113c22b044d08961158224849b09345b8424984922dc2125c24b16e1093e1278b70868f0d1c5bb434b869e0d2a1a0c34116e9327e64f8b7487470e8c5bb436d86da2dd21d0c3a116ed0d0e1a18b7486772dd419d8b76868b0d145bb433f867e2dd21a4c37f069e0d221a6c37f0699254e4a98b84874b0e945bb439d873a2dda1cfc39f16ed0e6e1cd8b76861f0c3c5b9431186222dca1cac39516ed0b565bb82d516e50b9617482e4861b0c345b9439987322dda5cfcb73173e2dd216ec2dd16e50e5e1cb8b7685cf0dfc17342e185c2))) (q (ReplayFast.packedGroup 6 0x6740cc815b17d1395604a80a10b62003c08a86049ca723d42b287089ca30c9c1b24e4f9c020602722c2811c89279e59f89e69c9b05940074e4b812e392616a83229c8f082c22f857703bd39163b08e438f86390661e817c9c7f1d8465d4d73865a246c44689651ae60e3a71ec5530b71265e3ea856f132e2bd271dc2c70586333271cc5650b7138de09b85650c992a2e58c8a8a9c6b32ac2a54e33828e04fc702ce050ba538c60438dec99db23d46764e299c5a2fa40cd8e29033938be08f800e9c5b044c0ae819895872b0c3574e2b8f621942714c11f02c2003a713c19b0332044c5b64e25839608026f7c4990645367e070864c93c30ab46cf89e09af317d42fc85c50b8e14fc2a089a094b31fcc6f7499d839607240e68007132a26745a68b19167629646bc8bf29aef0b5c6bb4e2395d61f0a4ffc9ff15c628da710c3cb010e05da70fcaaf14832a1c5204e1d86ce386e6c189d09c330b1c1844e1780ae05aa51dca3b06d5307660e838e9c2b1eb43594e138b86171c6344e118e5e16fa707c6c5004606d2706c0c91895382e3a3873f04cd38262668e0786520d9a67cc29b19f1296e52d84129c0b26945524e0393b22d7a700cc3d0f8d32ee3388cbb1bfd36ae0368daa9bfb1e6c1408dfc9bff03f40c04dfd8cee051461f4dfb834606944714a3b861628ec5ac8a2694a72d24529472780da1c9a4c8cb49132137e62a785b49bef1e643ca8df58ba631963578c65153d37ce57889d91bd937c61dc8d81828a05f260ec391065a3602539c413183a29ca6f4c5b51bd216f26f7c7e5061537b61e581809bd702c42df4de9805e158a6f2c79b0a1205141354de18852080a514cb4714510d361a6897e9bb71c6461f434d9b721d843a6834d0d02183446b8de511350d366f08db90eca1d846ed874d069a1f64429860b06fa00ec6f3c5611b8f1b64128434d9b721d846ed874d069a371c3058de58ff60df26e3c0e10bbd0d366f08db90eca1d846ed874d06fa0d346e385df0c150d361be8dc700760d342b084bf0db2092a6f1c7fb0ac137866dc87650ec237846ed832713120a5c69b874d0d22182430688d710a603842a885530a9e21dc44c834d11361f7427c8417097e052440b8c8b049601b40e18da69bc31d3432a86770ce219944bf8db90c1a154444d88d6948f2c9c5234d7b8c3e2bb62e0860895630acc6bd49d582920a5c27c88950f2e14c453d8a8115062d8c5938aef15622754576862102fe16443e24ddf82ee05f403686550cee16fa6eec32308ce083a6edc3791b7225fa6e3c00b01c20374304860b04961a443fd86d90ac136e63b08765025d36be09783789a6f34dc3b08db91b8d0e8616a83390742120c18e82af0566106c6d787dc9bb310f43fc822a9bab142c6ea4dd78bba19326eac50f0835374e5b9831e9ba3144c1d74dcf993e0de26e6cdcd056237240074dcd86fa04a608b8129001d372e24d83229b93045c6e04dc79a6e1d844bf4dbb87520e9c5b782b306e60c7c684c0571a110d3e1a787f9063934de6d887651b75327610882090d9e0712230c2d516de1f741b7805700c60c8c230881e86df348464e8d3706de0c726e2cc9f0fb9370e08d8dc186760de26dfc12d1b7b0ac41be4dbb92fe36e61ed898285d31fe41744db185a636c41ea89889b630ecc6d883cf078604bc6dc8dbb1a6d346668c81d49a6f0df41bc82af05620acc19c8c9f0676106c00787dd18ea0c8c6a9805d1a6d36ee097837d06f20abc15882b3061e0ce464f833b0836003c3ee8c9d08c2018c40f4db99b620f3c09783c305a60ecc6dbcb9516dd36d636c860c85b70b6416d800f06861f726d9c323063a00b46a94db185a626226a9c3a91aa60eba169c3b307b20f6c1e983c7025e0de41be83390676327c15882af0566120c20d800f0fba143c63a8daf05a60c8a6d7c815064601642354dad828e187a6d5c08b010e1cd41084da980da022c04386871b4f1cd42de4da5802a1af462a4da390320b926d0c1811ab2233a6cfcae31439367643787ef129d366e45388d69b331e343e04d978aee19326cacaef15da1f026c9c5fd0b7136465cc83249b1f24744a64d8d876e13e42984d8b90d221ac0934d8994522d1c5914d878baa36162c187dc9b072d6451d4d818656359a6bfc91912a535f616083909af715443fe412b8256003a6bbc2af063935ce4da8b6a9adb0944068824c9ac305240be4d5f855e35126abc05b05cd1e063c086b29aa310e421e831c9a9b17543264d49822204740074d45993e0dd2699c8951a65350e27b85309a4b1e5c27c8c589a4706e41044c5998b21f1268bc7c71a2b303c29a4435863e10d41914cc5823e2f62588c3b3198a2c444bf83db07ae0f14157837d1746047c5b6800f05aa0c6a683c2af064933ae5b9832499cf2dbc46b4b25823e044c5ec800f012a066a588c49507ae25fa57bc7d516222cfc57b4aa995ce2bac5ac8b2715522c946734b7f8bf214f45bf4ce790b2231c41e85f499cb211c5908b5916152aae5938aaa99bf30f40bc4cd385ae0b543ee800f006a1ff2668c11f16da003c16a831e998b0f444bf4a55969a29542094c4d9a2e104a5c1cbd903252e0615a832496ff17e42fa853f1a052dde39087290d6510fe21f86db038522b65bf88ad16ed2dc66bd8b7096fb35dc5b84b799ae62e02512cd6d1701) (q (ReplayFast.packedGroup 6 0x314c3ae875115813bb619580bb06cd3bae14e836a9ccb10d47324ee9952e2d0a773c2b106e53b96016837c9dc7136426b87829dc320ec4a64edf833a06640ad8b6c9dbb09d426b8edb876e350a76cca8b19b53b5e1ec808b1b413b5635886cd0f6e1f32769caa3146d3b462858ca69d9f2694766caa50ba13b2e1d783a1074d3b26030805f08d53b1e2de800f0af61aca762c0890b793a3e02b8e8e916f0e9c1d68819116d335e036809501261c6466b4ec391ce23942b04ec18ae632e437a85b69d7f220c43e8bc49d7b1d7c3a986ae9d7719f42a88602967b059c04c867d0aee2cf275cc009001a04c275bc009001a04c434181610126066a75ac121022a003a6a7c16705aa0eba465c3cd1196353c759ca4116553ac645788a90fb93abe5618ead968623f2755cb770b793aa6135826d042e08640e5848c9d4f01b40ce4ea582c205740074ea38f863a865fc88ce9d3f2efc4d28bc5124a1aba58bc89715922c5a74ec79b0f8539f6361854c968f19fc30485d71d062d245b98e7d16991be633e86490ca2175c5b986f88efb19f4359877d168d3a6e4138821133d3a6642d8e9790fa23326c0c3c71b013a560c0817f01d203d409f8c529d27094412781b91d23088c20d4e8f805e003a746c199033a05840ae8e8b8142003a2d8c6090b622f9a744c6750e32328c4634e87833206740ae8b6c9bc718dc2b98de29d0b17ec4254e838c1216c4740c6091742175c397857c90972ddc2da45b18c7618dc425860d173615442a785b100b21f7435988150e1139fe24d83249cdf11b41094e679cce39bc73e86490ae605b43048603019e00d40074e7d9cde18e43978b9d0b6d39be0318e6e9ccf1eb431e8e669cdf1cbc2de4a3b947615dc2b98e6701aa003c39785209ccf05b46f1ce6d0c0528ee32685fd147526ee10c84cf123e26ea678cac315822f141528c5299a318243278b638f5a05b25acc16d0d6615743064b4d9692194432785770ae6175c007816d1697154c3064b498f5a05b43598b478a9e183259fc7870d9616da59ec64d0bfa1cd42db4b31823604b40074b2f8076378a37cc6390c7a1be45ce85b8964f2c4c31c872b0d661c8c2de46f980c215dc37c8b198aa216e237cc5d50fba16f42dc881f0a9e1be4359472b8a9e1cac2db4b138c0e18242a78786961b1d9438c87c715ce2bac5018b57182a09144a781a316171b1c57d4b0982c202542bb8aff9796193257ecb6d001e20b40504af598222fb2579c67b0eca21ac07c84e307a606044e88c3b13ae280c5ab8aeb165209144a787c70d7a10c457d4aef8bae2b82571c7291bf12b86304864f0c9a1bf473a4ad984be1f1256bc2d71aa60c8a1b7c3e106dd11861fc846087430f8c1d04a9d84ea2a7253cc11319a129ae53c8a6a94a329e452849cd94f227324e3ca79138d278e53c89e2943f29e450f4a3994f228e24f6ca7913d92b0e5718ac295a72b8c5704acd95c62b4a551cae315452a5e5718a96951b2b8c54649cb95c6272a4f5cae313d52b2e58c8b1295432c645504a9596322a5250dcb19143528d658c8a3494472c645114ac9967e33c24e0cb3f1381104e59f84128a232cfc2884ac7967e2cf2562cb3f1661286659f8a1894db2d3453649bf969a26fa003cb4d000d2afe5a68b4a95232d3459749f9969a27e2531cb4914c52a1e5a48a9094132a1c50446f395de1bca066caef01992ab65778aac956f2bbc55b4a0795de281a55ecb27157926be59389ae93572c9c4d54a5f968e297a52bcb4714ad01565a38054932b2d1c4ca484796b2211a3facb590fe91d2e5ac874a8d932d6436444b796b212da219cb590865009e5ac802694df2d8c5374a6196c629824dbcb63136d26a65b189a8908f2c2c4234abd961a211a537cb09108d1fd657f87f48fab2bf43ea4a6d95ea1f52531caf30fa91d2e56c874a94c32b5c3a546f3959a1bca52fcacb0de51b2656386c894af2b2436446af958a1aba4e0cabf0d5d26fe55e86ae896f29b425b49bb94de12da22cca6308b126de53084588867297c219441394ae104a066c9c1019926be4df80cc80ab26ec02a49a9936e0152013c9a9004d26ae4d78026932b26ac0134007932a001a5eac50917a90dbe63a836e88c300342304e458ce239124d6c27d135931be13e8c6e9af3195c6bc43a1909a0e826ddc3ed1b752dfe32b8b7e9a9f0ed46a74e55828e39ba668c3eb19a1235613b88d49c6709f473345b38b663952713c0c51c6535de1f08d769bef1cfc6fb4de5850237925e5c67d1795357e1f08d5e9acb09fc6b247b9828e1ee21a7cd51069d34460a28d109a8309d46a04ce9850633a244fc67b113d0cbe27e832e9b4b0fdc71341f183e236924dcc3e313710cf61f3833c970b12545c24ba387ca2e8a6b7c0211add39ee63d857c9cf31c8c2da412b823204aa73bc1bb0d6539d63bf86b29ce7175c3264df1850237c4738cc3d1ae939be14087990cca30fa736c54f0d6539ae14e83649c0f132c7034e6985360c2a733c1cd0f2a09b2732c22b063d12ee0e3826c886f116c1278251097610dc20d4e638dee16e2518cb4d146128ee39785b68103020414e8a3a96c32d8c5b04cef8cae33ba730c1a10489397e2b585a69cbb09c41008203039607240d181a1091933be2fa8cef0bf12d865b089669cb7395c090811517b239665f4819a9caf) (ReplayFast.packedGroup 6 0x1a5c62280891f02366c036849f06460b5c725832500fe01cc1e782970cee25fc3cb84d91f0e1f74418814709f63cd4298859114f62a0c63e8cad181a33a430d87c30e7a03247674f878f2e0a5c33b82b7001e02dc4d284fb1e6a14c43868a831f0b3d3c6184f8192ee25fc4c484f90d2e3114044806d079e0a5c33b84d913aa363453d8c251f013e0e38986ae9f031a0424f832305821a5c46b8877028a0e42622cc4512ed3bee2778f7c999f1a5c6678efb0fbe2dba622c97f1ef6366c34b8989079e0a5c33b84d9028e13ec6224f7f9846003c0db82129df713643cb83cf052e19dc3e28c3f199e2b9c5788137028604f44388d83150a27642988535030213a422284ef01ea0eb45df832714b610841b14ccf89b21e5c1e782970cee1f1461f8ae715e22bac0a1813d16ae2a144ec8ab5136214c429a8181088a13bc07a8991177e26945448a5b199e10944a7894b10be256c48e87d51d9e3bea6cdc6811b353dee7bd89889efb11dc52d4f7b8d2e0f3c14b867712ee13e44bf84d91b1a34fc5408a8301d203d461d8c0d02fe05047bcc9a518a63d3438687131e9e2b043c687c29e9b1f147a687c69eef175c3034c6598ca17427bac2450a5e09b423687269ee70dcc7b8c33b18453dbe4f581d49edb007c4e1446186f20df47b58c9f06720abc15984609ed736fc6e1800e9ed313c4299446188c2106a4e1c9c302193c1e1678f0703a93d9e50f8a8e9ecb003c6118f6385620c927b0c7eb0b513d7e27985329ebb13b466d4eef89a2131466d4ccf8eba3bbc6674cd5999e33540bf4f5b8426082437d81de9ddf159c2b58eee9c831e640a38e410f893d662af800e9eaf17043034f5591ae3cec44d805b05660c727a9c91f123633327a8cd8306d53d3e3ae87510d5d3d363ae87510f261aba7a5c9b10b4d3d262a68a8b15813d1e0748bbe913321dc14b83c3069a1f1c57889b5113213e41bc837d064e0acc1c78149113522665ca88989e8b336c50d82aa9c3b04ec074832b1c3a05f27a1c80b0ae13d060038a209e7f159c6544f3d8bb2003a79dc8d7064a0acc44d4f399c96003a79bc75d0f2a2b0a79ac2811aea3cce27d8c369e63175c3274f2f947a2a02796c7650f2e135c27c8d8d14fa29ec5418a03195a2ff46068d730f72090c69989670f822474372870b158216f46298565029e03243114f2b8d62161a794c15518a52c662bb8b189e0f288c4f44d998f2e1f126b9c0ff1cc1073e0468719040608043b28d731e0e068c0d287c10f262b0c5608b350fd2256448f8a5b039e14141618c5301860e2a1a5c4bf069535ce3a98d988f7306943af82448d2f25dc34b8d73131213ec3dc80e5024a049c75a827509ae00fc04a88d7130e25fc43b8f031dba2fac29783c908da3922781c7650f3629f453d8a8314062ff46068d3b048a259c3e086bd0dca26fc7818d8f959e1c723dcc989130e35cc34b87b91e31266e3a88d8e8f7335cc34b87b9015606723dcc697050625dc27d879b1ae6266c746819d03321ee444a8ef700da0254056800f077a11ec05b853314f629fc63e8c2517fa2ffc6748e33072214144b382190436204475787151cb9266e34b828312ee13ec3cd8d7311ae25fc43b819d00da025405680a1001e0ef423d80b70a6629ec53f8c7d184a2ff45ff8965123a247c793815719d238cc282899a9e4f175c44d8f258aa2181a4cdc99b1896080a791c1971e4314845ec4f1f8a023c7648f89649e37235c4aa857c9e33067478bc1991e2b02845ec43b5876a307258ccb1911353c4e44a81570a121e6c1db8edd14f631f46128bfd19d209b41c7839119ea34cc4b387490de2013c1968453125607544f68b549e2308842b78a9513f93c3e0a68f0d842e09aa6b9cd73130d3c2e3ac8d8e9e1302440cd4f078342020c1014f05865603b41b34f0384ee1d942718243048a086c780c21717c535ce4c4897f1ae6049409384d712ee13ec75a803f04ee0454072879b0eca06b4780865f0f862bc45428beb0a5e0f242368b6d1c913c0634b8d9a835b1d9426b84fb04ee1e6c1db8edd14fa29ec5418a031b062d5c5fe8c0d048a090c3e0821b0432085c38c870d0e26264c56086af13b62cb46298d6f035a0dac65987e910e20eac44988f912cd3bfe0d182029df715a430c4d738d2e35cc0cc4ef391b2245a778c4b5044135ce4c48efb0cbe35cc09b89770f361a5c1418ef31de2056c5ec869706f20df464f803b1dfb177c3034ef38d2e0a0c3e187c50e9a1c6430480db1de53bc65788aeb15ca285455a8bfd1de13bee6b986971d4a3be6772819c9ae735cc4c44ef78012002c0b54ef1912a1424310861f12ca09ac2b4856b0b8203243a388410c0e18242e88ecf0da22a7c0088ac90fbe15826b9c97f0d2e0a0c4bb84fb1ae6197c09b879b09b23bc477b8a83181a1f1438c8e569def2f64298852f079211b404f8323074a235a778c4fb0cbe1e6c77b4d73931225fc0b183b70d2e0a0c4bb8ea50022057409b84d91db629f453d8a831b0631f46128c0d19d235cc7794eed90ee235a6b9c5090f3635cc38c8e331de21f0410f832b1dda1d74560838f10e2224c4cf4ef7912a0edc76d8a7b150631f46128cad17fa3034674826d0722188430f89670f8a115402785670e8e1c643898d189deb11ec62c4ef397d20672778c26d0e3238cc0e487c11ddf)))) (q (q (ReplayFast.packedGroup 6 0x36a46dc8fa512ed36a64c3897f0306049c23083fd025e0a2c59883f901ca136c4bb8461076613e42988a8118763ef42bb81451b5205da7dec677011634fa0c1c183130d3cb67de8a5a8317224c5e2418388c222ec07283b303063f24202818b024a3ad4796897e9f6f2b0c5a9892a9e5b00fc14784d70eca25dc27c8797112a2fac53e8a831406303412287c10f86067c385865f0b7a3cb47db4fc992fe060c0a4866508c203941d9898912ee0a5c26c817d180a36327e3c29f0fe93f165fe895e8307060c4bf4fc380fe314a0c1c98901ca11841d9897703061ca40928eb5007e06b2394c4f909b20a5c33b8d8d1a7e2a04541807300fe30ec606817d02763de20c1c98912ee136423088bb11a603941d98183052e36345408c3b1f8605dc03687291d56377e2b986b28e531ca42a78dde9f87118446988bb028a060a6c9c92d1295217e196885f06cd060e0c1818b1d6a15dc6c9864c9b3722346cd4fc18fbe1f726f9cdf30f893efe14f836a9f7b0cac5df4fbb8e6202bc2de4fb9867214627dbc06704153ed653f8a2906113ece48d883912993ec63c487cc9f5f2a142964f41828e13ec624cc4902f9399e0078c23056e0c926cdc32d10be246c423445d863e0c9422e82e69a2b1814324855d1c29338616789a7154932be48d894c9563246c4b24a3b9e820b3a230c461130d27567338a3b16991186230897692ab136c6d7469192721a44038807d134924e6074813d02f91a466f6817f01d203d40a189a488c31a44230897e91472cf4598489999c215ba34bcd150f851a46140869688c3118434889390d2e32bc4c48d9b11ae19943cb8b6f12aa228c2a88faf13aa226430385df1e360dda44cc06d023622641ea8b7293ab154433285b90b7e1c844888587156200341ea8087113227527d7c461127232bc34888d716de154439a85bf1b8631ea7ccc3ad00c20ea278dc00b001a02c2766c5531c9b059c7264caf88c21a4465788d69c870f3c332817f18762a044e78cad0f2e32f43a8875d187e13647c886e30c42186c7c5888b1d9932be23089391b361e5c34b86650d22262426c83cf10ee2dbc2a88e431f323c6c30686070e9a170474287c30aca32ba78dc69113121a5c072812b02323eb45b982d51e3624541914fad88f6021c61c4f9989b20f3c07c87650f8607be5738af114062a144ec82450a6a07bc0c04e438f2e199439a85b50b7e159402e806d18f602bc05b8e4302561834303874d0b821f0c657ccaf0c31390e3cb8665079e3e640a18e429e4f071c10849af848626bc502493992fe1a5c49c834d1e4e26247d2c89502921e5c3328297078613e43e18cbd15e22bac4da8a8513b22ad41c8838f17d605f43108053017a004c4e14def89fe247c25b4bdd815e37ba59fc5d50d222f74301812f166215dc3268d09167d3c9e7d6893908c21a4434b88d711363c9c2a88989078613e47d286378c0e18dc4254fa581ca04bc5988beb0aee3e945408da9187605da7d6c1450d2d3eae28489669f5332cc7a74fa3936a0e22781c9b316d1388652989db036533b614e829b09192c661c88ced12cd24e634b83b908c21a4446b898912fe21dc14b84f909b214c453d8a81150632b461d8c0d127219943cb81490c4205fc3e2856500da1c2c2de4939950230ec43b81451e062c647d1893901ca3882781c3b914f630941c88a81187603e40bb80451e0524e644d85510d2216c43038e750c6e24e27d1cfa31f4a04aa7d3c5730c6e2ed475d4f558722291c5084e4381f20a347214f2785260a3458cc89b0aa21a4458c812b1e4e181c63d8f5496331a4404c8b189c871d947214fa58d22026c58c4fa3913615443488f270c0e3e865b98f558c6e16e2230c46112ed3116275853088c311844bf468186720de2230cc450d02366c4c486971f463e841ea8d371eaa11827d1c08b1dfb3bf47b54fa1988a1a043cb89890d2e0a5c33b889908c2051c0bf8cbd187e30ec3ae87510e1a2a043578ac31f1613542648a5b1f3f11bc7cec4f50a653bd638c8ef49f33136c7cc4f9b86722e627aac69713120a5c33b86811b361e5c3e18af113b203947aa4f99852e1d943e18af1150a27647c781811f2f03cc5df4f55828e05e277ec0890116355e24f8e4a93ab0df43fd8efc913303946dc8d4a8d0325fc34b8c45069a19dc34081490f2e22544c48297078613e44ea87c309b62bc409789b506f20c9c1c746818d02226446b4a0b8f12193a44cc6971132022c4c483c3188a19dc43b8d5709b604bc1bc83271415355e4c484f90d2e0f0c14b86770a622a0461d88a1828a05fa44cc9890d02311446b88a111360acc44c870b0e32127c7aa8f3b063a2cc46118d570bae11a43038f958fee245a44cc4f90d2e0f0c14b8c45069a19dc44c87c7025e2bc45428bea988b31144bf4f8f8a6a14c423a846f1ef713bc52d4ccf81f2135c61c4c4592ee3e3c4c484d90d2e0a5c7bd8c450796022c33b8797199e1c343898f910f862b9c5788b57150a14d47c58475166e1abc7c9c91d0fd13e4626c829707961d447a78ac11f1a3e2c07480f51502314c61d8cc29f1f3dec6cd4f8b8a623e2c29a4f8d9a7e30e47c5c4f509de11d46594eff88f23bfa7c4c22114022a927bdc697188a022c7bd4f819f0230fc65e8f878e1a3d3a7c0c6770f221e2c7a786af0e263102622c9771312) (q (ReplayFast.packedGroup 6 0x11ec68b4319967e0b8c2fd85d50bae2f2c5bb85b50e4231ec2ba85770d6602c43ee86d3005a1ff2171c6071d9a2b820d6c167001d053e4bf898908c222ec09883b3035a0c641ff84030e521834304853b0b820b8c141865f09b222543cb8d8d10e229f453d8a830eba1d446cd8cad17fa303430f86191a661f140a781550ace15a42c7893b127e0eac67887f485c726241418461026222ec394860d0aa6153c1d9898912fe06b418c898d0c120ffc26c8403112a1e5c27c88d31b1a29f453d8a83140630945fe8c0d1a66259c48e8b190eba0b8c5bb8bba85c723d42ec86b30fba1b7c2bc87ff05c6110c7574b198aa6153c3cb83b30f821c2c5dd80df1632093a5ddc00f012a3b1a58cc8950f2e259c372870b016e036c2ec80e101be2eac3ee80ab0b5a2c6438a8d7317751ca64c4897f08c20ecc09888bb035a0c641ff84d90f2e1d34394865f050621c25c5cf4b15d521c660f8d8c8e5311841d98131117626244bf81ad0632100c1ff88d305061d3426c83b3063222543cb84f91b1a29f453d8a831406360c63e8c25195a2ff46068d3312ce13fc3e08919123a246c38586e510e239d42bd87290b8217ec2da856502ae188a394c6070aa61544394800e8af715ec04a85bc8e53136444a879709f21ca410a815719d121c63a687870d6a2b8c2a78ac10aca181c2df85c10156188c6b9814f1e511ca637280b70e520c9c42a80e30fba04dc3ff83910a0a09b475788fd009e1c547b78b428e530e2c1c7804b05860b1c67688fd10e20d8a18cc8950f2e13e414b866502920c643a686090b82187c55c8ab5150a2d9c29889431a650c6633282970f2e3e943e184d915e22a146c641ad931213e44bf8461117604c41d983190e520ffc20184d9035a1834304853b0b82175c5c586df0f360a0c76d8a7d14f629fc5418d9b18fa2ff45ff8a29181a3f843e0875d0ea22b045618b431f8e11ec046820103962fcc49d893f1e3a3bd414d899f104a0c2a7e3cbe90e4a3f1a7f0c70b0e322fa47e3ca13026e3a94136803915dd2e2e23081310e5222ec0d686090bae18345d088d30d6615742ad8ea5001e1f742c187b517153bd64158fc6835b262414184610262234c45d898906321ca41ff897f09b21d340d686b10f0e073c27c8d8d14f62a0c63e8c0d0f361f04385871917d2284c09b8ea504da06dc577c1c70415073e0ae8aee835b1d344c4897f08c21ca41ff84d908060c6427c88bb02620ecc73a828f17d629f45418c0d1dea1acc35a86cb0da21b5430385c1039e2fa43cd87c10e1a1d2c35781ad007e117a0d6c1ad01da3de607f89a48e97247410d874a839f0a3c27c8beb1506303453f8bff14f6309453e8b57039d3bd62eb8fe08e530c644bf898908c222ec469813107660a5c33b8fe30c1a18242eb8ef507f213643948d8d01d203d45408a83187630347bc86b30dbe05140bf8073134a3d347a787130f861e343574f798aba003c01f8f789deb18242eb8ba10c1a19dc14b84f90766022c77a86df028a05fc61d8a810a6614c423a846f099232cc7a78b129deb022c33b829709f21acc366855d0ab61b6400787dd0b061e6c77a81450f6a05fc3288c3b1d1e017c540820f1fd311b42994ef58cee0a5c77a4fe3863219dc4c4829712fe11843a68fe307f213647f3cd8d15063f966068e9c9fc719dc14b83b301162c4e3cd8b09828a32f218cc97f08c222ec4698131167e0c645848b13001e154c0508bcb0c0d2c4e0ae85d715c32c4c5704b3f97ce18345d08b9b00ba153c2a887dd00b61acc203c905103d0c664bf898908c222ec469813106321c8473a8b3f080e2dcc5e58fe18c0e3f7e36887868e431c842b985b50b7a17ec747864c967f39d459f8b9d95c61aca59fc5750aee003c2a98b3f0fba0aec3c389338da61ff218cc00b001a175c30386d10aa23f7439085730f0e16f45ce864d0dfe036406b8fdf06260c645c3891710aa23cc20b89329fbf101c0588fdf122e081c1244fdf85d20dea7eec5d70c0e1b443594e7382ca39ca7acc06d14253cf626b80f918912be62bf85811eb21f72171c00d0bb20b8c57c45798af215ec79e87dc9e3b247c48e8a5c89ff13fc78e4fdb8ace1c442d34fd9843213f41354fd789c6217c69d8ca890e321c44cf8b409fab01fc5df4fd3828204ec6294fd1858e3aba0e7c47b039d3f3e2b285a29f531c347d44fcd8e5a1aca7e5c05d103d3f2647287fc9d5309b40e48ea89dd315bc77488fc9f271d1c68c4f918ad2159c63c40998132369a7c6c2c70605117e105845f03bd04c609889869cdb246c44589648e4700a405843f1852e1994045818118762bac4bb87971be61f0c38687131f2104c6098897e83070264391857b0b7904c6230818307e60fc414b81310cca0f9c07283b309b23d044bb41318262261a6caca29113904c64bf846103060fcc1f8829707ce0fb407283b309b225dc09886770116060461c8f8d13a230ec23a8b3716ae2bac7a6870d0e261abc7a78f92826325dc230818307e60fc414b83e711760ecc736816702ca342409581310f3635043b2852115061c2c6ca4e6d88c222ec4698e6d025615dc75cc64d0bfa212a736c97708c2060c1f983e707da22ec4698eb91cda00a40588c7b0bae3ef6326864f0ae61ed2736cbcb0c9a15cc5bb8da99cda16fa0c1c98712fe060c093846107fa) (ReplayFast.packedGroup 6 0x6f47ad4259977e2ca46068b2b136a2c845018669208a296c2228391026e065413b80e50f8630d412c823ea08b2ca46068b2b136a2c845018423083e411409b839104ee1f0c12d8240a08b0654072827704893d567aa826ca08710542318c9ca0831704071503f9e5a0d8c1b284cd01e2123281ec425083e253a084c32b02111646334876510d6138c4688b21163e2ca46c18b57195a2ff4606836b06c6253c4a680ed084a210c2598bbf16a628dc52d8337088a112c4448cc1125a1e2c3a287bd0b22186281dc4231a8d34a613b866916422ca45018bcd181a08fc2fc8d931a51143628688871d42235281cc8d1119e21b44448682a06f0e4464688cea05f022c03c808506d60d8c0728f2d07de3a9a812c98b0e4f0c0417a82fb08da11bc23a8727205e4092819c0e5032940be046806d0e66084c0cf808b042201e40428981130e136c819902f12f203940938d4110d640d6797836aa067136c4c3866b0eda21a48194aad955a2ca2819c8d1182a2814818cd4704ea0902817c1c70d2a065409b898112f213ec6a3902d84ea099463f8beaa04b0234036846d08ea11bc03c8085204940ae4428ea29c5f044c71750299222254a61bc797186e1f0a367c20904221b3c39286b2a04f0aec1be46698cd219d4098472788da01b4046808500f211bc23a82fb06021c9c812cacb20461aca796c3291e59408e0dd872d0425407e091824ea03b2efc56180bb01921c4c29e87c7179e17c280cc28309f61e6c3e18ae715e22b945e68a15150a2ff429884a914b632cc4f58bbf16aa02ec060821f019209b42fa81d50de2259c4b18833128224aa658c4f702ae09aa64dca3d16b52b2e39282110426075c0ec90188e4f0a0c56581310cd21d8c1418727193632c2393c1310cd21d8c6a3846d0e4e0a0c6498976996319a43b18cb09e8727ac56181d50f1e09a26c9c7950e1a1efa658cd471b252b2e6a38675159632c464d8d939b2613b42918a5b0482280c5738f429b27351c80d84c714b62efc6c98af11e871f1c3e186e10f1e2b0a6c9ca09142a08fc05c826b04ca1e3c3ca8d189937351c35486ab0e2640740ea8cc90f8e296c5738af1177e280c50a823f19360902658cacb0cea30d45738af115d62d5c50a8a85182a26c446788d1106632c427684fb0a46296c65989a316aa06cc4b886ab0d8e364a658c6751a8e14c42638a5b13d6268c54b81b30d521c4c36281d50b3e09a430b8f42986b1f1c3e186e10e261e3c6584acb8cea1d7c3a98acb047232c40d987950e1a276c3e28a5315e213b461a4acb8ea61d7c3b287630cea351c80f84ed0a46296c66d8bbf15862b2c3ca870d0f8a2b9c5788aeb1406285460a89b1047a233c46880ed017220cc43a82670fd61bbc2cf501f8ea61d7c3b287630cea351c80f84d7098e296c66d8ac315961e5438687c515e22bac50a8c15136209a446788d10dde20cc43a87eb0b3d407e3a9875f0cea14c453e8a7b1506280c63e8c0d047a407c68c90218f2a1c343e2501f84d209943ca80b9177140764f289ed14aa3af426384ed203709042988a07940e2a0a5d7cbaf0f85332626384ed0a6229f45418a03181a090466487c6a03306e40db841b001e128c05b848ca02f21142e98ed3066d405609c8c52a02721b4466501184fe13ec69f500fa01e04c433c867b0e61403e338866d0e61243609b890d01f6356e6ad88d08383070420d500d90ce402e41488d0a01321e4803c85b11994016234881b0dfe1622686c20119f6114c0278d0c91e3067c0fe44418aee003a0e0c8f1038211021a5c06f00f62efa16fc0dd06950ae619d833905720aec20d82df001d400e1598374a00301b418f4fff839607246864e3782f238dc2d347938f1a1e4c5614ffd87ce235a7fdcb57128d3fe60388bbe9fef296c546854a9feb0bac1c64ff38aee3fc604d85bc9fdf14ec2df41318262261a7f6c99d04d93fae23d830a9fc703cc7304fe181da085c1214fc797fa24646994fa580be003a7bdcbbf09ea3dea6e3c7330f9a1eb46e386b298e32d5c5018d3b0486091410c82171ede2efc4a7894b16a631c27cfce8f0b691d2e3ac87a10e953e160ca81b71d493dbe3638431196115166a38a5b0a8a2b0a799c4f105860e42794c75d0ea21c345604ef58e32022472a4ecd8e262b0a745c0ab1cc71cd42df4e439cc616fa6c2c6070c6a16d2098c13112ed345e49a896e983f3e7c66d4bbb88de11d45f984ef19b52c660c080f5177d2be60558da6931b055449dc2c5072122ee2b086068e53131452d46658372094232fc5650c4115760a58ce888c3175c5f443f180e605040bf4319812a3a2a0a7caa3178904c609884610766234c45d898912fe053c1f683e707e6136414b83190f2e19942ae860d0c12197c1f8808b01d203d47218143177e26947c78a83181a1f0c7c387c48cbf19943cb829709b2153c2a9865f001e00fc35986df030611ec7d6853501d203d454189a51f0919de07a89a08cbf0a5c05b80db01c2037c5bb8bab00da051c721455d8cca1e5c14b84d90e9a197a18cc4d9063219dc04587290c1a18245d085d70fea1e6c49d86b10aba003c0b387b50ca124ee14b84d90d661b7c49d875d0ea23d3c5608f8b150230ec74a493b852e197a3facaf90d6615742ad8d85001d1ca633b82970e9a1b4e3cd865f9e661f0a2ecc7190af3))) (q (ReplayFast.packedGroup 6 0x25dc3b084fb0f361e1453e8a7b14fe2a0c6c18b5718fa30945fe8a29181a1f0c3e086550cd219642fb8ce904da1b9c17a8bfb1236247c48e8f2d07fe3e344a788d710ee229c1c78391018e0b1c19a8a3914cd3e3648e891b0dce1aec56189bf159e1c7423d81cb03d63c7446e842f178a0c0c403830a9e5b04c43b08873129e1aec8378d8e97f704c44b2894d10ee21cc1ff88d685eb1b9c3cd898909f6135426482f50e2a072c6598f1d139b2d145f945f7826225fc3b08989050625dc3cd8785150630343e186690f82196432a8a7b17fa31f427d9019026e17dc26d84d50992136417a812307fe1c5438781970142025400780b7139a247478e8c4b039609a24e6d03911ad17de4c4828312ee1e6c098897f0ec21e145418c0d0f8229ec63e8a7d16ae360c80c8bfb0e2a1c3c83783ff13120a0c4bb879b026225fc3b08785150630343e08bfb0e1e1c5479687c30cd21c2c32c865514fe28a453d8bfd14fa2d5c5e684fb203241c42fb886f11ae21dc453896512ce05440a5891d0756200c40886af060a0c2400b89a48bef1d844cd89931512273400180c50bee36742a549cd93262a244e08a9f0d5e27344a6891b0ba617dc29d8d9d0b7e152c1d5806d000200947c68158a0e325fc4bb878513120a0c3cd81310ec22a0c60687c30cb219a432a901901ca3a32837c79b131213ec0988761050621cc4a6899b129e247c56186af166a28047028105020603c411089a520db07241344e0599f22f044714bfb826e04c44bf876113120a0c4bb879b0f0a2a0c60687c30caa40645fd819b203204c44bf876113120a0c4bb879b0f0a2a0c60687c30cd21954745853b17f604dc32c8a7d16ae2f346c183f307fe05440a58873129a266c48d903306d617dc14e8e049e5b04dc098897f0ec2262414189770f361e145418c0d0f86196432a8a7d16ae360c80c846f08ea11ec5fd82f503360fcc1ff8151029621cc4a6891f1427296c6768bbf02060daa17ac4d907fe0bd23c2c9770f36262427d813112fe1d8480c82831a8214cc298847b09b20ffc09182f51e5a1f0c5788a150f0a33a46588137142641ae6e48be88f0b04c410a824f04921b543c2501993120a0c09883d50ce225fc4bb876109f61e6c3e18af113b2285454290630a6614c4237847508f6132466d901519d232f40389018a0d3135452d506789aa1232832c0eb177d418e03e80f70301418663a8322a0bf1434136505d810e0efa712c4731c49416e18483030fce0a6c6664c69818e12c4634450d8a0e143280ac13f2029363e4df8d8ea0b304fc82bc07119794156354853d18e5414e2a085a8a0a30cec1ba504f80761fec2b1504d903a01a42c3504b8682130a824c06d0649411e6568620a02f032c80b50458ae214fc2d150438432099281fc7990f85132e10c84caa077086c561503990ee2592817c19b1f4b084c10880cf00623e9255ecbe91425222e53387d5123617144458abca057066c0cc80951a9140967468d49012a05840cd4e598332044472c4d298f7a1f0432a86690cb209f40558d289e5b1954334865917f634a2753c8931f5534a6746819b023a3a92533c86f10ba1f52393c8fd0396112c10044cb8996090a1dac1570769165e121903b04890efe1df88a08a1b140452d42598e4e09644c442f58d1a38a2177c873207d096681286690e4e0c0417782f501160bec03c80850212096428683fb20722c845958b1f1b062d5c4da8bfd12f6221c82289830b2e21ac533836307160e3420f84a501721232533cf2d065640f44c887650ec2318a286c259204a19a4045872706020bbc17d806d0a1a064c09b8a67206e14244bd4a678e4e096446ac88712f5143612c8109204a19a4046808b0e4e0c0417d807900da11b4072853914ce049c091811f0ec6410c286870b0426260c0cf88691a522342286c5390cd2143475388d11652303446a4ea7882e14e4434851f12e9299e072825902124094334872706020bd404582fb00f2021481c8b21163e360c5fe8597930625ec4358887208a0d941b5841f1e590966236808b0e4e0fbc29c846d00da02340458727010a01e417d82f50602409408482590b2209dc1f786690a26143c285841b037a064c09387631d3a2bac60a8bef10d2260a0decbd902be06f22c8c3ef0246164212cc3ef0cd201b423682590b2e21b44688b29181a14e4289850f0a161e6c20d81b904261c2c3de87611305165e1f781250b23064c5ec815f036e08247ad84630a7109663348597119e2c845948bcd181a0964341859113050966334886d0ec6041412c459787de01b4533868302c6165c0c94a678b2222144ba459781ca19a4436876311a22c845948bcd181a09662fc859711a904268128669011a022c393830105ea0bec03c808500da04241f78e5b1d4e066c0b18bd90f32047408f859104ee1d8c815897482134094334808d01161c9c18082fb02120fec7148ea711121e6409381230ec609dc75141098e4e25ec3938983010a01e417d808b204a221c3348301119e2c7c5fe904504b22c845ab8d8305ea21ac533841f207a0d8c1b587610211299e39382f505f6023423f902f14ce133452a5045888a112c61ac79b12cd096681282fb0602221c39382ef05ea022c03c8085011a260c33488cf16422d5c6c1806d0eca21ac271894d1e0a0d8c2598258837b) (q (ReplayFast.packedGroup 6 0x422426d825a8b27164c2b8880b119d168607280fb01f224cc09880f301ce09cc2d08cd521264242671c81300a6338a849c79b0eca25c2848c7950f3219ec3e38c4115d604fc60a8007152615c44058821119d335609883db2111168607280fb01f21e6c09880f30b420f6c4bd45a192661e543c781310cf609cc66a875f2122169c2d0882d0d8a1f1c6208af104be05144fb81fd19b30f8424f8cd8a12319ec139909099ab2b04545901519a907460e8897aa1232a6c847cae90f8d07463ca878f01f604c433d80f301ce09cc12d84c709a608cc0e8871317161f1a845c3e119b3392c7b541d195822b0c80a8c5314b601cc27981d119b1096e1ed87950f1e19ec139908b0f8e1c4c5608ac3202a314c039817f190e274461d84f309da096c5018a8114b60904846c4230a69422e1398ae715e2280c4ec8a850a6214d427984ed04c6096c0bf824100e6108c24650898f3625ea7eec08b105a0f643ca878f0cf60efc4e989d715362ca42d185a70e262b0c46888cf0fd63afa499c7990f123efc2ea85d70cfa24cc3288bcb1d1e212a499c7990aee15cc2ba87f5001e1acc3ee8b93057624ca7dfc67d0c9215dc2b986070c12154c7ee800e8a070914121821b042e086456081b1035e336c6b3850307213d2644287a90c41199e23d87328cbb199c32e81309e7f219c7df4ea18ad23cfa5a5cea10f8929860908693169524a66a389290ebe1d4c7a44929848609040d2854d1512294c4c8899314c602fc4948a60a10f01b42d38318a1071e6c3cc88b4a04f193c32885db08813e5610282489baf00342bb8dd69cc71d8443985f89be316f436685b898e7003c63d89118aee16f2452c0fb09b634fa1fec687026200447ca8575130e37c484187631ffa398c144908712220ecc1ff83fd0ce203ec043847b18e6344c27c88a4922337c434388d7204e226c014803500661ff448885bea10f002c0048b7307f24216158845c9cc7002c63d8687210a00d47314ffd914e3ff2842cdf1130e1a1c81382f507f1420e6f88687001204a48139081a0f20fe2813c8d7204e226a639c293026219c446b8ffd07660fe4639847b0e2a1c3c4bb84f90a66344c5408a8301d630ec606817f0f8605043c68bb8a0ff11ec29a472989a21ca280eca850a653d662e980cb06c938061498e011c6137c680e89871f2a002c004868705ea2dcc6f88d490806065c32288d69be3002c4c3897705ea2dcc7ca85730d0e37c43858f589be304c407e86711be2229c83ec3ed11ad41ee27b8145189140c617a8402a03b4074818840320f30bd44c35031930e1a1c80e80a11f2a15d4818507594fa3d4614c8f50a06300240cd819d02c600cc17a845ca03b25fc4c3828d026219c44c483cf12ee1e6c6a08c0f13e53cf61e784f7028a3cf25f8cbf112993d667ac85bea0331d843e34f958d0e2ddc5b84f598aae1aca639c1310ce20a4c3e38af113b231cc7ac80fd1bd93d661fe88d698e719c414987c715e22a144fb89d908f60f5410182010a6614d462081810852113c252804901d612325b8c5bd005e16d255ec7190f89276e23a84d30a5d165e0be817f01d601c46294331836e002c0048be91a923d6c124841904510bee6a4819485eb2624141813120320bd41de83c912fe25dc27d879b1f2a19a44f98af115d62b944fb8a15150a26c45fe8b7105f60cc400580110b2e14bc26a84c918e60ce480e81371eb22af438c8e250402080c52a8a530092267454989db029a41540da501d8022002c098879b13120a0c33489f315e2285427d826d038e40745f481b70916082280ec98909f60a0c3cd81310cd227cc5788a1504da33a45728bfd0ec238cc0e581c9133a296c10f901c98e704c44bb879b13120a0c4bf8f950cd227cc5788a8509f6406450a8b7105f60cc42cb852f05ea0f241d990728b2f002c236847b17d206dc55e8209026e12ea198cb7113120bd41e483bd0766370419842fb826225dc3cd8989050625fc7ca866913e62b945fe8aeb13622bc45428a1515ce2d5c27d876105ea136c17d852f00f20bf4237847520ea169c026805104d90cc680c898905ea0ef45ec8b71026225dc3cd828312fe3e5433489f315ca2ff457589b115e22a144fb84fb0792003c01f82fb1eb22af423d87190a5e3894100820309aa13240e68a550826294c6598a93167628cc4ed8bf31c1e246c2d48c73066220ac412888a85f704c44bb879b13120a0c4bf8f950cd227cc5728bfd15d626c45788a8515ce2d5c50184fb0ec20bd426d852f05fa0bec237847508f641d42d4853d0a82165c81880ef18a92dc609889770f362624141897f1f2a19a44f98ae517fa2bac4d88af1150a2b9c5ab8a0309f61d8417a83c9203203945b88113023e136c007852f007e0bf417d846f08ea165c83a90529f2b25dc3cd898909f625fc17a83c9077a0ecc80c82831f2941de60689f2a0df072c0e68c7994aa31e27cac69d0262235c43b88a716de19644f98af115ca2a145fe896711ea3e5429784db20e63724091837d0746065c15d906e9f2b11b423d87351f2a3a2a83ac7130e1a3c745f987e915222cea839c4db20e3048c1bc506f812a003a81cc7d9193e373c1ba811f05793e1605585770ae6117c6a48f849f1b3a940ca4f2d803e152a5fdc0c102b11e1610c8ac30bef2d4c49642f5a0322624141813112fe) (ReplayFast.packedGroup 6 0x31d41d4833b15ea12241914ce381f604c41ed81d10cf609cc5ef8cbd187e273c61d82350e1631f454082670a6a071c23681ed04212bd60368c231bb62dca570cdd51aa5011e0d681d101f604c433d80f904e603943b287c315ce2bac5ab8c15008e1f7c4318ae115ea0ecc1ed83c70936338c4a787e3118e21dc60890911baa0ea464f87dd06460c740168ad699c706b407d81310cf6074413987650f862bc457080e501f2011c57a83db093605c41d98a15046609ac593c4e90a712bd609888630cf609cc3b287c315d630545738b57119a234465e88770fc604dc0a2894f07c2136c57a8c111ba92b8607d8131008e218c33d81d104e61d943e18aeb182a2bc450a8ae716ae03cc073817302de23443f18947129e12ac11984e104ce415c52d8043177d011e07d81310cf6074413987650f862bac60a8af1142a27645738b5701e6039c6d983c7028a3f640bf8047119a221c75f887d11062efc4cf804316a2099c10d8233125a2532023c0e501f609cc07380f901e604c433d81d11b660f1c0a287650f862bc44ec817f1d4e01b402388891d7e2efc1f8806f0cfa2c9c5e58ae0808f04c442b8ea700da1d943e18aeb156a2bc47518ce3008e1f54310882117963efc33e8ae10c863aaa753c06d02621d943e18ae517fa2bac60a8ab515e221dc75188cd10ae011c3108ce30faa20844018bcb0cfa3a9c30385511d61338e51c89a5008a338a023c805008e26826d9c0fb026219ec0e882730eca1f0c5788a8513b206b407c83e11d960f6c26d8beb1a8214d4274846d1b6622ac45a82b32092292a6d9c3e1212236ca765c0fb035a03e40728ecb212f425c24190911371425e1f08c11212b375429c4ecb835a03e407d80e507c20e8e1d1868109050e8e1f08c111baa42441d18378995f215c65743a387c20e8c19d909305623b2c007509387c20c72848c3e105aa3daa57ac3e115e9415e135844f04cd3b864198ee09f4f2d4466d8425207a252c419892c9ec30594611800f1dfb0ac418d8ecf873a0dca425c3e1182106b60e880fb026219ec07980e704e60f640d6876521221f0c5758c15109631fc82c89a512f621e443f87d49d7b0c241838421055931fe414886311a1212e33d82730eca1f0c5788a8507b2136c5f5853509e613b423a8a5b19b62efc80a9056835b06b44b8459388ea14d212dc7c50f861c3475e41ad81f6164c09883d903a219ec07980e704e6039412d888510f2221c43f81ad212604fc4258007134a20b454987d50b43168438687c515d630544d88f6111a1168675e85710f862bac60a89b10b4106b6036808b179619f43be86070ae6154c3268e730359096e07d813107b2074433d80f301ce09cc12d81472126022c03889a518fe233c5a58ea3165608d475e8a150dce099a63fc0f301ce001c54989a5028e03ec09883d903a219ec07c8273104620a477e87d5119a20d47678cad156a2b945b38d751d3a257c3728ebc84b703ec09883d901ca096c849806d0116021c33e877d0e6a15cc2de425b81f6164c09883d903a203cc072816f109620b412d484b826e19f43be85730c9a212c2fd8b3e8b27074407d813101e6039c43b8593212231fc0a38145115a19f47d38fdd8aa2212a63fc0fb01f2039c079813103a221dc7ee909101ca164c1ec867b04e6424c0388511177e28cc63f87c31d462bc457582f3156a30544668ecf19c6150e2a188ac98ff08d411d898319d231fc7c7509381f604c40e8867b04e605fc65e89cf046a31f46748982a1230f6433d82730eca1f0c7518aeb104620a460a88cd10ae1f5482c89a49fbb21dc07d813107b2074433d80f301ce09cc7d089710eca1f0c7518cbd15d6208c4148071182a269446688570fa93e860a3814511693bf65958b1f165228546568c0d0c4215bc37186ef0f7e08d41334ecf8c422ea430f4ce3942a26d47ec838d19ab20e419a4ba9906e3b3c3568991000e2c3c54988750f9e15ba2c9c87702620f64416808b04b719ec13988cf16963a8c59587130e1a1d4c4ec8ac1202a05fa0e8c0fb026219ec07980f901ce09cc07287990f2a1e6c0e8887721063ac41e381450fbe096c2a1882d01163f740bf8ce3139e274c6128a2907220c1c184844509fa10841568a1b19b5150e33e85510c6d096e3cc879b1d62096c33e85510c0e175c7d0425b8f36420c0a28795026219ec139897b09ee150c643825b00e62ea22a1c4db12e107463cd897b01f604c407380f901e6039449985430f761e3c3ca87131582314c01f82730cf6286c80a807303a2163c3cc8ce30b26167c1e383f1139e31f4028825b09ee08cc132459387b205fc4e989d714522ca4183830911a210843f682ac83a3039407d80f91266039c079878f0f2a150c3898ac118a601cc56187bb0f3604c42c983d9105a07422c9cc5300e600fc80a81310cf609cc2cf83c707e2164c4e989d71d7e2a6c59488270b43168c3f588d08b3f0f847b5459380e619ec13983c707e2275c59488cf119a3a6c41c8c8b09ee42222a1c0e501f603e449987950f1e1e64098867b01e6039c13985a102e6022c039816f1322001c4d28bbf161e288454986af1d7a1f1c5788aeb136a30542c98543104e20843ea859f1d7e233441c838d071e1134167459f81160f8477e4543826219ec13987c715d626c460a859f11a2233c2a1883310ea))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c13f84fb130219ec3cd8af5167e3e6c05f88410e8a17445528aa1138e2d44086892b002612ac6434b3f8f3613ec55c8cad156a28545428b1f15ca2d9c135826d0a66233c3e287c312ce1cf437384490d6e200c75745b18cfa16c459f4af589f609fc02382d3028e22144b28b6b16ce276450a8ab5182a2f7c135826d1e923e6c46680130176010c5d449bd90722682119cec30c15011e07d813115ea011c07980e7046626f44bc90a513013dc645582b31161292e26d8beb18fe14d427684f3133e11d466d49bd808e03ec347823302622bd41ed80f301f2039c13980e5137a292c390814512f242b4741c131110e13dc397868f0e9a1de40b68e8309b615cc53e8a7b150216f45018b57184a2ff460a8caf07222324431909f1ace086427f80af048240b43d081a51a59292e09883db149508ce07d813115ea0f6c02380e5216208cc7b887211497292c4e78c3b195a2a04741868f026218242e089791f37197444290a89d071de45a6cd4112f11c8634787211d0622b40b68e851e491c863478b3f169a1c840b64f71846603ec0988af507b6011c07980f901ce09cc072814509ee3dc432e88bf11863dce347898109b62fac53e8a7b16ae30947b9874d21593dce1c7894f129a1f8c42184b3213d3dc657a84f7028a011c07d90b1026209cc7b94233a1622bd407d81310cf208cc0a284f7216508ce07d80f9046604c441680e507c2347645882b315af373c3ee490b88ee14d2458c3e106f908ce48580fb026220b407c8233026e051c0a288b307c20b5c6908339173235dc191831d08360ac44838fcb016508ce48580fb026220b433c90b115ea03cc07c80e7046613a427d84f711620f8416b8ad71f360ea2119c27301f604c457a8bdf18762a044e78c7d07b603cc0738c870a6608cc26384d308e234741324ad784e619e45ef8c3b15020f6c1f082d706460c7415880b3007e2efc56b8c870a6611c40e84ad789d213ec4588ad6921703ec098882d0cf242c457a804701f209cc24f890b1ee242ec27b908aa17704c47b9cbdf18762a041ed90b89ee304dc0a3814511660f8416b8d211ee20c8a485c0fb026220b424f8827104219e48588af5008e03cc07c80e701ca242c859813f028a26941f08e4b0faa20c43ee82b31cce0cec1b9490b89f613dc48583e11ee60c92859c27301f604c457a8bdf18762a041ed8047217142c607d813115ea0f6c02380f301f2039c139806d02ea05bc4de8821105a209c0448073093e26945df87d5106242cc3ee82b306420c9416090b107c142e65f58980a167127c09890b306460f8427b8ebf1302215c85bcbeb216b301c46650b385820b5c858c4f71d7e0e44612898114f62faa4dec047144a05bc0ba806d01f604c457a83db04e6039434785bd0aca3a044bc84fb0f523d2455c8a15150a09ac1198530811f26444de808e975714541d440e185661f7206dc60d0c12154c00780df01c2036c5d550af839207ea856cb490e5e1f32855c4ed09e6336a854c7a91b59242e399890aa14b136c33c83db04e613ec6a08a81182a233c468909710fe218c5e28bbf027e01cc643490b87c20ac415782b30a2a22ac485800f067642941d48b2f18ea0c3c18886b10db23b260ef820e921714544558bed07c23e6464f83390fba106c48584871d9142961578515056622ac5f682b1214a036c0e287730c15429e46788d110c63afa852c2af056614541f088ab06760ea4187831104251d663ac876b1585428e0e4826c86671f5451c8332a1431f5448f8cb2a13f0e3c1c8833514662b2416685109e07259c781826ca13b01bc6295043878e233442b8ac90faa28cc4d2814504e601bc0e4817f1916273c19a8c7d2085426e42b88cca133154c30245cf8a22269454f85cf0d5d3a0633f857302da3a02525c65d1495425e42b88791191415e5b28964814b154c05285b68b9f173c3a54a1f855a287c3ea4b4d8cfe05945a64fc1826221dc43f88790c9e19445e285d50afe3f02742c5731d093e867428c989ed70f8c19c83729d97298c6b38a171d793a9e42b89a09b6705fc671cd5911a133761f18499175f0abc84a4b0f87120e4441f833495eb011c4c548a1905a23421d0ca15165508ee44382be846b0f1c45041ad8cf23372023c0f301f2039c07d80e5035a08d402383e10d023dac6088379083600fc2218bbf03a20e8484b41d1898e134c52d4047846a08cc11d81d101f604c433d8273008e0e8e5d78d10846b074407d81310cf609cc1d183c7028a011c27b853114f62a0c63e8c0d04d608d43e14047828a03ec09883c701f2011c0d681d10cf609cc07283f506f20c9c4ba88870a120e3c52489b3181a338c13543a381f603e40d680e507c236cc1d18db310ee011c0e880fb026219ec07980f901ce09cc1ed8af5028e04fc7d088ad132213ec3ef8b0f0a6229ec5408bfd182a2594466883510e92bd607d813107b619ec1398af509f614c454189b3181a33a4671c2351d392bd607d813107b636cc0d680f907c203943408c11083631d40e8867b04e622ac159837306762bd48008ce29b67039407c81ad01f60f8460881d1026219ec0798273212e0f6c6d984e90a2a14c479a8a7b150631f46068e9d0ebe08d43a98ddb99d209a480a86e7158136ce07d813101ca03e40d6909707b60f8434081d10cf609cc5f6841b026e) (q (ReplayFast.packedGroup 6 0x31f46128ed3071e0e444038bc52086279419780c70f4e09943ac84531aa903461e3814501a2011c139824d02fa30ec54082db13020c566a0898a849b034402382730d4a0b6c44383c70a12051433c8673131609343a6816d0ef21b7c26d8d4114fa29ec5408a0316ae309461d8d3b048a090c657839102ee3dbc10b8045129e023c4318d66849b0b6c4c080d10cf20b6c32a865d0ce6262c126804704e6221c1e38509028a350453d8a81184a30ec60a839102ee0b040368bcb062a127c191832106e22f9a18ac3c70a120514443838f064e0e44352840b0a0a0b1c17988c9212e218c3018ebb06ea1f546b38553057a0cbc20e8cb2849b011c13986a5110e0f1c284814509ae3b6c53e8a7b1502360c6128c3b071e0e440bb832d065601140478f3f1acd034635282db110e0f1c284814518f20934068877b0ce621a435988cd165627644da8a850722262c13f8bdf0a6214cc036804509aa11b42238aca81a30b6c39983c70a12051418a825101ca034218ac50905b631e412687330d4a221c4c58fcb078e09fc18b831510d6136485a8eda862f09fc0db81b91f960f1c0a28a7b139e14cc0be823508da03940368211049e1acc0e181d70836088c007431584fe0f1c0a28c7d184a0e3c1c88327062a233459589d9150a05f411a85330a6202f4022841f088e1324246431584fe0514434812f049e0de41bd821508160c5413283171e4d09363bb81bb049a0394128424d83761ddc39983c7028a0346128824d042a0344106846d093a09fc2998a7b150231f461d826502ee071c036820a98f30b6c4c04aad8d621eda395c8cd155a17e2352c2db0d4a09fc4c546a585b61a9432a86790cba19cc685877b18f201b403d900f1f961ac40dd8e470e5531e66858f030d4a19cc44383c70a12051468790a502ee273c61d8a810a62136463c50a58d4a19cc68582db0ef6197433c908b81ca16c27e5c65d0caa403c79ece150f991b062848411123e13fc4b0894d12921e9c3d086c11d5d31e626484d50006221c2848c7d184a2ff41c7839118f227f466d8453109209943d0822098f3000c51a83350fa6210c4b289610f4e115463c4e81968a23f2687c001078e0514687817701ea08ca687c9cf1876275c6128a8116520e3c1c885330a62111c20f84a719b6294c5118a7109ce0d5c464880705e20b3a685cf030d4a19cc32e86790caa000c16d8887078e14240a280f31d02342c79e8177139e30ec4eb8c2515022ca41c783910a6614c476e88c9088e107c26388391a1d3cf616d86a50ce63a0432e86790caa1de479e4d0b8ef203cc0008d0b1e7a05da685c9cf1876309454083910a6614c4403844705e2107c2638d0b059d3cf6036807d00f627546f18fba9d0303cc78186a50ce6197433c86550006004416d8887078e14240a284db1a8229f453d8a811406360c6128bfd1876305469d838f02ee01b403e807b002e0054807823d048a12c43b58f3d118631cc7dd836b02363a0279ec8c9212e21ac49f833512ca28cc3d389c09e070b6c4c54ed384361e841354d1b888e114c0fd46a585b6221c1e38509028a32dc4e78c3b13ae31f46128a8116520e3c1c886a504ca233441c8d1a9d8706bc3b4823e9a37114c00088cf100e1f845368a21059e0bc4597c53313151a9635287a1110e05141e38509196e273c6128391071e275c594800305b612c446788cd100e1f8441c8ac913f628cc11083351e7a21ac4c24af5908a0cd476985d28d4b221c0a283c70a1232dc4e78c2507220e3c4eb8b2917fa31f400186a504d5214637881d48d4b12c44b288cf119a1a943a488430fc2267c5648b51146624ac435833485b7221c1e38509028a19ec140879b05b62bd43528849165e214465b89cf187631f45fe8aeb1bca09b44b38d750e7a1b9c35b8eae996f0f1c0a2817d002608d2597c79b050219ec44383c70a1205144f2838f1492275c4d9817d017637924f2c0bd018e346c0be4851828a142444382810f362bd442483c70cf61a9442882c5000e26944f28b2f071e32dc4678b4b1656276450a905d04da376e37381d4996f0f1c1798829046a1f544eb883917272ca44664b2f878e292461289d7163e08d417988ce95eb0b6c3cd82810cf6221c1e38509028a40dc1c88a49148e26cc6068b671bca09b46ba89670e7a1b9c35b880308ae3aba428c79b050219ec44383c70a1205143528849147601140278235109f32dc136484988aa114c78146a5900e204446789670c532ff458f42db8f360a0433d8887078e14240a28e9d16263a8c5788ae513b228544da8bfd02fa3794136839112ce004c05d804305e6201c22a8a3a85a71e6c27d82811bb508a61f08ba906f20c8c16d841a83b312fc06e82288387070c359873303b20842119c04705a61e0c0728af5130609fc4b884fb13021e6c42489532052243c47288e7109e085411984bf0d660de41bd8299165e183430586a50baa18a45c986270fba1c2440f81c705820c34134882d011628445158306909f011c3c180e5049d08ce02387831092254c0728af50452002c06f8232909303940238af512e226043c18ec3126e1f6c427884910a2182430586b10db21a943da824b0452003406b85850ca53b0e07280470f0613041274ba987c21a02428c84f10a2182c597837a95eb260c023897101ca1e0c2d88885028e) (ReplayFast.packedGroup 6 0xc9421d8f5a8a1f0f4c1f484990a1e138c1b58299209209fc579898a991302bc1924c1d99c60602287cdd507a609fc0dc850f00da02bc61186791ada06043a68c3b15d63a744c5450f9baa06e428783e90932392c7ad4be79c2a19fc3e64b798e8a251a0bdc0f700fa05ea589c22304912bd61f1853892d31a1479e4893910a23323bbc7770d650a066ac88cc84ff09fc140898a879732e435942d3a0f20b4c43683cb01fa25a40be90631bfe38c409b8139027e2efc4f28b211652280c5e68c0d1306224c045806d01fa2de43428af50bf217d429d85c10b6e3b042bb845f06aa067c271824495eb1d343b687cd0f5a38541aa81bb0012003409a825093cb2344804900d132b208c5e2496998762bac4c5898311271e6c4f9488d8be617d435f854a85a721b41e580fd04fe13ec44684d1098a13644c082d30a6611bc66d8cb31126234459589d902fa418c80a48938796208c41483010faa06046ac9008911b13ec13f886d079603f4298901114fa2a046c18c1506d60be45c6434d92362582169c79b04fe0f2c07e8a7b15022a0c63e8c3b181a05f483187c30f8a04e480a875b0ec61d3c4fe822105a50a96361854a854700a41a68b4901162c4a0c5c5410a7a3074561818a843f11e4151830a83c7279c1a68b490116346c01481310cda05145f3817f13a62a6c51489cf18fa27445e6850904d609b40e581c9039a25a4446889303c62794075821d043e296c5e28479054633da0f1c1cd03922a6c045866d01ee150410f8bc510560a940f1899493cb2efc4d28bc5153220ac82249698a1205141a68b490116346c01481310cda2f9c0bf89cf18fa09b40e681c9039609ac4f389d315362ff461289d1179a322c4f2839109620b1c57a8c890e7a1d244b48e77043e17d451b8cd49cef03dc5df8eac991309ac57a84b104da07340e4866d1bc62f8451b8335107217cc02380f71a3d2bd6258874715e9279e1a68b490116346c01481310cda05145f3817f139e32b46128c7d13a614243d488951ac626346d6862104d6322c4f285050b8617142b384b117c20cd451989e71382104c28881d503520a8407b899497cf00a45f34b4980522f9c5a4879b0052262468d8131069a19b42848c890a622a0c83b897e991300a44c48c89099225fa644c02912fe2d243cd802913120d346f28073011201fc0368d1b026219b428481451c8a27cc26c80eb15e2127c1fc8bbf136a0c8c51b82c1161d27960a289e501d60e3c644817c831722340c54e478ed2069411f4de3952e378a6fecaa315861da429e85f90be220dc2e94de580522c4e5898be785022f9a589c0291626261a295c47709a214aa10fca97043e378e561871720a9087e10f873d0e8e2efc2a085f09627346c0148131069a19b40a2817f18762a044e78c7d0a1226243cd8dfd16263794299853104da1c4c386874f0952107c2248a5c9027201c40985a29a3700a41e189889a1f1db4439894c9a171db41224cfb89ba0daa63ccb5512550d361a6802920f10d360148b4913120f0c09886710f360a04284814518f203dc07580fd07f225fc1a689f316262bc450a8a8504da14cc02181e9011d31e60148989078604c43cd81451c8a25fa5f3c27f12f92d260148986965f1cc40578fbb159715dc2b9835494770f0c13f905d08f6315a510c211042606ec0db86b303ae003a352c8650fa90d5673b845e85b719747a44279842a09920bac22d03f5034636381fe80531a9444383c70a120514068827900522cac4ec89b5150a0e3c1c882c102ea07240e582db0ce605f482e823501d603f451d806d03d21f3c3e9909f0946129c5cc852b07ea0c8a16dc0d102ea07244438145078e14240148b2b136a0e3c54289d904f21a9416d8a21008e02f44e183550a62262a510c17703d22cba0bac887028a0f1c2848029165626d41c8838f150a28544fb89d901a209e435282db04ca09b425880c70f4228844c0817502ee01bc28889fb062a08820bac279008e05d411682211a3607ec4fd898b08ee104a510c279078e05140be8235008e01bc633444190522f121b8c54b0be10cbe0e688fc80530b6c0148980849b33ec2d38a6d152615c2014c2db110e0f1c12686550cf219743398029119221ac19782730b610cbe16d877b01a209e435283c7028a0dc405b8e83131500a616d86790e5e19cc32e865501a209e444383c70a1205144618a2100521d343bd816d008e138c36f85730b7a01b40bb89d1139e280c6c18c25048a0dac1c881a50fce201c7eb40298e5e16c401485bd1bc62752014cd09005211042a785fd0b5a0cba220c6030b6a03542204a2594da2c0c4174a2185b609cc2d882db06e202dc13980d104f21a9444383c70a1205143bd8f7313150dc6139872f169216c40b685731d0a32e47cf85bc865f385464c42738e5e2cc42bb8ae30b7a16d470a8d090bfa3262126c0d104f21a9416d8887078e051446788cd0fc221a442b886b049a1dec0978273139e05f411a806d01122894037868f138616fc29080b70a9e3b1a139c0d104f21a9444383c70a12051463e8c25071e0e444038a6d0faa288418b80c704e6114c132431787220e3c4d2909f009e12c41324273900e034413c83c70a12051400289e5059e1ea441685b0849b0f1c44388cd10d6215c46787e104f21a942848145008e05f44e889cf1406))) (q (ReplayFast.packedGroup 6 0x884428826e99eb05441629036991b062c24e8d23066210141fd898310d625ec4c583ef08020ecc39a80ab0422071c64686891d4a06540888c72991b221c284879b0cc6055c78888cd191a33d27dbc66f194a27ca691c18b07de10144bd888707f6260c435898b0f3610041d9876504ee34a439a90bd0cc619bc13b8d290156348c749c52118e604542c84e1f81ca362e09b81949a5320b433a8ea29a471954349882d1d452fe620888fb1f6d2fd66528e9c97bb211419585d08b231a0c7c6451f8b8232620dec76504ee138c4688b211652280c60682452182039408287990d0606520c5c49d0a7225ec5fa89890316260c20a8417093a147c0de81931b162fd40c58415093a25ec20b851f037a066c32a819313161e6c4c4859113062fe48608aeb182a2334468888517ba20b470f4bf9931625ec3cd8bf51312062c2c88983093a06e46918d49024a084c03287610e161cd41918d2917f22fba5fac989031616444c1841d082a105c24e806d015202ac5f490bf105a262c4bd86690f3623445958b1f165228bc5fe8c0d218214e40dc81111d2613a428f874d0f7a2fd438687130bc2396c4428cc112ca3c7422a844b061143163b28c2ea17f262443588690a72370c28f897a831712740c585388977285425d502f858211aa72dc6831cb52f7624e8735015640ba0c5c97b1306262c4c4849d09d237540c58735015608440e384630836128c25c8bdd218642fc817c689205e3a32861c86b10d2049c1bc50bf8cc60f04443879b1e2242f64668bf921812f7639a849d21762f72788c157110e0f044668b2b163e28544da8cad17fa09bc1c8898d1e92187c4b380c90e8e0b1c3768f109cb321ac4348dae831725ec4c48dd5110e13a44c5879b1306127433490bd0782416c5958b1f165226d46568bfd181a259c4b2891d0316055c2828f450e261d743de418b8f3619a4443905b165230348608331163e2ff44b2891b123a259c59589b516422f346c183c1217e3a945f48e59016e1a0c3b088691a521c3438986af1382271c54f85d30bea17bc00f853f17c2041c0a8818aa18309dc66e50bf8cd242fc3cd83311d4a39640c9868301ca1d846948cf91a621c343898f1d11f20eaa85fc79b1c521a0c4f982770662048c7528192a17b37545a48983093a02a41088463064642ee03282e703be1f5c40d86b111e6245a82dc3c11fa320b44674f45905a19a40ab90551fa240da710c1570c3d335633483c1105a2d2a2c8c3b3082a105c24e897b0a72147c66a841512f6105c24e83b3131214e428f83cd0b222fa40898dc08b2310544bd84170a3e262c3cd89891306107424e81bd0326066c2c880e51b72049c089811f0caa09dc66e8869001e2b9c01f8bcd0bf214ec71087350422019c2dd4e2190d22b9c5e685f50bf22bac60a8a03105a34c429e85411552231c43f8bc513462efc0d980c9047d387e20a8cd58152335262ac36b1c3e17e230ac4d90ec21a5a17bc2f708423d12309c3d104ea04143098245140a280c5558a3d182a29f42fc85f506d60d9c46688d10a6214d43f98845084212b440084f31999184e1e88275020a185420884f30c2614c453e8a811406360c5e68c1504860dac1b385f90bea233410d8217107e1fcc80b85d315463afa30ac3d104ea041430a8aaf179a28245208b2109960dac1b388cd11a210b441f87e71002333230ac3d104ea04142fc85f50d8a008c30a85310a6a13b42118cb31c4211ec85d836b1b062c8446688d1107a1f9440087d48c2b29f453f8a811406360c5148c1509960dac1b388d12176211417682f910460bdc82d461387a209d4082840d09e614c453e8a7b1502280c6c18bcd18fa3054121836b0bf217d4466821700421b1430986151d52314462a50bb804610b43f98f44a1672a145574bd18ec62f441228a0514062aac57385f90d721efa5e8c6bd0d8a2f42858c6590e9e170c2fa4c2b98562fba703ce07065a42b674d8cdaa153161402e80690641317e3b1866f051e317a852c2950cd20f5c046853314fe185c5ff8a9b04021bbc2d350998676046c1b95095852a1c643349048a0ef0a545a550558cd222242b387910c4130ce14d84791dfe30cc185504991a22fe43e24617905a023438c866914fe2a045418bff14522a6c60a8c0d04020c2c18485a7119e23443e2804f0fda20cc30b824ca08b32943e2504383da09b233ccc15119d19b633c866d0261403e40c83209faf301c4674fcd919e3f2e60385329f873e7c07a8c529f3f05f40c080411f853dce50a89d904fe04fc0bf804304d93dbe03e8bbe9e7b21fc4674f278e762b0a781c73b12c53b1e31489649c631be43278577025638c2760c7390e8e08fa75dc27f027e01bc0bc4ead8b12245a741c3e91f32003c06783789a370abc1598dd51a3539de13f817d030201ec80a4e318cfa059431c9099001d2f4e3ea883f06ca0d9c21382aa8a8f2f4c1b5414f9c4e174c2a3814e9a3722b45f64cf7866e28e43ea4ce3826e0e9a66ec7650f852d263928fcc893312645a4897a99171d44287c78f0f8512661f4850f0932308c19d8cdd06e9126628783e909323374192450f9312262c2878a3f13ae0f4c1f4849904fe19ec0c0806d0646392c63a8c8b2129143e1f484990a1e144c29c450f87d2126429c850f10d6260a66ace4b1915143e28789829917) (q (ReplayFast.packedGroup 6 0x13ec14181630d121bc44168bef20922cac58f8b290e1a1c4c5428bfd181a14c42998e9d083e11bc3a789bf15862cec52d84ab17e51bc61f580a903251576253879b070213ec14186f10aba1a2434186550ec636f474e849f07d602a45788a850a62135c44fce4b0d530c9419182b105660b5c00787dd0226373a2aec4a707021bc40b1879b09f60a0c2ae8ac715aa1aa443b8dbd033235ec1f28105113d36f641688d116562ca45428c0d0d5a096a6bdc0ab17963ef256ac1630cd219bc500c0ab14022f2c5d68fbc958f15741c086f1094e2b1c334866f14023ad45d68b3c958f039437884fb05061aa443b889f1d6a049c59e84d7105a311c298489f8d5221fc43c84fb05061d8c74e8ae715e22bac5e68a85182a17e435688d10fca1f522aec3810de2129c27d8283093e0fac0548bbd0aba19bc3b18e9d15e22a1429884d70226047c79c46f18cc62214354455d87d6039475a812705aa135c18d90750a61129e1c08887094e15743788ac70d5219a43378e8b0a9e227c3594ac78702129c2ae86f1110e1e6c1418ac710921d343b2876315aa3c4c0ab8127167e35ea56ac55d0702221c25386f1158e21243b1876501522b545ed83f7024e065c6de8ea497b7221c42487650ea61d7c3cd84fb05063b7442d8a7b15022a0c5fe8c15181a259c4b288cf0f8a200c5fc870d1d5d2b1e05486690cc619bc39a8af9219214842bb886b1d4a3ad44f6c3f7032d21263cd84fb05062122378c8870f3613ec14186550d521bc4424ce9d1d46316c5788ae5158e1f845428bfd089214c44b38965098e134c4f646f1910e1954354879b09f60a0c3af87530ec61a4c3418157167e188482a861f0ad215ac560883714463a6c81b8849059d1aa63cd84fb050641144668b2b163e2ca45428bfd181a14c4299896712ca3a74372844b0e761d7c5ed455d894e02a424f88870f360e0427d82830aba195437886a90422071c56f8f8b119a2cac58f8b29142a2a145fe8c0d04d214c429989671d3a1cf4254841f0dca112c814c6b714b93e2e443865515be1e6c27d8283158e3a743a686b71f16284463e89b3182a29ec5b488cf0a66259c4b286e50896200c39d8eae9f1709b41348157042a1a0c436901e958f1e6c27d828315e22bac5728a15150a30545fe82690a6214cc467896712ca12d420f87e1158d2b7e3cd84fb05062d2c82287c518b21f845788ae5142a2a145fe82690a62259c4b284b5083e2b1e22589ed900620d4666455d8702263c2ae485190d221ac09286bd87ee06722aec4a7093e02a481188870f360e0427d82830aba19d43548211038e1acc0eb8a2105f6352409b80d7049e09b43a68c7d15ca3a72354c70b0e4a1f143c08ae517fa259448c90288abb127c05490230e6a084457c87050d65129e25386550cd2198c337873501561bc486480a510a21aa41c084fb05061ab453d8c7d0ab91ab67c5853313b6131c863455d8702157425386550cd2198c3378a0110621bc435686a913da02ac443879b09f60a0c5fe896712ca2b1c35e8411096a3f64134815103a92b1e3a48ed304d2054422b81d494032be474585750aa21f7235ec8870f3613ec5fe896512ce309451c892b169e2b1c4e0893b07160cd476e8a070d7924ee16382c311f91af63af88870f3613ec14184091dba135c5418c0d0f821af412280e501fe065c4d2813712751bc64c783808abb085c2ae46ad8d522804443879b070213ec14186ad15be42fc53d8a8318fa2ff4606896709fe1bc4372826d04d21f040a58765044142fe7c585331e23132426a90c695bf129c33786630cd2195456ad0c915f11aa6253866f0cd2221c3cd838109f60a0c5aa8ad515be2d147888b2b163e2ca450a89b5150a2ff460685310a66259c4b2841f08de12ac66d8a35217e432c47e86a90de21b9413487c1128608dc3b850cb89561f4c163892b07220e2c26c814b066942fe35686ab0e761c743e04f11894e195433486630cde3c440558735110e232485f85bd219315dc2b98eb50ef942fe33480ab0cde198c5e5865510d6049c30385530b213c46411882915f23a2c3ea85750aa2323641887dc894f221c1c084fb05063c442538c8d1a4723344678c7f10ae348a253c8870f3613ec14190bf119a233c2538af116d63a7449fc93f12c942fe4438b2b163e2a142538bfd1f163a8c4a189649e23221c3cd838109f60a0c78890bf16562c7c5428bfd1f1614cc4b2841f0956431e2378cb2a17f221c3cd84fb050623344678823094e2bc45b58e9d0f8a259c4b286b70e761b9441a8f4597f23aba253c9b5150a3e2c299841f08de0bc465984a707153c46443879b070213ec1418c8d119a233c82d8f1110461f843ea8859106e20d4093869312ca2be45b38565156a18642b9877c991b2b54443879b163e2ca45fe8c0d12ca3a743e28c8d12ce1adc372871c9e23233c74c900d1a47208c3ea4c8d9a52335435b873b0e1a1aba1c0c49d03160ecc1fd8401080a0fbc4c5898312f61e6c4358509110e348c1988c8d105a19d482d8b2116562c7c5918b291b06285451789b5195a2ff454d8c0d09fe259c4b2891d19ea0e0423f86a90e1a23ec3768f450f7a169c3b0806d10a304942c8447f9e9e1abc38987bc870329ac428814b134a0a74042830706160b0c1c0847f09be0d8a428ca0113da1424282838f0656) (ReplayFast.packedGroup 6 0x1a0c4d78c990dea15ec6bd4c95936a28540e582c304d20e2c10a8c949b7b2f8c6254d859052087a6abc47b08f211cc78e8982892726bc2498d570d0619342bb8d7b9d6a18224d7c5d706322f2a249cd570d0626bc6bd849316ee36126cbc537122d35ee6ab86830ca2193c2b985d50bae1acc18c86cb0af9355e3418ea5014204842a985b90c8618e47df49af8d06048475a85ff1d4a365a076c32b042e03b44d74d19853a03fc2a38d7297f708bc0ff478584361e125fcc75d129e251c255892c970732cc5aa4b7584361d4c1214adf938223dc56445e181561a0c39a8e928927153c2fd86b30ae619321e5c54f0bf60f2a243c1230f1e1e543cc8283090e0fdc56f87350d1206547528161036e117c2f08250890f048c3c787950f320a0c0ce81930d123a940b081b715be0ac45ba84870926106c12484bf06e52dd61048f5b08ce0c6a56fc76110d219bc5f78b2b16522a146068a691f061f1a56ac3e502c6064a535c76110d21e3c3ca87990506027405480ab17d23a945f78b2b16522a1460687c70e261abc53484e909ee0f9419d9083075929a62998f110a6128060c68a6b14d21e645004a6b97d229ac0c6848094d7044480f80dd81ba0de2534c0ab17d202a40c6838105061d346948a6911122802534cb7d1b9122e65be8123070222e41d983c5170522e65be81230b1e064c1fb88b907c9163e2c78ea491730e043a684f7050622e462d87c315e226d4534815711120e441788ea294d30634500c279139721a44b848b98cc619bc13c458f8b1e06dc08e8ef710a22df41f2833116ea122a428c11d036e09422c7c1370f32198c0c6838117b213dc44485a10c3e18842e088370fd61d342f28739024a1824349858f0eba25c23f5c7990cc60a0c62d8ea30f861f844028af1178a28544f5826d0892014437781d4894f04dc13c87990cc604940c68381050606742538bd91112168430f86210b821594304874d0f063a8c428882d15f1168627b8283157232b450a89b5150a2b94135838f0a621f0c10a83570e9a407a253cef707ca1206435897084f304940c6838105061a0c24084f7094e06542c8813702ba06dc5a48a21041611b40e3853314f631f413c82488abb3ac431f855f0c0d129e3418125015202ac5f480910cea20b40e785d7173621dc75886071cea233c3fb872512022cac48b8a851fd11206341812502c622d40ca81cf17d10636253818d04b6058c23084810d06049472d819507ca02445be8b9a890321b41f2812320d6064a230c18d0f360e0427d828308c219bc434885910ca1d8c4248e9d18b621fc5788ae5133e1f5450a8a8517fa2d4453485310d5a107c2638481089611244b18269043624aa230c4a704b6058c0c683810d060e8450081098d061e6c27d82830cea20b42308d291d3a316c43c887f15e22bac0848a2f150a26c43568a990faa1fb43f585a1060e014c2d144618d06058c3a6855d07ca049c3048461032d15763a9875f0cea135c42d88670a622a045418c15181a233c3e2887f0e1a32a21d0c683093e0fac0548bbd1c963ad212dc18d0f360e0427d82830cc6221445c89cb15aa21243b186930aba0e8455c8cad156a2a145728b670a6214cc12d8cc1083e112c535848095ab22e44e584a707022fe4349855d15aa127c56f4bf99172272c0c684a710da1a7c1f2868117f6122c56fc33117b122e60c688b9024a21b409148b9894e063445c8bd9110a198c3cd838109f60a0c424875f0ea61d943b1812709ae216c2988a7b15022a0c5fe8c15181a33044b288cf0f8a2b7c3728bf910463aba5fdc0ab031a129c4e5869310da0f940c94adf831a129c1c0849f07d6392c37888850cc6352475a876310912b562ae83eb01521bc40cd869f0249157644286630aba3f422c7c5671d42264c4318adb0ee10e8644286630f360a0c3af87530b1e187c310883715aa3a8410b882719d20e84467458f910a198c3cd84fb0506054c0a68ad50c32159c5618adf0b1e233c5958b1f150a2ff429885331982112c0e84adf910a198c3cd84fb0506316456f84491a312b5641b85d1153e2a8c4e0870d16961f84563c8211789272e25389cb07d602a40ce49cb910a198c0c684a70f360e04141855d119e208c3f0882d15f21cd42b289cb14f62a0c6568c0d0c323a742e085e50e9a18224e5c0ab09f60a0c299846d13961f54356833117b206524e5c83110b240242be83e51b85157644286630f3613ec1418b2b163e2ca45428bfd181a14c42998cc112ca3a743e2841f08de35ea0c6c381031a063e3318dbc831b129c0c6818f1cae0f941f5879b070213ec141816315aa0654055882d20922344389870d16562c7c5948a8517fa303429885331d3a107c262846f14b632cc5618b450e762fca0c7c18d0aba129c3cd838109f60a0c0888125023a048c6a48be90cde2f6401f819b1b7a0fac04c8b2b165228545428c0d0a6214cc3e2841f098a11b4237870b14b608444e581c704da2fec134409997de15dc04c418d8aba129c1c086551b7a1a243418ac7031e06346a48f13150230545f78d569e27352427d82830a6611b47898aeb182a2fbc7254f1388da04443cd82830f8a1c2c5104dbd8f3613ec1418885208a23345958b1f16522a145fe8c0d0a6214cc66089651d3a107c2258d7b8dca1cec2559028958f1954253879b0702)))) (q (q (ReplayFast.packedGroup 6 0x37c41f284f70a6629ec53f8a81184a2ffc60a82010406232412f838f107228a450fc30906160b1c2168021143d37c6098882d10ee102445a84fb0a6636f65408c15119221ac4c04d978bfe361638f87cc9af71afc4c54d57826209ec138812503320fbc1bf82be9a5304c41d983cd024e06625f1c47b13151afe0f38131016a024c4168091007e003403688770cea1c6413e8be30f2a1e6c3c790831d620f0482d87df16562c8c5948a2f1536303466b90870f8e1afc5608a8b152a15342b88025058e0c1a5f1c0b5012209f409881e710ee2c3438c8675012620b402b868317c63354678c3ef03312f8e0988127024a0f341448b4a961b024438c8675012620b4036829507ae11ec83b88cf214a2cac4fb8261040102d675a8683016a2e6a45dc2890eca3a2205ac8bb016a175c5f4813115fa18fc75a874d03ce1c64098867510ee1a0c0cc83b3119e2ca4606827d0f8d22ee4c58eb50d062e6c05a85d717d22db423d813107ae175457e863f1d6a21dc3bc877b050e136c29a8a81182a23244358683026206641f2837f12f102d675a806d10ee079c34181310c122c3405a809d015220b45f187730ef21dec0cc83b3131625e445d83e510d6232464acc071a8122ee45d813097c7079c09886831d6a18243a6887703320ecc5f18c990f1234a4141838097c704c433a8877105a0ecc4678b23153615942d1853b0c0d02d658686831d6a18240368877016a079c38c81310cea1d34341819907662f8c41683eb0802369414a8ee30f8e2bc45758a85182a2e9c2988e9908ee11c427590ac97c719d44678b2316522a6c60685a70f7a15943c48c98816b2c343418eb50c1221dc0f387790ef606645f1898b1d6a06641d98131145602d41f58da510d63b74600cc0711912f8e3048773026220b44bc83eb013e22ee1bf87d911752c363418eb51d4a28ae0178606941f015c02e8c9893df305482d49af87d60c7a492c2890cea21ac2718b0c8c8309dc5958a85070213dc5f5449390d632921e5cc151199079e3418493135e079c2bb86450c823ad430483cb0c0d1bd623d907f1802080a365cb2d11c517865618b35158228d41e6891f12360eac411833711922c846c18b5706c6253c21788e28b67210c49641e7935e1a0c2f08ea503ce37c46fc86cb0b6517860508e3c83cf079c35944599052208c666443f942a09a20f3c9af0d06326470a85e104fa1e24249887702621b7c3d986f50dfe16d45b885bd0af6154403680ad06323ad445683c1016e142421f884d1742038c10a89ef0e2a2f8c0f38269192a284450789b3058611645158bff16d23d5447c8309060607ec4b281511d25079e70a85e10e2a1a0c3d984930dea16d42a888ad0a1204c42de80ad078201b413e887703ce249441182c7061228a45918a7f119214cc4c1878710d60fec72c4c958a1204c41e0827d04d2284450789b314562ffc5b481fb14ae396a5f1ce150bc21c54098827d0f1211b423d847908e607b448b826905d2260c506837b0f0e3c745ab886b1b2d27be3a68509026216f405683c1063216d429d827d0f822b9c5788ae5142a32545fe826912ca27bc236847b08f2079448b88d913061b2478e49ef84fa1d3409887c115e228bc4fb85bd015a0f04036820313de295e4118e1893df2b945fe827d0b7a02b418c8131078214245788c9500da16d429d8a571cb510fe4d7868319321ecc24986f50b6a154445685090af63ad42de8319015a01b429d8b710262385437f86df0bc209f43c4887706fe1ffc6bd8a5717c6355c4928269042a038c1938215092622b4098837f0ffe0f0470a85e104fa1e2443b89ef03f611b423d8917130610fc3c3824893df14244fa89ef148e2ff41c58fab12ca0b0c3a48eae924b1d343d984930d061bd42da8551115a14242de8131015a0f0470a86df0bc209f43c48877039624945b38a8115d63eac4b287c103da3abc299891d130524963a684930d061bd42da8551115a16f4056806d026238543d986df0bc209f43c48877145633c43e08ae517fa2492678ca2b0bc207243d984930d061bd42da8551115a142409885bd015a0f042bd8eb5063201b470a86ff0dbe09f43c4887703da24945b28b6b14062d5c542853319e236143c18d9710d60fec7464d978e9a1a0c3c189471d1a23646cb4d858f0e260a678c0b7026233c441483ab130533c65158c150e9a04c4464830b0fda20d41d58e9f19e21e0c00e8749047d24960e5850907823eac49289649aaf0dfc3ff85090b7a02b41e0806d04fa21dc5088a0f136628ac5ff8b691f5625946ab81fb0396249647e8eaf167624944938a6d1b0a41ba5f1c5e1092621dc4d7868319321e2470a86df0f661bd437f85b50a7616f403680ad063215ec75a8551115a04c41bf87ff1af6295c3a68509016e0f0413e8be31f56259472d844b03960b0c64a8af10f823d540a88dbd04d22844515830306123a4e01088291d3d2f8e0cf874d0f66124c34186f50b6a154445685090b7a0c6405b857b1d6a385436f85e104fa1e245b58b69142a30343e081e704d209b410a81510492086c5f14dbd8e9212d46de4e5b8a123eac4b288fd1d5e2cec48e89270f06068c52a4a578e9a142409883c104fa1c543e08af115ca2ba44fb8c9517fa3eac3a68727168a396c1018a5708da3bca72dc1a503561e0c27f8cb29af7) (q (ReplayFast.packedGroup 6 0x147426141d7824e27b2017c059116621dc09882790b4a0c5c366802f0ef21dec43588c916562a1476e8380805f075c366802e83af0164459881704f21b3418b88190d0604c40908eb5022a3a94048806b1e12075c39986b302da1f3431d86030db2083429b8409093d1b062008e86862f09e43418e2904f21a0c360812700b222cc2d288af0ffe21dc3668727032a164409b863f0022287c13a8316943f049c341877b1b8e1812393c059102e09e409386cd0d06061c5f4864b1c2a1dcc01746cd80b222cc45782790b4a063409846c187f638a22d2c68302620ecc1dd8e2884f301644598683026209e41d983c10776049c743427980b222bc43b81e7026209e42d286750e321afe3cd827d169500be02c87d703ce1a0c30686090c7e18ec0ca87cd005e1b342b045a5824a1a0c3bd86090c7636121bfc86b09b23024464427980b222bc4598877026209e41bf85a509f20a1c26b8dbd0a61169613c898a8a07138c10c83291bdd0dfe138827900b222bc45987ff10ee079c098837f0e2e1c444c0898b09f21afc26d8a7d14f62a045ab8bfd182a232484b886314c62f1453683ab165a1d6459d89610fd2103447e437f8a06049c13c8059115e22cc3ff887703ce1a0c09886c106fe13e44c086bf09b629f453d8a7f1502280c5ab8c2517fa2ffc54d8c151192425c4318a63178a29b45448a97167624942d2853b0c1a1d340b686df0e4e25cc2a68e7d034a252c80d81fd123e097c10b909e92e7007c73047278e4e259a492c8490ae21ba437689669093014c02683908d83049c13c8059115e22cc3ff88770d0604dc752863f00221b0418bc3170ef2182218bc50902621afc26d8a7d14f62a045018c7d184a30541c788c9212e218c3ea83170c12085c05e874d04851b0631f8ea5024e1a0c1fd8a2b03391afe27c8bea8a07049c02c881903ce1a0c036808d07ee0c7c0cb82b11d490dfe1fd819884f304c443b81e70cea1c6402c88af05121e6c5a540b58d0610040ce8eb51d6e049a02cc0b5131602d41bf838103ce04c402c840104f203940938125124a260a02cc0b5070209f40f38719026219d41bf805910ee1a0c416808d119e2d2c5918b290f362a6c60685a90f8e25c429d874d0eca049435f860486ff0164341813106fe0f341e0812710990dfe1d980590262126c1bf8eb5024e0eec724437f876609e602c8683033902d602c86830262140c1d080b507ae0f145de40b58a060e8414181e7026219d402c88770d0602d45de88b5210620b40c68719169502d628183a10506079c098867510ee1a0c05a879b06fe06345d087190e9a411466a884916fa1b0205ac4f70a060e8414181e7026219d443b8eb112e202d44678b2b150a14c42ae853309b209e423d82b307ee0df205aceb100b221dc0f38131105a02d44668b2b150a14c429984d908da0acc1fb832487430a0c0f381310cea21dc093812507a225cc5408a83182a303446788cd105a21ac1d08bdb12e10e860f381310cea420c55e83a092e7135c76e853109f622d235fc63f0329140e28189808c1f086c39d82428a07183c13a897900b221dc0f3813109b6140c0728eb5024e00fc1e8886b1a8229f45408a831406360c60a836b1192233414c882d0b36163415382d5135d0a9e410882710d60dac1b38f0510be2f145df8021054e091470387590f4e074c47d86f28a0725e427d805910ee079c341813104ea136c35f86c1105a0f5c6a08a7b1502309460a88c9212e218c426850314f921360b183e5032d140e50181e70262016443b868306fe1f642ea8ba10c0e1d343b9816d0ac21b7c0088d8b07220e3c1638d67133e02f428146c180b21a0c0988bbd07ee0dfc0cb884d1dce3a9235fc4db12f213ec02c887703ce1a0c09883d110d6350453e8a7b1502360c5ab8c2517fa30544648827105a20845de86c106fe3c1441887d90baa3a6c5e286090c0e1d343b9816d0ac225344a786df00220eac5df88df02a2336c16583908c1f016434181250ef6065431f86088abb13dc1e2827517d502d6341813110d6049c2c8855d032901666f88683016a024c02b86bf1a5202445f181e7026220b402e803f00da21dc02c860f141e306c3ee8d570fbe35ec56d837f09ee14cc53f8a8117fe28a460a88c91b2e01b410181e7026220b43418d291802287c42b8972980310240cc4adb90ee22d427d853314f629fc5408bfd17fe28a460a896712ca389418488c9102220d43b7c2d1134e1f52307c0591be21a0c05a809300ae1afc694809117c6079c098882d00da21dc31d8e150f621ad43b9860901ca049c092898b04e230cc09884fb09ae14cc37a8a7d14f629fc54081a11406360c63e8bfd17fe28a460a8ea91e7e259c4b282010612232412a8811106a21ac1218a630e762b6c3b740598d0602d404980570d7e34a40f38131105a024443b80590c7638543b98609024e0494138898b1302183c4358c0080b302d404881e70e161a0c04980570d7e34a45f18131105a017402c806d141e306c6ca87dc9be31a0c05a809300ae1afc694809117c6079c098882d00ba01640368789141e306c3ee8df10e1636563e6898b0bf605b43bc877b12f21c246a0890f14fe36543fe4df18d0602d402e80570f12306c3ee8a0f01261afc048806d1aae35ec3ef87890d0634a45f181e7026220b443b8d970332) (ReplayFast.packedGroup 6 0x193430386090dfa3f7c5da45a59d4a079c0178683001e175c2d2864d0dfa16143eb86070ac21b4430445918e32023422acb8b0f89073e0178683039e164424486831d4a06640f38131043e02d45f484550a071c641d98675105a03b41f7847b09f6429222ac7b31cea115435944899d4a00bc34185a5001e0174328421f843e0494017868309123a9428186430c7a18fa281c683043e1dec6c24489843e1dec092802f0d06065424485a50ca2094402e802b001d1226341821f024a1dec70a84559b6a0942112c27b0a65087e017868309121b3410f8195044a2fa210fc6f70d0600bc36689811316136c09884890a06079c05a882d050e11ec046907f14fe2ffc39384550ee605b470a864f0ca217042ea857f0fba1f7c4bc847b050e136c83f8a7f14520c2c14c83091502305453e8b57212e13ec3a58ac3043e2f141bf82c70b9f0f941be445583ce262c14380b508f60234098898109b6140c83f8a7f17fe1c9c4168a2906120c2c5408c1514f631f453e8a030dee1f2427d909708aa34ec769801d0172012c2e744558a0626044c5828709b602d483f8a81182a079c3e4847b011a29fc5ff8727145229ec5fe8a7d16ae1bdc366848908a91c9e38b81a50405115609881e7016a20b484b84fb011a11ec184802f15861c9c3c4821f12ce11544088eae843f11ec18482c10616221c43f8bc510c6087c14f87f107ca25241d78d211e3a0ce422185188e4f00bc34185a50c9e1c9c32847c98d0600bc36684890f6238ac2d2864f0e4f17543fa860c8def262c36f816d04ea1b344c084db0912140c05a81e70d061bdc38fc47b011a41fc38881cd18051bde0ca809117350b2e13a82cb20591b3609881630d0602d40f3882d0a0612244c0898b09b604dc752827904ea157453e8a0314f630945408c150d9a1bae44389788d9b04c4323801111920e3c1c88863058e359c5ac8bc5042e02f436f87590485191e43e885711911636752868307f63be2281c0b50d0604c41e081631a511226093898b09ae02d409883cd1d6a00fc07281e7105a09d44bc84fb13022fac1bf886b14fa29ec43f88791406360c63e8f3f06ce0dac5e2829d177e085c7f080c3205a1d64165c6eb04d502d634180b50802122416586c11d6e3ad2244c0b50d06049436043a1877625ec4c1879b110e21ac82240ed910e1afa05ac1e70d0604c416580ed0a0602d41d08b6d022a3a1c24483ea874302d428180ed0596079c341813109120a9a05ac503059603b40f38683024a3a1c1f5858d032a164413c80b5093e0cc205ac131074202d424081310cea0f444688b2b150a14c42cdc4d912e10e863cd83a08b1b1a0c092802f039e2db2281c28301db03b44bc434985560d8a165c683024e0fdc74342a782c60fac0cd427989ee058a076c1e7026203b40728eb5024e049401f83d11d6e0fac44384f904ea3b745408c15130221ac1bf82790b1a233213ccedd1502305453e8d8314062a0c13a84f9110e135c1e8886b06fe23342cd82a681db03b43418e87005e061c5b682258bae3342076c6831d0e0fac27c8131110e0fdc1d9802f03ce06542c8813702ba0044076863f0c860b2c112827905820c3440e83912152309437b8a7b0f9a3b743bd42cb82ba04dc3418e8707d60fdc1d9832706920e3c5d08c250ef21dec53d8a9c81db04dc0f386830b8218f46c283eb09f204c444383f707661d340b687790ef63b8c36f8a9d10d609d453e8a7b06fe03b45ab85031b3630944138821129e253474d860307220eac5df88df0596336a31fcd1516c6192213cc683032a05742c88e8707d604c41fb86390c86089413c874d02da1de43bd8ee30e061bdc54e886b14fa2d5c680891684f3181401d8320844b08943bd863e844b18240988edd14fa2d5c26b874d0ef20894435894d123209e231fc9150f9918ee01786830b4a193c3288d87001d180e4138ac68bff207418f45a5805e1a0c0ae8f308a5721ac86240b589ee04c41e887190cea02d43e287c70f2a1e3c4b884d90eba3b6c5608a811d36305474c448987a219d476e8a811506305460690210cea3a6429587c70f861c4c3c784888a5719d474c875f0ea612265608ac31d36233c46888671d7d0e861e886750e321f1444384f9016a2d2a18bce9b158102d61dd8af115d62a1460a852b0a6214cc74c84c508e242b2017c02f016901663c98bc4805f16940f38131062e19d4017882d00b2205440c88af11661a0c2448da50bfe0e84200849b069e245a1d0c7890e9a0a0c1d044898e9a079c09883170cea00bc4168059115e22cc34184888b4b079c09883170cea00bc4168059115e22cc34180b50e9a2fdc2ff84899d4a1e6c09086c11d0e0a0c1fb83a19dc621c205ac1e702620c5c017882d09123ad40928093074202d2244c1310d06079c017882d09120c5c43b86c1032a2c345cd44898d063a9431f81210c110c5e38f81e7026200bc4168059102e205418b89170912127c2d2816d0f921c242ff816103b517fe0f38131005e20b402c88170d06192c64c8b6d0bfe06522d2c1e7026200bc4168059102a0c5c48b849f0912205c40c86830f9a18ec32387ad03ba182475a809300d50c5e34183170f9a18ec70a86d70c050c5e0f38131005e244c4c0882d00b2205c40c87d70d061dcc3e488f3087a354480781870c962db213cc4891732))) (q (q (ReplayFast.packedGroup 6 0x1ac424f832305b2019416e820f0db63ab44bb42098152127c1fb854506460c9415882af056607142ad82088ac311a440d87dd05ce373a2adc06508ce077c3838725122e23cc4bf454d87ee1a3479d45458a8a048c2ad8113001e127c05483f70a9a327403283228a9b127c68345458ac225ec2ad854d0a8a127c05483f706460c9415785810b19169627b815711121e641c88a49184a26cc6068a7b19621f0c11b85308b1b0b040c9819d026e3a94030865509ee2224173839108ce30941048211163e1cb439981c50b1e23322c0c55b07ee02a424f832305ba003c1928b9f067e0de22b0c55b0a9a151424f80a907ee064c752825b0e660844191832508ce0abc85d89808ab7127c05483f71ec515162a2854d893e02a41fb889e8a8b0fdc1e2818a894f0a243df4481901e1bb4654435d8cd62194697424d848a090c3078f0083cf21dc4428e4d1a4106f64678b1f17fa35fc4b24159910e3eac31488cc824319bc436876309ae184a08ac07502a2072416289a8816b29642a5409d853633ea017c13103ce02d4416821f0cea027475a8127024a00fc1e68277022a12240178789070241243c48277026219d43e28af115d626c4046827713ee38945178a090262219c42d886b105a0f3461987890cea169c2d481210dbe1ecc12686bf060e1f14405835d053a24a457241218f6a25c2017c1e7043e045404e812504ee02d409381211d4a00bc34186510aca12240988675105a0e0404685a715362c8c09883cd0cea20b42c888d10f36120208ac21f013a049413b80b50262049c1e681211d4a045475a81e70cea20b40178683039e135c0848be902b21c2c130865112e2019c4358d5d03790986098878912e221ac60b8cdc82b304c40f380b5043e073c04e812504ee049c1e68675105a05643c484812091056610f809d024a09dc09384d7026202d41e6868303ce00bc0908ea502b211b408a810917d23ad432880670d9d056604e8127024a135c09881e7016a087c0e78277079a19d441685351502305424088d0821311ec83f871f0c2d02760f38131043e19d405a882d02b20f5c14181cf0a8a1604253809d011a0984852845520922d2c27b880b10ae218c58b409d894e156c2c08545043e05641418131016a0f5c084800903ce19d44168683013a153417d8a811506058c13c8c15181a316463f88cf0f8e322c3ca8ebf0eba2b0a253c5810a8a087c0ac8283026202d41eb81090012079c33a882d0d061c4c38c809d0a9a2a045418c15181a31fc4688561094e0bea2c0c545043e05641418131016a0f5c08480110016079c33a847508f611bc2c087650c7e156c6458d930e262b0c52d8219199116060848159016a11ec23683308ab7151410f8159050604c4084800b03ce19d43b2863f0f8d1536299853504f213dc2a682fa84c3087c3ca8789050604c405a83d703ce19d4416802f0d06023423d86170a6609e41308651040215947a589f48a9b135c42645458262079c05a821f02b2140e4b881cf85060f5c33a84fb0f36073c62c87190319073e1eb847b031905661c0815903ce087c244897503ce04c410f8675016a20b4341855b0a06058c0cc415983ce087c2448109002204c433a80b5105a073c3a687650eba1d440ac8b2b16462ca44fb8a9b181a0e04046827d0b52169c3e286e9158209445458a95033e15340fe87cf039215c2244c7190701073e0ac8b29181a087c09881e70cea1f1c13e838082b3087c09881e70cea02d44168159079a21ac46841598d060fec2c681988213073c10f84890eca04c40848ea503ce19d405a882d005e1a0c13b83810e3202343e38aeb1362169c2b2864d0ca2175c3c4800f007e15140cb805b02b115161d983fb10d641220acc683005e079c098821f0cea02d4416808d0e321d9413b87c715d626c42d385650ca21e2432685c10b522bc44fb8e251dfe28545738a03181a16042ad87b50e960ebc69086df09d20c9c4dd854514aa09ac6aa89c9017205622c0c789026219d438c808d105a1d943e38aeb136216a457889f71dfe30545738a030f661acc35a8dd1078233543238c7f1d7e220c4cf8a8d19b61534267897289133a9434181950b0214ec34181cf1d4a087c01781e7026212243c482770b4a00342eb8b9b0c9a1bf45da45a58cea003c5f4871919ae331c3e245818d063a940f38131043e02d401786070c1a175c5da800f0b0219443d981950122140c0cc455b878203b2084c1cf1d4a00bc34185a5001a042431d865109121f7c3ec85810fea1acc35a855b0ac22ed430645618262087c14780b507ae079c33a882d0d061d9426d87c70bb21c346458ac3166a1584426886b11a22c845958b57150a253c5d3847511c5158633a8ebf0c82233a2adc6830c1a1d3431f8bb4821316940068131043e073c1478ea503ce19d4341878902121f1438c8be9032904262d2800d0262087c0e7828f016a0f5c75281e70cea20b4017868315e22bac5428c1511a2233c419863d0baa042430685610d66156c3ee87ff02620a3c1eb87b5149625c22b0c3d70d621ecc2b084fb10fe1f7c35687d48213079c09880b5105a087c1eb867515d6305446788d10f120a3c3a6863f176a1ecc27d888718b611ec084463f816a04c41eb81e7105a087c33a8aeb182a23445788a85051e1a0c43584db0bb22fa42ae884c8c7b) (ReplayFast.packedGroup 6 0x60c16e8a81182a2fbc399864117ca15dc2b98e2f032a117c01c8ea485bb157424e4183886e041c34586750c8e00bc434805f093a1ccc03283d70916128c2368123032a25e427d81371d4a05844438011036e0d54105824904a21b7c0e38705042a1d345b8882d0cd62fbc67a903716422cac1618bcd142a26d4542826f071e14b43d084d51966336c3578c530a7a02f406585f0820f017c24e8647086e1ccc03283d70916128c236810705ba049c34a89790f9a19d40ca88850f1213e409b863f04a2093c0db821504461edc00786df007e060c41686610d5a40dc59582c3142a2a14137852d03aa1354626463f8d2a25e424e84f9110a0f5c23684db0a5a29ec5408c7d182a1ab43668ed51c210b7602f849d0c8e01941eb82dd0d06221464a866e85bb041c02f849d0c8e10dc03283d70916128c236812304a206ec35989790dbe221427d87a90cde2cac58f89b5150a2ff431f852d12ce055c26a8f33072232cc5a2893a820f017c24e8647086e01941eb82dd0ef6041c34188850cdd041e21b82dd0ef6196c32388690eee1b7c091874d00be127403283d70916128c2368b2116562c7c5e689b5150a32b431f88890cc6065409b8f3309ee041c296898d072213541638cb3153215bc7a489788cc71ddc36f877b0e9a128c34d810789ee055c296898d071e3ccc26a8cef19b602f451a89c5020e0cd42a085c50bdd18fe091863e85bb017c24e8647086e01941eb86830cc619d432a869b0d2a325416e46638d06221402f849d0c8e136c21b806507ae11b427c852d14f62a0463e8c150cc619bc3b98127032a1b363998497093a09d43d48ef70986071457746ad8cc2416a341c43712f119d61f28e57198a066a337c8690cb62332331c65520b61a6a323c43713011906416869b1c2118fe1f286808c7b13ec4b8462989f622147e646179f962342230c49d00ca0f5c2308970886f017c21b849d00ca0f5c0c689708b432cac54284be8b03221c4b8448790b23a5a21bc60f00be127403283d7091611b42c081230c7a168431488d1119a20b443d8437090e185a31ec05f024612745958b29150a303431e863f07ca064c141879917b21f0c3a688508c7f11b425f463d824611b456a84bf850613dc299443790ee048c3a68761049e094421b802f044612fc0db8889001e0f947cc46298b02048c307805f093a01941eb848b094611b463f85a111a2233441688230faa185c3b081230c2e183c243862909aa0a0c3cc8c5d1965121e091860f15aa13dc141848718b518a630782830f321a5a30bc02f0d2622241f2819c8b43017c24585810246183c24e806507ae21a401785a1119e22241f283392185168641687350d2614842c781948b03183c02f849d00ca0f5c236828f0eca136c29a8a7d15022d5c60a80670ac102660338c7f11a223344a6882312b21d04496899f16a1019e42b8ee11199017e032805f070209d4033858107ae118430789710eca136c04c85a10ac22cac5948a85181a2fac29a8c8b0f8e430427684f308ea1aec30b45618702183c2d083d70c52184c2b088d08c530f5c63f876504ea20b44118a4b178a2a0c5668c0d0f8e430435d87950e39026602f858100ce01941c083d708c225c430788570c7620b431488cd10f621f40178689013238bc426462990ae136c3b283d704ea2c845958b2916ae2a14606894f129a2fac29a8c8b0c521f1a31dc85709b61d941eb8275185e23445908b2b16522d5c5428c0d129e25345f58535191618a686086bb124613cc23a86178f2a2972309c76507ae09d43cc8cdd1d462bc45758881150a3054525460f8cc619bc01745a18eca0f5c13a85a110d200bc3cc8cdd15e22bac5428c1514961766411858c8b43136c1eb8275129e2d7c5ad8a85182a292c41188d08b1b2204467458180ce0bd403244c389ee055c1364067930e1ccc109819f0422071c1c0805f00ca0f5c261898100ce25e426d827509f6350453e8a7b1502280c63e8c150b02039468581268b0306540ce813707ca09b444387a911921586434802e80cf20b47458af900721b640338705038a151620a81de898701941c083d70e6608440e3805f04ea195434d86950d1620b44bc84fb110a1ea426188cf0fa617145958b1f150a32b45fe85330d5a18644b3846f168a14762b388fc89870f5c13a84fb110a1ea44678b2b163e28545428bfd04d22fac35689650436086463c42dd910a20b443488c680bf1514091805f032a0b748118733038612ee3e5824e8387084c0dc8a2103863a4216ec2dd07f60f9427b812300be065432a83ff07660194141818d097600bc34489cb17de2ca460689710ec2121c3e144bb850613dc32a888902ae1e640b588b90b42093c30f8621042a20dc3f58cb10bca28444f7869280bf0b741f283fb07fe0ecc09181371d4a13dc444805f05061e642c7866302d74114466870b165612ec108405f9d4a222481187330422084c02f8981037205ac06c80d7049e1dec0e188690cb6106c4bc88cd0f52147458f8fc70985156e85a853085bb048c0c982dd00be1b3a16ec2dd0a8b06dc5a4821285bb048c0c9820f801e0364838420991ea245a032c3f70152127c2a28323064a0acc15780652046156c36740658152127c1fb8545064a0acc158832304121ac43968065001e044c2b089170db6377476440658e5a)) (q (ReplayFast.packedGroup 6 0xbcc36d814115d6269460a8d22957b2efc30146e98dd22b02073c0e71f2d22860c488a0953b0eec4664a95996611fa545c78d0e8a2592535c8411255292e0798fd283070ce40c1412d825a00de01b8372947730544f24a2b85360d8250fc797110a329436d445188a223f250cc2130b7e14842a781c4940321dc1e549f59936253a4f7c4e310da1d8c3e18bd115ce2bac5018d8316ae3054122836b085a2bea4dec0fb10d2356a1c6c1ad1ab21bb2179c7650db61eb465e8af115d6208c414807100fa0bcc4ec89b5182a05f41c688cd01ce26f24f6c8691f6d21ce2df86310b7521ae439886b0261278e63d87350425276e2138a5a93ab0aac50c8a9e915f22bc15188b2939317c41af85ee86530ca4275838e88e721842e285f4889f278c6598e0f08e6113c0fd49bb852e1c7a4d4c29520fd137626e8475079214d4797809c92e72d9c660495598ea106a2c9c3d50b2524e624f8c8892530acc098894f11b21ff429d8cfd0bf1248e26a841d09d214543cd89f315ce2bc45ab8a85207a14ba33dc2751ee9195e0c48657026119c633d867102611ec63368e3684c309843d845a584ea1692355c6ab17f124561e08cf4922719f4718414f828e053a45cc1592179229614588a4913f19747a041838832060a084c3d7021121460ac8c2e88ab19a422a45918cd2164223fc66908fd20760ac9044903305648244817905a42922cbc67d1f4105ee0bd8596902b05645a547cb879e333a3e4c28319251efe1488fac8f73197472047b784e23aa23dac66d1dad1eb60ac8ea28eaf19b465f474b89ee28ea139c67f04e51cb61f290388d23197434843b987723872392c27f1d291c7e32e8d608dff056486046f784ee2dd2376c18920b51bae2718d0e8db7056466e42db828e0b6a11ac27f046906b61ec81ac8d9f09fc82e46cd81fa40ca356c3e320a11a961e68f3e8d07136483946758cd2364a335c3cd2019198e04390008cc30a147f1464782b236621dfc27f077d0fc633683f08c83197449c463b89b22552309c2890f71183e0368ec48a3f19fc4ea451b84fe3602260c1591d3912ee1468af2891709fc6b144618cba36b221bc66d1ae10ffe0238d6a877b09fc64042f78fce0bda150cd091f4908ce3449024843f08cc098420587c63b420e7c3eb1dbd06463448e8c8317130449b41898cda087a0acc67b0c1d019626a8c1280bf14fc41585a88073017c01c806502b206440c483d70315062606e8205007205640c481910156087c032882d17d201b4150838105060ef43cc8a0111a241245958b290e1a1c4c51789b5150a30340e787c319163d3c5618a6909d213cc27b84ed074e296c160847506110b7619d83ac854300bc06e8205007201942458380848f23444678869111200ba103c2831a85081630980dc83cf221c0f340dd82b21a2c01c81910156087c032882d17d2044c1c080dd12f209d41eb84fb110a233c5958a852171037606e84ba839f0c9c19d888909ee055c1c74159807202ac10f8065105a081c5f4811307fe0f5c15082dd039e1ccc27b8159042a088c06f80d7040a34140e389811ada1ddc3bd87010e0a21a44bc8c9919fe055c3d48b2b142a09ba102c4f70e6606e40dd8247040a106c35989790f9a1eb437f88870a36055c817903682b30ffc01c8be9022601941eb82a105ba073c27b80ab043e09240ac8187086d0566399882d016e01b40dd820508c21f344bc89810e9a1ddc3bd88870dbe21a482d8cf516422c7c5918bcd195a2ff454d863b02b21e845f085a30bde159428f415990d21b7c443815912ca23d448e870917c23f3a31dc1570f523d24729815888c31e2470a888902ae416c5958b1f136a32b41c7861f064e41020e7c3ff00ca0f5c01c8be902260b74055821f105a01b414184f708c2073c44481570f32416c67a8ea319aa2cac58f86b70e1a285465684c319623e4c30f41cf807202ac1ff8065039e00bc24589708c2701941ff80390a0602aa245c28307ae02ac10f88690ec229ac61543bd8c76184a150c3ff00722fa408982dd0156087c032882d016e01b427b827508c20a841de84c7043214c453e8a7f1502280c5148a9b182a416c468888910fa220c01788651d96267c080854104863b0c2d185a90eae1b8c56042a184ea13dc10f882d08ea276c7e68a7f150222245148c15005e0c241858641058a0a844d2446188de0b0c7da8532877b0ffc13a803917d2044c16e84f70156087c032882d016e01b46598cdb14b628d4230802f0c822cac1de848a8c8320b482d88d1090e220c352448b946a2cac4da848b02a20b14587448b96462a6c5958a1516422f344f58c53020215042d185a90dc637f40ea89810f1e086e10d826888c313dc444815720b62cac58f89b5150a32b41c7855d066a211430f87a912e110de06c837887ff0fec0c542dd87ca395a103c03917d2044c05580650916081c21b864107fe2c4c16e846113010b7610f849d05ba222482d8b2b077b2a142ae42dd893a0ef4017886917de2cac54282dc843f19a43358661043d190601c8be909160cfc0898378886f0cfc08983e506f1060e6538da30759041e1de84f918b500e601c805fa0f2019201cc05f093a01941eb84370c8e041c017868b10d219d40c182dd1502305401c86eb119100e6083802f0c8e21a402f849d00ca0f5c21b868b0cea) (ReplayFast.packedGroup 6 0x260c45c8b9b131201b425d83d304fa21ac0ac87150e1e0b5c63a8ba111b225ec3fb86330b5e15cc2d6889313a230ec4eb8b5715d62ca446686050ec227cc566c959128d181608c860491db039407e8604912706046ff80e50c0b175c73a86048fef0f4c435815911262cac59489d9181a06040bf878b01ea2b32319cc7505ae2e6c1f4816512f62bcc3c486330fba22b42ed864d1c7e19f2319c16511da1fdc20d8dd50b6a0d1431983ac974326241e9886b0e321c2c48b897b200a16243818ba115e705945798bb18ec21e6c65d46018fb218025d0c159173f22144668b2b13b2051c0bf4601915a05942ed8652887726243858719130622e45cd83d304fa0fa44358159064a0c8c16b8c7505aa2e7c48b897b0b121ac438185bd0b761fec01d822b0ac6003c21d867d0c02287c6b64b9f9bb210f43fc803b0836375447987dd0b761ac41a38587115a21cc1d64b9b87d202b4019832506460b5c63a82d51736376421e87f9007623cc79585ba9737245c4bd85890d621c0c2de85bb209e1a4a3c5c78b0ea21f0a5c5cb7d01d203d47e98c5300de05fa5bec18102fa01ec7e948b993120eec4c1886b0e3222e44bd4b7584fa056438a870f16562ca44ec8c0d16ea322c56048b98052221c3cd8033117201825bac3bb0a361c9465b80e921392d8e3cb89f296b301cc7ea4b4b951a28da4f7cab7006626241e681b9080a09c401781051316056484489ee96272bfc5e24b0d820603c45df4aff8e2a1c3c5614405846610144c58159005e2adc43683ef076606e44bd8983110e1d844668b29181a2bbe13e84c0945712ac4b24033815a1004344803314552b8e0d08ec085cf11a440d82e680671a2457180330d812b8e05684011cfd2ade1fd8a3a951702b41598324948f23f40e68268947706443448e2d023e0c64515cea5033525ce41188290fa922de23d83c10e1e1c5456085a1108b0f0446688cf090e2194411899e816b17d42f781030169197e34980a10aa606542db81370cbd083e0dc898b131201844bd80ed84fa1e640ac81570a1203b43878bb11c6503b60ab81590f3222241e08509041e0e3c41c898d072209f44228973105203b43d688cf0e2a2cac50a88b704d5211638c8cd4907320e442288cd13c7187c55b8b2892e70b1c284888902b2055c536899716763d2449d8ab512e522de39e8c6880c3100445b80ad134e262c4c48061077622240dc827d0f3227b44c149a7824a1a4c0ce420f84fa1e640ac8a49148e2adc4d98c0d16ce187c135864712ca2a2c25a8e0c80c322dc05684010246064c77b849b0646018410748b79316262444481b904fa1e640ac81570e320e843e28aeb156a4154310861f0ad225ec13e87190f8a2b945fe8af1136a285428489651f5609b41358841039612d43cfc0531d010e860dc871904fa26240ac83a08ebf1dec30444fd89fa2f0a396c4791cd10e062e1879f0c3d06e60dc83808e031e6445c46fb925a126624c83368a1724b42e98aa316a50e4e37d8e74859f21043a28ca880a7269c51c850b0726014c167450b81960cd224cca3916a90d861fd850b06720dd41bc872d00662f6445b427784ee1e6c3d68361110a00ba1b0c1590ec621b460c420d8f3220520dcc983041a0d844c589890372011c24c827f0a9213044bd454987b2011c338827f15ce2bc45758bcd13b230540be818118fe04fc09c807d06aa2694691826110d217d4468883d132909861ec867115d63054023827f15e227640be8139027e060403e89a51a4621dc045806d026e0ffc5738d830cfa2f2c326864f0aee1274013886b09c6098417c836a893b19f459882e2887f0cb443e838e86c306e44c58765130508e62ba85bc846f09fc0be818100fa4052118c5730aee2cc43be40278f360f64023867104fe19ac8048a211592298c5e2899f14662a2411b813906aa01f414e81811be627444e78c3b1b0631f457584c10ec61d4c3af8ac10e1a1b9c2a48027046208e413483610a020cda11bc67107b228843359009159228cc4cf879b008e09fc0be89d1139e30ec6c18c7d15d613046ba87530ebe2b04373826d04ce14042838217046e0cdc5158cda86ab04fc09c8bbe837306e4106c2a312f506e624e820d07d214e44c5849d041a25ec3cd849901ca2d2413f84e903723752106c35501ca2d2424e898b04fe1c0427485131baa1e6c0dcc1b9041a34141248af1038e085421f470186aa12744c5898915ea260c07480f50e021acc36f897b0eff21ac1ec86710efe1d747a787511586269456089e500e23564392477f8f360f64338827f098241645758bbf14751c061aa849d15ea03f407281bb0efe09421aac97b131626241ec8aef16921274338827f0f361c0461d89d715d62ca42608d750cd640243a686b71442267c4c1886b191627cc46888cd158220b444286df0cfa1acc0dd8ae313c604641aa4a2190463cf2380c98b13120f645778b49093a19c413f8ded02fa01b46d5808b026e051c8118a210d6615cc38082d315e719f43254aef969212744c5867104fe2bbc57a8dd5037208341098af100da34f2332c74f0f850d5633e85730aee1acc1aa854f18f6175c302448f8cfa39cc63d800f02ce2bfa106c1b9091e262c338898904fe13046ba874d0e1619946b6820c95df144c57a4adb875e03641d44acd82862ee2563c28d07b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d42a8816905e700bc0988eb1005222b20b4c67d0b7a01b401781310c9a04dc0b48e731bca13dc4b884d9190d08c627c8fcc83c717ec2fe85b080af1c64385823100ae154433e802f166217f42bb85bd1a12283c32687891d62078c45640578e3208c42a9855100d204c401783db02b219f414a870b0b621d342fd82f30fba15d42de860f00ae2dcc4578933161239ca179c2310e3216c42a78ddf046217ec3a687190aa615440348131005e0f6c0ac867d052a1c2c2de806d00ae2dcc1798789197a05144568e7285e7154401781310df218040148eb080af0a5423d80b1141e015c3c4864d18b613ec75842318e3219f438585b50b7e08c42bb8b7316623dda118c7190cfa00bc38585b50b7e15dc2b985751e362cc400785b10c0e00b41188e750baa1e1c3ee88eb0ff901a6034897a84ef10ac4714069930601a424d809d006e0a244c482f30fad086e5468ac315c6152a04ec03700d2126c4c481590e321c54387870b013a1e644c187650dfe2b9c5758bcd156a305413b821b10d20cfc442897a867f231c41188291a0617d42f7861f020203bc2a58153195509de01b809d0f3226244c186ff15d630545738b5714061d9414480690936056438a870f079a138c43581d9143e3b844a68afb0f0a068c120421b890a0fec349812706f20d0419f83190af903b60ac888517e9027601b828900d21214251849b1312056438c87150e1e2adc01789ef079a1d8c082886d12e213043cd8ae715e22bac13b80ed1b06285460a8823105221e404e89e5133e336c56181cb0a0e086a0ecc15909261b6a076c1590ec630b201bc719131201a424d8491090a25ec29b89830d9e101401b874d110a1e5c0ac870b04fa03b4577877f15d62ad460a865f0cde0f341b04037910a1e5c13e80ed0efe0944127822303b20c644d3819313da2f641e680368eff048c09283cd13d91b3e4c1897b00d22624014849b010e09f4242834f0d9e0ce41f18dae8d9f01a424d808713120f6413e81590e1e21ac3678ded1876275c5758b2919162bfc4f246cf81d203d43bf457b82b21b3c61d89d715d62ca42bd47d78f361ab236ec0fd10da307224ec6190c4203142e84467817e1742232c76301f6352a169c67d0ae616b473a860c805700ac36e423988ce0ec2034c06912f50826440887b178901a64c48983093a21ac3eb827d00d20f340ac87190e2a1c3c385879b0472082450f8885119a2cac58f8b2913b232b460684c11e9e1a441f781250cbd08e64c187d704fa1274034898902b21c6438589ef05a608e404384bb0cfa11942b985bd0b6a3c6c0b48551115a35343ee44659cea11942bb812b0b61119633e8b9c84731c6413e8087069e19f4385846504711f5e24e8069130626241e6871910d61f5c4f7820f11121c023ebc27d02b22dd43678c3d0af5110641184408af70f040ac8c7f19162bfc75f88cd119e215c4ca449d84fa01a44c4849d07821c6438a870f12f6221c3cd8029156e083c2bd898285e7221c1e081590e2a1c3c04382f30f1a1e4c56087d7165627640c08a4b02fd0bce44383c102b20bcc36d813b15e22b1c4ec80f303011f5e4668c7f1442215c5e2460598622da224ec27d0e1625ec4c48719093a2adc442879713060f8c03481590e2a1c3c10481270c0a2bbc5758ab50cbf1a4c0cc865f17b1181609386930e9a1d940ce824f0332035c18c4209910a1e5c0ac876110d22d8c5738aeb15ca2d5c60a8bfd118e208c41483ab128e257c46c8208893b1c2c4bd898300d2262438c87150e1e0a4c04387d70c0a0d3c33e8bcb0b7a16fc2bb8551115a12721a7c79b07b205643b0834f13e51816034808713120f64149898302b21c5438787d70c0a1d843cd8aef069f41644f68cbd15e22bac43f8879069d15ee3b2857b10461eb23ebc3d902b2051c5cf817f08a2275c5948a208c0b1814149898307c601a44c487190cfa1e6c356812f0b62373c73a8e851e4a1f72356c7650a921b6a302c069131211944c1457b82b2287c228c8850f2e05644318857133e0eac5a08ac10f162b945fe895f08a22592232c7ff010e0f6414981590e321c2c3cd8465028e2e7c65e886310ae1d4458944658fae1f6c78d88ad0cfa15d45b885b502d202c4328805b170d05a60b48e8f0cfa16d21a7c13913b230548318c7f134101a6034834f0e321c2c4c4897b08ca15ec5b983f50c0a2ebc18e460586221ab22bdc2e707ea0c9419182b10566424416b82d50d4616f42df85870d62158a173c3f5151602b419182d705aa1f747178dce80d31c2c38c834f12f60fd430282b105661fdc44980ad0646206c23482e70b1201a4358857b0b76158c3494893869e25ec4f384648fef0d3c30282b3055e1c2c38c897b08ca0fd448b898311e61ac436b863313ce02b2319c323209a16ea302c719069e25ec1fa8e7f00da37940564465869e0fd438c8465064a2adc4c4832300520e7615982b1055e37544568d1b073a3a0a232c9890e320d3c55b8b730052059468d86ac8877045c1fa833b02ca346c1b9434f8e3226240ac87150e1e1c2c4c1886b11720fa413e8b9b07a610ec0368b73097602dc302834f063a245c4bd82990fee11943198bb10cf918ce0b285b50ff622b46cf8d2088cb059403685af0ae615d42d68589112623b423289d1074e360c72846058e3210ec5b980b70e16) (q (ReplayFast.packedGroup 6 0x1e242fd460f8b421c642428069016a38bc167870b018a11ec14a85fb89ee316a2d0c719063202d47178360890b1c6403480b51c5e0b3c38580c500ae1d3c24285a100da0c641b085e395fe01a423d8057052a14dc5958a2f150a22dc29983851d7e0c243f383028b43121405a80570e9e1c640348e2f059e1c2c062847b0d1221342d0853791a220a4227448580ae1d3c57f80b50e3201a471782cf0e16031423d8689052a21644328bc5104612144268ebf09ee3f32242c0570e9e2bfc42c8865178a02d438c80691c5e0b3c38580c500da0c641b0806908f6113c6c48a5688b32a0460a878f089f015c38a870f15fe2b0475f884486c30f946e040c59c5e1a2406242cf8d120f5c1e2860e818b0fdc0568bbd0b7a065c2ba90851d4902d60348057016a03141678361024235221b0c719059e1a24385833f812a2442167c0c502b2015c05a82cf067e00240068134859f015c062886d00d20f440ac80b501ca0a5438a870f1bfe1b742428458818b1c2c38c806900ae02d41fe8715052a03142bb800f019e1a1c17a82cf0b7e14ec1b0840303350fee44d88a70ff611721b0c7190e161c54034829500ae02d4062857712fe1d8443580e50ce20f3c19f8cf303010b3e38c82f512ee1c2c0348057016a0ff438a8295018a15dc00780d512fe1364072806d015a19c41e78d3f0a6e13e445340c592fe1d8434385bd0b6a01b429d82f5015a2dcc33883cf016e191205ac0c500ae01a414a87190e2a1c3c38583610bf60f4443682cf0a76121434486cf08f60fec4b8864d151a2b0c3c9874f0f86316c5738af115d613bc5018bcd13ee28bc5428c15016a296483f8b8d2012178c10d84d1089e25ca367c0ad0b7d19962388f9c890b21b403483d1052a1c6438a870f1bfe03f436e89d113ae12143f28d8316521d3c4668aff13262b044008b051512267c417854b107e39aa167c0570bf621b403483d106c2031414a87150e1e0b3c6ff80fd0dba11664e889d7090a360c5e68b290e9e17cc4668aff1382200441e8bc5153e1f9c7ac42cf86c217ec22c805700d20a5438c87150e1e1c2c34480ad059e2ef423b84710d9e2cac5948a85181a1df44b88d8d098a32cc52d86af0f2619923bec4d91db51b3e43683d1119a221c4b884d90ec22bec5af8a851db5116602b886d00d20f4414a87150e1e11ec1fd89710c9a2b0c3c9874f0f86316c5788aeb09de13d45428c15174e2e3480484d108b119361e889e516562a145d38533098a1344300c4f514b517ee1b080c500ae01a414a87190e161a1c2fd85bd0b6a14ec30046459bfe27445e680fd197617e42f888611bed1806343897f05ea21ac3b0864d015a37fc07e8cf28bf71c643438361018a015c03482950e2a1c3c385897712fe0bd443584d90ec2180432685fb0a6e234c453864510e236343c68a81158230ec5c5865f815a065a2fdc5c10aaa16fc0568dff01fa34ac4e8453780ae1d8403484d910d61c641fe8687052a1c5438785fb0a6e253423b84711e3919361e783b70c1f02b45de46019fce226c343907c8bf73f945ae457d9c06253a29bc4d90c2a14d43c48a810c9e30ec09b817f1d490d86338871902b20d8417a80ac8923040c77543618ce21c640ac83fd1d4a195424840c58e3201b406286550ce205641fe8f8c818b07e4036805700d20a5438c87150e1e1c2c1b0803f0aee15f41e780fd00f616f42dd86870a7621b42fd80c50a6a14cc26284d10c0214dc2fc460180ae01a43a785fd95fe13cc52d40c594fa2a045e68c3b0bf217cc0be874f018a2ee22fdc4d90ec214d485985f88afb1c641b0857700da1c2c34485bc86c301b438c833f0d120d841fe8ea5092340c40cb43618e321a240fc806d00ae01a414a87150e1e1c2c43682cf07f625c41b0816303290fee436806907a20a5438a861509b21d844d48a7d15022d5c60a8afb0133103c04c42cf90da0f443448bbd0b7e14ec1b0897109b21d8429a8a7d15022f345ab8c150bde253c4a68b8d119a1f8c40082ce86c30f4427c88870a66301c54e433f83f201b402b8069052a1c6438a870f0e160f3c07e808700de01ec1b084c509a213641fd849102fa25fc436853710da0cfc2fc85f515ce2bac0628d83182a2efc4d28b8d119a28743f2880117a514de5578bcd150a2b9c59085330f862334249c95d12e1124602b8069052a1c6438a870f0e16274461d8bcd15d61f0c242868707fa16fc007853b016e05a44e4448580d20a5461d8aeb0f86275c59489d1179a21b45c685f90bea23343f2873f107a200458943fb8e32015c07e8069079e0a5438a870f0e9e2bfc3578993143a296c4d28a89016e003c1fe83fb02fa30ec5408f5e87f721b406280c307f62abc5e68a4116420d945c687e705550fee43685f3111a1fcc3f283651d662e321b0c0fd079e14d453e8a811506360c5e68c3b181a05f419f874f0d5e269405b80c3001e0d9c43683fc867f1f0c19f85f50be221b429d86870b7d0cfe06281698e7e2ee202bc70b0e3201a4098815900ae05a42b98577005e0f6c19f80e50256135c1b0806d097640444b843618cfa36a219fc70b0e32015c0b485730cfa0b4c19f806d1b510cfe017813109761df2169c5731cea16c20f1c577005e2f2c2eb806d16e611ec39187cb05a505a602b813102b201a438c867d052a1c2c2da81e30cfa) (ReplayFast.packedGroup 6 0x27840da42bd8e161c64062806b0a1e034c034840b10ee0af417442ad943a2cd45e282ad11c620ec1818947089a40745af42e98e3215cc2ba806b016a0dec64f833b0fba003c2ac87fd11d61aca15ec5750ae616b42df803b0ff6003c17482bd16f61f742ed8165082a245c327858912d5124e2ba857310d21acc473849306f615542d685bf0aae25c415e8b7b082a3ab22d6c02d016115562aa82bb1bd5124e2ba8c9f06da124c3ee43a98e3215cc062808700d211ec2ba850f07b619c405a8057052a036446788d110d20ea4185829906f6327c35987dd11ce124e2aa87fc875319c45168a2913ae303453f81810a6617b424987c281b30314043806908f6143c1ed8671052a2cac16789d9145e2f7c025830881a71c642ba80b50e160ea42df806d0b5a2dcc06c80e110ee01a4062850f07b601ac33880b500ae0a54072812901a6060423289d71652233442c886510d2400c456860f1d61036638c85750e160ea42df85ad01b22dcc0368069018a143c1ed806b016a015c14a80e10ce204a406a8a0b08c90d0e07280e186f20df41a180e08bfb0cec690831106e9036638c8b73016a036468483788b5b031403580b501621c8c772457b8bfa01a204cc0570ec2143c4348069018a0f6c33882950e2a41fc53e8a8115062d5c60a8c0d15f602643e143a98e3215d42b9850f00d6031405a8069052a1c2c2d686630fba1b2c01d82e9057a003c5bd84150686245c17285891d6225c44b6857b07511b2e38c85750cc61f7403480c50ce202d41ba874b193d198e38c85548b5b1c642ba85ad0cc615543ee46638a1e03144548029175916b638c85ad0aea143c03580b500ae01a438586630fba1b2c15782b1001e158c2ed83430dae21543be8931131e24ba3becb9908360c8c23489168d971c6405a806b0cc61f7422e8d448cc70acc2ac845d20a2003a287c06b016a1c64385868721020bd428783fb8b7a16fc2ba83fb11ad143e0368719016a25dc06286871bca3ff216cc94704ee2532035c7190e1615dc035868705ea3fc2035c7190aee00fc0628671016a1c2c0348057052a1c5438783db0a1e026c2dd853b0bf601ac42c848716422cac5948bcd150a30340b4876105b225c427c853282d319c40b487c28bf70f840b382d506460c7c5cc82b3067222b4690406b80d61eec38587190a1e15dc04d85bb0a7601a406283db007e015c38a870f0bee17ec432864d92e2183e03480c507b619c402b82950e2a1c3c3c68793110e13e45608b53178a19144678fcd16562c7c23b8471150a183c5fe8a5b0a62204425589608c8b13e440388030c1e2dac4b0892b095612cc2988a430715183e4ec89b516fa0e4407b8fd28bf714ec01f867102d22f345908c9712e117de3dd8069018a0f6c338871900ae1c54387886902d22f345558b5b1642233429b85dd910e12e229bc8cd11a2220c3f18a2489731eec4a3894f0e8212ac0eecaff0bed05a62fc85ef01ee03ac0b4406b8e161c642878577013616ec29d8069018a0f6c01f8671016a015c14a87150e1e01ac3e18ae715e22bac5728bcd16ae2a1460a8bfd03ba116c4b88869119a23442fc85ef110603dc0758bbf134a2f1435787e316f1116e332888709f2233446785330a62259c4b2886508ee200c2558ccc83bb0f840b382d5064611b45cc8c5b09d2329a035c70b0e32143c2bb809b0b7601a406283db0ce202d402b82950e2a1c3c3b0874f15fe1abc560897105b201ac5958a850a6613a427c83e102ce0b541918ca7173101ae5a9874d07b600fc004845b00f6269407584b90ac61ac403584f918ae2df2035c3e102ce0b54456806b075e118c0ee44b98fbe0acc4728bc512a621fc48c88cf1006257c5b589d916fa0f8416a866285b31c2c02b80b50012143c38c8577013616ec3a6876112e21d3c57f80c500d211b423b847114b6128c16c85630fb2239449b895285b31b645c2841b05b20c8c01483e088b70f6c29b899f10ca233443b888707c2059c16a8d4f0646348425c845b0a3114de1ed887f119a233c2f688031872344c0c084a5139e24ac7e2450f80d203141ed803f0ce21c6402b82950e2a1c3c23d8087059e168429b850f15e217743e187610e9e25c457f8a211789177633885a10f7617744348971144201622eec50f155e1684468882312e6267c2fd873f158114de33883db0b4215dc01f800d1062216424388cd02ce21dc41e8879107625c43b085370f861e242ee86528bf711642fa80f7134914de5738af1179a2d5c4ec85f5129a251c83180eb09aa2644365450f8b422764517818120c6121407589a088b3168400180eb0302274c514848508b221642e585f4890b208c184880d119d11664cf8a6315822a2439f8370867f208c44188ce859f0314043806907b619c402b82950e2a1c3c5958b2913b230345ef818120c602e46298ac10e9e143a062c70b0e321a2419f80b50e321c2c06282f502b201a43858719016a03147178689059e121422c853710991686432900a8a6f01a423d8057052a13dc25f8c5b15021e3c60a844f889e219429b4459890a1c6403480b51c5e0b3c38580c508f61a2414a80a11d4a16842fd860f0ca2409c2ba87dd0fbe13dc25f845918b5183e034870b0e3202d40628e2f059e168430784f710ee01a423d8057052a14cc5408c15116e23343c689ca8bf7))) (q (ReplayFast.packedGroup 6 0x2bac5728a85182a2ff40ed42ad8fba22b44b8871900d202d464f88550bb601ac00782b900ae1d3c062850f07b619c414a82ac85cb10541728d5e857311b423d83e116e63d8a066c0cd11ce1acc47280570e9e012403480c50a1e0f6c3388295120a25c43c687c315e22bac5728a85182a2ff40ed88ad103e0b5c11cc47b03e5076e243845a831711b40f940cd92a223943ee883111ce1acc02b874f009201a4062850f07b601ac33880b50e161c6414a89710f1a1f0c5788aeb15ca2a1460a8bfd08b622b40668c9f10aa24242ed800f16e218ac313870908c608e2066c8e5115a1f7447386b311d2012403580b500ae1c64385841b068221544878de90c4e076c384404980ae0ae43a780b5009218c438c85af0c5e18942ba80cd031616ac15e87dd05d220c403480c50a1e0f6c33882950f1e1f0c5788aeb15ca2a1460a8bfd08b625c215cc0b5009218c438c85af0c5e18942ba80cd031616ac15e87dd05d2143c062867100d2015c14a87150e1e2bfc15c8ac085d30f8406982ba857b0acc7e442bb97da0f8464f88551a4212f44aa42b9960a2d4c1ed81bf13ae2ca44b88887119a233c43284870c8a20ba0dfc3db037d062e03480c50a1e0f6c0358671016a015c15c8aff03160aec094844101b2113c1d442bb818a021c034847b0a1e0f6c3388057052a03ec3df8d13098e134c2bd418b85722bfc062808700d211ec38c8575016a033402486250b5618c42b9850f07b601ac3388057052a20c442c87dd0bc623943fe82bb001e0cec0c580fb0f7e344c27981d083172394094878112e2038c0c589528573033402b874f00d211ec062850f07b619c414a8971055b1e340f9c4fb18b5033603480c50a1e0f6c0358671016a015c14a871510d21d84066847b010e026426d84c909aa04a40f9840b0bc60de419382ad057220a4411897314c632cc59684f111c614cc62d8a7d0e823fea15cc069018a143c1ed867101b22342156c86910fa121c49085c919c907ce05a806b00d2033404c84db0252135426480c5010e11ec024862f0c5a18c438c85750a1e015c14a8715075220a441182ad03e60ec417284690832110c659898f12e625bc418893483e702d403587190aea0124318862f019a01a404c84db02521c5414a8057018a143c23d8087099213541d4882910460ab40f9836d05d10ab63b0886907b619c427485331a2629fc54080f7145230ec60a817f119a0d5410dc2ad14b507ce1d683af193e1f7415c837c819b143c024862f0e3216bc3188069016a03341f080d317da263c28a40d3882e0abc6c840cd80ae1d84287886900d203141ed86710e320a540668a7d15022a0c5ab8c15181a121c29b88cd0bba1f0a066c0570ec2143c434871900d203141ed8671052a1c54387821b08ee11c40fc81f308b21f442aa88d10a6e23343f287e7110e033429884c919b6034c0a08fd30bee03dc4d58e2281a7015c3b0850f10d201a406283db0ce20a540698bdf1c0612e2066c06900ae0314338850f10d20f6c387871503f21554466847108ee13ac52d8cb319b60334561421b8a1e015c4348069018a0f6c33882950e2a1c3c299853509d613c426a8a5b1966336c56180cd119a2cac4ec81bf96fa03dc0758fd302d3314c0378bde819b015c3b0850f10d21c6403480c507b619c414a887d11060e1c1c187d501a61d0439f8743019a05fc2aa89d10a6e3fea066c069052a015c062850f07b61d8406988690ce201bc03d8c530bee03ac06687e516522342069c6710f8632f4578806f00f6276462980eb02f9012603480c50a1e0f6c33880b50e161c6402b82950e2a1c3c069804907c206fc03681f900de01ec2df853b043621a43b0816910fa17dc62d87c309d613c45738af1179a2a142fc853501d6419a10dc1bf03f202d4069804907c201a4062850f07b619c402b82950e2a1c3c25f8a7b15022ff460a848712e213e44438fcd119a21943078c5b12ce25943a788031e8905a633888690ec223345908b29179a30340b441bf8a1e015c0df8869016a034c02483e1018a00a44b841bf857a02d4069804907c21c642ba857300d2031428783db0ce2015c14a87150e1e086c22c87df0fba15544668877046a273c61d8c7d150205140df85570f1212fc27b90428aaf193c35987190e16155c2df8b7301ae093c36a82488aaf01ac38c86d10aae1b6400780d7049506fe2b986390c6a176c81386b316e60ac42ab81bf007915563388b2b0927276411a445987b619c42138b2116562ca45e689d9181a2f7c0c0813b028203dc4d28a8f0d5e152c3a78168884f121c46888cd1106289210dc069018a143c1ed86710e32015c14a87150e1e1d8c07d8181183a27444eb8a03179a2ca410d42bd816a034c02483e100d2031428783db00d619c438c8057052a1c5438780e5025206043b1846513a2275c5018bcd1652121c15e88d1043717e42fa88cd0fca086c75f42bd816a034c02483e10a1e015c43288690c99012603480c50a1e0f6c0358671016a1c2c38c8057052a1c54387847b010e01240728723025206042df876308ca27444eb853b179a2ca42fc85f108b221646fb404980d2143c06980c50816021c23d871907b601ac33880b50e16015c14a8715075220a424982bd119a2cac16789d913ee28bc542800117be06044d4804b009203ec18181fb084e) (q (ReplayFast.packedGroup 6 0x2ff406281bf110a1e5c22888cf1006257a062c15900d2012414a847b135214cc26d84c909aa086c4e38cb3089a09dc062810f0172021c5ef427780260074181421b8faa220469141bf81ca056402487190f3206fc44088cf100a188409b814703d71a4c1fb865e837f01243cc871901ca0564034829514c61f54580882f119e21dc44483e1109614545f6813702d232f434980ad033905a60f5801304ce02ec062410b82b201a40248295207d03164e3810b0132269202bc15900d2012414a87150e1e03143c58aff15822cd416c8b5b182a2344466880100ad0316575837b182a2cb446888cd100221ec53140b582b201a402482950e321c543878869016a2a3456185c30f162b9c5e682cf0bde3cb485840b590d205640348049052a1c5459a837b207d02660378cc280d7220402bc87b133d012603482950e2a1c3c02b80c50ce2143c1ed804910d21d840358277166a0d04560816911a20e1c04c89d116ae251c1b6894c81331c640348057018a19c4287804910d20f6c0b488cd11a2200414a876100d609dc1a0870f0e2a2b041c3899315122c6c58280b5037e225c3e8883d105e0af423d80870132418c51384c909aa086a0b4c70f0e2a0d04560805700d2031428783db0ce20a5459589d91cee03dc075901502d10e1e58d8b5310d20f6c46888cd100220ec44b8bc5125a06fc3f184c90af90d0613b8b0500ae01243b0850f10d201a406283db0ce21c6414a83410e821d1449087c315ce2bac5e68c150bde234446687e510021104417434184ee2cd402b80490ec2143c4348069018a0f6c338871506820dee5738aeb16ae30544a3894d11a20db621589988683012403480c50ce20a5464542bd979a0af213bc05700921d84287886900d203141ed86710e320a5438a870f151a2b0c13b88cd16422ca45e68c0d0f861cfc3a082bd8bea17bc16782bc84ef1c543878ac3151a01ac02b80490ec2143c06286710e3201a414a827719150b3e5e68b570bde1fbc4a3427790d20f6c5738af115d62f345ab89d9150a305446882ad04ee17242fa85ef057b03dc2a542ad8fca1f8c5bc85ee84ef200453687d516062c544178897010e29a41c3817e80d7015c02487610a1e21a403480c507b619c414a87150e1e01ac13b887f055a2f141d5899f15861e4c59989f315ce2d5c4cd894709aa238a156c27700ae01243b0850f10d201a406283db0ce20a5438a870f055a03645618793123a27cc15ccae715d62d5c60a89470fc62342156c76110d229f45408a8316ae305460688d113e61f8c56642778a1e015c024886900d203141ed8671052a1c544f688cd0f262cac54280d98cca08e4066c4c920d101ae3b088690fa221e448d89ed119a1e4c5908b3516ae251c13b8cae809301a4062850f07b601ac33880b50e32015c14a87150e1e033457f8ac1160a25c406c82ad165601243e987d110b220bc468404980d20a54385871900ae031428783db019a2bfc4b886710e1e1c5456080b500d603641568b2b057a0ae411c8a8118760f8402482cf10fe267c3ef834106720db40078b73056216ec01a837286db0f8400581e71cee0d0e16b834286830f845cc82e9083631d41918b73014e0cec0f342e99aee0b866af87dc859f01a414a8057018a143c1ed80cd15fe25c4338870f0e2a2b0405a806b01b20ab45958b6b119a233c4328bc510060b3c2778c34859f01a402b80cd15fe2d4c4b88295016a0314338806b0a1e1c3c38a8ac101b20ab45b58b2b07b6233c4668865178a200c495879b12bd0af65a983db110e121c46688cf10ca19145e242b980d20a5402b80b5018a19c4035850f019a2bfc3878715158225c406c82ad15e229dc0f0840d0822139c3b184c0855b0f6c4ec8a85037e19940f082398cca14c477d853483c307440e0c3e11b99062e1f08b95115903664b8870f0e2a03345608aff00d2031428783db0ce2015c14a847b010e036442c8879119a2cac16789d9145e2a140bd8665135214cc02584ef13b60c0a06cc9710e1e1c540668ac115fe01a4062850f07b619c402b844101b228842d0899e819b25c40c580570e9e012403480c50a1e0f6c0358671016a0a543c682e90f8622cc5788a850cca078465e8137047211ec4d48c5b09d213bc066881f075e0ec4482890706760db419c86b30752070400740cd80d2015c3a780c50a1e0f6c338878d052a1c2c0c582e903c232f409b823908f6316c27787c315e22a144d48665019a02d4170881b0752245a11cc8b300d2031428783db00d619c405a8719052a0f8416b83af1a4213a419d8c5b0572003a0f0c069018a143c1ed8671052a07820c5c0570e9e01a4062850f07b619c414a89710f1a062c0f0c1f903e5062e0c580b5019a015c3a78069018a143c1ed806b0ce21c2c14a878d05d21f0c2328cbd15e22b940948137145e2ff411c81e11b9e0ab41f084e908f6316a0f0c937122e07845d442ad993e2eb46e783b106f60f84160829908f60c0a11cc91911ea13ec4b1418b816a015c3a78069018a143c1ed806b0ce21c6414a8341055a25c43c687c315e227640c58239057a0f841598559064a003c03683430301062e034829500ae031428783db12e21d3c338878d03150ea63388295010e1284232841d0707294c635434180d2031428783db0ce2015c4b882e98e9e0a543c687c315e2) (ReplayFast.packedGroup 6 0x15c09887610092196414a879703e5026e02b907907661c6402b8131009201a414a87150e1e1c2c04d83cf076e02b434e85bf0a7625dc15ec4d910d61d8432c8b6315ce2bc45e68b57142a398c2f7894d01ca041448f81971c2613ec5eb409b80ae04c402486590e3201a414a870b01360f0c056869d0b7a25dc2b2879716c622545758ab502ae188204dc05702621d8402486590e3201a414a87150e1e1c2c0b4834115ce2bc45728a15150a2ff44bb879706f60ecc4bb8b57179a280c0988a8d158624742e182bd10de026c26484d50a4a25944b1889120de359204dc36d0262252c46c837103820b5404d83870efa11b419c852f09d236ea1b8c66101f60dc21bdc04900ae25dc3cb8069052a0d045728bfd15e22a1450a816902620dec42e886f178a22441d484fb12ca259c297891f11f23df2205cf1d17e50dee1d9805712ee01a414a804906822bc45428a1515ce2d5c0b481310ec21c5438783a9129a253c4cd837b123e1abc3ff8277075614bc46e86008753132426a852514b6072c245437b80d20a54024805706822b9c5ab8bcd02d204c43b08659125237141bd438785aa026c191437b8092015c4bb879700d20a541a08aeb156a2bc45428ae716ae2f340b481310ec2196438a870f125225344cd8b6f0fba246448f86af028e215413b85c10a5e256c30f436d892a0abc8288cea868304c43b08659207d05a638c869d023d015e034871900ae1d840b483db07ae0f141e883038d26047a167c87b2135087610e8bc484ef11dc2388cb2843b220453d8a81195a305424e81ed900a233a0b4c0570ea22bfc3b287610f7605640348049052a1c6438a870f0e1605a426484ed0a622a0460a821d026e051c0ab8693024a09dc43d81ed015a0fac0cb4277919a21ac42b81ed04ed087653d8cad18fa26fc549826b04da08740e482cf110221ec2b78c650c350b3e5408c1514f632b4466861f10ae31920eec889071d05a602b87510eca1c3c7a787610f7605640348049052a1c540ee810b030a05a453d8a811112055c27b8c7d195a305430f826b119a20dc0648c6483bb0124034829509e6072c0df8a7b18fa09b4134814d189505a602b875115fe1c3c7a7815900d2012414a816910d606145408c15119a23440ee887b08810776024806902b221ac14a870f00ae3d3c0c28a81182a233444088d114fa2d5c0c7875115fe2c1438c82cf03ba25243f1882e830b06fc0c242cf90d61f4c3e8887b105e23341bf8b2b09e62a140c2c90b196505a6387871500ae1d445608f4f0ec21eec0ac806900920a5438c870b030a21ec42b88cd16562a140b489a904ed0616387871500ae1d445608aff1e9e1d843dd815900d2012414a87190e1607b413b816916d60614442818f09f624fa0c2c069052a01240ac80570ea22bfc0f68db90e1e1c545608f4f0ec21eec38c81dd030907b683f8a81182a31fc2ec8bc4830b1c2c13b818502d22cac5af88cd11a2252444087e3133d05a60a389d9142a39dc0b48bde830b0f844318bc50ffe347202bc15900d2012414a87190e2a1c2c02b81850f321f0c5738af115d62d5c50a8a85182a0c0c1678067135214d4298847703da13ec2578afb03ba21ac434874904ee051c13342cf80d20a540c2815900921e643e18af1150a06fc1818aeb182a2ad44ec8ae716ae2f3402b87190e1e1c2c26c84c912820b3c46688d1031e145443b888110f607743a2810b15321f544b982ad17da09dc09b80990ade186a181c069052a056402487990f862bc45428185040e0124444818500ae05640348295099213544a088cd16562ca45428c0d0f162bfc52d84711ed10b3e02b8941127a01a426484db030a0564024829511a22334400888510f60b3c0ee878b15ce2f345ab83030faa042c23881ea86070ab441482d9825e212a167c069052a29f45418b57181a12e43e1424d86720e7c5cc8322830b01a40c2871907b60f5c1e283d1076602b4069824d09b6132426a852502460b3c28a8bed172e22aa167c069052a056402487990f862b945fe8af1142a015c38a870f110a330448e8f1d08ae1f2413680c1189509361d9806907b60f5c1e283d10e161c6413b886900ae061414a815900921e643e18ae716ae280c05680d3129e23643be833920e201a414a870f03260394717803f0499061638c806907b60f5c1e283d10766047c056818480af01a402482950e321c2c02b83b307b60f5c1e880ad01a60b3a0c2cbd9030a0ac476789ae859f0f6c1eb83c507a209dc43480ad076605643cc87c315ce2d5c4a3894d11b2136c3be833920e10ae628a8bec823f36945ec811f039d09de05686931e42075a02bc15900d2012414a8057207e02d643182b880af05640348049052a1c54387805710ae02d4531899f0faa2cb4560878b15ce2bc45ab8a8503d611dc238810b0fd107ae29a853309e6042a062c099030205f403d813d177d02d603482950092220405a87990f5902d6024888100ae031443580b502b2208c402879900d2012414a87190e2a1f0c5738af115d62d5c4ec8a85156a18840df810f166e07ac29a84770fd107ae09b84db099213540978cdb1cee07aa0dfc4711ebd043e08585310a6a11dc2768cb28217132426a8cb2818b015c42b886b016a05640348049052a1c54387810b15e22bac57289d9142a28bc5428ab5182a)))) (q (q (ReplayFast.packedGroup 6 0x2d5c1b5894f01ca1d3412744638f52388222dcbd90de111664668169110e1a2c15340fb83da261c43484770e6611d42108425083e107423683db04fe19cc07d8979054613ec2988a7d1502360c5ab8c15129e23343a6845901fa0daa22cc3e11c963dfc094800b0676079c63a841b0446093a07dc1ed10d2107c211876d01f611345e4903c889f09fc1ed84fb110a14c4603866e889b1db4145824488570394122812888230ac400743a98ec20f3c43580fd13ea0daa10ec887153907b64c581b903da00144c4827d10d205643e38bb7207907e61b58e1b02f907b63b0898a837b159c37085a682872a6c514882510260c1a09ec0ff09b9047e4b2880912c5041e7c784c909aa307a069c46f0a6501060208a41150a0dac1b385350a62108400b80c31ef5026e09b817d02c5015e0be818100f60d52024c08320a50016024821d00ae22143cb806901360f6c33882950e321c54387800503f2021c03d806f134a2c1c35780d3156a305446688cf0fc220bc40288030c321d1439c810681a7001404d81f900de01ec629805700d20a54338821d07b6050c0248797110a1c5438789a50d5e0ea427a84ef19b610745df8411010e01b408f8a8115d6076c3e1874f0855001608f8049043a015c442879700d2026c1ed8671052a1c6438a870f027a06f40368087000a2ae44ec864102fa0f84069844c800b04f4002861f0c42173405f89bf02fa2a4c4eb856f165207b208fc049043a015c4428797028601a404d83db0ce20a5438a870f0292047c27c81bd002614cc1d4806f14f61abc61289a5017a0772215c12f0855113607280e908570f8420cc681047110463a981d10d2d0ea62998c5b14f61cec61441f9813601240a381bd8092087402b88850f2e01a404d83db0ce20a545ef8cbd139e275c6568b290c3e188446688cf0e7220dc40287e11625015e02b89708287015c4b881f900d211ec04d821d07b619c402482950e321c543878797110a050c5b58b6716d2276455a8c15181a02640c0817f119a233c3e180b90fc217b40de882f16062c044df8a870e7215bc30c41bd8fa6201430c873918c9050e024821d110a1e5c0fc806901360f6c33882950e321c5438781bd1982257c277827715321abc39d87450f8632f43d68aeb02862ad430c88050add06f6024821d110a01a4238847b01360f6c33887190e1e06f446688cf0fc2200c41788fd16722c020dec1bd00920874442879700d211c404d8671052a1c3c58f8b29195a30343e187390e7618644b2880f09de23f413b8b44837b012410e88850f2e01a4238847701360f6c33882950e2a1c3c57f86af1d5e296c40184ef037a233a1bdc4f91981087602b897e823f13e462b871e820f18144af409b80ae026c4b8400980120ac42ff845c8137012403482950e321c2c04d81310d260874093811f078a0ea403484f902620f14024888502b21e5c14a871508f6041c7e685330e9a20a453d8a810c1232b45fe8c150b8234cc4b388cd0c321cec41a8480823f026c10e8127009204c444281590e321a4c3cb8069052a047c1eb837b026e2f6459f861f0aa63d5a1bdc3e5024e1a4c0cb8dc306310876024809b026222140ac87190d261e5c0348057052a1c3c38583d106f613ec0c7841110ce216c10e8783024a29843048bd90b82105430c861f08f6054c7e68823132d105634980ad07d61b3c29081970aa23ad416a8e64875302b42de856507511046024879700d20a5438a870f157232b455a8a8515ca2d9c0ed87c31e4e25921d4c88502b21e5c0ab8b3f0c410dee03484f9013604c41e88049110a056438c86930f2e015c14a837b043a1e0c09286090b82055c59f861e843b04c442d886700d20f440ac80490f2e0a5438a870f09ae14c461b875315fe270454f821c86f704c41b6c3d1031d026e02b897f00d213ec38787150e3201a414a804900ae026c1d983d7078a0f4458880ad04720db419c88850cb21e5c340907101ca38bc3b183870f8611b45738af115d62b945e68a85182a2ff42fc90b10bea14bc463896715fe17143f2834086db0ce444286590f2e2164432868120e238bc3b1803f070e1f0c2368af115d62b945428ab517fa14bc4b38341152e2b0c2e18619101e15ba1a0cbc511f2074211cc41b173241820decb4316562c7c5428bfd068208e204dc069037a012444a8797052a196404d87c300ae055c4bf82bd8cb21e5c0c78b3f0bca187a0dec70f0e2a01243cb8069052a196404d87c30e9e2b0457f87630e9a015c4bf8885057a0f9409184fb031e2164432837d1b9e267c3ff87dd11ca0acc22081bc868319942998bf3095609da15ec1db180e05a20edc6650e5208e204dc0490cb21e5c0348057052a1c645788a85013613ec2994169910a404a04dcae517fa2bac60a8af1150a11b423d897f015a22140ed88cd07d60e1c43686a880af012403482950e2a1c3c02b81310cb21d8404d8341057a0db40b4897709f21e5c5b18c3718b62b9426a847117fa3c74699436d8136012402b81310cb201a414a836d16c62bc44ec8a8501320364062837181ee41921b6c05712ed0af602b804906da1c2c38787150e3201a414a804900ae0d0415e809b02621d8432c861503f232ea15ec4d902621d8432c80ad0d3a100c2df853b12ee1e5c43882bc86db1e5c4bb434180ae25dc034847b0136) (q (ReplayFast.packedGroup 6 0x4c426d8275035e00bc4bc81cf0b920f940cc819d005a2f6212bc43d0ff223ca0d7c77b0ef205b436f87730e9a16bc39985ad035e280c53e857c835f1dec02382750ef2136c0b686df0e9a04ec69d8243048a06bc5608ac304ad16b609881890cba16b42b98e1518f6059432545af808e09d426d89791a8229f45408a03187615ec09f806f02ed161685a8d408503221414083fe8ab305e46ac88c683631de43bd81b10b0a16bc13a85588b5f00bc34a813107de06640ce813717b2057c0ad8e8f01422bf430386570b822e44429837310d60afc3d4888513c623422acc1b10b0a1dec3bc816d0e9a16bc2ac89788aa70c642a98bd9032d1566098802f0ab21b7c2e785c9910a13ec3d48d4114f62ff44b2891d123e29f45ab8caf18fa280c2c4886b06fe3f844a78973104620a42f0899f0d8e237c66d824508ae03fc1368153134916be0d885978d2a073a2c4cd4109f61ea44428b6114f5161634a83b3005e04c40cc81cf033a056c74783cd0c0e0dcc64f85de836304c40d88a0314fa15f42c483d30b0916263bd81b1140a30ec5018a7d0afa06e4023827f02da1dcc21b872f0b1219742b985ad00da38540bb81370b2d1626023827f03020ffc03685ac8afb1dec3bc813107b62d320d8c77b008e09fc3bc855902da1b7c3b9874d026204ec12182451a7615f41ed81af15822b0c12b8655031219740d8872f0ae616b470a8d4100da2a0461d8177026e04fc325857b18f5095e13f858904ae405400a8d3e8b1309fc0be8c49187613cc540908d14b506c60b687af026219540c4865d0ae622d47428648835f1dec3bc874d04fe011c121858916ae04c41ed8d3b048a04ec0b686df0362069436381af129e252c42b85af18e224b409f8b4f16a6104c56984f30a62312453d865d18fa1eac62845af8ef204c43a6877b04fe011c121858916ae0914363894f10ae069439983db042e1dcc0b68d41113e2a0470a8c3b182a16bc0c08177031204dc2b985968b5f19fc098806d0b5a19b45ac8603119e026c7e045ad8cfe15cc28f85b70b571544456458982620f6c023827f13a229f45f58d4104ae05f40bb81890cba01b445a851e8afb156413f80470486085c69d8245027606e42bd81a5027e01bc5608ac3146a2d4c2c283d302ee27446c18b570af916161f1837c8afb21ac1b3894d066e3ecc2d9457b8486091469d8f008ab3138c26d83e31ad10a5e2d887350cfa0a5c2ea85d71cf50a5e39a867d0c0e153c2a98c73052e15cc1698bb50f0e05b214bc67d005e0a8c739429385260a5c0dc455790f221fc4cf44078fba0b5c20387dc8aab19f475c450f91fe24042c24497892e1ecc3598b4911de25ac48b44bd897a308c45a83e10bf912f645a82b9055e105c1f08d90894f0c44690428d90ca209c42841f18a6a091421181f084ab1574098423f8eca0a343388255047e06e426d87c715ce280c023824484ab1d94146867117fe423a11fc765051a19c40fe825f047e2ecc253423f808e095411f44a59c1e1b1455d449389ee08ee0ac8c6082833bfc7128cb281e70f0463f80f31d7e09fc11d81b9010e05141df8c3d006f06e401b8c8b187e3cdc62040f38372021c13f83c118fe0cfc37688cd10d621a442b8bc501e612f42498af081e70f0419f8c7f119a215c5e2827f01e6262a09dc4cf0432090a079c1b9010e0f040348765174a3104578813b028227645df80f3094912f60dc812f131600dc3e387c50e9a1cdc3ae85b10f222b0a25ccc7f067e1f5443e8d22894b05f40c0813b02823dba250c4f108de14b21c2caeb13622bc45428a2f13ee20b41eb847b102e023410189a9061210a425283851a19122e4358c1d11a2214440c80e916562c8c3ae89d915361d5c2d38fc30dd112060ac81890e5d016e1f082b3064a0c74458805b166110ae1eb86f48753136c3b68beb10d22fc21d2c7a50cba187a1bbc293000a19c43b080fb078611c43e38af113b22a1417d8a5b19b62df407b83711fa601bc62042fb8992311213cc3f106e207b60be818102762d6207dc41f084a07b407d876104f20bec1e182a3040e29f45ab894f10d225da17dc41f084a10840f680fb04f20ea433882830ec211d423b842308da0f84725846906760bec4bb879b0f862b9c501842b06f10bee17d846d03da11dc23a841f084a108407d8279075211a41d286a302c90bee23681ed08ee11d420f8425084203ec13c83a908d20f84725867105061d8421182fb074a0dda234c3e11c963d9222ccf63001d0e9620f8425084207b407d8279075219c4141876108ea107443483db207a248c5ad8a0117d90dde1f089770f361f0c5738a0308560dda17dc3e11c9619c41418761026e0bec0368c231a1205943cc8cbd07b60dde1bb88d685f70f843b08323064a0e94158800f02ca1e643e18ae716ae253c43488d684f307b407d82830ec211d423b8421083e108c23680a9007221ac81e8b5f16b62d745048a41150a30546068edb07d609e472584590f86195432c81630d9a091417d44598f3625da13cc2831db621ac3b0815907a223343e1892306c614c443b8799064e09e41d640fb83da11d423b8421084a107c211846d130e03ec4bc803907a211643b68275020a09145038d4088b31ccc05482130072408c0db81c308b219540c4865b1f0a2be222cc3d1015221a422c8b211b06) (ReplayFast.packedGroup 6 0x208442b835f84ee1f52183c5310a6a13bc13b42d1987630540c0835f11a10b2643e88830fa90b0e0028523031222143cb80c30c8e20744108aeb15ca30545fe8a2b04a109667a787c684a311c420f8a53048e29c480484e6848f11c420f827714a61f54538886709cd08965ac8602837b215c7a68879194906be2e0875e835b09fc1eb814710f622045ef84510fa9030e3cb8885102901e657b8874803b0a0c4c04001803a260400e8001035e140c098401d800200bc09881af07ae20b40c4801d02ae091c27b8889206e2c845958b23122a0b1c1618d83136a2a1454d81dd0aba013401c886b09b23b6c194832b00f2232c103852d018625e40de801f0b51013623d8224803b00040178131035e0f5c4168189003a0134141827b12f213ec44287a9119e2cac58f8b23150a2ff454d852d12ce2594237847504b206f448f8a551f22169a084c5670ad223f2026c01d000200bc09881af07ae20b40c4804d12f213ec44280859fae14c2026c3d7105a06240848799007221ac468881916562ca43868a85181a14d429880d3191611d42768a94803b00040178131035e0f5c416818909b200e423d827b009a18a44bc4001803a2cac000401d810a007413f8131035e0f5c542863d0a610006042801d12e204c40d783d7031220b446788d1106609fc04584fb202221fc643821f000204e43358676810b00740458131035e0f5c4168189035a2cac4678581026206bc0458189003a06b45958085130106b613f813107ae2764542818101a6087c26884c50e4a336a042c01d04fe022c09881af07ae20b40c488cf11a2050c0c089cf13a630ec63e8bfd14522a04575897107ae09fc069808b105a062427d879b1aea130429980050e1a1c4c23a81ad04d604fc0428f4309562d0c5f941ad89521cf452e40d389e6034a0a1c35f043d007613f808b026206bc1eb882d03120b2400e804709b640446d08c1d1a7e30e4435885710c613b423a830712f100760988189035e022c164825104fe0f5c416814305a21efc83f8a7f150228a461d8c151fd606b4468801d027204fc43589c285a304c40c481af01160b241288385028609fc1eb882d0992135466d82d108aa2cac4ec8a2f035a06047f5801d2029094613f83d7077e051427b89d7190e2ca408584b8828704c40d7827f07ae0e14128814316562a1423f8530828709441c281af028611fe27d897884a30e143bd8733026206bc164827f07ae062426c84c909aa04bc66d825105a206ec22a8b2b13b206b40a38be688ab04c463f855712f10e1609881af07ae20b40c4838508fe1154467447f859209fc1eb818916562ca44ec8a85181a06b42c9853104c613b43e28fa90f85115609881af059209fc04583d7105a06244688c7f10d6215c0a184ed060e11d42c98c3914fe2a045148c3b061612140d6801d08170d545e2430784fe022c416818919b632cc50d899f101a202c24589d315d206b4645826308fe1c3422a4143826206bc1eb882d0312234442b886b18fe0b2413f808b190e14c469f8139027e29fc4e18a29003a007c18381430edd0e16164827f01160f5c0c484c909aa0e140858cdb05a2102c0a38f8085a3288c13f808b105a062446787b516562c8c4ec8a2f05a206b2164c27f01160f5c416818909e611bc2998d1314fe2a045148c3b182a0c2c18481ad11a231fc242801d059204e4753440b89aa132426c827f01160f5c41681890216336c52d8b1d1446286c2058b2b1646276451781ad03020b4609f9015003a007c183814305a1102e13f808b105a06244688c7f10ae251444b880d1016122c5748c8b0cea3b343e3438587ae20b40c484fb0f36102c237810b070a20547c387ac881714cc62d8a81128a32821c2c87910fe13541eb882d0312042c5a287d510c631fc40c8b1f0e1a1c4c5fe840a8463221c118404d89aa1324046847b07ae20b40c4800500961f1c4a288d116562c8c4fb8a2f15363434184404b800a0f5c416818915d60e1433c40018002022c09881af07ae20b40c48c870a62012c0268a7f14522a6c18385a30b4e1fcc35c8cb4810b21fc66d8a230aae0b443f6830680f304940d7813107ae20b40c488d116562a142508409005e22244da8b211b0601b412c8079010a064c296813709d6030c1958ff506c5030e676899118c60daa05cc5270c3e030c05c83668a4f02fc0658366837b0f5c0c4882d110a233c5918a9b163e2ff45908b5708de11d429385290afa06f42c8c6e512cd15f6442857d0d6e1c6c78e8acf12ca1e744df457d831232bc2be86b90d76168c4a7894b0ad2218c850457d8e363c745678a910fd1122e5148a9b1d7a0c1c01285a2835f06bc4c143c181ea0d52130c9df036906be4c581b9026220b40348261078206bc0178889036111464eb8b2918fd10f6098818915e22bac4ec89b102fe06043ab85a902723db2130c1b904fa04c4034808d105a0624130802f0f321f142c88af115d6159c2b489f7136238942d4897b0f8a2b945fe8aeb182a2bc44fb8885118e215c4318451133e1b145a0820311fa11e44af838d923e336a130c1b900d225ec098882d011a09f41ec820d031235d43cd8af115d609842c88c3f13b226c4026813903023db42d4420d831221ac245875110a106c613e820c835f06e413e814511aa0e32016c779036205b436f877b0e9a))) (q (ReplayFast.packedGroup 6 0x2a145fe8c0d0a6635d42608c4f08961124386871312c609b439d901515810c8603f80730f36088c26284d102620f6c000818920120c8446888270c0616745df8d7501d2303411543218262062411183db201201fc3cd84c509a2002c13f80010286219c11589d7181a05f46ba83550b3a3cf45e2422b89f60f6c13f8b69150614cc627844b0892259c43f8bc506aa213c0be42238016087c0988223064208ac4b8834587b6062413f814702fa30ec54089cf17fa32b463e8345113d0d1e13f80050f710d161ed827f09f61ea44428d6505b614cc4b289670ad2107c255906e8457000424f822a864300042cf422b87c2392a111c00103e208ac044822300ba167a111c00b02620f6c000818900b625c427d824a80bb059c00082d507c20bcc69085fb193e0ce402e87dd0836241c40f4097812e17ea005c00b0262088c26c886b12f20c4e1ed827f031213ec2988a81182a40244688603061b0b7c80883c1190d0b7e13f807f16b20d540748c48844704c41ed827f031214a40448223028e2f7c61d89d715022ca40df82cf05be23444138821021f043c3ea4185830a0bde276853085bf04c40c485290112088c15a83db04fe051c5ef89d716520b3c61d8a81037e000443182b70a6214d42768477030a336c3ea8e9b0b190ade1f084db0c7636fc2cf812f05b20ce416a8f710a2a354c11c42b584fe051c5ef89cf17fa0f6c27d87a9110a2e7c643894112c9088e0058979026214a427d800b0cfe02241ed827f00020624125822300b60bcc15a8c871a7e04e409f80e5008e270c01680111bce183215ac3e10569007e27d808907b609fc0c488d1183a2cac58f8b2313b22a145fe8a9b17be06fc06c8531027e0d5454b84d5003e16a42d187110e2e15c478e887f101e258215ac4db0b3e0b646a783e10c76167c64f83390736017469c424b87c209fc2368b991a260ce407283788457000424f805b05e60f842918223800217ec2cf400b82620f6c13f8001031210dc26c886b087a002c04480051caa08344138223056e20fc1a380f50456103c23b82b50a6a080c53e842d049508ae1ed822b09e613b45298cdb142e1c94155824b13a10ade1ed827f103a233459589d9150a2f7c1318530856b27c45ff8d8314fe0d8c0df82f70a69095661080668447208441381891d362c5c40e88cd0f1e1e545948ac1181a03e63ae87c6801704c421b843d10d60f6c13f80010312157c46888cd104e002c16782091d3603e42ce8b5901d21ee207cc799028e09fc72a8f291979002e09883db086e21ac0c48001087a157c4688821104e233424f84d901f209fc45a8b17106220fc1a380e501ea002c0368097184605942eb82230626095420e822b09e613b46278cdb0a6a301439242558a2a0ec416f83450836240c7ca846a8447059445a886b09b206241118417083a125c329850f045613a468b422b87b609fc2988c8714fa0d546c18a1d0691088e28a83ad075e0d144aa400b886e04c40c483db09b221ac000843d0abe2344466882710422c5c41f834701d203d40728831093e03e413f82b50456095400581650732003c190829900760d8c51e8b8f16b61d34033400b80020ad445a800b092e0adc32985d704450ade20b850f1a2d095627483970a620c8453e82990497360c1b1400b856a22d424f85150016088e111800e845721ac466883b107e136401f82d5177e0c8459a829906c6360c51e8a7d16b614d403389490eba10944714223893e06dc11183b106420b7c15b824b0fba39d42bf840684470b5c18682548017145445a800b0bae088c1d88321068a08ac6ec87fb0836240c3058c770726245a1a3c27f06ce28fc6c189d7181a29f40c0817d0a62167413187c4844731d41ca841b0446038a15ac8b5093e392c191832505ae1f7415a8e6702ca127c19182d71c96145411c83ad068a0d1c73387dc8abf21ac26c827f16422cac5948d8316ae2a1460685350a62322c27984ed189e1084212836306d625242d980e90933210c24c443d90d613641ed827f031213ec79a85310e1a1c4c53e8a8116ae30544cd9009062e234221bc13107b609fc0c48529000a10f40238ba5187a10da21ec13107b614a404480051caa000421e88b505b2157c15c45a7916a0f8424a8b9905720ce40b3816508220dca21ec005011204c41ed827f031213ec3cd8f351aea3164264843d04ee209c41081bc8b03127c2bec3e11c9607022afc167038114ae3b283db04fe350460784c08a53000466c4523984605942fe451d893e12f40b284688a070cec5b644e7852a00140c48797110a030c323881d104e20845788aeb15ca2a1455a8bfd0cca0c1c5a287d5106a20dc4af851d0c3112b66c68c0f0c8d0ca643583291c3e3822245c04507210fc603b8e5e84ab00f42af87dc81cf04c40738a8104a90b260f688271d360b2484d41ed919e234443182c881cf0a2c1ed81891876305407390a70c06215c74b40e787e2039c0f644858aae336a222c44503122334468836706d620fc2568421215907c624a805b05d103e63b283db0526062425d80f910d601cc0f8859d174a2b9c575845594062d5c60a8245077f01941df41f190d603e425d876507b60a4c29588d116422cac50189d9150a090c0be80c103e111464ec804102f90efe585894e837b06f43ea408589f2221c0424385904e) (q (ReplayFast.packedGroup 6 0x29ac42081cb00a62d520d7c00b12f600dc017813100b6002c00087a90a1206e403082711112055c0c4898b0dfe2bc45758ae5142a26d455a8bfd04da3f6471984631e9225944b381cb0ad2246c3cf405b8002002c8488037024e0fd424d884b04a2375410283a70a0608e201bc00b0262016c01489750262016c014800b057e04c40c4800b0372022411a89d7165230ec5758145078e09fc0348c8b0f8a1f1c5d287950eba00dc56090a7104e3a6c75f909a80b7002c0dc808904fe04c40c4805b043e06bc0a3817918762bac4c281e583da06e20d7c0010016167c1fa909102ce079205dc5571665016e0d7805b028e002c0dc808904fe04c40c481ed15e227640bc80470175016e0d7805b008e000400590910372022413f83f5026206240348ba515e227640bc813703cb126c68d831c835f002c4c54109899e011c13f81b900d22e9457889d913ee28540bc8139047e126c72e822f0a72079427485130f3609a205dc00b037202240348db11ca9017605d89c280b704bc000800b0936212c02d805d0381002e084800b12e100761e890b51db9002e005801d0213002c017813103e2222408483d1031213644358a9d16562c7c5428cad0aba081c092869512f206bc23141f183e225c400581f1003b00740988109005e26043d484fb07a206240c684e7000a135c1618c5883e304c408483d110d607c44bc810910d6136409883d1001600bc0c482830f3208a484a800503da209c410881d15e221ec54281850fa908a6005802f0f32042443584d902620f4400082b7024a08a215bc2830db61d945738af116ae2a144a785310a6a109427984ed189d08a6000849f00160cc422d41f1801600bc0008131031222140c78585024a165a084c00b000204c41fb812703e20f140848b110451088e09888210f52062474d86031682336c55188fd124e159c24e4109826207c41e2800b0002042415b81271ee2125411142b78002002c093813103e20f147b8825110960ae2128c12707ee2f6404f8efc8213094409881f1078a002c01c827b005e00040c4810903da0ada164c8271d360ccc66d8219123e12dc82b42b7824e165a084c00b005e1ea4098888509f609ec5788aeb15ca2a1455a8bfd0a5e25942388477123e296c52a8aa316760422128c13103e20f140058039024e000401785250b2e0adc3d4888509aa132426d827b031207b45788aeb15ca285460a8bfd12ce259448d891d1282250c46388211d3641bc4fe87c904da053411041f1801607c427b803904f6094401781570072049c00083f7026206241bc832703ba292460681ed13010946005802f026207c444484f702ae00e413d812700020fdc0c482510a6229ec5408c25182a0774466832721850946005802f0262222427b827b0312136c26482510f3200140d88c59070a2072128c02f0d2a1dec127819d0332035c70b41f18016049c00083f703e208a63408b990836016c63a909305620fdc3408b9906c22db4114422385722f6415888b083db1e6400287c48213002c0178131031213ec44287a912ce259448d891d0212127207cc3db04fe062427d830c81cf0d540be400b8262002c01480e712e213dc0a283db04fe062426c8531190e29ec54082df184a3054853843f0c05039e0058131005225c400584f7028a04c41ed827f0312039c0448c8717be132426a8c3b13ae2a045948533037e09dc1648cda81cf002c27b8145026200a41ed827f0002062407c80e720f614c4643897914f601cc03f8c7d184a270c05e80bb071e0e24688826511061e542298f0681f3002c27b8145026200a41ed827f0002062426d84c909aa25e40f68bdf139e30ec63e8c2515022bac25f8c8b189e111c224838904da09943ca8c690e2603e20f6c4d50992136c005813107b609fc0c4822315e22cac64581ed11a22334413859d1d7e1f1479b87c6844701fc039800b09ee051409883db04fe00040c489d9136a2a140be84bf1386313c22380bd071107b64a2813107b609fc0c481ed0a3630ec5758c8b0f8e19d4389859d1586429a0f6c94500fe01cc26d84f7028a04c41ed827f0312270c05e80bb04461e3c3ca81ed117a16741c78c270f8d07b627b814507b609fc0c481ed214e042c56187130f8e124c57884471f45088e13f83a28017002c4b884fb044604c41ed827f03120b4404483931656402412883132022321c43380f5072b0d54190439387b609fc4ec8a8517be06041e081da84a3131426b808909f604c41ed827f031240241c988d1119e050c43f82511a250e4e26284d101120f6c13f8189104e208474d86030faa336c13b81bf1a262a0407a8c3b06930d545ef42d1844604c41ed827f031213ec168830d8a620c4c540886710b63054186832183122f143018f3c85a3002c4c08223098a134426b84fb001604c41ed827f03121e6c19082d116562c7c59489d9150a2ff460687250a6635d42608add19b6112c3898f030ee10b461908223001604c41ed827f0002062480482d113ae2f7c0c08139027e050c07a8abd11a10b460c483db20121e6c26284d109f609fc5b48a830a66313c225844912ce258c16888d11d362d44495873b0e921f22168c79b04fe219c45e855705a22d445088aeb125609a439e84c086431e6c11184c509a213ec09883db04fe00040c4807f06422cac58f8b29142a) (ReplayFast.packedGroup 6 0x2e098828302b20f6c0058005006e011c086897100c211b423d81ad004d043600283db02b21d9426d81ef174900de005813107b60a0c0ac803703da2bc44ec810d035a25c41ed84d9035d04360058131000a0f6c01b8e55010e01b41a380e507c20b6420c40378016001409883db0506056401b81ad12e2136408689a908f6021c53f8a8115062ffc61d8c0d04022b645ef41ad800a0a0c27d879b1e6a35d403084d1098a2bc42388cdb14b627647b98e7703ca3d1a086c0370016001409883db0506056400084d910d63cd445a810d0f121be42b98e7503c6244a086c13107b6056400580051e6a0a0c00087c5103a20645788801150a06145838b1d105e1f4444b40378016001409883db02b2043423d803700c30a0c030410d825e002c002813107b6056401380bf850611b42d3806189f61e6c62c402787c200041c3859e801704c41ed815900161e64013806107fe30ec57586ff12e10186005802712e2043400581470f3204c41ed828302b2000426c886b035a018405f8c8b0f8a1f0c4668015208e2c7a0d6c10d0016009c0a3879902620f6c14181590002157c16781ad0ea2074c53d8a81150631f46568c3b181a19040be8bdf0f8a03d404780150086186c136826708ce13b47c441d382620f6c0058799021a06b43a88159004e157c167886b09b2051c1418ba70a6213cc2768c4f084a10840fc80e90412074c55942098262043414184d9174e0f6c29884f309da313c210842500161e640d6875102b2009c2af82cf028e000407a80e903a627445068ae717be1f1404780150086186c1338f8908cd074e4358d8316ae0d8c37d8948835b21ac26c828302b21f0c5738af116ae2a144a6894f174e14c4257842509e6313a086c00b004e16044b8805b828e1e6409883db05060564000805b021a02fc466881d163e2ca46568c0d0c42322c0a1c0150f8502fe0a3879902620f6c14181590002050c53d8a81150632b461d8c15181a05f45ef8c7f19161f143e1801300e2082400a8bbf017e186a0a1c13110f600040ac83db0f32051c0e9805b050614c42c9811909da32cc0358a5b035a25cc63f807d00e2050a086c001026205641ed8799028e074c14184c909aa042c66d820d1a4627145958b1f13b232b40be8bdf08c2004c05f810c83a70a0c279846f01a6316462d8a7b0ea21d7463e8d8f03a609b2106c13110f61354264805b028e1e641ed828302b200040858a5b035a25cc03e807111a2050e40c8bbf16562c7c59489d9195a30340be8c8b0f8602fc0a1405b828e1e6409883db05060564431885700b6083410f899f178a04645518a7b15022a0c6568c3b181a11840be8c8b08cd087e0988159000217644118b1f0f5a20546568751002a1882106c13107b6016c42b8863028e1e641418159000208240358aa3023229ec5408a83195a30ec606817d19161f143e184670287005430d411981a614c42c98f5c80b7215c4318799050605644a284c909aa1f0c5788aeb150a30540698cb30435009e0a3813107b60a0c0ac800109f622140c78b3f1f360b6c41b87eb0e72005479a87b9128a050a00ac6e30d6e363a005c13107b60a0c0ac80010cfa002c02d804709ae009c45a89710eca21ac25d801500da2f2c05286ad00e21e243ca864f18e2274404d40a5800219f439a80a4804f016c00584d7008e000433e873502620f6c141815909f64044298806d1502305401380a5893e369c1088a190ae615dc2a2405b800219f439a80a5175a22b473d85510232016a052c001014a2cf409540a580021cd416980010cfa0294247411b800219f405782d31b4d002e000867d0e6a087c4b8800b041a2eb408d8e7a843f087c1418001026214ac45a851d0d5a228c499421f825e083401bc8b5006e25c2106c0010a86002a102c0010d1e38442a7872f0b7a0f841c383251662036c12b816d0e06245a030c3d315e22bac4ec8c150d2201820f8c8850f2e20720d7c86b000a0564320809903ca314c5df89a5035e2d440f887511e9e1e4440e88190f8a21ec1048ae7125a1f9c6c18c9083e3056442887c715ce2bac5ab8c15129e23343f1820883cb01ec07a8180835f05640d48bbf134a3d3c3c8881d10321f141048ae70fc62d5c4a441a9978e1f1a00ac015002e151c12240618cd60b3c10d402b80021cbc33e864f0ca217545e585d70ae615d42bb87f502da1acc3ee800f11d600aa02dc0010cfa18da01bc0010cfa04bc17185b11d0a39d2005c00111460a5a000c0010016260a000c00b00b604c401b886b005e06a41dd800100c22224380898a8353002c4c5800b12f6016c0d4800b000207920d4c131006e21ac0c4805b005e002c0dc827d03da2bac60a8885118e20844138ae517fa2bc450a89f70f3201a427481af12ca33040e5891b11f6112c1368603075607fc0a6815303522efa0f2c49b080214e20d7c131006e21ac0c4805b005e002c0dc827d03da2bac60a8885118e2b945fe8ab50f3213a46ea89651982107448d822280b7016c005897a80b704c4005803713160f4c0dc808904fe21ac0c480691aea1e6c1068af115d630fc40e882713b2305409c813f10f22c641904037801606e40008131031200dc017805b02ae01844448271035e26140f2879915e22bac5728a15136a2ad45fe86210c3e15a44ba82711fb21424769896504da))))) (q (q (q (ReplayFast.packedGroup 6 0x31f46568bfd1e16259448d891f088225cc5518a391e1e0cdc04a836706c6159430880ff05361edc57c40959472174419b862306ce054c7bc40378036009c016886b09b204c41e8802f110a1ea427d800100161cbc34781af04f601341bf8a7d14f6208c6c18c7d17fa25944b3891b123e24742208973190628e401b8319016e088419b826906c60a6c8374037800200da016c00100161cbc34780ad03a5009e00d81310002002c397868f01ba009c01684db026213ec01788850f520f5c0268a7b17fa259448f891b12ce2a0460a8a7f14522ffc6568a7d16ae11ec1f28001012a02840368319016e397437280e91192200c414844107561d6435d894e81d304c4461889d213102861f2812700023c8a04ac3e5024e00040748dc1063100b61f2812700021a3c78b89a6804f0004181401b826213ec005827f07b6006c01388850cba2604015c4d910d6156a013c00b1302006c09883db04fe13ec26c886b0a6229f45408d8316ae30ec013802b01ca0dac352829b053a00b4095809510460be40bb8355166a2f1448d8caf12921dac471409590d60f6c13f84fb09b214c453e8d8306d60a743528a81182a30ec53d8c7d14060dfc84b887f0faa2f141aa817700e2269410b8fe105961d62016c00100161a3c2bb81670aaa3f74456402b82620f6c000800b0d1e00b42d8402782620f6c13f84fb003613642988a81187629ec5fe8c7d14fa2d5c6c18a0310d60004005872f0d1e02540238f0b06d60d9c013802b06fe1f9c0508b731a1202dc2eb815b0f9a32e40b6415b8f1238544b289670d6a246c48f8adf01c728cc19b40a18002002c3478e110b560282015c00b012a011c000827f026221dc43c887f014201b40578b731a1205dc05b802b027e1e240718a33066e103c10c8269047a06844ce40e38a220aa456440a18002147a013c00100161a3c0168026812b0004347872f1fe61dec095802780022d1a00dc00b130204c41ed801b0cba221413f84fb0002002c3478027056a01b4043809505b615946d34095957232b45428b1f14d2348a00dc0010016006a013c00b000204c400d80270cba01b415a40278016000400d813107b609fc27d872f0d1e08142de846d0aca14cc66582da803709cc390400b8016260c005897b012a21ac0988159001606e400d802f04fa07b45758ab5004e0fbc0008a1f079a126c05683871d6a03a204ac00b12f6002c00d813102b206e4017827d03da025409b8001024e1a4c6784095803600bc09888850002002c01e812715d62ad45788a15004e1e641f781b904fa056430f85c102b6028418c809517b20cec071821504d613a40c1822682b7006c093800b07de04c40ac80e980021a4c0178131032e04dc0ad8f490aa638e201ec49b05cd009e1f780010d2640ac78a89a68037002c4c18131004e0f4c00d8047001606e413e806902b21d9443584bb174a138c700806d15ce0fa47a88e7e804f002c0dc801b008e09f4034813102b200041f189830eca2e942a48af1093642444ec8dcb063a01b45b982af02f20cec6ea8ce28037002c0dc827d00d204c40ac800100360f4c01380871caa00f44b887830f36422c6f9403d801606e403481310036056443580e9007904b626f84cd14b503a600581b90262006c1e98027010e09f40ac8af115d6276460a81e502fe0d544f2897a804f002c098815901d2009c4c140e9837201a401ecd7512f5009e005897b003621ac09883d302b22bac60a88cd11a2200400581b904fa2bc44ec81e515ce2d5c6c180692012009c0de812d0f3606e413e8af113b207945738d8310d60fa40348c3f02fa00f4036806f01d2103c73f8511053228cc19b8362837b1e6c13e8af113b2079450a89f715ce360c43584df099a00f409c901506aa336c51b8bc50a1a072c19b87e703fe09a41168364807b1e6c13e8af113b207945728bfd142a30fc0be806f01d22efc2868fec804f200413e8af113b207945738b571b0621ac01e8027025b04e41aa8a37178a1f8c3f3894906c6247c19b40278f362854435827d187e009c0f4842504da256c4a4403d8f3609f457889d903ca2b945fe8a1509be13340138139202a0d544fe8cdb0a1a072c22582691816258a013c79b04fa27640f28a15187e05f403781e901d22efc82f401b801606e413e806902620564000812f004e0f640438e55003635d43e288b51265006e00581b9004e021c09883d9130609f4034815915e22bac57289d913ee30545fe818102fe389409c813f1386006c10181fd08f2073412f825d12f6056463f8a21037a32cc48f896517e6155c5a040278016126c013400b826205640008283001600bc349803d025a0f4426b81d703da2bc454289a9174e0fac0e7846d070e3ad20ebc131025a0f4401e800b005e0a0c0c681d712e21e6437f81d915d621ec60a856083af000405587350d26074e7908414825b00040058693024e0f9478c403d801600bc098828302b206bc0f68af115d62a1460a803d07a206fc09689a90cd6176426884c519b601ac803899e825b04940008693039d00f60058131007a0f5c00581af007a11ec0988159005e0a0c0f6800500c225c45758c1515e22a140178131059e31fc0f5821a807b0f9409280010d2602b40eb82d90472056c5ec83390aa60ac4096803c835f049400086930e6a02ac01bcf210329) (q (ReplayFast.packedGroup 6 0xafe698800082f705ec00042b7914a0002154c9f300010a765338000852f0bbc000427d921a000213cccf9000109ce6bc800084d732ec00042679c8a0002099c1330001097e6ce800084b72aa400042598d4e000212bc69f000109463508000848f2dfc0004135826a000211fccfd000108f61de800081fb03f4000422f8bda0002114c5e70001089e2f5800084471da4000421f8ece000210dc53d000108363ad8000841317a400042058b8600020fcc755000107be3a7800081e303c400040ef81de00020f5c5c7000103ae075800083cb14fc00041e38b9600020ecc5c50001040e08180008203040400040f781ee00020ebc54100010416082800083ab196c00041d38ce600020dec659000106c63b08000835f1d8c000418f90ca00020c1c859000105fe436800082ef17bc000416d8be200020adc5f30001050e2fc8000827b1db400041318bea0002097cb8d000104ae2b18000824f21a4000412594e6139208dc5310a6a091427884eb0846313a07fc2930112001410140dd800219b461d8c1501ba09e424388651d7e180c46740f5885e0daa06ec0010cda0372074c001078619b42988a8101bb30ec60a827911a2121c30140db800214fc29e8ca88187000443683cf01fa19b469f84450a6902f62938336814f00041e7866d01120a446ff40a59ed6120a050c3e11b6e235a04ac0010b8a246c53740799372120c1f08323063a029c1578ae080e321fc464406f9a762f247854063898e134c52a405d82723c3202dcbff145207ec184872d1ffd014e13e82830371013e6418220805f0b5416b85868037042c17b8cb280270f845d5400b8546059a000c01b12f6006c4bc800b0262004c0178889078a00040ac804f052a00140ab84f70f3207b40d8881d15e22bac3f08a15136a2ad471984c3071e0e4431081c91072201c4cb404f826205640058013005e22241e280010072013c14784d702ae13dc3cc8edd003a018c53e8a7b15060d645018cad181a1bdc31081430f89013e009800101561cd401c813102b2002c01788890d260f140928195134e04dc204849f0a4213dc14187990b1e05aa009c01b001604c4027801312f213dc13f865d078a1e6400281ed1caa316457881e9142a130a009c04f0cba002c09883c50036004c1ff8c3b150215744b840138036014c4b88131001613dc13f83c5009e222432e802b02921e6402d806f20f6321c0318013017a0172037c4f7078a132426a806f097e316c5408945079501be627844708923d52031cd270a6101760988293078a00042988c8714f6023c612848a809f006c005813100a6013c02e8971000a05640a284f704fe0f1426c886b040e41ec64383b914f62a0c07a806f18fa30344d28e3304b1017600d897100a6013c09881590016051427b827f078a1364435820720f6321c1dc8a8101ca03d460a8063097201c44d24053803625e2027c00b028a13dc13f8131078a0564029874d009e001411d87c7188211c423b8af100f601bc0f489d9142a099428d8d4700b9013e00d897100a604c40ac80010cfa002c1e2801b009e00b473a8e850ae639e42a882f30f663efa016c27f008e00b2031c001015e029408d40538016006c029804f12e1014e00085b0809f04c40ac827f078a0394097802d89b641ea00dc02d0036262a01bc0ad17c9006e01681b9003600bc005820f04e21ea40ab8509006e1d3409888870002056404a8aee805b00dc3a6800b0262221c1e284f9003600bc0ab87a9005a05b43bd87790dbe09d426d85891a8229f453d8a0316ae31f46128caf09863c3c7ec81dd0722115c027881111fa2cec5a18a31000e27ac19a8d7303a900b600d802f0f52002c0ab813109f20f1401b874d110e0564141818f04b6316c59f81ed00c6188430f87ad005a11c45788805106e1f844da8a850faa01e417d805280c7001414a847b1a4900de01b898b003600bc3d4800b02ae14240988887078a028413d80c300c6013453d8c7d184a2ff465884c309fa26340ee8391087e3eac69980c70e920734163893b20de2cec55f89f9000e29b4495822110c604f2031c0c3014200dc00d802f001600040568be50aca036c092806281b709ec09883c50f52055c28488871dba29ec63e8c25195a2ff42618ed303ba0e443118fab039607245ee881119c1018e000872f0d2602b45f2819500c6036a061c0a104f604c400583c5003600bc3d481570a12221c061804d14f631f46128bfd1962130c0ee83911f5634cc25880c7039a24ec4218b3b14620cd2061c01b024e000434980ad0d79028600080370e5e006c349802f001604c44c080dd01561f3455680a1081206740cd89a70c7e0a82050c0010e5e1a4c3e68fbb0dfa1aca01bc01b005e002c0988887000205643cb8037037214240ab827d03da02565788aeb15ca285455a8bfd04da38cc7a48fab039607244078ee8806f04c40ac800100361a4c017800b110e0f140ab825b050600b459f812715da118a016c4f9078a05644438005052a07c406186471a4a00ac256885b15e2135c2628357048e26d4403838a80370a8c005c00b0036262a013cbfd18fa09c45a08cdb0432247c13481cd17e5006e00589790016260400d8027024a00da013c01b004e00b443584d902620f4401788850f5213ec000800b0d1e09d46a0858506fe29f453d8d8316ae) (ReplayFast.packedGroup 6 0x1ee342802d00f613640a7407b805a13ec14883db024e074c2988d3f189229f4540806d00f62f3460a8e11119a234429d8879023602c20a7c0030e5e1a147f981c08237056c0fc8e26805b074c01683d90372021c4c5805d83720a4c0d880691c9d00b64bd898b005a22140dc812703a60a4c0d8806906ba0eb45738aeb03b22f3455a8c1505b601740a1402d8546126c0dc812703a6000c1f4838713160a4c0d880690f8e2b9c5758bcd182a050c01683d3083e2334804880100f100b609480a48007000c0a7800312ee046c0e283d509b60a2c44f811b000626241ea802d000625dc001811b1312136c13e886b0d0e04f41ea87bf0e6a40440f1806d155e101a13ec2f507dd046e001811b029f19c44c3411b8006053c13e81b90e6a02bc14584db023621ac4bb889f0d0e0fea08dc00312ee04f4001814f04fa06e414584db113e02bc39a81b90d0e0fec2df853b02860b8c557829914122a1449c811b07d909f60e2800304d6261a0e2c0031311053e0a7886b0766000c4c483c3130e09ac39a849f015e24e410982af0562071436c810d0d6218ca135c4db04fe04f400287c715ce2bc450189d9150a19841c982431d76068c6a384f308e214ba0a7c003029e06e41e783c3130e25dc135810c829f0a14001813d1312136c4c380050f8e2b9c5788a03179a2d5c4ec86610486184c0a1825f1d76085c71a410d8d0e3ff2001c003024e074c09e827f021a06e41ed802d09b6053c0f18b2b16be23344688c7f00ce20044cf8b17023230141ff41e384fe276454282370231053e08681b909b60f6c13f812703a604f40a7814707fe0c344eb80b11725053e08681b909b6074c1ed802d04fe000c093813d03c602c4468827d029e2c82058c1ed100202c20f6c83d085a3b820f1c0af0372136c39a8127027a0e64466853b164221cc0a7c3c10979043613f8003029e04344bc414f800625ea058c079144a050c3f18422800f238c4a34003824e074c09e800303720f6c26d8d4114fa2a045018b57182a0efc1c9400384fe049c0e9813d062a2f340a18003000e2214140809907b2262c0f68aeb156a305416d805d918e201403c400383a6049c09e8315179a050c29d813116ae280c13f81e310ee21fc43c805d029e021c60e8181068e1f9422089cf0e5e1a145468c7d0b6a16fc0018577016200441aa82e6829f14ec13f81d300f2234460e8b2900da3034577843680f31f94512405d84fe00a409381d3027a0ecc1ed83d907a60e9424d807909821e6c1ce8af115ea39fc4ec8a1509d201b402e81790212266c0a741e383a6049c09e8315179a050c29d813116ae09fc014843907660f6c1ec83a5086a13043e987d1195e078c12d882f02120d2c582443984fe074c4668b2b16522764606818115de01b421bc6851c2110d613f81d307660f6c1ec849b074a13043cd8aeb15ca30545fe88c70fca28944018b2712cd10b65ad8aab02610c5609e8ae715de29f418a83a587b6262a001c003018a152a16ec16505b9029621d8b7307d20e9445682b3014a0c921d2c07905aa0702005c1650016003a173ca8d15462efc17381c91c16174a17bc3e11d9d001e3e9887b028e09fc0e981d902622abc55389d9141232b475d817906b210b41d2807b0ade2a4c00389bf018b085c17b409985220f6c0e9888506262cac4ec8a8501b202641b880c4885b21ec0ec861c884f13244a74425836240fa211cd35129d108609382930362214220fc29310a1105648d891d0ba5103e3988aca880f3fbc0a140e390d6360c071836b04f20d3c3f98ff681c721ac6c18bcd04f20d9c0ad84130a4e076407143fb9fe60fe41fd43f58d6204aa1f7c6991ff90f8e1fc843510960b5409443cb82f6336a1e0c86b027a280c6c18b571a763f8409d836705be12642d943bd878641ea1ddc005040108d60e9814504ca146c11a8cb7008603ac04743b98f8a1f1c3c783b887630ec43e243af98b20ebc11d43b9841a2b0a1d8c7c7075f08343c943ad8f8e2f3c09842e187c222b417083228753131481a8530874f20f441f813106ce07bc10684d114b90e7e46682e5831e060c5e241f38f3607ca135c1af0ce2011c14587970f862b9c5e6813103d6050c5788a85142a2764501814709f635940bc80430cf6006404784d30f6d04ce33887c315e20f3c228826a819f0f846a780cf15b6003c15882ac819f0f840678133055e41445b9413385ae0f84067813305ca0abc608843906ea0cec66942e187c20e7c801413387c20b5c0678b8105c1033e63a83e108361a041f0841b17da0ce40678375056204ca1d1ccdb1652155c46642ad95b6374a000c2ad00010e663958000851b0a3400040fb81f600021cbc46500010dde1bb800087271134000438f8b4200021c4c44f00010e161d4800086e30dc40004381961a00021b2ce6300010d862138000857b0af4000435d96c600020b4c16900010d661c080008093012400043578dba00021a7c49100010d1e1a7800080bf017c000433386ba0002198c48700010c9e2398000862719bc000430d937a0002090c12100010c264f68000829f053c0004303a162000217bce4700010bce6f1800085df317c00042e7911a0002171cc5500010b7e375800085b3375c00042d39c0a0002168ca1300010b3e44580008597418c00042c7a0320002161c6cd0001))) (q (ReplayFast.packedGroup 6 0x27fc110404583620a4c1e3800506ee124a009c14904fe13dc11e82fb072214cc02280fb088e1232007c00d000603ac0078013014a25ec14981d3028e1094578806b84fe276454280d68027000c00681d3001e0f644bc829312f606c409380f701d6004c03e80cf01ae274461d89d7179a2bac594806a81af0f6406981d302f62f7c08c80510199033e0698355202a033408c407d8362049c53e8a8115062f3460a8c0d00d731fc46688d119161f1c3e188010dc22c5c6c7883d0d7205da009c29307b2074c23d8087000a08ec62087c704ba01f2007c00301ca03f4023800d00d602940d8829312f60f6c1f081d3028e1e642128cbd15d601b460a801306260e1c191832510ee0b5c15982af05621f7428a82b90472003c49880d7209501ae1f088b50b4e0e1c0358515055e0dcc1cd831c814b00344bc401387c2004c1268378801b0a8c006898705ea003400180fd07ce0394052849f015e11a419182d701c10296006800301fa261c1498671021a0d745728bfd15e22a1450a8797131203dc07584fb1aca267407d84d50a5d0036151800c813323f44b0407d95e227dc1dd400d801a263c006807d013222141ed831316562a144ec81d304fe0e240a380d3099213541e5409980fa026400180470e5e003407b8281013713ec13f83db024e074c04d8b2b119a234443c844112e60d546218a68813709fc1ed81d313b22a145ef8355202a041a04cc07d001a000c043829107b6049c0e980f709f6015c0268b2b150223344688c3b10f22f7c1aa844080fb00341ed81d30006011c07b80eb00fa046c44282b506261ea427d808f1ee62caa03ec72f001a02643428ff3000601ee07e8047038101ae1f082dd16e6003c02082b1092a0ab417b8bec80af0a441ed81d301ee03ac4ec8a8501b20d2c1a4400d854606e44c58293001a021c1a3400d83a6000c02380fd13160a4c0dc8005058e2bac60a8ab5024e03dc07580e5014a22143cb81f1028e0b6c4638173100a26b40e481cd1131000e001800d12e1005e6598cdb0faa01ac00b400d800600344bf405180fa3fe2021c0050762076a020c5fb07c21162016ca21073d00a62ab801783062332006c1d304fe01443cd807b07b613ec0068011002e273c61d89d718fa2ff45408aeb165214cc29880d3098235d41c78475041a07bc6c786e70dca09a44b384a90909005e0e9805100f60f6c0068011013613ec3cd827f02fa060411b8043027227f4568801708de11d41808cdb00520b945108b2b163e078c5fe84ab023d00a6237847519b62d0427d83db0f3609fc0e988d110322cac58f8a1503c62ff425484ab04d21b9c5dd401789f61e6c0f980610a6608340f78a7b0e3a31f45fe86e70dca09a477889628023001423d8060801b026c03d84fb07b601443cd802904fe074c0018057001a273c61d8c7d17fa2bac2608d75041a07bc6c786e70dca09b4134896312ce04e425a883b190a24aa006c1d30052014403d83db005a015c24f809b09f61e6c13f800302fa060409f8139011e006400b857d02fe00345578af116562dac0ad81431aea402410687391bea174c3728aa112c62d441d48a6a801b000c24f857d027e04e40478011015e13ec13f8a15150a010429984d1098a313c221844904d2085439a90230422033c3c081df049e003409a40cf8ae61c1c2dd891711ca04aa02bc27f000a06b46ba80611e6a0f84578846d08e20e1c4ec805703c1026e03d802d09f60f6c028879b005209fc0e981af02420e5c26081f300da2bc423689d9150a026c29884c709a6033c11b80d319b5033e1f085fb05c20c8c19280cf05ae0e6c15982af05620de43ee800f01aa0aea03dc003130501460018980808709fc16580e6805b0f6c13f81d3028e22140be89cf13ae31f46568b291aca0b6c7cd88cf119a0144377880503b2063c4cb4003800600b483c4003805a25dc016898902660a4c03d865d06ba2bc44ec8003078626ea001c02d07da04cc149807b0cba0d745728bfd15e22a1450a89d915ce2f343cb8003131206c40a3826709f635940bc83cf008601b41f1823909460a140e0838708da127c2978e330396250408589cc850b0c0c0a18131003207ac68f808e826700b44c3407b805a25dc016898703620a4c4c482a30f36043443584d9026500b601683db00f60a14133c799028e099a142c07b005a0f6c0e9827f028e05f44eb8b29062622144bc401387c212545cc85150672004c7cc830f02520dca058c4d906d501ee0e9802d07b601ec05881b1050a0a4c093828b155e2bc40a187c70f86322c35c87951b1d0a2e4ec8a8503c608dc06984c909aa336a142c293000a021c72740b1800600b403d80b112f21cbc13e828180da053a13ec4fb04fe0f6c09381d3202230740c08d130992135441489d708de0e8a0a7c685081e16f2058c3db03a60a4423d808708fe344a03dc07b04fa02c400281b1005a0f6c09381d30a3605144e88267179a1e543c781430d72363a058c07b04fa0014057870b029e06c4149802d07b6049c0e982810a7621cc25e855f09b204bc05888cc8503049c0a18399155e2f344ec8b210136234425e84d9016109f60d88293005a0f6c09381d30f8e10841d68ae715d62f3460a8143119a1f9441e81c5900228920a7c98f005901ee03d82a312f101ee001811b00f625e208dc685165d) (q (ReplayFast.packedGroup 6 0x4f426d813b187234ec0f6899f1f4d001e02883db04fe000c33684fb000e1e6c01680eb01ee011c007808b002220b41a380a5002a11bc23a807d15e22cac260822f1141005602883db04fe000c3368015045e07ca007c02d008e0a8c2c0800f005901ce0938c17055100b600380030052022c016402980a20f6c13f80030cda06040058c3b13ae2bac59484c11aea08340f7870d15862b040148320805b09fc003805107b600b4151800300fe007c02b81af00e6051c44282bc80e7025c0e0405780a20f6c13f80030cda13045738af115d6096c5e689d9182a0ccc1ca817c805b09fc001866d011200147388180800f01440018007011600b407b809b130100b6001808b00a209f44c04007800e2602007c2a307c203945ca8dcf0fba0b5c02880030112003c456802d17520ba411c841b063a241c158881f0b0602ca016c2a300a213ec1ed80030cda092a00fc49f003e02dc234400b80a20f6c001866d031e209c60e40078546001c005849f07c2392c03d401f87c2000c0368b59064a0c8c30182b305ae3232005c0f7024e014427d83db04fe000c3368089001e007c02b882710422cac46688790c061f541aa8bdf190e30ec0858a81037d001e04382a3011e1ccc24f80a32046084c10881b7038e070c003874d093e0f847258129049d001e047849f010e049c15183e100a20f6c13f80030cda001c0c082b513a2002c5e68e4b08d204c4094833b2081001e0478127054601441ed827f000619b4039807f015e005446880fb16422cac5e68b5713b228540a18131005a05f46b2821b166604e44d28aa5082a0afc00340af893e01441ed80030cda16642348399016e21e411240a3811e021c09382a307c201441ed827f000619b40368c230146060408b833b13ae0dcc594831103ce2332047c12700a213ec1ed827f000619b40448345003e06048088d13104e275c26484d508e20e8a043c12700a213ec1ed827f000619b4023813d17d60e1426d82b714fa246c48e8c4900fe2f34713813080d7360c435832d10be223c0ec8943108d01765e287d5158632cc3888e2480a3260c035898b131206e40028293000619b40d881270f8e2bac60a897b00a203dc02e817106aa0a3446688790641017607b80eb00ba03ec3cd82931312000c0dc8089068e06c4002866d0f8e2b945fe89ad18de2674280808680a3017407d81b103720014001866d052626243e38af113ee27645738bcd024e02240a1817900a2075c10d901504c207f202ec1b90006022414981b1000a19b44c487c715e227dc10081cd039203fc5728bfd15ce2d5c093879b00a203ac07b837118a60174286899c80bb06ac214899b158101463cd81b9039a07240d88005000619b414989890f8e2b945fe8af113b22b9c5e6812701120174199814302f201440eb821b0272097441088c11d3e2592035c9830372262c0238989000a0a4c00180890cda01745d283b307b20f1c5738af1021225ec50189d90dee01ac0bc408794a6299423e406b824e04f402380030cda280c5e68b570cc204c46578e2680b3336c659899f053a0764098405595822764016405180060224028827f0cda09646ba8d37075a2bc457580551d11014613f80030cda014202ac8770b8227644d887b080a322140a38558805b09fc001866d02fa04e47cf401584fe000c33683db09f6185a009cb4b0a9500361b390170261000e006897f001a25c40438013052606e403583d903a60034001804701fa03dc075879b09f6023c237847500b200b443c887f00fa2bc459584c1071e083411781ef002a2f146c788d106e201441aa86e705e22f7c02a89d280fb06e450a8a851ee614c4629838313d212a46ed8268805b13ec3cd829307b2074c02380fd00fa2a147b9853106e20e0c01684ab1d8d01f65788b2b00fa130202cc29307b2074c02380fd01ee03ac05280591e6a05bc50a8383095233a2047c1b909f6004c3cd829300d60f640e9800301ee01840f98533041a08bc0f78a7b1502363c63e8c150dce28841c788cd04da21e4205408780d6000c07b80eb010e004c00280a480b32bc4595808f0f8e1f14510838f10f2083402c40a585260f640e9879b1aea30fc575813f06aa30544d28a21071e00b443c87d480d700344b882a300d5023e5788b2b0f8e01f611788cc80d700344bf800d12e201ac00180fd07c2127c057846906860c8a035c00d000603f41f0898309f6004c3cd83db0ce20394002800f1e6a35d403080bf15e211c41c38f7306e20782009c00d1301003e44283db03a6003c55c8b2b1f360824466400f89f60a444ec8a15150a08f46b281e90a6500360068977001e02940018047002601f402281b105260f1c09381d3001a03ac0a2806b15e22cac5af8c8b0f861f1c63f8331067e1e546c7899f0d762d44355407d83620a4c0e981b901e601a46514013801e0f1c09381d3001a000c07b80eb12f601f444488cd165627644da8a85002501f600681d3001e0f1c05281b112f6000c075807d024e29f45408a8516ae30541988537084e035a03ec00f014a00340e983c7036225ec022814509ee0a4c093800301ee03ac17d84bf01f6313c2238c8f10fa035c4ec807d011e2f7a06bcb2b16be2abc093836111a214dc3f2800102ee142c4a3407d828a0a4c1e381d3008e03f40758a15136a3dcc11a8b0f0f1e) (ReplayFast.packedGroup 6 0x49c0ac8ae715e206a45018b5713ee246c4a780570052221c74488270c063a6c5998dfb0482091410b8101177e01dc0e481fc8053000c02b81b91316027414481b1003e262409381590352246c2608af113ee01f445d888512b600b4014808d1dfd01f60018989105a209c41087d514a20f74076802c80af000c4c58989024e007c0d881b9051213045738b57129e02740ac81a9123e246c5728bfd15d6305457889f70f3627bc44280ed118e1f8c02b803d00f728944018faa80af25cc17f814080ab000c138813d01ca38bc01f857a804f000c34d8b250089007e4c48003024e007c44380270372262c04e81b1041e142402984c10f362adc5788ae51d1227dc5fe882112ce13fc4b2891b1d3629d45a084e5081a03ec21488fd00a307340ff4027804e2622020c00301ca38bc01f8272804f000c093801f110e262c0ac81b9051202745d28aeb182a231c5728bfd15e228544fb84cf09c214243cd8fab12ca200c48d8041156e3a6c837802704d2112c5fd40418f361424144815720de09b200fc003003e06e40208989024e262c02981b1013a13040ac8ae715e22bac5ab89f71362014455b808d105a3a2471285a900be155c10d8b3300aa03ec6f04055824a238c48f894680a3000c0d8805309822b945fe8aeb182a2bc44fb81590f3606e404e812701da221446382fd05fe080c71284291e3e0492023c00302c61a2c0cc404580061a6c78c40418006007c09181cf131200f44c582570059007e00184cf09c204f40dc8271003e01044c58989013a13043cd8159024e2bc457589f7142a305401489ef01da221478788c705fa0bfc72e4029827a09c42608aeb13622bc44fb8ae50f3602340148e25004d0106001801f037209c409e898b131213043cd8159024e2bac5728c1517fa00f401680ed110a0f744638965149e209c410891b14d900b6001849b02c6346c5d18b6d0081007e00181b904e2133c270813d0a0e336c4c48127003e262c04e84c102b22b9c5788aeb179a27dc60a89b1005227bc0768885118e0bf4414882305fe3974077805880530564093808d105a017c2ab88ba803f000c4c4850714a6293466d81b904e204f41ee803d131612243cd8309051a155a00dc86b0161005607d896512ce247c2258c4e801f136483f400b904a20ac0058fb30fa9002e412882b059d001e10f81f90d5d000e00380030cda03f4005805104fe0ef4003800b00a20a8c2cd400b801e014400383cf01fa000c336800b10d613640d88267002a360c5e68b5706ce04c44a687450966405a00ac00f00a2001c1e780fd04fe000c33689d114fa2b9c0be853104c61f0a005c97f00a2001c1e7827f000619b4005808b105a0d5a005c00b002a25c40058015001e0144003817f079e03f4001866d09b206c4133855f025e2334413882103da2c5a00ac00f00a2001c1e780fd000619b4014807f002a1c34389859d025e015c59581ef00a90056001800f000e03f4014807f00a203e426884c50f3605fc1e7827f0cda35d440c881d181a209c43c822a8017003c028800702fe0f3c07e827f000619b404481ad000a029c01683570016274461d89d71042360c5e68a8115d62ca40df80c30f8a23342628795074e2c5a007c00f130100461b38131064e02f2007c98700a2001c26c800301f225e2003c00720f2001c13f80030cda003c0a38011093e00541288977054625fc1ae8af113b2006c036817901ca028200dc3f9064a0acc6734011801e051c003827f000619b404480150f3200144bb87c50022337a00ac007130d003e0038977001e127c00383f900a20a8c45384690676059416e8d2118ea0b5c28c841706f20dd406a82b305761f72007c007130e003c4bb801181ee0014003827f00a2000c3368d7512fe2bc4542801102e20d5406c401180a20014001866d1aea2b945fe8af1142a27dc3cd84fb01ee03ac0448ce9135a08b44ce80fb01fd003e0038977000e25fc001866d04fe0224003898700a200146ba8af113b205e409b82a304d6229c1fc81c11b920b546a7833d1a420dbc7dc4007801e03dc0088015000e25c200ac003105a022c02883db04fe19b409380151b662cac54280ce8023001c4b8805107b6004400d802d0f32051c007804701d609fc001866d024e06c42128045197a2bac00f8ca0805b3bd4001401b8022003c02380eb01ca001c00d802d12e2011602883db000609fc06e8a81097e2bac50884f7028a19b409381b101d2132426a87c7191619d46278713089227046368264805b127c1f084bd02ce3d8200dc00712e20044002800301120144007800707b609fc3368045036222d4620813705720f84157823e801f09fc007800700a20f6c001808b0cda06044eb8b2912e2005602883db0006049c450400f800e25c400780510022001c1ed827f000619b409381b104ce147428d80dd13a2275c5758bcd16521f1c0a1859511a1003e003800f12e100460038978801f01441ed827f000619b4044818113ae2ca461d8a81024e2344466800b037e2084007810f00a209fc001866d0112060461d8a81037e274c5ff89d116ae2f3441e883b0262056c10f81f90b2a004423b801b166e1abc47181cd129207f406689a31c1d004613f80030cda02240c089d317fe014461c8203040213540e684a4801f09fc001866d030227445ab8a0300a2)))) (q (q (ReplayFast.packedGroup 6 0x420408640b7804e06c401c8005003e0a543cd87c115e22a1427d804f210202cc83c80b70a5e11b409280f7015d03360e481cd05e502de02780b321023bb40279079003e136c07080d5099213540598027036200e400282950f361f045728bfd15d626c45788a1513ee13ec840896712ca247406c806d015e02b405b8669021e0eec3e484710442320c066410f839607240e682f30199036601c8041026e03b4083826d056241bc3ff845c81ab02cc7fe404f803e263c013402d878a325a013c987003e009c44380d5078a0c4c58f802d03aa2cac50a8a85195a00e400f827b0f52055c23180d919620bec1ac81eb009d040606180ad0051035600f8039005a0384067810108f6009c44383c5024e13e413d804d14fa29ec5408b57184a2ff460a88a111921cbc4118829028201b408780b701aa037c48d891f088225cc54b8a39124a0cd408a838b177e0bb471d81a7086610ac0a2c6bb0079037e4a689650e9a3ec206ac027003e0f1401680e1019e0404093803909f201345408c1511421cbc44388c90282043c05b811101aa01b4414882314fe2ffc53d8bfd184a09ec23d84d50992037c48d89731c7628e419a838a81bf1cbc067896512c21e2483787cd03f61ddc0cf8cb901be09220a0c0cf0b7a028c2b986430eee1f32080c0dd01ee02bc014402d804e221c00f83c5024e13e401c84db027a0a1c5f58385005a29f453d8a81123619540c481d50902280c5ab8c2517fa30544a788c90fc600244118441133e2a5c59989251bf609041228101022a085c5df400981ba02b401b8ff3001204a40838040804f009c4c3400380060ca201bc003006d04fe00189ee8067000c019413b80063e1209cc003080904d6001845a8267000c51d412b80060a9a094c0031c5d00e60018038824b000c2a6412380061bc208ec00315a9046e001884c8233000c360411780060632089c003205504460018232821f000c18c410d80061a0a085c0031d1504260018afc820f000c75240ff8006073a07ec003032103e60018e5681ef000c71640f380063692076c00302c103ae001815e8123000c04840e980060472073c00317d10386001812281bb000c1fb40db80060f9206bc0030801024e00180928157000c05540ad800602b206ac003030d03460018d48819f000c34540c380061a6a05fc0030d1102f6001869c8167000c34640b180062ef2054c003015102be0018b6c814f000c1f540a58006100a051c003032902860018198813f000c5ec409d8006057204dc00307e5025e0018ba2811f000c53c408b8006058a044c00307bd020e001811080fb000c0c940558006066a020c003032d00a6001819c804f000c00f8041007200a4013807d08f6015404981c080fb000c44281d50072007c13d84fb00fa20b41eb8fcc80fb000c44281d50f5200e400f827b09f6049c02a8b6d016e01f42978a7b150231f45fe8c1512ce39b44b288c70c063a6c48e891f1042320c5a0822104d2072c197407d80062db419d83e50d050156001812307ca064c5ec82b105ee26ba020c0030072007c13d84fb024e136c013805f0082221402a847108ee020c03e8089016e2db2041c8850f52062409e8127118e2c845958b2316ae285454d894d1e1e247c52d80771fb63c7410d87170b5101de0418077177d0226001846d003e00e409384fb04f6136c02f83e500fa0c8c19280b705aa104202ac003110a1ea40c4813d003e136c01c827b09f6049c2978a7d14f629fc5408a0316ae31f45ff8c15195e253c78788c71d3620844138b330faa37ec1228101134a01dc85740418006009c020801f0072049c27d827b09b6017c1f2868b109a01b45b6809f016e0cec02a80891642022c0f383111745022e0c4812700fa231a044c0030072007c23b8189027a136c0938bcd16ae3c2c657894d129e247c13b8aa5166e021e2e9817703ca01fe10d88e280fb000c01c801f08ee11c409e84db024e01f45b28b57195e253474d838c80fb000c41388210072007c23b8471027a136c13d84fb024e01f43d087a700fe09dc48f821912c225347578b5f034a2824120407f968a1f5447e834c80fb208400f84db09f62ac416440558006062409e801f09b600e413d84fb024e14bc53e8a7f15022f345ab8bff182a3c2c657894d0e4e247c72e87111bea2b040bb8e9b03ca155c46340418006007c01c812709f609ec26d805f07ca044c7178b6d05aa014444280410a5e11b4191404180061ea409e801f09b613ec01c8a7d14f6280c5e68bfd00aa010447b896680bf062423d882d07ae311c2974051800638bc0898b6d0bf500f609388c9104620a41d587a70b2100b609384f9078a221c85b40298006048c1f28046804f000c1f28026803f000c0dc898b013a06c400f805313121304093815915e22bac0d489f7182a26c448d891d123e00a44638887110a21fc55b802d011a389402f85a90aae036c66d81cd01f60eea014c00313162624093801f0362014c2608ae716ae253c0dc809d02b206a448f891b15ca2ff457889f70f3600a43f1803d1d3601f44108b331682142444387d512ce015c65988fd01f610c40284057881a072c22580d111c500f600181b100a626242608af113ee049c0dc809d13de083c076803d05fa25cc17f8e25040610c465940298006262c0dc8289013a06c400f89890982) (q (ReplayFast.packedGroup 6 0x195400d810b015603f402a8035020d011e011800d0116011c113821f027a07e401e805f09f6007c26c80210792003432a886b08f609ec026808106fe29f453d8a7f10fe360c5ab8bff04f21a942ab89df16662b040da82d3039a25240fd895700d900f6006813d0902087c113805d004220a4411800d117e008c27d801f09b20f2432a886b04f6013453e8a7b14fe2a046c18b5717fa2ffc60a827906d6037c01e8f5305f23892023c0230042011c032805f011613ec00f84d900420f24006865510d611ec13d804d06fe29f453d8a7f10fe360c5ab8a29129a253c48f895700da016c396830b0d8e0a7c05d88e280db11ec27d84d9079221ac03680a301ca09e41b586a51ea60bac0e589b680cb00340118481004222fc02e801b9052208c27d801f09b20f24435804d14fa29ec5408d8316ae2ff460a894d129e32bc220801b028a007c43584d909f60f240268a7d16ae253453f8bff04f6389437a80651ea5006e1e4807505f20e0400d404789f6007c26c83c910d604146a0827514fa2a041c28a031b06305448d891f1fc21a941b38cf7104601c2011c00d008e04fa006c021003e00340d8802307921364027c0530da5009e14a80050af1008e4c48021003e0f3400681b10046014c3cd84c100e62bc44168a85022e003c09c400d930e262c27d8021003e0f2401180cf001a221c204802b01b209ec0738083013900364c584fb003e136401083c90046033c43580270e66013c5908b2b1b062f345ab8a850a5a11b423a846f00be00343a687cd1c2a06ec8118d6d01cd003600f84d900420f24435894d129e32bc48e891f14b6294c5518b2d001a03c4043405f8e660176055814e809f0f2406788a1015600ce09d85bc804f262c27d801f09b200841e48023019e21ac13d847b20fe017c0158a7d14f629fc540872f10f221fc6c18bcd16ae31f45ff8c15069e27943358aa3151a009c3a6821f03f21f342a58ac30f120734136826901822efc2e9807502ea056a013cc83003e21ac4a6891d123e256401380f107020884836402786ce04c40658cf6804700cc09e801f09c6008401180530f36262443882a90792009c5734033804604f400f84e3020a0084435897d0792350413a8a7d09ba01bc5018d83179a2d5c0138fe1048a0d3c42f81430262253c12f86c70ba62a7c4ee8ac51bf606ca013c13d003e138c082886b1b062f345ab836702623c2c16f891f202d008e00f84e3004613ec13a804e8047008400f83cd027a138c082886b037204fc138808d114201bc68c8b2116562ca45018d83179a2d5c4fb82451fc2132c13c86a50262253c65786c71a5a37d402e87a711ee1c442b686f28043008c01080270cd205640528110804f19540768655031202b424081411fe60342010c0230caa00843348159015a0ff4052810700a9008609e801f020a008c044886b004e00cc13a83b71dba29f45018d8316ae091400d894f00ca1b1c01087f10556287450d89a3166637ec6b740338066011e0c4897c804f261c0118655031202da011c023008e06c40138089003e13ec029879b10e20aa45788a850a620f4405980cc8163029c058832305aa0342066c0d501fd008e0238027051e007c08281b1011221ac3cd806f10e20aa45738a031b062f345ab82451fc2132c1b2813105be0194011825f202e10544ea8368808f033c066804701db029406c8093015e034404ec09d01410366014805501da0342023c01f004e033402383b709f6033c044886b005a221c5908b2b163e00ac6c189b5150a2ff413d852d015203ec0018c4f002a111c1298c8e808f033c053804701ab04ac04980d0819b009c13a84fb0112013c4c340b7815a04aa027c13d003e041443583d117d629f422a8a80804f02dc01380cf036202cc0dc801f10d62bbc5758c15043a007c43580b7004e033c0d88089037202cc5778ae700d2014c0d4891f123a2bac4d88af1142a27dc5e68d830f36035c019808b0936032406a806d01b203dc6ea841d009e033452d40f781ae14e206cc1b900d2072c027405795de2b945fe8af1142a27dc3cd80531d12259c40188271d3627f45998b410442015c52340d5811601f407280d1075a0b5480b831b05320da2064c49b01ae2c9a05bc0330372022400f886b020a04f44c58069051206a43e383ad123624745738a03179a2d5c3098243048a0afc4a780c90346174c54f8ac511c5022600f84d909c6009c32a801f09b2138c01380cf02720e8400f84d90372138c01380b3019e06c45778ae517fa2bc450a89f715ce2f343cd806901ae04e426f84cd10d6022c24d853909d2013c0e581c9039a04b46598381168a050c5f9821b1e39013e029826904da0854060804f00fa092403688f0809f039406883ad028600fc3a381d718cd009e06b81190106034405780ed00a9007e0279079004e02dc0de81b10072001400f82950f361f045728bfd15d62ad45788a85142a13ec02780d50a5e14c423b80f70112055c2618d33112a0dec48f80d881ef00e400f80270362001414a879b0f822bc454284fb0a5e11dc23880b7037a2b945fe8a4f14a2295448f81a9023e0a7206ac027016e06f40d88039000a007c14a879b0f822b945fe8aeb156a2bc450a804f09aa132406a8157098622541bd80d98c42203c83740d589b6420406a833b067202bc1f1823881ab) (ReplayFast.packedGroup 6 0x4c00a80231b0602b4061801f008a003c1db84f9001a225426c886b1b1a14b44c380fb153a2cac4da800304f6313a00ac00f008a007c435802e8017007c022800f076e13e4006889509b221ac00d802b006a00546c18b57069e011c4a6894f1236247c01b8a7b14fe2a046128a29131a0b444d28ced01f623740058d67060900de00f886b008a136400a8b57129a247c00783b71b06011c01a802b001a006c32b84f9112a14b423a82d1058a055464789868057003400d8657008a003c00f886b0026007c00d80151b062f34435804509b22d5c4a7894d0056040c01a891f1236003c1db8047001a195c27c88951b1a14b407d8cdb18a6313c4c381f7153a3a6c5918a9b07e100ae00f8045001e0edc26c886b06d610bc0154035803e21ac022800d0036195c007802f805a004e5408c15002500b600f8045001e0edc27c800d112a1364435852d088e261c0ab8c8e8057007c435804509b2003c1db800d0cae0dac15f814303ae086c1558a1b1666238a00ac00d0036195c00a401b801a006c012c1d5130d006e00f8045001e0edc27c800d112a1364435801b002a360c5e68b57008e25344a7891d123e00ac0128105005a14b4236847b0cce11d4055821105a2104c0e38155131a27ec52482210f5226cc137402d803e21ac02284d9001e0edc00a8d83008e0d3c27c800d112a29ec612898d05a223741da402590d60d3c13c8ed9004900ae00f804509b2006c00783b7001a22542508a7b184a055c282402582862f04152401b8186007c022800f076e13e4006889509b221ac05680250046360c5e68b57129a253c48d891f0036039408180a3020204dc0528c8f153a2cac58f89b5150a32b40ee852d06a603ec14b8cb310920b343ea862111b61e8c78e401b81ea006a011c0ad003e011400783b709f2003444a84d910d6291453e8b210a5a00b423680a500460c8c09b8d7c804b02b4061801f008a003c1db84f9001a225426c886b081a00546c18bcd16ae253c00d80e50202028c0528137153a323c59584471f5d006e1b581430fe21b0c012803c802b007c022800f10d62c84009c02d130d003e01581b1001a003c32b8045003e136401780130036003401587970362003c32b801f008a1364435805305522b9c5788ae5179a2d5c50a8a8517fa2534297891f01f600546278891089209b409b815304e60394091401b803e21ac02284d9001e003432b802b052a06c400281a9123a1e5c1548ae716ae253c5788a85142a2f34501891f09f614bc07d827708e22cdc52d801b006a03c4081838102a6347a01ac1b106ca0afc03f402b930e00ac0078031803e21ac02283c911422c7c5fe8cad16562a145908d83001a221432b84d909f61ea42968965017211d4237891f05a215ac0a986208057261c015800d110a007c02283d106262c7c5fe8b2b150a136427d87a9002a14b2015c00d001e195c00f804507a2003444284fb04f600aa008c0a701fe020c06880af01d60152007c01f008a1364006800f036206f4008802f8792013a008c00d001e06f43cb81b1003e011426c886b014e02b400880bd05060aa45738b57129e23640188735093e369c48b83230e0600ba018c01f10d6011426c800f036200340de8797014e004405e828305522b9c5ab894d123e2bc45428bcd140602b4009852f08da09dc1928323070e2cdc00d80d10082027c01d8e43005e16e200dc86b0362253c082804d04be0d92009c4fb00890046007898f0089003e06180370022026c00d800f01561cc407c8055013e03ac018803508be082c38285b6801f04f400f8105008a0f2426c886b050e003c53e8a031b062d5c121824506ce253c25880c70d8e3ecc19b8a33158a0b4a008c045003e00dc1e480c309b200340ea888506262c845958b1f150a2ff439780570156004c008821f0f520164296896508de247c07140598792136427a84ef01c500460068885008a007c1e4831316422d5c5e68d8309b221ac4a6894f123e0042009c01f008a136408282c309f6027c29681b71cdd00461a781d50d4a0e6400886c30025015e01b801f008a13641e4800d110a0c4c5958a8504f641fa01bc00d006e015c4c34037815a029c061846d006e384419183250ff600bc01d83f480af0034442801f008a0f441898b2b150a136427d852c808b2624006898b0f2e06c40dc8069037a1ef45758c15008a007c1e68168808f03c41958366808b2624006898b0f2e06c40dc8069037a1ef45758c15003e21ac44288c7008a2b9c5ab8ae9179a2a740b48047195e3a6c599894d123e253c4cd882704ae280c029804d019203fc02b80e503d604c2026c1051bf60912023c821104e06e403481bd0f2e06c443584cd09be0d6c02c8365048e072c47d858b14bd0116006898b0f2e06c40dc8069037a1ef45758c15003e21ac44288c715ce2d5c023894f0fc632bc5728bfd01ae126c0228a24808f00344c58797036206e403481bd0f7a2bac60a801f10d62214463816915ca2ff45738bcd01ae0d441ad809506ca01e424d8045900614e42748cc0807b0aac7b3854a8047030c05680548043053430f401b8186011408980e9013d0036010800d0036056417a401b801a006c0c489868037261c010801f00460f2427d8047110e1024026837f007a006a026c2750221006e0108023003e011c2048887001a))) (q (q (ReplayFast.packedGroup 6 0x2a424f800f0242003410940178026005402987c6802b004c0ac800e800f000c00389768017000401c40078026001c0d8801a800f002c00980010032001c01c83d102fe06f45738af115d6360c5428c15119a19ac2ec888910f60004001803912e2004c00c80530faa005453440118a6211d42768a5a8017004c0de8053207d001e00c80010026001c01c83d102fe06f4054849f00161cd410980530f320034444815709ee05aa006c001014e003472580d0801700640008013000e02a424f803907a205fc0de8257002222244668b2b142a2d240008013003208440e380530f32130a003c019002600040908038800b301c0044001800625dc00c8013000600140ac800107a225c400981b109b2009a002c0030026002c0008053000a001c4b8801307a205fc0ac81b109b21f1c5738aeb16ae30544a78067119a1f8c0e2400b802600041e8817f02b2014c002812f10a220645958b29041a07bc3ca8a85181a0ee435781bf0e520612003c01b002600041e8817f02b2014c00281b109b21f1c428828d15e22bac4108a85182a061412a87d48003000c4b8800312f6000483c80068003004c003847b0362014c0028159024e0f5c00080270f8e08ec42880db09b6132426a8aeb009613a427990ab104620a40708cb3182a267c6918017106221dc04580bf05ba0b640054007800e006e0018970800f000c003801912ee0006009800302b206c402980050f8e2bac60a8af1150a2b9c5ab8bcd024e13dc1e288cd047621440df833105f6220c23b8cdb1966267c5aa8001125a02d200cc00312f5001e00380dd011e0df200ac4ed09b2267c855829b04f20d8c0788cf68027000c4bc400f800625da005c1090235001e00182b105660abc04f88ab0571000e0038015001e0f24005800312fe045c005815902fe001c00a83c908f6001414a801914420e3c46689e5002625741d7400f801600540038003007225fc23d83d7003d00260bf88a0800f000c4bf8015000e002400583c5022d00260038887002a0f1413d800902fe002c3cd80051039002600a827b000e221c1e2850900120624005879b000a1afc00f87c5103a20844138af115ca060c3ea8a8517fa09dc51582068013005413d8009000e221c1e2800f0f3600140ac86bf0f8a2074572818f03062ff403d400f81c203740804009800e221c00a8003001202a4007817f0242007432a81d503121cc47dd8ff30b7e15cc3ba845f0db225a2007c03900130054001800902422602004c01504ea001c44383c50006006c3cd87a90f4e1e840048189004211dc238800f119e02145908b23098e074454d8277152e2b0c59b87170446069410d86c917121f3c470400f804211c423b818904ea221c1e2850900062084413802b0046060c1988b2116562f345428531098e018c0078b3b0131008e413882104ea180c3ea8ac304ee088c0d284c70432406a010c18904ea0f142848533046229f453f8a8114062ffc60a83310c062b0c393807701de0312004c0cf0e5e002200dc01504ea001c44383c50a12000c011846d004a006c41088270016001440e82ef030600a200dc003000e0054011846d004a0624238847704ea221c1e28509119e02145958b1f1646131c0e88a15136a2ff454d8cdb003600846298bd5009209a438b8711207500ae1e28b6b16ce2a1460a8531066200a6263835e804b03741e280ad06460b044c081590b4a04ca011c015000e0f1400f800a8043052c786401f800a0564030401b82a2428a003c003000e25fa00cc29516562ca45428c0d0085004e14a800507a205fc0ac87c5103a2bc443c8557150a1f543328eef060d001e003817f0016004c1b680148027002c3cd80530026001c0bf8159002a0f4427d8117000a1f14030881d10322bc4236847108ee21e45428531098a336c74d80bf015a02c200ac0031305004e0058007000604844c1400780160054070801f014e2e546e787dd05ae004c12b800701260702003c0a7063e001c0204013802a03840538013015a106200ac021001600e400281590006260c14a81af0f8e2bc454280a709f6006412b80ad002a004c11c852f067211b48018323070e0b5c0948ad6803303cc07f80eb025100560018983014e02b400982390672005403e80070a2d0056001898309a6131c0108885001600e40028159052a06bc3e38ae517fa1e5c27d896512ce2bac55a8015182a2bc44fb8ae7179a029c0728129007e0e1c23680611cba008c463825b031e0d045df8019034205b40ff801b03962e0a011c1590f8e2b9c5e68803118a0eb40a181d900f10086028801f823a02bc19d808b014e062c253809680370814535401583d60082009c2af014e023c608400f94b6104c5618b4f0436088c5358176801b06dc09a400b80062602003c2b1013d000e00f800d008a136400783b7000606c40de804e800700340128007000600c44c34007803e0114007886b0026030c001800b027a007c022800f076e13e426c852d130e11b423d8667081202ac08982a10051000e00f8045001e003443580030cae004c00680030cae002c00f8045001e0edc27c889509b221ac6c6852d002a261c54e8b21163e2c8c6568a9b000e08a423140079b0603ec32b886b00d638246598cdb189e001c74d81f51fb5005600680030cae00b2001c00d004a007c022800f10d6) (ReplayFast.packedGroup 3 0x14c009401d876e006200bc3d1003100560d8801280232e9c00c400d8a620062002c4d90031000e00c80130002000c01c8005076e081c5408c15001a00444bb80130032102409080070221004600080190026000c0028039076e081c5408c15001a00244bb400d8032004c003800100a600343858039076e02a4007815902420cc409787c30f1e1e5400880bf006500460098713062d003600980030f8e05644bb40058006004c00c80070002005c3858015116a022c01c80530f861e243c78795001a003c0028121017e04ec32840058032004c1e4871315860014009801900a614d40698010801b004c00c80010072)) (q (ReplayFast.packedGroup 2 0x8c04d80a100aa00a40684009804205fc00b80110012003401580e508890016002800a800f002c00e8005002500060008eaa8007002c0018005800a006a000c001000e04ea009c019040e004a016c0190242004a015c001024500a60008090804f00040554025800e02fa011c00701650086003808a803f) (ReplayFast.packedGroup 1 0x1b002a000c5738af115d62a1460a8d830016007c0038005001a0024012802716ee0002006c00b005a003a004c0210012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have h15 : f 15 := by
    have t : ((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)) := in15.mpr trivial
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u64 := (R u128 Z3264 128)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u124 := (R Z3914 u60 60)
  have good : Claims4 f s700467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2576 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z590,Z3449,Z590,Z590⟩,Z1244,Z1961⟩,⟨⟨Z155,Z2793,Z155,Z155⟩,⟨(R u15 Z786 15),Z3617,(R u15 Z786 15),(R u15 Z786 15)⟩,(R Z1418 u60 60),Z2059⟩,⟨⟨Z265,(R u124 Z3031 124),Z265,Z265⟩,⟨Z1009,Z3793,Z1009,Z1009⟩,(R u15 Z1569 15),(R u105 Z2209 105)⟩,⟨⟨Z379,(R u128 (R u124 Z3302 124) 128),Z379,Z379⟩,⟨Z1160,Z3910,Z1160,Z1160⟩,Z1809,Z2374⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2634,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z643 u9 9),Z3500,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1290 25),Z2002⟩,⟨⟨Z180,Z2819,Z180,Z180⟩,⟨Z897,Z3666,Z897,Z897⟩,Z1441,Z2078⟩,⟨⟨Z286,Z3113,Z286,Z286⟩,⟨(R Z1039 u116 116),Z3827,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1606,(R u124 Z2257 124)⟩,⟨⟨Z470,Z3325,Z470,Z470⟩,Z1189,Z1840,(R u15 Z2398 15)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2698 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z694,Z3534,Z694,Z694⟩,(R Z1340 u94 94),Z2020⟩,⟨⟨(R u1 Z205 1),Z2847,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z936,Z3703,Z936,Z936⟩,(R u89 Z1492 89),(R u41 Z2123 41)⟩,⟨⟨Z306,Z3167,Z306,Z306⟩,⟨Z1077,Z3855,Z1077,Z1077⟩,Z1725,(R u41 Z2288 41)⟩,⟨⟨Z505,Z3368,Z505,Z505⟩,Z1208,Z1871,(R Z2458 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2744,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u15 Z743 15),Z3572,(R u15 Z743 15),(R u15 Z743 15)⟩,(R u89 Z1371 89),Z2036⟩,⟨⟨(R u65 Z239 65),(R (R Z2968 u57 57) u60 60),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z980,Z3755,Z980,Z980⟩,Z1519,(R u41 Z2171 41)⟩,⟨⟨Z333,(R Z3233 u64 64),Z333,Z333⟩,⟨Z1116,Z3880,Z1116,Z1116⟩,(R Z1762 u97 97),Z2343⟩,⟨⟨Z565,Z3418,Z565,Z565⟩,Z1228,Z1924,(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2586 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z612 u80 80),Z3458,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1249,(R Z1974 u118 118)⟩,⟨⟨Z159,Z2797,Z159,Z159⟩,⟨Z790,Z3632,Z790,Z790⟩,(R u124 Z1429 124),Z2063⟩,⟨⟨Z269,(R u124 Z3035 124),Z269,Z269⟩,⟨Z1014,Z3801,Z1014,Z1014⟩,(R u15 Z1573 15),Z2221⟩,⟨⟨Z386,(R u128 (R u124 Z3308 124) 128),Z386,Z386⟩,Z1169,Z1818,Z2382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z670 u73 73) u79 79) u109 109),Z3510,(R (R (R Z670 u73 73) u79 79) u109 109),(R (R (R Z670 u73 73) u79 79) u109 109)⟩,(R u25 Z1294 25),Z2006⟩,⟨⟨Z184,Z2827,Z184,Z184⟩,⟨Z902,Z3672,Z902,Z902⟩,(R u25 Z1453 25),(R u41 Z2085 41)⟩,⟨⟨Z290,Z3125,Z290,Z290⟩,⟨Z1044,Z3831,Z1044,Z1044⟩,Z1618,(R u124 Z2263 124)⟩,⟨⟨Z474,Z3330,Z474,Z474⟩,Z1196,Z1844,(R u15 Z2402 15)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u113 Z2718 113),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z718 u80 80) u94 94),Z3542,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u25 Z1344 25),Z2024⟩,⟨⟨(R u1 Z212 1),(R Z2862 u64 64),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z944,Z3710,Z944,Z944⟩,Z1504,Z2143⟩,⟨⟨Z310,(R Z3180 u64 64),Z310,Z310⟩,⟨(R Z1091 u81 81),Z3866,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z1733 u33 33),(R u41 Z2295 41)⟩,⟨⟨(R u15 Z517 15),Z3384,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1212,Z1879,(R u128 Z2464 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2748,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u15 Z747 15),Z3585,(R u15 Z747 15),(R u15 Z747 15)⟩,(R u89 Z1382 89),Z2041⟩,⟨⟨Z250,(R u124 Z2985 124),Z250,Z250⟩,⟨Z989,Z3760,Z989,Z989⟩,Z1553,(R u41 Z2181 41)⟩,⟨⟨(R Z348 u79 79),Z3237,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1120,Z3885,Z1120,Z1120⟩,Z1771,Z2347⟩,⟨⟨Z573,Z3427,Z573,Z573⟩,Z1232,Z1934,(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2590 49),Z35,Z35⟩,⟨(R Z616 u80 80),Z3464,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1261 25),Z1984⟩,⟨⟨Z172,Z2804,Z172,Z172⟩,⟨Z794,Z3642,Z794,Z794⟩,(R u124 Z1433 124),Z2068⟩,⟨⟨Z275,(R u128 (R u124 Z3090 124) 128),Z275,Z275⟩,⟨Z1018,Z3813,Z1018,Z1018⟩,Z1586,Z2232⟩,⟨⟨Z398,Z3317,Z398,Z398⟩,Z1173,Z1827,Z2387⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2681,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z678,Z3519,Z678,Z678⟩,(R u25 Z1298 25),Z2010⟩,⟨⟨Z188,Z2831,Z188,Z188⟩,⟨Z921,Z3680,Z921,Z921⟩,(R u25 Z1464 25),(R u105 Z2101 105)⟩,⟨⟨Z294,Z3146,Z294,Z294⟩,⟨(R Z1064 u17 17),Z3845,(R Z1064 u17 17),(R Z1064 u17 17)⟩,(R Z1630 u64 64),Z2267⟩,⟨⟨Z478,Z3335,Z478,Z478⟩,Z1200,Z1859,Z2416⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u113 Z2725 113),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z723 u80 80) u94 94),Z3551,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u25 Z1354 25),Z2028⟩,⟨⟨(R u65 Z225 65),(R Z2866 u64 64),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z962 u17 17),Z3729,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1511,(R u105 Z2148 105)⟩,⟨⟨(R u15 Z317 15),(R u128 Z3185 128),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1097,Z3870,Z1097,Z1097⟩,Z1750,Z2332⟩,⟨⟨(R u15 Z529 15),Z3393,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1216,(R Z1896 u33 33),(R u49 Z2491 49)⟩⟩,⟨⟨⟨Z147,Z2752,Z147,Z147⟩,⟨(R u15 Z778 15),Z3598,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1400,Z2045⟩,⟨⟨Z257,Z2991,Z257,Z257⟩,⟨Z998,Z3764,Z998,Z998⟩,Z1558,(R u41 Z2186 41)⟩,⟨⟨Z356,(R u128 (R u124 Z3291 124) 128),Z356,Z356⟩,⟨Z1133,Z3897,Z1133,Z1133⟩,(R Z1791 u33 33),Z2354⟩,⟨⟨Z580,Z3433,Z580,Z580⟩,Z1236,Z1946,(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u113 Z2614 113),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z621 15),Z3491,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u89 Z1277 89),Z1998⟩,⟨⟨Z176,Z2815,Z176,Z176⟩,⟨Z883,Z3651,Z883,Z883⟩,Z1437,Z2073⟩,⟨⟨Z282,Z3105,Z282,Z282⟩,⟨Z1032,Z3823,Z1032,Z1032⟩,(R Z1602 u79 79),Z2241⟩,⟨⟨(R Z403 u80 80),Z3321,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1180,Z1834,(R u15 Z2391 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u49 Z2688 49),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z690,Z3525,Z690,Z690⟩,(R u89 Z1318 89),Z2016⟩,⟨⟨(R u1 Z195 1),Z2835,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z927,Z3688,Z927,Z927⟩,(R u89 Z1484 89),(R u41 Z2119 41)⟩,⟨⟨(R u15 Z302 15),Z3158,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1070,Z3850,Z1070,Z1070⟩,(R (R Z1653 u80 80) u94 94),(R u41 Z2281 41)⟩,⟨⟨Z497,Z3341,Z497,Z497⟩,Z1204,(R Z1867 u116 116),Z2435⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u15 Z739 15),Z3559,(R u15 Z739 15),(R u15 Z739 15)⟩,Z1366,Z2032⟩,⟨⟨(R u65 Z232 65),Z2946,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z970,Z3735,Z970,Z970⟩,Z1515,(R u105 Z2152 105)⟩,⟨⟨Z323,Z3225,Z323,Z323⟩,⟨Z1105,Z3875,Z1105,Z1105⟩,Z1754,Z2339⟩,⟨⟨Z548,Z3399,Z548,Z548⟩,Z1220,Z1907,(R u113 Z2507 113)⟩⟩,⟨⟨⟨Z151,Z2789,Z151,Z151⟩,⟨(R u15 Z782 15),Z3613,(R u15 Z782 15),(R u15 Z782 15)⟩,Z1408,Z2049⟩,⟨⟨Z261,Z3017,Z261,Z261⟩,⟨Z1005,Z3771,Z1005,Z1005⟩,Z1562,(R u105 Z2199 105)⟩,⟨⟨Z375,(R u128 (R u124 Z3296 124) 128),Z375,Z375⟩,⟨(R (R Z1145 u94 94) u118 118),Z3904,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1799,Z2369⟩,⟨⟨Z585,Z3443,Z585,Z585⟩,Z1240,Z1950,(R u113 Z2557 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2577 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z591,Z3452,Z591,Z591⟩,Z1246,(R Z1971 u118 118)⟩,⟨⟨Z156,Z2794,Z156,Z156⟩,⟨(R u15 Z787 15),Z3618,(R u15 Z787 15),(R u15 Z787 15)⟩,Z1425,Z2060⟩,⟨⟨Z266,(R u124 Z3032 124),Z266,Z266⟩,⟨Z1010,Z3794,Z1010,Z1010⟩,(R u15 Z1570 15),(R u105 Z2210 105)⟩,⟨⟨Z382,(R u128 (R u124 Z3303 124) 128),Z382,Z382⟩,⟨Z1163,Z3911,Z1163,Z1163⟩,Z1810,Z2375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z652,Z3503,Z652,Z652⟩,(R u25 Z1291 25),Z2003⟩,⟨⟨Z181,Z2820,Z181,Z181⟩,⟨Z898,Z3668,Z898,Z898⟩,Z1447,Z2080⟩,⟨⟨Z287,Z3114,Z287,Z287⟩,⟨(R Z1040 u116 116),Z3828,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1607,Z2258⟩,⟨⟨Z471,Z3326,Z471,Z471⟩,Z1190,Z1841,Z2399⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2699 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z695,Z3536,Z695,Z695⟩,Z1341,Z2021⟩,⟨⟨(R u1 Z206 1),Z2852,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z941,Z3704,Z941,Z941⟩,(R Z1497 u94 94),(R u41 Z2125 41)⟩,⟨⟨Z307,Z3168,Z307,Z307⟩,⟨Z1078,Z3856,Z1078,Z1078⟩,Z1726,(R u41 Z2289 41)⟩,⟨⟨(R Z509 u73 73),Z3372,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1209,Z1873,(R Z2459 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2745,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z744 15),Z3578,(R u15 Z744 15),(R u15 Z744 15)⟩,(R u89 Z1379 89),Z2038⟩,⟨⟨Z244,(R (R Z2970 u57 57) u60 60),Z244,Z244⟩,⟨(R Z983 u81 81),Z3756,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1520,(R u41 Z2172 41)⟩,⟨⟨Z336,(R Z3234 u64 64),Z336,Z336⟩,⟨Z1117,Z3881,Z1117,Z1117⟩,(R Z1763 u97 97),Z2344⟩,⟨⟨Z567,Z3420,Z567,Z567⟩,Z1229,Z1931,(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2587 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z613 u80 80),Z3460,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1252,(R Z1975 u118 118)⟩,⟨⟨Z160,Z2801,Z160,Z160⟩,⟨Z791,Z3637,Z791,Z791⟩,(R u124 Z1430 124),Z2065⟩,⟨⟨Z270,Z3043,Z270,Z270⟩,⟨Z1015,Z3803,Z1015,Z1015⟩,Z1581,Z2223⟩,⟨⟨Z391,(R u128 (R u124 Z3309 124) 128),Z391,Z391⟩,Z1170,Z1821,Z2384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z671,Z3512,Z671,Z671⟩,(R u25 Z1295 25),Z2007⟩,⟨⟨Z185,Z2828,Z185,Z185⟩,⟨(R Z907 u17 17),Z3675,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1454 25),(R u41 Z2086 41)⟩,⟨⟨Z291,(R Z3130 u57 57),Z291,Z291⟩,⟨Z1045,Z3832,Z1045,Z1045⟩,Z1627,Z2264⟩,⟨⟨Z475,Z3332,Z475,Z475⟩,Z1197,Z1845,Z2403⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u113 Z2719 113),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z719 u80 80),Z3543,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u25 Z1345 25),Z2025⟩,⟨⟨(R u1 Z213 1),Z2863,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z953,Z3719,Z953,Z953⟩,Z1508,(R u105 Z2144 105)⟩,⟨⟨(R u15 Z314 15),(R Z3181 u64 64),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1093 u81 81),Z3867,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1736 u33 33),Z2300⟩,⟨⟨(R u15 Z518 15),Z3388,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1213,Z1881,(R u128 Z2475 128)⟩⟩,⟨⟨⟨Z139,Z2749,Z139,Z139⟩,⟨(R u15 Z748 15),Z3587,(R u15 Z748 15),(R u15 Z748 15)⟩,Z1392,Z2042⟩,⟨⟨Z251,(R u124 Z2986 124),Z251,Z251⟩,⟨Z992,Z3761,Z992,Z992⟩,Z1555,(R u41 Z2183 41)⟩,⟨⟨(R Z352 u79 79),(R u128 Z3243 128),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1121,Z3886,Z1121,Z1121⟩,Z1772,Z2348⟩,⟨⟨Z574,Z3428,Z574,Z574⟩,Z1233,Z1939,(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2591 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z617 u80 80),Z3465,(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1991⟩,⟨⟨Z173,Z2805,Z173,Z173⟩,⟨Z795,Z3644,Z795,Z795⟩,Z1434,Z2069⟩,⟨⟨Z276,(R u128 (R u124 Z3091 124) 128),Z276,Z276⟩,⟨Z1021,Z3814,Z1021,Z1021⟩,Z1588,Z2234⟩,⟨⟨(R Z400 u80 80),Z3318,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1174,Z1828,Z2388⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u49 Z2682 49),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z679,Z3521,Z679,Z679⟩,Z1314,Z2011⟩,⟨⟨Z189,Z2832,Z189,Z189⟩,⟨Z922,Z3682,Z922,Z922⟩,(R u25 Z1465 25),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z295,(R (R Z3154 u109 109) u121 121),Z295,Z295⟩,⟨(R Z1065 u17 17),Z3847,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R Z1631 u64 64),(R u124 Z2268 124)⟩,⟨⟨(R Z483 u9 9),Z3337,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1201,Z1862,Z2425⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2726 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u15 Z733 15),Z3553,(R u15 Z733 15),(R u15 Z733 15)⟩,(R u25 Z1355 25),Z2029⟩,⟨⟨(R u65 Z226 65),(R u128 Z2875 128),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z967,Z3730,Z967,Z967⟩,Z1512,(R u105 Z2149 105)⟩,⟨⟨(R u15 Z318 15),(R (R Z3209 u94 94) u118 118),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1101,Z3871,Z1101,Z1101⟩,Z1751,Z2333⟩,⟨⟨(R u15 Z531 15),Z3394,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1217,(R Z1897 u33 33),(R u49 Z2495 49)⟩⟩,⟨⟨⟨Z148,Z2754,Z148,Z148⟩,⟨(R u15 Z779 15),Z3601,(R u15 Z779 15),(R u15 Z779 15)⟩,Z1402,Z2046⟩,⟨⟨Z258,(R Z2997 u121 121),Z258,Z258⟩,⟨Z999,Z3765,Z999,Z999⟩,(R u15 Z1559 15),Z2195⟩,⟨⟨Z365,(R u128 Z3293 128),Z365,Z365⟩,⟨(R Z1142 u94 94),Z3901,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1796,Z2366⟩,⟨⟨Z581,Z3434,Z581,Z581⟩,Z1237,Z1947,(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u113 Z2616 113),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z622 15),Z3493,(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1999⟩,⟨⟨Z177,Z2816,Z177,Z177⟩,⟨Z894,Z3654,Z894,Z894⟩,(R u124 Z1438 124),Z2074⟩,⟨⟨Z283,Z3107,Z283,Z283⟩,⟨Z1036,Z3824,Z1036,Z1036⟩,(R Z1603 u79 79),(R Z2246 u60 60)⟩,⟨⟨(R Z404 u80 80),Z3322,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1185,Z1835,(R u15 Z2392 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u49 Z2692 49),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z691,Z3528,Z691,Z691⟩,(R u89 Z1322 89),Z2017⟩,⟨⟨(R u1 Z199 1),Z2840,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z928,Z3697,Z928,Z928⟩,(R u89 Z1485 89),(R u41 Z2120 41)⟩,⟨⟨Z303,Z3164,Z303,Z303⟩,⟨Z1071,Z3852,Z1071,Z1071⟩,Z1712,(R u41 Z2282 41)⟩,⟨⟨Z498,Z3343,Z498,Z498⟩,Z1205,(R Z1868 u116 116),Z2436⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2738,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u15 Z740 15),Z3560,(R u15 Z740 15),(R u15 Z740 15)⟩,(R u89 Z1368 89),Z2033⟩,⟨⟨(R u65 Z233 65),Z2963,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z971,Z3742,Z971,Z971⟩,Z1516,(R u105 Z2153 105)⟩,⟨⟨Z329,Z3226,Z329,Z329⟩,⟨Z1109,Z3877,Z1109,Z1109⟩,Z1755,Z2340⟩,⟨⟨(R (R Z559 u73 73) u79 79),Z3412,(R (R Z559 u73 73) u79 79),(R (R Z559 u73 73) u79 79)⟩,Z1221,Z1913,(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z152,Z2790,Z152,Z152⟩,⟨(R u15 Z783 15),Z3614,(R u15 Z783 15),(R u15 Z783 15)⟩,Z1411,Z2050⟩,⟨⟨Z262,Z3018,Z262,Z262⟩,⟨Z1006,Z3773,Z1006,Z1006⟩,(R u15 Z1563 15),(R u105 Z2200 105)⟩,⟨⟨Z376,(R u128 (R u124 Z3297 124) 128),Z376,Z376⟩,⟨(R (R Z1146 u94 94) u118 118),Z3907,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1800,Z2370⟩,⟨⟨Z586,Z3445,Z586,Z586⟩,Z1241,Z1955,(R u113 Z2558 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2578 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z593,Z3455,Z593,Z593⟩,Z1247,Z1972⟩,⟨⟨Z157,Z2795,Z157,Z157⟩,⟨Z788,Z3619,Z788,Z788⟩,(R u124 Z1427 124),Z2061⟩,⟨⟨Z267,(R u124 Z3033 124),Z267,Z267⟩,⟨Z1011,Z3799,Z1011,Z1011⟩,Z1571,(R u105 Z2211 105)⟩,⟨⟨Z383,(R u128 Z3306 128),Z383,Z383⟩,⟨Z1166,Z3915,Z1166,Z1166⟩,(R Z1815 u97 97),(R Z2376 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2638,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z666 u73 73) u79 79) u109 109),Z3506,(R (R (R Z666 u73 73) u79 79) u109 109),(R (R (R Z666 u73 73) u79 79) u109 109)⟩,(R u25 Z1292 25),Z2004⟩,⟨⟨Z182,Z2821,Z182,Z182⟩,⟨Z899,Z3670,Z899,Z899⟩,(R u25 Z1448 25),Z2081⟩,⟨⟨Z288,Z3119,Z288,Z288⟩,⟨(R Z1041 u116 116),Z3829,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1608,(R u124 Z2259 124)⟩,⟨⟨Z472,Z3327,Z472,Z472⟩,Z1193,Z1842,(R u15 Z2400 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2700 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z697,Z3538,Z697,Z697⟩,(R u25 Z1342 25),Z2022⟩,⟨⟨(R u1 Z207 1),Z2853,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z942,Z3706,Z942,Z942⟩,Z1502,(R u41 Z2126 41)⟩,⟨⟨(R u15 Z308 15),Z3178,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1082,Z3857,Z1082,Z1082⟩,Z1727,(R u41 Z2293 41)⟩,⟨⟨(R Z510 u73 73),Z3376,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1210,Z1874,(R Z2460 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2746,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z745 15),Z3581,(R u15 Z745 15),(R u15 Z745 15)⟩,(R u89 Z1380 89),Z2039⟩,⟨⟨Z247,(R u124 Z2983 124),Z247,Z247⟩,⟨(R Z986 u81 81),Z3758,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1521,(R u41 Z2173 41)⟩,⟨⟨Z342,(R Z3235 u64 64),Z342,Z342⟩,⟨Z1118,Z3882,Z1118,Z1118⟩,Z1765,Z2345⟩,⟨⟨Z568,Z3424,Z568,Z568⟩,Z1230,Z1932,(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2588 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z614 u80 80),Z3462,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u25 Z1256 25),(R Z1976 u118 118)⟩,⟨⟨Z161,Z2802,Z161,Z161⟩,⟨Z792,Z3639,Z792,Z792⟩,Z1431,Z2066⟩,⟨⟨Z272,(R Z3051 u121 121),Z272,Z272⟩,⟨Z1016,Z3806,Z1016,Z1016⟩,Z1583,Z2228⟩,⟨⟨Z392,(R u128 Z3310 128),Z392,Z392⟩,Z1171,Z1824,Z2385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z676,Z3514,Z676,Z676⟩,(R u25 Z1296 25),Z2008⟩,⟨⟨Z186,Z2829,Z186,Z186⟩,⟨(R Z908 u17 17),Z3677,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1458 25),(R u41 Z2090 41)⟩,⟨⟨Z292,(R Z3131 u57 57),Z292,Z292⟩,⟨Z1046,Z3842,Z1046,Z1046⟩,(R Z1628 u64 64),(R u124 Z2265 124)⟩,⟨⟨Z476,Z3333,Z476,Z476⟩,Z1198,Z1848,Z2413⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u113 Z2720 113),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z720 u80 80) u94 94),Z3545,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u25 Z1352 25),Z2026⟩,⟨⟨Z218,(R Z2864 u64 64),Z218,Z218⟩,⟨Z955,Z3722,Z955,Z955⟩,Z1509,(R u105 Z2145 105)⟩,⟨⟨(R u15 Z315 15),(R Z3182 u64 64),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1094 u81 81),Z3868,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1737 u33 33),Z2329⟩,⟨⟨(R u15 Z519 15),Z3390,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1214,Z1886,(R Z2483 u80 80)⟩⟩,⟨⟨⟨Z141,Z2750,Z141,Z141⟩,⟨(R u15 Z749 15),Z3591,(R u15 Z749 15),(R u15 Z749 15)⟩,Z1394,Z2043⟩,⟨⟨Z255,(R u124 Z2987 124),Z255,Z255⟩,⟨Z993,Z3762,Z993,Z993⟩,(R u15 Z1556 15),(R u41 Z2184 41)⟩,⟨⟨Z353,(R u128 Z3244 128),Z353,Z353⟩,⟨Z1122,Z3893,Z1122,Z1122⟩,Z1773,Z2349⟩,⟨⟨Z575,Z3430,Z575,Z575⟩,Z1234,Z1944,(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u113 Z2612 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z618,Z3467,Z618,Z618⟩,(R u89 Z1272 89),Z1993⟩,⟨⟨Z174,Z2807,Z174,Z174⟩,⟨Z796,Z3647,Z796,Z796⟩,(R u124 Z1435 124),Z2071⟩,⟨⟨Z277,(R u128 (R u124 Z3097 124) 128),Z277,Z277⟩,⟨Z1026,Z3820,Z1026,Z1026⟩,Z1594,Z2236⟩,⟨⟨(R Z401 u80 80),Z3319,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1175,Z1832,(R u15 Z2389 15)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u49 Z2686 49),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z680,Z3522,Z680,Z680⟩,(R u89 Z1316 89),Z2014⟩,⟨⟨Z191,Z2833,Z191,Z191⟩,⟨Z924,Z3684,Z924,Z924⟩,(R u25 Z1466 25),Z2117⟩,⟨⟨Z296,(R (R Z3156 u109 109) u121 121),Z296,Z296⟩,⟨(R Z1067 u17 17),Z3848,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1632 u64 64),(R u124 Z2269 124)⟩,⟨⟨(R Z484 u9 9),Z3339,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1202,(R Z1865 u116 116),(R (R Z2431 u79 79) u109 109)⟩⟩,⟨⟨⟨Z113,(R Z2731 u118 118),Z113,Z113⟩,⟨(R u15 Z735 15),Z3555,(R u15 Z735 15),(R u15 Z735 15)⟩,(R u25 Z1356 25),Z2030⟩,⟨⟨(R u65 Z227 65),(R u128 Z2886 128),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z968,Z3732,Z968,Z968⟩,Z1513,(R u105 Z2150 105)⟩,⟨⟨Z319,Z3211,Z319,Z319⟩,⟨Z1103,Z3872,Z1103,Z1103⟩,Z1752,Z2337⟩,⟨⟨(R Z536 u9 9),Z3395,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1218,Z1900,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z149,Z2759,Z149,Z149⟩,⟨(R u15 Z780 15),Z3602,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1405,Z2047⟩,⟨⟨Z259,Z2999,Z259,Z259⟩,⟨Z1003,Z3767,Z1003,Z1003⟩,Z1560,(R u105 Z2197 105)⟩,⟨⟨Z366,(R u128 Z3294 128),Z366,Z366⟩,⟨(R (R Z1143 u94 94) u118 118),Z3902,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1797,Z2367⟩,⟨⟨Z582,Z3436,Z582,Z582⟩,Z1238,Z1948,Z2548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u113 Z2617 113),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z632 15),Z3495,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1288,Z2000⟩,⟨⟨Z178,Z2817,Z178,Z178⟩,⟨Z895,Z3656,Z895,Z895⟩,(R u124 Z1439 124),Z2075⟩,⟨⟨Z284,Z3108,Z284,Z284⟩,⟨(R Z1037 u116 116),Z3825,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z1604 u79 79),(R Z2247 u60 60)⟩,⟨⟨(R Z405 u80 80),Z3323,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1186,Z1838,Z2396⟩⟩,⟨⟨⟨Z87,(R u49 Z2693 49),Z87,Z87⟩,⟨Z692,Z3531,Z692,Z692⟩,(R u89 Z1323 89),Z2018⟩,⟨⟨(R u1 Z200 1),Z2841,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z933 u81 81),Z3699,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u89 Z1486 89),(R u41 Z2121 41)⟩,⟨⟨Z304,Z3165,Z304,Z304⟩,⟨Z1072,Z3853,Z1072,Z1072⟩,Z1723,(R u41 Z2283 41)⟩,⟨⟨Z499,Z3351,Z499,Z499⟩,Z1206,(R Z1869 u116 116),(R Z2456 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2742,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u15 Z741 15),Z3561,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u89 Z1369 89),Z2034⟩,⟨⟨(R u65 Z237 65),Z2964,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z972,Z3746,Z972,Z972⟩,Z1517,Z2169⟩,⟨⟨Z330,Z3231,Z330,Z330⟩,⟨Z1113,Z3878,Z1113,Z1113⟩,Z1756,Z2341⟩,⟨⟨(R (R Z561 u73 73) u79 79),Z3415,(R (R Z561 u73 73) u79 79),(R (R Z561 u73 73) u79 79)⟩,Z1222,(R (R Z1922 u97 97) u109 109),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z153,Z2791,Z153,Z153⟩,⟨(R u15 Z784 15),Z3615,(R u15 Z784 15),(R u15 Z784 15)⟩,(R Z1416 u60 60),Z2057⟩,⟨⟨Z263,(R (R Z3023 u57 57) u60 60),Z263,Z263⟩,⟨Z1007,Z3774,Z1007,Z1007⟩,(R u15 Z1567 15),(R u105 Z2207 105)⟩,⟨⟨Z377,(R u128 Z3300 128),Z377,Z377⟩,⟨(R (R Z1147 u94 94) u118 118),Z3908,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1801,Z2372⟩,⟨⟨Z587,Z3446,Z587,Z587⟩,Z1242,Z1957,(R (R Z2574 u116 116) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2579 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z605,Z3456,Z605,Z605⟩,Z1248,(R Z1973 u118 118)⟩,⟨⟨Z158,Z2796,Z158,Z158⟩,⟨Z789,Z3620,Z789,Z789⟩,Z1428,Z2062⟩,⟨⟨Z268,(R u124 Z3034 124),Z268,Z268⟩,⟨Z1012,Z3800,Z1012,Z1012⟩,(R u15 Z1572 15),(R u105 Z2212 105)⟩,⟨⟨Z385,(R u128 (R u124 Z3307 124) 128),Z385,Z385⟩,⟨Z1168,Z3916,Z1168,Z1168⟩,(R Z1817 u97 97),(R Z2378 u109 109)⟩⟩,⟨⟨⟨Z61,Z2640,Z61,Z61⟩,⟨(R (R (R Z667 u73 73) u79 79) u109 109),Z3509,(R (R (R Z667 u73 73) u79 79) u109 109),(R (R (R Z667 u73 73) u79 79) u109 109)⟩,(R u25 Z1293 25),Z2005⟩,⟨⟨Z183,Z2823,Z183,Z183⟩,⟨Z900,Z3671,Z900,Z900⟩,(R u25 Z1452 25),Z2082⟩,⟨⟨Z289,Z3121,Z289,Z289⟩,⟨Z1042,Z3830,Z1042,Z1042⟩,Z1612,(R u124 Z2261 124)⟩,⟨⟨Z473,Z3328,Z473,Z473⟩,Z1195,Z1843,(R u15 Z2401 15)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2705,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z704,Z3540,Z704,Z704⟩,(R u25 Z1343 25),Z2023⟩,⟨⟨(R u1 Z211 1),(R Z2861 u64 64),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z943,Z3708,Z943,Z943⟩,Z1503,(R u41 Z2127 41)⟩,⟨⟨(R u15 Z309 15),(R Z3179 u64 64),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1083,Z3861,Z1083,Z1083⟩,Z1731,(R u41 Z2294 41)⟩,⟨⟨Z512,Z3380,Z512,Z512⟩,Z1211,Z1875,(R Z2461 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2747,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u15 Z746 15),Z3582,(R u15 Z746 15),(R u15 Z746 15)⟩,(R u89 Z1381 89),Z2040⟩,⟨⟨Z249,(R u124 Z2984 124),Z249,Z249⟩,⟨(R Z988 u81 81),Z3759,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1525,(R u41 Z2174 41)⟩,⟨⟨Z345,(R Z3236 u64 64),Z345,Z345⟩,⟨Z1119,Z3884,Z1119,Z1119⟩,Z1770,Z2346⟩,⟨⟨Z569,Z3425,Z569,Z569⟩,Z1231,Z1933,(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2589 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z615,Z3463,Z615,Z615⟩,(R u25 Z1257 25),Z1977⟩,⟨⟨Z165,Z2803,Z165,Z165⟩,⟨Z793,Z3641,Z793,Z793⟩,Z1432,Z2067⟩,⟨⟨Z273,(R u128 (R u124 Z3079 124) 128),Z273,Z273⟩,⟨Z1017,Z3810,Z1017,Z1017⟩,Z1584,Z2230⟩,⟨⟨Z395,(R u128 Z3314 128),Z395,Z395⟩,Z1172,Z1826,(R u15 Z2386 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2652 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z677,Z3515,Z677,Z677⟩,(R u25 Z1297 25),Z2009⟩,⟨⟨Z187,Z2830,Z187,Z187⟩,⟨Z920,Z3679,Z920,Z920⟩,(R u25 Z1460 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z293,Z3140,Z293,Z293⟩,⟨Z1056,Z3843,Z1056,Z1056⟩,(R Z1629 u64 64),(R u124 Z2266 124)⟩,⟨⟨Z477,Z3334,Z477,Z477⟩,Z1199,Z1851,Z2414⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u113 Z2724 113),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z721 u80 80) u94 94),Z3546,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u25 Z1353 25),Z2027⟩,⟨⟨(R u65 Z221 65),(R Z2865 u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z960 u17 17),Z3726,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1510,(R u105 Z2147 105)⟩,⟨⟨Z316,(R Z3184 u64 64),Z316,Z316⟩,⟨Z1095,Z3869,Z1095,Z1095⟩,Z1749,Z2331⟩,⟨⟨Z520,Z3392,Z520,Z520⟩,Z1215,(R Z1894 u33 33),(R u49 Z2490 49)⟩⟩,⟨⟨⟨Z146,Z2751,Z146,Z146⟩,⟨(R u15 Z750 15),Z3595,(R u15 Z750 15),(R u15 Z750 15)⟩,Z1399,Z2044⟩,⟨⟨Z256,(R u124 Z2988 124),Z256,Z256⟩,⟨Z997,Z3763,Z997,Z997⟩,Z1557,(R u41 Z2185 41)⟩,⟨⟨Z354,Z3263,Z354,Z354⟩,⟨Z1127,Z3896,Z1127,Z1127⟩,(R Z1789 u33 33),Z2350⟩,⟨⟨Z579,Z3432,Z579,Z579⟩,Z1235,Z1945,(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u113 Z2613 113),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z620 15),Z3488,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u89 Z1273 89),Z1994⟩,⟨⟨Z175,Z2813,Z175,Z175⟩,⟨Z797,Z3649,Z797,Z797⟩,(R u124 Z1436 124),Z2072⟩,⟨⟨Z281,(R u124 (R Z3102 u116 116) 124),Z281,Z281⟩,⟨Z1027,Z3821,Z1027,Z1027⟩,Z1597,Z2238⟩,⟨⟨Z402,Z3320,Z402,Z402⟩,Z1179,Z1833,Z2390⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u49 Z2687 49),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z681,Z3524,Z681,Z681⟩,(R u89 Z1317 89),Z2015⟩,⟨⟨Z194,Z2834,Z194,Z194⟩,⟨Z925,Z3686,Z925,Z925⟩,Z1471,(R u41 Z2118 41)⟩,⟨⟨Z300,(R (R Z3157 u109 109) u121 121),Z300,Z300⟩,⟨(R Z1068 u17 17),Z3849,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R u128 Z1650 128),(R u41 Z2277 41)⟩,⟨⟨Z496,Z3340,Z496,Z496⟩,Z1203,Z1866,(R (R Z2434 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2736,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u15 Z738 15),Z3557,(R u15 Z738 15),(R u15 Z738 15)⟩,(R u25 Z1357 25),Z2031⟩,⟨⟨(R u65 Z231 65),(R (R Z2889 u116 116) u118 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z969,Z3733,Z969,Z969⟩,Z1514,(R u105 Z2151 105)⟩,⟨⟨(R u15 Z320 15),Z3222,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1104,Z3874,Z1104,Z1104⟩,Z1753,Z2338⟩,⟨⟨Z547,Z3397,Z547,Z547⟩,Z1219,Z1901,(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z150,Z2787,Z150,Z150⟩,⟨(R u15 Z781 15),Z3603,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1406,Z2048⟩,⟨⟨Z260,Z3016,Z260,Z260⟩,⟨Z1004,Z3769,Z1004,Z1004⟩,(R u15 Z1561 15),(R u105 Z2198 105)⟩,⟨⟨Z374,(R u128 (R u124 Z3295 124) 128),Z374,Z374⟩,⟨(R Z1144 u118 118),Z3903,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1798,Z2368⟩,⟨⟨Z584,Z3439,Z584,Z584⟩,Z1239,Z1949,(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z2626 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z633 15),Z3496,(R u15 Z633 15),(R u15 Z633 15)⟩,(R u25 Z1289 25),Z2001⟩,⟨⟨Z179,Z2818,Z179,Z179⟩,⟨Z896,Z3665,Z896,Z896⟩,(R u124 Z1440 124),Z2077⟩,⟨⟨Z285,Z3109,Z285,Z285⟩,⟨(R Z1038 u116 116),Z3826,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z1605 u79 79),(R u124 Z2255 124)⟩,⟨⟨Z459,Z3324,Z459,Z459⟩,Z1187,Z1839,(R u15 Z2397 15)⟩⟩,⟨⟨⟨Z88,(R u49 Z2694 49),Z88,Z88⟩,⟨Z693,Z3533,Z693,Z693⟩,(R u89 Z1324 89),Z2019⟩,⟨⟨(R u1 Z201 1),Z2846,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z934 u81 81),Z3701,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u89 Z1490 89),(R u41 Z2122 41)⟩,⟨⟨(R u15 Z305 15),Z3166,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1076,Z3854,Z1076,Z1076⟩,Z1724,(R u41 Z2287 41)⟩,⟨⟨Z503,Z3366,Z503,Z503⟩,Z1207,(R Z1870 u116 116),Z2457⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2743,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u15 Z742 15),Z3564,(R u15 Z742 15),(R u15 Z742 15)⟩,(R u89 Z1370 89),Z2035⟩,⟨⟨(R u65 Z238 65),Z2965,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z979,Z3749,Z979,Z979⟩,Z1518,Z2170⟩,⟨⟨Z332,(R Z3232 u64 64),Z332,Z332⟩,⟨Z1115,Z3879,Z1115,Z1115⟩,Z1757,Z2342⟩,⟨⟨(R (R Z564 u73 73) u79 79),Z3417,(R (R Z564 u73 73) u79 79),(R (R Z564 u73 73) u79 79)⟩,Z1224,(R (R Z1923 u97 97) u109 109),Z2522⟩⟩,⟨⟨⟨Z154,Z2792,Z154,Z154⟩,⟨(R u15 Z785 15),Z3616,(R u15 Z785 15),(R u15 Z785 15)⟩,(R Z1417 u60 60),Z2058⟩,⟨⟨Z264,(R u124 Z3030 124),Z264,Z264⟩,⟨Z1008,Z3776,Z1008,Z1008⟩,Z1568,(R u105 Z2208 105)⟩,⟨⟨Z378,(R u128 (R u124 Z3301 124) 128),Z378,Z378⟩,⟨Z1148,Z3909,Z1148,Z1148⟩,Z1808,Z2373⟩,⟨⟨Z588,Z3447,Z588,Z588⟩,Z1243,Z1959,Z2575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700467 ok700467)
