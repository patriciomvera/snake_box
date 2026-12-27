import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
namespace Cert000356
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738254851))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9329238147) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 20341569134595) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243))))))
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩⟩, ⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 0 1 [2, 4] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 17] (by decide)), ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩
def trieLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))))
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 17, 33] (by decide)), ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩⟩⟩
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkLLLLLL m, linkLLLLLR m⟩
def trieLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 7305658333200028598407))))) (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 40134925950981) (leaf 22541666230281))))))
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 7, 11] (by decide))⟩, ⟨(m.upC 3 0 [2, 7, 19] (by decide)), ⟨(m.upC 3 0 [2, 7, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)), (m.upC 3 0 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩⟩
def trieLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))))
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [7, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkLLLLRL m, linkLLLLRR m⟩
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkLLLLL m, linkLLLLR m⟩
def trieLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 7379454317793767399558) (leaf 7379454317793767399556)) (.fork (leaf 1138699) (.fork (leaf 8247209713667) (leaf 23640372502531))))) (.fork (.fork (.fork (leaf 41232558546947) (leaf 14844413698051)) (.fork (leaf 23640506720259) (.fork (leaf 41232692764675) (leaf 23641312026627)))) (.fork (.fork (leaf 41234571812867) (leaf 78624544874627)) (.fork (leaf 85221614641283) (.fork (leaf 94017707663491) (leaf 111609893707907))))))
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 6, 0] (by decide)), (m.upC 4 0 [5, 0, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [6, 0, 20] (by decide)), ⟨(m.upC 4 0 [6, 0, 36] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)), (m.upC 4 1 [5, 6, 0] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.upC 4 1 [5, 0, 20] (by decide)), (m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩
def trieLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94017841881219)) (.fork (leaf 111610027925635) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 7453250302387237781643) (.fork (leaf 1155085) (leaf 15944059559947))))) (.fork (.fork (.fork (leaf 24740152582155) (leaf 42332338626571)) (.fork (leaf 24740957888523) (.fork (leaf 42334217674763) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))))
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 20] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩⟩, ⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)), (m.upC 4 1 [0, 20, 36] (by decide))⟩, ⟨(m.lowC 4 1 [5, 6, 12, 20, 36] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [4, 7, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [4, 7, 21] (by decide)), (m.upC 5 0 [4, 7, 37] (by decide))⟩, ⟨(m.upC 5 0 [4, 13, 21] (by decide)), ⟨(m.upC 5 0 [4, 21, 37] (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 13, 21] (by decide)), ⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkLLLRLL m, linkLLLRLR m⟩
def trieLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720907)) (.fork (leaf 95117487743115) (.fork (leaf 112709673787531) (leaf 95118293049483))))) (.fork (.fork (.fork (leaf 112710479093899) (leaf 112711552835723)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))))))
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [4, 7, 13] (by decide))⟩, ⟨(m.upC 5 1 [4, 7, 21] (by decide)), ⟨(m.upC 5 1 [4, 7, 37] (by decide)), (m.upC 5 1 [4, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [4, 13, 37] (by decide)), (m.upC 5 1 [4, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 21, 37] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩
def trieLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 6346382602072256233604) (.fork (leaf 7527046280383705464964) (leaf 7527046286980976582794)))) (.fork (.fork (leaf 7527046286980976582788) (leaf 1171471)) (.fork (leaf 25839664226315) (.fork (leaf 43431850270731) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 43433863536651) (.fork (leaf 43433863536647) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365067) (.fork (leaf 96216999387275) (leaf 113809185431691))))))
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)), (m.upC 5 1 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [7, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [7, 4, 22] (by decide)), ⟨(m.upC 6 0 [7, 4, 38] (by decide)), (m.upC 6 0 [7, 2, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [7, 2, 38] (by decide)), (m.upC 6 0 [7, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [4, 22, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 4, 14] (by decide)), ⟨(m.upC 6 1 [7, 4, 22] (by decide)), (m.upC 6 1 [7, 4, 38] (by decide))⟩⟩⟩⟩⟩
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkLLLRRL m, linkLLLRRR m⟩
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkLLLRL m, linkLLLRR m⟩
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkLLLL m, linkLLLR m⟩
def trieLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911371) (.fork (leaf 113810124955787) (leaf 113811198697611))))) (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 1187857) (leaf 18143082831885)) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [4, 14, 22] (by decide)), ⟨(m.upC 6 1 [4, 14, 38] (by decide)), (m.upC 6 1 [4, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [2, 22, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 15] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)), ⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩
def trieLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 97316511015049) (leaf 114908697059465))) (.fork (.fork (leaf 97316510998665) (leaf 114908697043081)) (.fork (leaf 114910844559501) (.fork (leaf 114910844559497) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (leaf 1220629) (leaf 29139004497941)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 3, 23] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 23] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩, ⟨(m.upC 7 1 [5, 23, 39] (by decide)), ⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkLLRLLL m, linkLLRLLR m⟩
def trieLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 7822230218758660702340) (leaf 7822230220957683957892))))) (.fork (.fork (.fork (leaf 1237015) (leaf 47832447000599)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546408279848181778) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 42] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩⟩⟩⟩⟩
def trieLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (.fork (leaf 7896026202252887867526) (leaf 1253401)) (.fork (leaf 48932092846101) (.fork (leaf 31338296188937) (leaf 48932092911641))))) (.fork (.fork (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462613) (.fork (leaf 101715094462601) (leaf 101715094446217))))))
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [9, 27, 43] (by decide)), ⟨(m.upC 11 0 [15, 3, 27] (by decide)), (m.upC 11 0 [15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [3, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 27] (by decide)), ⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩⟩⟩
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkLLRLRL m, linkLLRLRR m⟩
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkLLRLL m, linkLLRLR m⟩
def trieLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119307280490633) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 85232590957989897410068490) (leaf 87421711769739))))) (.fork (.fork (.fork (leaf 102815008792731) (leaf 102814874558603)) (.fork (leaf 102815008776331) (.fork (leaf 8043618171440365453450) (leaf 1286173)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 51129237020685) (.fork (leaf 85835946946058649289785356) (leaf 86322065875085))))))
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.sepC 12 (by decide)), ⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)), (m.upC 12 1 [13, 4, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 4, 28] (by decide)), ⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 5, 45] (by decide)), ⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩
def trieLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))) (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 122606218043535)))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))))
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), ⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), ⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkLLRRLL m, linkLLRRLR m⟩
def trieLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))))))
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [13, 11, 7] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)), (m.upC 15 0 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 31, 47] (by decide)), ⟨(m.upC 15 0 [11, 7, 31] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩
def trieLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56628540153895)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkLLRRRL m, linkLLRRRR m⟩
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkLLRRL m, linkLLRRR m⟩
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkLLRL m, linkLLRR m⟩
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkLLL m, linkLLR m⟩
def trieLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 31338833174537) (.fork (leaf 31338833158153) (leaf 57728185999397))))) (.fork (.fork (.fork (leaf 31339370061833) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 92919941079177) (.fork (leaf 101716705222823) (leaf 101716168319113))))))
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 27, 3] (by decide)), ⟨(m.upC 19 0 [17, 27, 3] (by decide)), (m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [23, 27, 3] (by decide)), (m.upC 19 0 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 3] (by decide)), ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩⟩⟩⟩⟩
def trieLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716705222793) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 25841543503883) (leaf 58827026571307)) (.fork (leaf 32438613270539) (.fork (leaf 58827831877675) (leaf 32438747488267)))) (.fork (.fork (leaf 90067113590792198824411146) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 102816082665643) (leaf 96218878664843))))))
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 19 1 [23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.sepC 20 (by decide)), (m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 20 0 [21, 22, 4] (by decide)), (m.upC 20 0 [21, 22, 52] (by decide))⟩, ⟨(m.upC 20 0 [21, 28, 4] (by decide)), ⟨(m.upC 20 0 [21, 28, 52] (by decide)), (m.upC 20 0 [22, 28, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 4] (by decide))⟩⟩⟩⟩⟩
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkLRLLLL m, linkLRLLLR m⟩
def trieLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431499)) (.fork (leaf 129205167038635) (leaf 102816082649227))) (.fork (.fork (leaf 129205167055019) (leaf 129204361715851)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (leaf 33538124898317)) (.fork (leaf 59926403964941) (.fork (leaf 33538124849165) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 97318390292621))))))
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)), (m.upC 20 1 [21, 28, 4] (by decide))⟩, ⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [22, 28, 4] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)), (m.upC 20 1 [22, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 5, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩⟩⟩⟩⟩
def trieLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95119232770189) (leaf 97318390243469)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458762415) (leaf 131403519221903))))))
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [18, 30, 54] (by decide)), (m.upC 22 0 [18, 6, 54] (by decide))⟩, ⟨(m.upC 22 0 [30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [23, 30, 54] (by decide)), (m.upC 22 1 [23, 6, 54] (by decide))⟩⟩⟩⟩⟩
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkLRLLRL m, linkLRLLRR m⟩
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkLRLLL m, linkLRLLR m⟩
def trieLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 131404458746027))) (.fork (.fork (leaf 131403384971407) (leaf 131404458746023)) (.fork (leaf 131403384938639) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416622121))))))
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 7] (by decide)), ⟨(m.upC 23 0 [22, 21, 55] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩⟩
def trieLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (.fork (leaf 62125695688721) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62125695639569)))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))))
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)), (m.upC 23 0 [22, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [22, 31, 7] (by decide)), (m.upC 23 0 [22, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 7] (by decide)), ⟨(m.upC 23 0 [21, 19, 55] (by decide)), (m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)), (m.upC 23 0 [21, 7, 55] (by decide))⟩, ⟨(m.upC 23 0 [19, 31, 7] (by decide)), ⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 19] (by decide))⟩, ⟨(m.upC 23 1 [22, 21, 31] (by decide)), ⟨(m.upC 23 1 [22, 21, 7] (by decide)), (m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkLRLRLL m, linkLRLRLR m⟩
def trieLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132503030800529) (leaf 132504104607889)) (.fork (leaf 7084346957107568115856) (.fork (leaf 8855301943827497320616) (leaf 8855234388183685070992))))))
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [22, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), ⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩⟩⟩
def trieLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855301943827497320592) (leaf 8855301943827497287824)) (.fork (leaf 8855301943827363070096) (.fork (leaf 50) (leaf 178)))) (.fork (.fork (leaf 3691421747) (leaf 3959857203)) (.fork (leaf 757653760568577280690654298130) (.fork (leaf 12282405043) (leaf 12550840499))))) (.fork (.fork (.fork (leaf 12550856883) (leaf 73146875095234585264668818)) (.fork (leaf 1482805) (.fork (leaf 33538930286643) (leaf 31339638579237)))) (.fork (.fork (leaf 33538661834773) (leaf 29140480991253)) (.fork (leaf 64324987412517) (.fork (leaf 101716973740197) (leaf 101716973740181))))))
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), ⟨(m.pinC 24 0 (by decide)), (m.pinC 24 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 24 0 [25, 26] (by decide)), (m.upC 24 0 [25, 28] (by decide))⟩, ⟨(m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide)), ⟨(m.upC 24 1 [25, 26] (by decide)), (m.upC 24 1 [25, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 24 1 [26, 28] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [24, 27, 29] (by decide)), (m.upC 25 0 [24, 27, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [24, 29, 9] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 57] (by decide)), ⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩⟩
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkLRLRRL m, linkLRLRRR m⟩
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkLRLRL m, linkLRLRR m⟩
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkLRLL m, linkLRLR m⟩
def trieLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134702591025331) (leaf 99517816152213)) (.fork (leaf 134702322573477) (leaf 134702322573461))) (.fork (.fork (leaf 1499191) (leaf 34638441930803)) (.fork (leaf 31339772796967) (.fork (leaf 31339772796951) (leaf 65424767508531))))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258023)))) (.fork (.fork (leaf 105015777091763) (leaf 101717107957927)) (.fork (leaf 101717107957911) (.fork (leaf 135802102669491) (leaf 105015642841255))))))
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨(m.upC 25 1 [24, 27, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩⟩, ⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [27, 24, 30] (by decide))⟩, ⟨(m.upC 26 0 [27, 24, 18] (by decide)), ⟨(m.upC 26 0 [27, 24, 10] (by decide)), (m.upC 26 0 [27, 24, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 0 [24, 30, 58] (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [27, 24, 30] (by decide)), (m.upC 26 1 [27, 24, 18] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 10] (by decide)), ⟨(m.upC 26 1 [27, 24, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩⟩⟩
def trieLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135801968418983) (leaf 135801968418967))) (.fork (.fork (leaf 9076653869361651826838) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 101717107875993) (leaf 136901614297257))))))
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 1 [24, 18, 58] (by decide)), (m.upC 26 1 [24, 10, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 19, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩⟩
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkLRRLLL m, linkLRRLLR m⟩
def trieLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 7084382990303170461848)) (.fork (leaf 1531963) (.fork (leaf 34638710399027) (leaf 33539064487979)))) (.fork (.fork (leaf 34638576115755) (leaf 34638576115739)) (.fork (leaf 67624193450035) (.fork (leaf 32439015923739) (leaf 67623924949035))))))
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 11, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 30, 24] (by decide)), (m.upC 28 0 [29, 24, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 24, 12] (by decide))⟩, ⟨(m.upC 28 0 [30, 24, 60] (by decide)), ⟨(m.upC 28 0 [24, 20, 12] (by decide)), (m.upC 28 0 [24, 20, 60] (by decide))⟩⟩⟩⟩⟩
def trieLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610995)) (.fork (leaf 102816351084699) (.fork (leaf 138001260109995) (leaf 138001260109979)))) (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (.fork (leaf 68723570860077) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 69823350956091))))))
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 28 1 [30, 24, 12] (by decide)), (m.upC 28 1 [30, 24, 60] (by decide))⟩, ⟨(m.upC 28 1 [24, 20, 12] (by decide)), ⟨(m.upC 28 1 [24, 20, 60] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)), (m.upC 29 0 [28, 31, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 61] (by decide)), ⟨(m.upC 29 0 [28, 21, 61] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)), (m.upC 29 0 [21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 28, 22] (by decide)), (m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkLRRLRL m, linkLRRLRR m⟩
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkLRRLL m, linkLRRLR m⟩
def trieLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823216705583))) (.fork (.fork (leaf 69823216672815) (leaf 96114251527134608856891422)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691405487) (leaf 106115691405471))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))))))
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [28, 22, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 28, 22] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 22, 14] (by decide)), ⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩
def trieLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 9371810785588751548590) (leaf 1581121)) (.fork (leaf 35738356260921) (.fork (leaf 35738356260897) (leaf 35738356228129))))) (.fork (.fork (.fork (leaf 35738222010401) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 106115691389105)) (.fork (leaf 7121298999747529801888) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))))))
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)), (m.upC 30 1 [26, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)), (m.sepC 31 (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 27] (by decide)), ⟨(m.upC 31 0 [30, 29, 15] (by decide)), (m.upC 31 0 [30, 27, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 27, 15] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 27, 23] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkLRRRLL m, linkLRRRLR m⟩
def trieLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734143692805) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (leaf 8412634141899923931268)) (.fork (leaf 8412670170696942895236) (.fork (leaf 8412670172895966150788) (leaf 1630279))))))
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 1] (by decide)), ⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩⟩
def trieLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (leaf 8486466157489704943750)) (.fork (leaf 1646665) (.fork (leaf 57730333745223) (leaf 48933166964745))))))
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 50, 2] (by decide)), ⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkLRRRRL m, linkLRRRRR m⟩
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkLRRRL m, linkLRRRR m⟩
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkLRRL m, linkLRRR m⟩
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkLRL m, linkLRR m⟩
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkLL m, linkLR m⟩
def trieRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 119310502109321))))) (.fork (.fork (.fork (leaf 119311039013001) (leaf 8560262142083443769540)) (.fork (leaf 7969930299079227113608) (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288)))) (.fork (.fork (leaf 8560262142083443769480) (leaf 8560262142083443753096)) (.fork (leaf 1663051) (.fork (leaf 50033081294923) (leaf 58829174317131))))))
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨(m.upC 35 0 [43, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 3] (by decide)), ⟨(m.upC 35 1 [34, 39, 3] (by decide)), (m.upC 35 1 [33, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.sepC 36 (by decide)), ⟨(m.upC 36 0 [37, 38, 44] (by decide)), (m.upC 36 0 [37, 38, 52] (by decide))⟩⟩⟩⟩⟩
def trieRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 43435877294091) (leaf 99740291233316286277107722)) (.fork (leaf 129206509478091) (leaf 113813212455051))) (.fork (.fork (leaf 129206375243915) (leaf 129206509461643)) (.fork (leaf 8634058124478226456770) (.fork (leaf 8634058123378647646346) (leaf 8634058124478159274122))))) (.fork (.fork (.fork (leaf 1679437) (leaf 42336231399437)) (.fork (leaf 51132458688525) (.fork (leaf 51132458639373) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 114912724082885) (leaf 121509793849541)) (.fork (leaf 112713566560397) (.fork (leaf 121509793849485) (leaf 114912724033677))))))
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 36 0 [37, 38, 4] (by decide)), (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.upC 36 1 [37, 38, 52] (by decide)), (m.upC 36 1 [37, 38, 4] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 52, 4] (by decide)), (m.upC 36 1 [38, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 38, 32, 44, 52] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [36, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)), (m.upC 37 1 [36, 33, 45] (by decide))⟩, ⟨(m.upC 37 1 [36, 33, 5] (by decide)), ⟨(m.upC 37 1 [36, 45, 5] (by decide)), (m.upC 37 1 [39, 33, 5] (by decide))⟩⟩⟩⟩⟩
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRLLLLL m, linkRLLLLR m⟩
def trieRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 8707854109071898132676)) (.fork (leaf 8117504253868195217548) (leaf 8707800064226900869260))) (.fork (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 61029271330887) (leaf 52232104501263)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 131405666967751))))))
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 37 1 [33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 46, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [34, 46, 54] (by decide)), (m.upC 38 0 [34, 46, 6] (by decide))⟩, ⟨(m.upC 38 0 [46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 34, 54] (by decide))⟩⟩⟩⟩⟩
def trieRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131405666967695) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 131406606491847) (leaf 131405532684431))))) (.fork (.fork (.fork (leaf 8781650092566125297862) (leaf 8191291231262545068174)) (.fork (leaf 8781587041621250719886) (.fork (leaf 8781650092566125297806) (leaf 8781650092566125265038)))) (.fork (.fork (leaf 8781650092016033906830) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573))))))
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 38 1 [39, 54, 6] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 34, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [36, 46, 54] (by decide)), (m.upC 38 1 [36, 46, 6] (by decide))⟩, ⟨(m.upC 38 1 [36, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.upC 39 0 [38, 37, 47] (by decide)), (m.upC 39 0 [38, 37, 55] (by decide))⟩⟩⟩⟩⟩
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRLLLRL m, linkRLLLRR m⟩
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRLLLL m, linkRLLLR m⟩
def trieRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 62127843434569) (leaf 44535523123217))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 123709085573325))))))
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨(m.upC 39 0 [38, 37, 7] (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 55] (by decide)), (m.upC 39 0 [38, 35, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [38, 55, 7] (by decide)), ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), ⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 37, 47] (by decide))⟩⟩⟩⟩⟩
def trieRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))))))
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 39 1 [38, 37, 55] (by decide)), (m.upC 39 1 [38, 37, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 7] (by decide)), ⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRLLRLL m, linkRLLRLR m⟩
def trieRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)) (.fork (leaf 82) (leaf 210))) (.fork (.fork (leaf 5839167571) (leaf 836881924263577371784019197970)) (.fork (leaf 14430150867) (.fork (leaf 73148055830988085085618322) (leaf 1744981))))) (.fork (.fork (.fork (leaf 51133264076883) (leaf 48933972369477)) (.fork (leaf 51132995625029) (.fork (leaf 51132995624981) (leaf 64327135158341)))) (.fork (.fork (leaf 46734814781461) (leaf 121510599237843)) (.fork (leaf 119311307530437) (.fork (leaf 134704738771155) (leaf 119311307530389))))))
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.pinC 40 0 (by decide)), (m.pinC 40 1 (by decide))⟩⟩, ⟨⟨(m.upC 40 0 [41, 42] (by decide)), (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩, ⟨(m.upC 40 1 [41, 42] (by decide)), ⟨(m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [40, 43, 45] (by decide)), (m.upC 41 0 [40, 43, 33] (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 33] (by decide)), ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 1 [40, 43, 45] (by decide))⟩, ⟨(m.upC 41 1 [40, 43, 33] (by decide)), ⟨(m.upC 41 1 [40, 43, 57] (by decide)), (m.upC 41 1 [40, 43, 9] (by decide))⟩⟩⟩⟩⟩
def trieRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330785989) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 117112149942421)))) (.fork (.fork (leaf 134704470319253) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721043) (leaf 48934106587207))))) (.fork (.fork (.fork (leaf 65426915254355) (leaf 48934106587159)) (.fork (leaf 52232641470535) (.fork (leaf 65427317907539) (leaf 52232641470487)))) (.fork (.fork (leaf 65426781003847) (leaf 47834326425623)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 122610110882003) (leaf 119311441748167))))))
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 9] (by decide)), ⟨(m.upC 41 1 [40, 33, 57] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.sepC 42 (by decide)), ⟨(m.upC 42 0 [43, 40, 46] (by decide)), (m.upC 42 0 [43, 40, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [43, 40, 58] (by decide)), (m.upC 42 0 [43, 40, 10] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), ⟨(m.upC 42 0 [40, 46, 58] (by decide)), (m.upC 42 0 [40, 46, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), ⟨(m.upC 42 1 [43, 40, 46] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩⟩
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRLLRRL m, linkRLLRRR m⟩
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRLLRL m, linkRLLRR m⟩
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRLLL m, linkRLLR m⟩
def trieRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804250415315) (leaf 119311441748119)) (.fork (leaf 122609976631495) (leaf 135804653068499))) (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 9076798002144061472918) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 53332287332377)))) (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048106303450790821912) (leaf 123709622509769))))))
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 40, 58] (by decide)), (m.upC 42 1 [43, 40, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 47, 35] (by decide)), (m.upC 43 0 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [41, 47, 35] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), ⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩⟩⟩
def trieRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 52233044189267) (.fork (leaf 51133398278219) (leaf 67626206978131))))))
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 59] (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.upC 44 0 [45, 46, 40] (by decide)), ⟨(m.upC 44 0 [45, 40, 36] (by decide)), (m.upC 44 0 [45, 40, 60] (by decide))⟩⟩⟩⟩⟩
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRLRLLL m, linkRLRLLR m⟩
def trieRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232909905995) (leaf 67626072694859)) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 53332555816989) (leaf 68725718605901)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (leaf 123709890928845)) (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 121510330736797))))))
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 44 0 [46, 40, 36] (by decide)), (m.upC 44 0 [40, 36, 60] (by decide))⟩, ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [44, 47, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [44, 61, 13] (by decide)), ⟨(m.upC 45 0 [47, 41, 61] (by decide)), (m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)), (m.upC 45 0 [47, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 61, 13] (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 37] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩
def trieRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 9298167940976811344028)) (.fork (leaf 9298154428528259072156) (.fork (leaf 1826911) (leaf 53332690034767)))) (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 69825364451407))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))))))
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 62] (by decide)), ⟨(m.upC 46 0 [47, 38, 62] (by decide)), (m.upC 46 0 [44, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩, ⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩⟩⟩⟩⟩
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRLRLRL m, linkRLRLRR m⟩
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRLRLL m, linkRLRLR m⟩
def trieRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (leaf 9371954918371161194702))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 70925010280481))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 123710025212113)) (.fork (leaf 123710025179345) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 98))))))
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩, ⟨⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 0 [46, 43, 15] (by decide)), ⟨(m.upC 47 0 [45, 43, 15] (by decide)), (m.upC 47 0 [43, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩⟩
def trieRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15772475619) (.fork (leaf 73148646198864834995962018) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 134705544192197))))))
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩, ⟨(m.upC 48 1 [50, 52] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 33] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩⟩⟩⟩
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRLRRLL m, linkRLRRLR m⟩
def trieRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 9076870068535266164902)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 57731273269289))))))
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 51 0 [50, 55, 35] (by decide)), ⟨(m.upC 51 0 [50, 55, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩⟩⟩
def trieRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 57731139051561) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 1925227) (leaf 61030211084387)) (.fork (leaf 59930565173323) (.fork (leaf 59930565173291) (leaf 61030076801067))))) (.fork (.fork (.fork (leaf 109412288176133265261412394) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 129207851638955)) (.fork (leaf 9224444023324234301610) (.fork (leaf 68727060930667) (leaf 62129722712141))))))
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)), (m.upC 51 0 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [55, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 48] (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 36] (by decide)), ⟨(m.upC 52 0 [53, 48, 20] (by decide)), (m.upC 52 0 [54, 48, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 52 0 [53, 54, 60, 36, 20] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 36] (by decide)), ⟨(m.upC 52 1 [54, 48, 20] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩, ⟨(m.lowC 52 1 [53, 54, 60, 36, 20] (by decide)), ⟨(m.upC 53 0 [52, 55, 61] (by decide)), (m.upC 53 0 [52, 55, 37] (by decide))⟩⟩⟩⟩⟩
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRLRRRL m, linkRLRRRR m⟩
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRLRRL m, linkRLRRR m⟩
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRLRL m, linkRLRR m⟩
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRLL m, linkRLR m⟩
def trieRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478797)) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))))
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)), (m.upC 53 0 [52, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [52, 61, 21] (by decide)), (m.upC 53 0 [55, 49, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)), (m.upC 53 0 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 0 [55, 61, 37] (by decide)), ⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [55, 52, 38] (by decide)), (m.upC 54 0 [55, 52, 22] (by decide))⟩, ⟨(m.upC 54 0 [55, 50, 62] (by decide)), ⟨(m.upC 54 0 [55, 50, 38] (by decide)), (m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩
def trieRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438324303))) (.fork (.fork (leaf 69826438324271) (leaf 61030076637231)) (.fork (leaf 69826438094895) (.fork (leaf 140203907735787) (leaf 132507192090831))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 131407411798191))))))
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [55, 38, 22] (by decide)), (m.upC 54 0 [52, 62, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)), (m.upC 54 0 [52, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.upC 54 1 [55, 52, 62] (by decide)), (m.upC 54 1 [55, 52, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.upC 54 1 [52, 62, 38] (by decide)), ⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [52, 38, 22] (by decide))⟩⟩⟩⟩⟩
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRRLLLL m, linkRRLLLR m⟩
def trieRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762366017710)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646))))) (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507191877809) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))))
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.upC 54 1 [50, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [50, 38, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩
def trieRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 112434528969722038816768052) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 9298276040563618513076))))) (.fork (.fork (.fork (leaf 9298262528114529304756) (leaf 2023543)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113038991888536552793096246) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))))
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 49, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)), ⟨(m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 50, 42] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [59, 42, 26] (by decide))⟩⟩⟩⟩⟩
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRRLLRL m, linkRRLLRR m⟩
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRRLLL m, linkRRLLR m⟩
def trieRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372058511608756486326) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 68727732002875) (.fork (leaf 114248139087094465260372026) (leaf 140204578791611)))) (.fork (.fork (leaf 9298289549712696230074) (leaf 2072701)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727731888189))))))
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.sepC 60 (by decide)), (m.upC 60 0 [61, 62, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 62, 44] (by decide)), (m.upC 60 0 [61, 62, 28] (by decide))⟩, ⟨(m.upC 60 0 [61, 52, 28] (by decide)), ⟨(m.lowC 60 0 [62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [62, 52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 1 [61, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.upC 61 0 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩
def trieRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889492573) (leaf 70926889361469)) (.fork (leaf 68727329235005) (leaf 68726792364093))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 9445872513899808129212)) (.fork (leaf 2089087) (.fork (leaf 69826438225983) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (leaf 140204310388959) (leaf 140204310388927)) (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))))))
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.upC 61 0 [63, 53, 45] (by decide)), (m.upC 61 0 [63, 45, 29] (by decide))⟩, ⟨(m.upC 61 0 [57, 45, 29] (by decide)), (m.upC 61 0 [53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [54, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [58, 54, 46] (by decide)), (m.upC 62 1 [58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), ⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRRLRLL m, linkRRLRLR m⟩
def trieRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889525345) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (leaf 3227907) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3318163))))))
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [62, 47, 31] (by decide)), ⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [55, 47, 31] (by decide))⟩, ⟨(m.bitC 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 2 (by decide)), (m.bitC 0 3 (by decide))⟩, ⟨(m.conC 3 (by decide)), ⟨(m.bitC 0 4 (by decide)), (m.conC 4 (by decide))⟩⟩⟩⟩⟩
def trieRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (leaf 3358983)) (.fork (leaf 3383707) (.fork (leaf 3178765) (leaf 3326221))))) (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3375377) (.fork (leaf 3408145) (leaf 3440913)))) (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3522833) (.fork (leaf 3178773) (leaf 3277077))))))
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.bitC 0 5 (by decide)), (m.conC 5 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.conC 9 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨(m.conC 11 (by decide)), (m.bitC 2 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), ⟨(m.bitC 5 0 (by decide)), (m.bitC 5 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 1 (by decide)), (m.bitC 6 2 (by decide))⟩, ⟨(m.bitC 7 0 (by decide)), ⟨(m.bitC 7 1 (by decide)), (m.bitC 7 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 3 (by decide)), (m.bitC 7 4 (by decide))⟩, ⟨(m.bitC 7 5 (by decide)), ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 3 (by decide))⟩⟩⟩⟩⟩
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRRLRRL m, linkRRLRRR m⟩
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRRLRL m, linkRRLRR m⟩
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRRLL m, linkRRLR m⟩
def trieRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293461) (leaf 3326229)) (.fork (leaf 3211543) (leaf 3277079))) (.fork (.fork (leaf 3326231) (leaf 3408153)) (.fork (leaf 3424537) (.fork (leaf 3473689) (leaf 3522841))))) (.fork (.fork (.fork (leaf 3244315) (leaf 3391773)) (.fork (leaf 3473693) (.fork (leaf 3490077) (leaf 3211553)))) (.fork (.fork (leaf 3178789) (leaf 3260709)) (.fork (leaf 3326245) (.fork (leaf 3211559) (leaf 3260711))))))
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨(m.bitC 9 4 (by decide)), (m.bitC 9 5 (by decide))⟩, ⟨(m.bitC 10 1 (by decide)), (m.bitC 10 3 (by decide))⟩⟩, ⟨⟨(m.bitC 10 5 (by decide)), (m.bitC 11 1 (by decide))⟩, ⟨(m.bitC 11 2 (by decide)), ⟨(m.bitC 11 3 (by decide)), (m.bitC 11 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 2 (by decide)), (m.bitC 13 1 (by decide))⟩, ⟨(m.bitC 13 3 (by decide)), ⟨(m.bitC 13 4 (by decide)), (m.bitC 15 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 (by decide)), (m.bitC 17 3 (by decide))⟩, ⟨(m.bitC 17 5 (by decide)), ⟨(m.bitC 18 1 (by decide)), (m.bitC 18 3 (by decide))⟩⟩⟩⟩⟩
def trieRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309863) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3506473))) (.fork (.fork (leaf 3522857) (leaf 3244331)) (.fork (leaf 3260715) (.fork (leaf 3309867) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (.fork (leaf 3522861) (leaf 3359023)))) (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (.fork (leaf 3162419) (leaf 3195187))))))
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.bitC 18 4 (by decide)), (m.bitC 19 2 (by decide))⟩, ⟨(m.bitC 19 3 (by decide)), (m.bitC 19 4 (by decide))⟩⟩, ⟨⟨(m.bitC 19 5 (by decide)), (m.bitC 20 2 (by decide))⟩, ⟨(m.bitC 20 3 (by decide)), ⟨(m.bitC 20 4 (by decide)), (m.bitC 21 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 2 (by decide)), (m.bitC 21 3 (by decide))⟩, ⟨(m.bitC 21 4 (by decide)), ⟨(m.bitC 21 5 (by decide)), (m.bitC 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 1 (by decide)), (m.bitC 22 3 (by decide))⟩, ⟨(m.bitC 22 5 (by decide)), ⟨(m.bitC 24 0 (by decide)), (m.bitC 24 1 (by decide))⟩⟩⟩⟩⟩
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRRRLLL m, linkRRRLLR m⟩
def trieRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227955) (leaf 3277107)) (.fork (leaf 3309875) (leaf 3326259))) (.fork (.fork (leaf 3178809) (leaf 3326265)) (.fork (leaf 3211583) (.fork (leaf 3244351) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497)))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3260741) (leaf 3293509))))))
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.bitC 24 2 (by decide)), (m.bitC 24 3 (by decide))⟩, ⟨(m.bitC 24 4 (by decide)), (m.bitC 24 5 (by decide))⟩⟩, ⟨⟨(m.bitC 27 0 (by decide)), (m.bitC 27 5 (by decide))⟩, ⟨(m.bitC 30 1 (by decide)), ⟨(m.bitC 30 2 (by decide)), (m.conC 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 0 (by decide)), (m.bitC 31 1 (by decide))⟩, ⟨(m.bitC 31 2 (by decide)), ⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.bitC 33 0 (by decide)), ⟨(m.bitC 33 3 (by decide)), (m.bitC 33 4 (by decide))⟩⟩⟩⟩⟩
def trieRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3211591)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (leaf 3424585) (leaf 3457353)) (.fork (leaf 3490121) (.fork (leaf 3539273) (leaf 3244363))))) (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391821) (.fork (leaf 3359055) (leaf 3457359)))) (.fork (.fork (leaf 3490127) (leaf 3539279)) (.fork (leaf 3162451) (.fork (leaf 3195219) (leaf 3227987))))))
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.bitC 33 5 (by decide)), (m.bitC 34 1 (by decide))⟩, ⟨(m.bitC 34 3 (by decide)), ⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 2 (by decide)), (m.bitC 35 3 (by decide))⟩, ⟨(m.bitC 35 4 (by decide)), ⟨(m.bitC 35 5 (by decide)), (m.bitC 36 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), ⟨(m.bitC 38 0 (by decide)), (m.bitC 38 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 4 (by decide)), (m.bitC 38 5 (by decide))⟩, ⟨(m.bitC 40 0 (by decide)), ⟨(m.bitC 40 1 (by decide)), (m.bitC 40 2 (by decide))⟩⟩⟩⟩⟩
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRRRLRL m, linkRRRLRR m⟩
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRRRLL m, linkRRRLR m⟩
def trieRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277139) (leaf 3293523)) (.fork (leaf 3342675) (leaf 3359063))) (.fork (.fork (leaf 3211609) (leaf 3342681)) (.fork (leaf 3244383) (.fork (leaf 3293535) (leaf 3318163))))) (.fork (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3473761)))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (.fork (leaf 3162467) (leaf 3195235))))))
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨(m.bitC 40 3 (by decide)), (m.bitC 40 4 (by decide))⟩, ⟨(m.bitC 40 5 (by decide)), (m.bitC 42 0 (by decide))⟩⟩, ⟨⟨(m.bitC 43 1 (by decide)), (m.bitC 43 5 (by decide))⟩, ⟨(m.bitC 46 2 (by decide)), ⟨(m.bitC 46 4 (by decide)), (m.conC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 5 (by decide)), (m.bitC 47 0 (by decide))⟩, ⟨(m.bitC 47 1 (by decide)), ⟨(m.bitC 47 2 (by decide)), (m.bitC 47 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 47 5 (by decide)), ⟨(m.bitC 48 0 (by decide)), (m.bitC 48 1 (by decide))⟩⟩⟩⟩⟩
def trieRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260771) (leaf 3309923)) (.fork (leaf 3342691) (leaf 3391845))) (.fork (.fork (leaf 3539301) (leaf 3211625)) (.fork (leaf 3391851) (.fork (leaf 3457387) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3309941) (.fork (leaf 3342709) (leaf 3211639))))))
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.bitC 48 3 (by decide)), (m.bitC 48 4 (by decide))⟩, ⟨(m.bitC 48 5 (by decide)), (m.bitC 49 1 (by decide))⟩⟩, ⟨⟨(m.bitC 49 5 (by decide)), (m.bitC 51 1 (by decide))⟩, ⟨(m.bitC 52 1 (by decide)), ⟨(m.bitC 52 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩, ⟨(m.bitC 55 2 (by decide)), ⟨(m.bitC 55 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 4 (by decide)), (m.bitC 55 5 (by decide))⟩, ⟨(m.bitC 57 4 (by decide)), ⟨(m.bitC 57 5 (by decide)), (m.bitC 58 1 (by decide))⟩⟩⟩⟩⟩
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRRRRLL m, linkRRRRLR m⟩
def trieRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3277175)) (.fork (leaf 3309943) (leaf 3342711))) (.fork (.fork (leaf 3449251) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3277179) (leaf 3309947))))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 1179664) (.fork (leaf 19) (leaf 147))))))
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)), (m.bitC 58 3 (by decide))⟩, ⟨(m.bitC 58 4 (by decide)), (m.bitC 58 5 (by decide))⟩⟩, ⟨⟨(m.conC 8 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 60 3 (by decide)), (m.bitC 60 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 61 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 61 5 (by decide)), ⟨(m.bitC 62 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 3 (by decide)), (m.bitC 62 5 (by decide))⟩, ⟨(m.filledC 7 (by decide)), ⟨(m.forcedC 8 0 (by decide)), (m.forcedC 8 1 (by decide))⟩⟩⟩⟩⟩
def trieRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1245208) (leaf 1277980)) (.fork (leaf 1294366) (.fork (leaf 35) (leaf 163)))) (.fork (.fork (leaf 1376296) (leaf 1409068)) (.fork (leaf 1425454) (.fork (leaf 1572928) (leaf 67))))) (.fork (.fork (.fork (leaf 195) (leaf 1638472)) (.fork (leaf 1671244) (.fork (leaf 1687630) (leaf 1835104)))) (.fork (.fork (leaf 1966192) (leaf 115)) (.fork (leaf 243) (.fork (leaf 2031736) (leaf 2080894))))))
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.filledC 11 (by decide)), (m.filledC 13 (by decide))⟩, ⟨(m.filledC 14 (by decide)), ⟨(m.forcedC 16 0 (by decide)), (m.forcedC 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 19 (by decide)), (m.filledC 21 (by decide))⟩, ⟨(m.filledC 22 (by decide)), ⟨(m.filledC 31 (by decide)), (m.forcedC 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.forcedC 32 1 (by decide)), (m.filledC 35 (by decide))⟩, ⟨(m.filledC 37 (by decide)), ⟨(m.filledC 38 (by decide)), (m.filledC 47 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 55 (by decide)), (m.forcedC 56 0 (by decide))⟩, ⟨(m.forcedC 56 1 (by decide)), ⟨(m.filledC 59 (by decide)), (m.filledC 62 (by decide))⟩⟩⟩⟩⟩
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRRRRRL m, linkRRRRRR m⟩
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRRRRL m, linkRRRRR m⟩
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRRRL m, linkRRRR m⟩
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRRL m, linkRRR m⟩
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRL m, linkRR m⟩
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem link {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkL m, linkR m⟩
end Cert000356
namespace Public000356
open Replay
def s0 := Cert000356.trie
theorem start {f : Nat → Bool} (c : Cert000356.Roots f) : Good f s0 := init c
def a0 : List Nat := [1879216128, 2953023489, 36243148803, 37316890628, 37316956165, 28589718409223, 81366276542472, 46182978195465, 81367350284298, 151736094461963, 81369497767948, 151738241945613, 151742536912910, 310099059052559, 327691245096976, 362875617185809, 433244361363474, 327692318838803, 362876690927636, 362878838411285, 433251877556246, 32987764985879, 156133067296792, 50581561643033, 85765933731866, 156134677909531, 85768081215516, 156141120360477, 314497105629214, 332089291673631, 367273663762464, 437642407940129, 332090902286370, 367275274375203, 437644018552868, 367277421858853, 437646166036518, 437650461003815, 32988838858792, 94561490014249, 164930234191914, 59377654796331, 94562026885164, 164930771062829, 94565248110638, 164938287255599, 314498179502128, 340886458568753, 376070830657586, 446439574835251, 340886995439668, 376071367528501, 446440111706166, 376074588753975, 446443332931640, 446447627898937, 14765690938, 15839432763, 49129623613, 50203365438, 50203430975, 134155721150529, 125358553862210, 134154646360131, 116558165348420, 257299949195333, 406867894505542, 406867893981255, 538810364104776, 398067505991753, 538809289838666, 538809289314379, 138553767727180, 125359090798669, 125359090274382, 261699070038095, 138553230331984, 138553229807697, 261700680650834, 120956748795987, 261698532642900, 420063108370517, 406868431442006, 406868430917719, 543208410681432, 420062570975321, 543210021294170, 402466089439323, 543207873286236, 543207872761949, 138554841600094, 134156257693791, 138554304204896, 138554303680609, 270496773804130, 129753915691107, 270495699538020, 420063644323941, 552006114447462, 411263256334439, 552005040181352, 552005039657065, 23356674154, 57720606829, 204533056311408, 195735889023089, 204531982045298, 204531980472435, 257308540178548, 186935499460725, 486042396954742, 477245229666423, 538818955087992, 477245228093561, 486041322688634, 486041321115772, 538817880821885, 468444840104062, 538817879249023, 208931102888064, 195736425959553, 261707661021314, 195736424386691, 208930565492868, 261709271634053, 208930563920006, 261707123626119, 191334082908296, 477245766602890, 543217001664651, 477245765030028, 490439906136205, 543218612277390, 490439904563343, 472843423551632, 543216462696593, 208932176760978, 204533592854675, 270504827916436, 208931639365781, 270504290521238, 27652165783, 28725907608, 62016098460, 63089840285, 63089905822, 239721723891874, 257313909936291, 230924556079268, 230924555030693, 239720648052902, 257312835145895, 257312834097320, 222119872073897, 538822175789226, 538822174740651, 503629212717228, 230925093015725, 230925091967150, 261713567125679, 244119232549040, 261711418593457, 226518455521458, 543222907769011, 525628573192372, 525628572143797, 543220759236790, 543220758188215, 244120844341432, 239722259910841, 239722258862266, 244120305373371, 552019000922300, 525629647065277, 525629646016702, 552017926131903, 552017925083328, 516824963059905, 449738115878857364645482690, 37193104162250714386627, 37193050081667495628996, 452156853015887142855577797, 452155967554119818597306566, 37488234020042450866375, 456992556348360264559431880, 37193158181254302863561, 29856974723799453842295496683983051, 19311171634843639299034763181101263, 2337507670653452672556410998993, 280497946748621297888268498, 19311052774464062020804686794395865, 4161693304923361499, 2337443590943608688558549078238, 25962603507745050016945417319616736, 4053719109960241380, 10348732820587529911058969600656109582661456115, 4485994296852648184, 4341995654323572985, 111946928378, 4341995670427078907, 3477187980321657088, 309521907741557948292206849, 4647736807289655556, 303501183947015, 333675923362456689726066952, 333675923362465485819089161, 31288920875034642354442, 31288920883830735376651, 336089347386791491111424268, 336094070185633119392731405, 336094070185633119123738894, 31584104809011551080719, 340930363831959589640016144, 32174472685761461555473, 353021097659567380011028754, 33650104151658132017427, 33650104160454225039636, 355439244482730615269167381, 355439244482743809408700694, 33945288085635040743703, 33945288098829180277016, 360268454363168795296862489, 360275538129065881878466842, 360275538129070279924977947, 34535655962384951218460, 34535655966782997729565, 5512533501747532064, 409067186688291, 391706724463766643239162148, 391706724463775439332184357, 33650536567599693697318, 33650680682787769553191, 33650680691583862575400, 394124871286929878497300777, 394124871286943072636834090, 33945864629958817812779, 398961164933265145106600236, 34536232497912905830701, 34536232493514588754222, 34536232497912635265327, 6089064631386116401, 479444521849139, 6377330196205408564, 514633189429557, 107651109174, 7295853388183507257, 7278050121679507770, 309520136673916904034275643, 111948501308, 4594096082678911293, 18986633266889553294897129575420227, 114094936388, 4594197247685005638, 170160738040838447601423226419181556041, 3152838635922002251, 2535602256193645825450096726351, 2525698735436568861288082116944, 22068380843292189857609920607949137, 108816016638470804534858067, 4486080067619557717, 222465965343991384744137046, 2466257062254388763790718275928, 2535609513438434760918873084250, 2525698735879290719057111355739, 4594091681683837276, 227304030166014491901694301, 2535602251470702789456286421346, 28337567996603548832100, 25962722369331634563297075774001510, 2297877871589778082501834740071, 29856974723800044084053859204632937, 2756521867099771242, 2080054402641839279612608376801642921267565, 309521760131525973593854320, 4017696910280003955, 309521907741522755330183540, 99064254838, 2612389085765177719, 111950074232, 102286004601, 2756521867100819834, 2228552016921391556843790799227, 2535602259292915018011263111548, 110876397949, 116242289022, 170161874014249504594538507279076757890, 113020539267, 86176993668, 99063206278, 115170382215, 25962752021863400093069937994633609, 4594197216543314315, 3496049064678757844438170734989, 114097164686, 304682367089928154927993231, 82418962833, 110873776531, 7007798955369697686, 309521317193497621741441431, 114094805400, 116243075481, 4288379048182891887775764713882, 86176731547, 2703815797897569098311773720988, 696951461847934145683128665702587133333917, 114094018974, 94766666143, 309521760131563365580149154, 298636409267707789789958564, 270832296512713954319896997, 2773168248785530329362929553830, 2703815797897605135904885707175, 3621230587740950952, 4341995668552257962, 104431456683, 261154985952724064328225197, 4990186322307715504, 7223795794145579441, 6953685382506090931, 114632462772, 3496097423040248503044232188341, 3842657764436470016581237346742, 4594201648686043575, 106579988920, 696962762638935159074661713173158262215097, 4341995668553306555, 1786018532904657977501067243884263977980350, 2535592586410186189923180581311, 4594096082683302337, 2535609512110035015813855416770, 7097695004579205571, 27099824919545168257478287314850246, 3297002176468226504, 473916632307183143742017993, 110335922634, 4341964877123031499, 696973395326858697871029024285763966341584, 598950139931196099836867516921279926243795, 2337514924208424412321736495572, 696973397761173723443703835238857208959451, 24340109787953505341417610990981598, 308307815698524033621234145, 3044752243523097058, 23466870864039798510051, 29856974740725743986883362989511140, 2466236504464184582818021249509, 2756521867371385318, 268412230975930273119015399, 4233764126655451624, 2060145019929821992367610532330, 3496097430124663032834954891755, 110337495532, 4845895190893957615, 110874825200, 891420808303109475073901335025, 2535592586410618522293267632626, 19392321024681940533988732948582899, 309521759915366393673683445, 7368016548224176631, 15091895591570186499703364974481913, 2535603468661150168653152326139, 831958574084548691962072535548, 1785982645046865806446095994108585336607231]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 227145614687387306973743512067653493360331035636564797402579513702055632124617549575255858452154845382376490548113327113815827169282617872483838695048100788516881195177203316465362312640699726301355595060890070034940435656988682406794329368747575824096959213574991068533285502175096829366449229409472942513689367655129178333377463989972727626326530568550889093446203992330333570046725388480167699089293227271575533326426681077834437525738002450498264465474364889765367819015229242700138290224472935202940901755526986066666316803899659698151525934820584713714320394446080325269372303568492351272878535728774025587578375671121411889563847072127291856569336393590821259595724484447835196135979703150936590385204020917917670920230861275984718440724934356871218199335377157440492576736340231149067071853374690759702810581098603143629706945725763220647547958398384646826141409105535885923801583063840957829565364518120079434359966066809028040288761606045093877851598857944018453638229000811037443814567756528172241115880408442042102065741173598036121786480125464927589359977272897500757840870551685725756015256960943877421337528665935481486562778075449951559475189072675332533183502566405920748655297891999311464768095984686889020619709645766875683157429507224267384764949866084280064606413625173685654361705197931148177221915127239545353900606322528183639670840927211500827057311407197312193390555395580688979967455934064606214290833266912319001800581811862541245715599599821041821627349180218366105475422103128797627464438486221641052751945725660275234635908143980572860093207538098537519536495489322684250894094403853562251968486495963898038362468082522267336736649083886775405605251070407157946233292680974840023958653996025729077430615662068340129381315198136132844645015121840835057111021290653893985809227806805174529954500759198564691752793149009893041636167421311596695766608636107838801846080565090435895342298329616764817278717903642647299031827273947455792927084021910396954699793107016512500530138085299480321844857999197334548632512873340162126607576015100461842227078714638767156345329741760975760239900657381814223484375468343150115285147952992805123045396981515080557423732276271126906180560332543479407954690906404599771501402879612651481820433944806505440965331902290490706392807609690975231883744038923853864763272606005161361579586482919606388027454146243983907186381976947718499992758450983923536653071311101562576056724022998788425202428620605557100195209192092409128976862998925527604502199223544324937428030483411090544061876040195580092528584298123412468591783967294719506344797794104013265227501854128651898991722735176041921243125390856263056520499518854398950515990149374704639684083731737555706077837990122243394443079795591168305878449539068603405645456898404354783288227756225570238774735949886473462257252672720074172909880255694393935862568267290143851549740261891343083749512413850203393983578462556824405893222569260679410939988287018976577700139155213648981949124652083155281702191391851227180697676224469337695394702959129235167410450639131187224771615714120946625528845704834499036821656327498233878082519858617734765501817936746487597116375718191731817848392087152120889381686257707483694375487344819325246522220309405201640526952286845485205138736231687312107677280107263893962961666576175781685867397784805176284463877254478668837681775806632524887798938184485818004460540009176017386087435909618106050937795088074773458575330256166985349757402811683170568754426470347522674505291945437283928105510419403625333124257569387009412678501730899315308120671829501832419142631430038121101300071440148164907562581858964792920227643455949473611840982834667634389982173631059943394468445302077841066004914138786789478323868858893376518831743966530282269954440391227959960147792387236619947089626516765687659410485129001359652306584555782240380368044342271371335005565155231426410967240241007883324017958838796294971452225344512107080892438256161384038486393475095369043012442646910495803746863977427681739779857871468258807026866586393428868247480943323633345265045371289870316467001148488936642267511934286762827588376539986729997760202391574042108448488431612756710550539111774764634376338638185424202635756972305708336619333682004542742756225385975925443426533883995419016429570)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1188492563824190901886307275266, 30992789678530975436453546179891720, 4486128445322891785, 4341929691677397514, 35569628158309206692365, 22068054025910383940408691954782734, 22068054025914073577486797781570063, 2357267557271555189308433830420, 20771663615272139929595682694828567, 113022112283, 1743231160946945009770731672093, 2060182496630230028278498071070, 27746785595135483089439, 114096050720, 2337514924208424269368581820961, 4169507793586349827613654258211, 2050276558464307756820955664934, 1733320387077744297390018794024, 29856974723799453842299890167157289, 2178967920740494672307977294378, 36454621705223176131115, 287752387290181791840145964, 114095854127, 128161191223882248307216952, 1012797310219742176976690935001835054076475, 4305955876416754236, 4305949273708499517, 1786017203676642385544270626092024005268032, 7367910982221435458, 4305958069798900291, 2864608259770290756, 2050276558464307756820955664965, 1733320387077744279796490441286, 165507709710553130562362028559650001482, 70125667467859048995623499, 309521317301597208548676172, 88324215373, 479170748154477227142257975611439544767057, 19148773691803441130778553508631125, 26611640604183784937482479762412118, 2535609512110035015813586784856, 160191365813174745799542774030102041177, 392913288523582315379692123, 7205886961638838876, 5530618277592175199, 2535592586410168171126624588384, 22068054018656829184883491256865377, 1355841817540776608745359685517108094177891, 108725441124, 3621230588012565094, 2060145021258005593267347264105, 297430878405763601687351914, 2198814860053232779369416168044, 28485123934798473892461, 4053730089503232622, 2535534550886718419098844238450, 24502408681281679704094071817966196, 24502408681281089408283712038572662, 24340129557516400283615394135413368, 3248479195432207288451746501242, 285334240503034159461438075, 2703815797897605127108792685181, 309521907597407567254327934, 29856826164950110498593756398719615, 128161191223952625642377858, 2228558066273720922737705194117, 261155133526670056931201670, 3044769835709141640, 2139382853850445055597409473163, 2540333691826279052, 2139382853850535149607305155215, 1010229197724338242540376625811, 3188933411691041428, 89934828190, 3317776026434244306932305498783, 598959445987807127482523191491029490733728, 696951461847953952723757231786984982450867, 1881894954818214509500135051956, 851772872695809532164621669048, 36159726036811086172892, 272040779574428810957787942, 128161191223776682304475944, 891420808303145517065596769072, 29517817271175069602610, 7224006926151062325, 3308021213146746178520289317715, 287752387182086604690232152, 18012938946958319003066255232275302, 309521022045592425206682472, 2535592586410618537685625901929, 287750321146750349220451178, 158197117666166523939796770622433203054, 3621265772384654192, 696951462983798605926077764982827076817783, 116241503110, 3793145001519830332493569201032, 4485994296852124576, 309513052259431098070602681, 3441145982179808191, 3451269787403957907001791383059595151972371602933218347942460724810735, 29517817253581541381105, 25962742190879372964757024256463859, 29517817271173727425525, 3179163011875464010203929187318, 6953579816503350263, 287752387290172995747124216, 285338963446048150155301881, 26611551471292030678585439192093691, 241807597758098552133915644, 4414031268329296893, 30992789678531565732257304057189374, 3675212198806721535]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 647106807962850498809370724443083651280328213828714152436659715068938772957874667575449857193649360702269270051825015286215001939173217235821109436657953890420725630900471599773411527587511117693237626067569549480800157964501903506156784622304120104559581401789204838102704474101623831448841865778662001243028994752769059974660348110955837895084856684547144059648005089779387234236567896793909781646205222789311464542744309811288623604042058857438985644111834468056555495011720958991121541025656263625954209459491633646843536095736035062943065022409116032992989466521875451744846931933268867983660534079537245171066668528789721643502800853283101600724428772433024079191318380560615249382204570455481033286132725057516601118423401943909917135868990304748092381327345571732072391501690274795400700217596767040942643633639164164867649132990106189985655821948004125110158984726941446659451688440022695336327663362269468726445956795959486832682663483643402985430801837023853629145013429553257728610355243864615187246801053469983738678242186290842902756681812533148125139855521635274362277473008089802313760469620894017815673350845852475474807177392241258186006055877395253878713231758810339276009913711988512812662788506884130425954938034962354920157584154969517811770086371379114294777861846339489491942762065225527051480451431782007414553296351880358021805994319422574949725864630062086900382796831440165275201512883997567118501828948684894864455584303844701108037050782213616827923653495990694891233519210999658991418763048223548279233010662322773049599682028806312516356197454496607241193650487560892672536436999977294257119776012713993606065680618517190651114466763367128466026976220522963687623599661455433028639002374565280571405329137547364390041857753538654113289931203641216570780546941002589840842974515408716905014975413595247553519607065928252955908298168840353569243896679203213830555007687394090124755596075535904934772803893696139594147010731773313799097414288707592633514874039362604646389549054306452619670039810063050835620798516419712794071901265477466391593842728789462231579147111803203091431927082119047900108074617557788565994590638602577147283182059724247665258421641931557646159491327308180742878934951975207706356798911599907239729082977039258170897473012149630166415554923310065672125546671012649991670053848449040732141103146261624982298393479196903695786430069952602740759941544242241719858480914954010827987230858130723013617397502786143406706371683986566394510474559321768418441904927551537733460500681181090589757632168961854588826383830540984619981225445731843009711781552698667386776617599730235246340276052941743536626472918492893455226429318097858884309489946605534448370265811685341173109528403894961451870593568250433159839772416730675852558093600949873631548406917742935895566396593187412609524833724900960491476920171229811541627054727433216534986594878749353312162172500870601396996817650304553481521701526958177732035156359391530596072031276455881915597074186479485133374285710515735786831363269946217945261172673817879242974421825784216512375459813911462055239811700534288682211022638852684522996455454131475753053267789824273824823054245120188167980830714707848319729663994122825123553980662426599520432431878459543712555657085534487549515551026815756662080094)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [20771574467875787367040189879063558, 5709682277768952587823653213133422192895464458, 891386953952941700962467517452, 115169596429, 1257898213794832045047928198159, 29517529023205389669392, 2357318339682664956559164118033, 696951461847953957559460510245501681275922, 696951461847934145683128665702586596463635, 696950798207541436638927841594730799698967, 2060145019929713888383021814808, 268409573888082166668006426, 268409573888082134455522331, 268405146561409287078220828, 33650194223650679428125, 7205957338974000158, 116241765407, 2535609505025620477233750610978, 1881894954818178465303507702819, 268409131436453571840021542, 51427927425562708184138840572496575089898429123461692406043687, 156864157726813114307165554491806585897, 229719520333741153487623210, 193450860229511532757586987, 22581282932143291798574, 3477187980321133615, 1633427147808094404879152092446149558277173, 18824334337289323978514790136091704, 3080776642226951226, 158193547942260778431682703078627349566, 2357271185082049720121323361344, 15416433932924067207234250722186307, 15416433951058102075406277210477638, 108816016638576370537600071, 2060180081139792085641148503114, 15416433941386695608565637900080204, 2535573241531217159194674205774, 33208120994192310047823, 2576369085915010128, 115167761489, 99061634130, 261151591571659518334735443, 2198841459521164076894220915796, 2327595686087580934484217238613, 116242486358, 2198832996892816784291371783255, 1049894052832678383850199585881, 2703786782349516568134345299036, 2139379228401367999610865587294, 904003442656523706193989942913013477510378435610350694, 4486009690284397672, 598959445987807122646819913032512791909481, 200723731917083700275662426207553098858, 36749967911686670423150, 22068054018656828968695315980227696, 4053716906636219505, 4053719109958669427, 1383056430390602602891193585965182824682616, 4305942676640339066, 3188794843963331709, 3188794843964118144, 3188689286015227011, 3188689286016013444, 3188794843964314759, 267204781075824979655693450, 309519841453954130643522699, 309520136673969680592409740, 287759176700890805498811533, 309520136673969689182344334, 2337443589319682461010925982865, 309517775130387494726538386, 309517775202462693835412627, 268414002115584923433702548, 309517479982482315373712533, 4017683683385218199, 4017421994785969305, 4017487970315474076, 4017542958513329309, 4017487965483635872, 4017683678553380002, 269622632751087438440928420, 4017688111767098533, 4017696907860120742, 4017683691438281896, 4017683691440444586, 4017683683386791084, 4017683691439854766, 3981393197230068913, 267204781075824985024402612, 3981650488321250486, 3981650482950968504, 3981615316028757177, 3981628510168290490, 3927616095328933052, 3765255599487980735, 3765255604858655938, 3765255599489815749, 3765220415115891912, 3765176433577039051, 2540322680331572429, 2540335874471105743, 2540335874472023249, 3765220415654728916, 3765180832697291991, 2540322680331965657, 2535528504486444576722788488412, 251482546378110312668206301, 251482546053851139497530590, 251482546378114711788459231, 213996547099471265573410020, 213989463225483389888402665, 213996547099471266647151854, 3188649703059756273, 2540322671741637875, 2540322680332489973, 3188689286016144632, 3188689285478356219, 3188794843964249342, 3188649703060542721, 3188645303939503364, 2540197327416071431, 2540126954376926472, 2540322671742031114, 3188911412866323723, 3873427740104070413, 3873498141329134862, 3873427768289989903, 3909597298772940049, 3909597298772153619, 33650680676173249549588, 31288920868433005679893, 31288920868433005810966, 33650680676173249680663, 287757110233195782534010136, 251482546378114710714717465, 251480184870609704674923802, 268409573888073368427500827, 268409573888082164520523036, 212794558642941571084326173, 172896759824452483052770592, 170478908149190029101012259, 170478908149119656061867302, 165642614574912356529771817, 3765455743086892330, 3657228582597825836, 34536232491282277504302, 34536232491298115261743, 4233830088764167472, 4233830088764233009, 3657356142858081586, 3981628525200676147, 213996547099471266647938360, 213996546775207694356223293, 165642614574912352234804544, 20218946646043525682500, 165642614574841983490626887, 3765398552374154568, 2468269474676479306, 2468265076629968204, 2468130936211641677, 3188858635233531214, 2468265085220689232, 2468265072335000914, 2468265085219902803, 2468130931916412246, 3332991415495693655, 2468265085220164953, 3765323785583465818, 3765319387536954715, 2468130936211379550, 2468269483267200352, 3585298547746280801, 285332469507516692287591778, 252679812396165522761749863, 252682173903670529877120364, 252682173579406957584356721, 309513052259448690256647538, 309512757039468324679849331, 285334240503047353600972148, 285334240503047360043423093, 309520136601859309996348790, 280502669871783687829591415, 2297856100298168977932056794491, 280502669871783671723464060, 280502669871779273676952957, 280501489100014571170829694, 309521317193497621741442431, 280502669691635288582133120, 309521317409705596817249665, 309521317409705588227315074, 297431763849446150641554819, 309513052187373504032675204, 229723652944902799149241733, 309519841453954130643522950, 261155133526670053709976967, 261155133526670053709976968, 261155133526665655663465865, 309521022045592442388616586, 280497946928765282983089547, 3549128996864398733, 3765442533914973582, 3837500125805417871, 3837500110504465809, 4125765703509087634, 19311052763582547845423691402057109, 4125730486656177559, 4125730501957129624, 287757110125100595384096153, 287757110233186986440988058, 287757110233195797566395803, 2139420336158699309939746149790, 3441161349840704928, 3441152553747682722, 3440890865148433829, 3441027209422640551, 3441027209422116266, 3441161345008866732, 3441161366483703214, 3441027204590278065, 230932283580475674310710708, 4017630921591035317, 3441152553748207031, 3441161349841229241, 3441156982128514490, 4017630922664777147, 3369068566599308733, 223678138330812397652841920, 3441145973321438658, 31584104806807960851907, 3333052996200437188, 4161728521776141765, 33945288083427156268486, 33945288083427156071879, 3008701431572338121, 3008767426697631178, 3333031005431010763, 3441126193117992396, 4305817321573127629, 3080829420392879566, 4305861302038238671, 4305808519037654480, 34535655960177066612177, 3369068591563806162, 4233759720019006931, 3369068591563871700, 3080767821703419350, 4305861303111980503, 4305817315130676696, 4233759695054443993, 4233794912980964826, 34535655960177066546651, 4233794912981030364, 265991427100947726281348573, 265987294922175630145361374, 227301668694507496554763743, 265991427100947728428832224, 265991426992848141084923361, 32174472683557871326690, 2535603463643185279893458916837, 288967805480879478575437289, 288967807336393311377659372, 37045277948697001235949, 19311171634843639299014938144970223, 18986633266889552087789476283422193, 265991427100934532141815282, 287752387290181798282597875, 287755044089764339914315252, 36159726133572135720437, 4305942654892840439, 288967807336393320504464890, 288967215185069119869785598, 290177471098055007870096895]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6047716138277965151100693599231014974320994436845533422363903383868965299913405997454735643193930686429968398666463762674168569380744432728939500561847562471914481278566365474235749850970770097545591701840560319424235643107322472404226535911300017052936558821473247592600860532204125321044134090176788796530481251492134205565708664436339217123253604696484857477595568224660700840730933332981260025226511961764928578865107104542986427885045616068555748982993958773305397675604020416568796686249029047973433410149282494258853812662446444404732918485894332337288780788801395685001286216218996935827229726831946982564775004904913914529472572182620344597401042287326717745190735427882151442425863126721931999492510131206927082715189109517396177062790208824525600363273798276866673086202804041303924815668583512560705944199239379969774206022568962774550143323467187588373084303683089565829256508365762524324927246437592046753549004444079700089894673316932948830756611886343780587963944293653569543215825228227993193560249011702410112490649767154690382782682901884415051778878373270495796973352092821486076908620654898773941925558551119883006251066587553009234874675603514424295223390773165010617891039930259117458724192944987699692467850967823765896289137648811067406559717930525821048373962972804455988442298394381240767745659131486251440566491785790715669970503156813686878104326026492386408368652057317610214982605397778568083216066118675392338555083214520060186993402400340534180854077423388770533089917130829554241731938297261316948043368736778389511702868325438522019670268968598930028946164636450624452960478646945075137894396591183661322340341593750598210909100576411206333446344749694835053413845273361486466309026136310644393930782859138166349372629555611951862673662230258438062498753037850858367150975656281269175980195918582317342995593344516614980136231803071621287228076532426774057999997344745258958159891093574658691692606522651060989473402047519204004402892939888500308927267910625874881287047797246685710899111478407142610913361256899001138460139774240144718837426862636778572791008695162690110233778007870198170229838350636015890117171164515488750073550401161780786627792098275233008349314227857987110269223775600262686781779850855135844153979678931115124473133325007493376893087114445812777173637573369425355017529558713032885397113447710162317709465325403452557615984037393020678063921795513716270260197883569107528518882526176030974470249671005316336792747406429153338430316006731492072984064690771093279821442713020576301521990580120431292982437758719844129386888463628541507976594327285539895353872973944261181189451402965114893726698898773037014603803962688121254594069234933745871032159178838483309842258660782474734878588382076909956689122373556310831926164857990938983367952515730619560201191235259404400290094599470477504736072133917060203150545636738944220409204076747801972902227680809863060471322872391060420925797493712895579768930891293700981007326745836580367110098219541534094021587343408873190199308385328591437038359859700036486613458795705316825402732515852620549557630979668498782294622350599717503932520987207926688726168371767576967290155391338341622147638808738738653071688903661592195992116060035857555323035999293127727668057757689873169315896148646512441956568604453110783121276791826401995951368804339942437427786597900576300747531581854447165988422085842341145773057060192766839005127454982269007698622866995263207468342317438583769079533293222850226084791464480425964113312217291077991957987123909059685148337982741330287067146646273014848980113856664361104115276804389393488111748050856261448512682936699251785251272805957306011834578648767827241535961779057820084559566198028971801106539011045657062743148394383845867755552035637128336025046275915371329159716701170191486388879024840254294436)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [288967807336362525052081665, 33945864614548204918274, 36454910071947090957827, 288967807336393320505513478, 170478907158327738040358410, 213996547099466867526899215, 2576349270274217489, 170478021714612199981880853, 33650104145052201031190, 252682173903670529875285531, 3765220415652763166, 3765255604856690209, 3765255604858721828, 3765255600026818086, 3765255600026687017, 3765255604858525227, 3765220414042150446, 3765220415117727281, 3765180832699127348, 3765446930887611957, 3765220415654598200, 3765180831623550523, 4305900887143355964, 2540335874471499326, 2540335861586204224, 2540322667446670914, 2792559461285107267, 3765398553447896644, 3981522957050451525, 3981509762910918214, 2540335865881171528, 2540335865881564746, 3080825021809432139, 2540197323121104462, 2540197327416464977, 262368487501494530526189140, 3909388385120425559, 3909592894283191897, 3909592900725642843, 3909388385118852702, 3909557720916956767, 3909584109196023392, 3927616088885696098, 3909597292329703012, 3909597292328130150, 3909597298770581096, 3909597285885679210, 3909335602118268524, 3909452167799117421, 309517775202445088764466798, 309517775202462680950511215, 2198842669479839115695202506353, 2535567196311643032727208334963, 285338963446048150155302516, 2337507670652281461755787875959, 265994379336696616186156664, 285338963446061359327221369, 285338963446061344294835834, 3188794838595409533, 3188689284404614784, 3188794839131494019, 3188794837520881286, 3188794839132280457, 3188794839132411531, 3188689285479143054, 3188794838594623121, 3188649701986014868, 3188863033280042645, 3333052988147373718, 4305861304722593431, 4305718350762677914, 2576230518723450525, 2576230523018876576, 4305687555310294691, 4305718350763726500, 4305949248205559462, 2576230523018417833, 3873533321407829674, 3585162192466745004, 4305887683875903149, 4017657307724191406, 4305931680447141551, 4017657322756576944, 4305887698908288689, 4233830072389605043, 3873533306106812085, 4017487970317047480, 3909592894281619130, 3909592900724070076, 3909592887839168190, 3981650488319678144, 2576160149979272899, 2576364672027399877, 2576355875934377671, 2576355867344443081, 2576364663437465291, 2576364659142039245, 2576364672027924175, 2576355875934901969, 4305900878015436498, 2576364672026941140, 2576355875933918934, 2576355867343984344, 2576364663437006554, 3657360541441529563, 4305830509270210268, 2792537441256216286, 3369033407191258847, 3369033407191193312, 2468269470381512418, 2468269474676741860, 2468269483266676454, 2468269483266414312, 4161763697559541481, 3873427768289793770, 3873533321407633131, 3296967015986370284, 285338963337961759098410733, 285337192450530682981455598, 3332927624226019057, 2468060563172234995, 3351084974279497461, 3351084959247111927, 3260969004756637432, 280497946928769681029601017, 2972668235969992443, 3260968980865881853, 222468326815498380091070206, 280496766157000580476966655, 280497946928769688545793792, 261158675986180504375531265, 4125695326173796098, 4125695326173927171, 4125660133211772676, 4125660109321017094, 4125660133211903751, 3909388378676401930, 10348732820587529564378934954904857738301675276, 3332927624225494799, 3332995816763430672, 3333066177724290834, 3333061779677779732, 3332995813542205205, 3332927617783043864, 3333061779676469018, 3333061758201632540, 3333061779676993310, 3333066177722980128, 3333066177723504418, 3441152570390681380, 4305718341635872551, 4450029255668799272, 4161798899111499561, 4161763682258523947, 4305900893047822124, 4305931679373399853, 4305878887782881070, 3333066156248143664, 3296966987800647474, 2720501866173306675, 2720471051125135157, 3873498141328938806, 3260933820384024375, 3837464945726592824, 3260933792198301498, 3837394544501724988, 2684437855522789182, 3837394572687447871, 4413996075367274304, 3296967015986566977, 4449958886924621635, 4450029270969620292, 229721881805248148834555717, 3441091004450412358, 4017551756753835847, 2792563859868555080, 4414031259739363145, 3369033377931728715, 4450064440040888141, 4450064455341709134, 4450082049675433807, 4450064463931643728, 3837394572687578961, 3981522959197935442, 4522130846546597715, 4305958048057792341, 4305958044298581847, 4305958044297533272, 4305958048056678234, 4305958035170727771, 4305949248204511069, 4305949239077705567, 4305949251963656032, 170160332353003264921788521560532096866, 267204781129868180554422117, 27599661940941261674344, 309521317193497621741442921, 2129479333536198064200500385643, 309521022045590243365361516, 2535598630449168546102873429870, 309521021739275082776975216, 261154985952713065987053425, 309519841453954130643523442, 27099666324174928581141856231298932, 298636409267707788443719541, 170161143510746600582706759779553908600, 3441145973322028922, 2297877871588534939454990980988, 309519841453954130643523453, 2576349265979250559, 1012797309814014722886495802526472260753283, 309519250959996385597593476, 2129479333536161973813113526150, 1584732519971495642368890640266, 1743213024107757189641030604685, 1584732519970919102451750016913, 2060125674164814610383950583700, 2535586541190215636731166201751, 2535586541189314916798713567131, 1584732506689155260997972793248, 36454621703019585902497, 154208135832402282897925299711596828581, 2060145019929479448283585189799, 2535586532924921295438964266923, 1584732519971495642368890640303, 20771663574154642537202271495591856, 259946060133111628267722674, 35272192424519149655987, 2060145019929479470275428358070, 2178967919116874929226134722488, 2178967919116874929226134722490, 1285060425791654276190630001054000297023422, 2486288266937505728, 2486288271232473026, 19148773691793552450962736565065668, 2357267557270960434848109696967, 158861894388802469915731108244277696459, 2535569614162417430107802310606, 20515247543100524500945, 20515247543100524763092, 32617771131810303317974, 2327595686087418666326952384472, 20219379079582642345945, 2179035627817570697265577662428, 2486288271232735198, 3351084959246587872, 2060145019929407491846227630051, 309513052187373504032675812, 18824334337289323978501562706434022, 15416433932923329067022198164461544, 2486288279822669802, 2535528504486444453571043727341, 309512757039468324679849966, 268409131166191384372647920, 158197117666166523644126379690274592754, 20771524945420801474918799690176503, 2535586541190792097475954219002, 2535528504486444453571043727357, 2535534550886718399298504235007]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8849011616627983262741335934816750329442168016511704032248118100619782840356894946170731102827959007435944173911897125839257728072199147346270684290041022016828086073515379671207853322973614010176483038574761779621671798549918052977604331879583654280865005631749060173951079343535257927969248689131223568295905357837881160589075031978662059516802396535520526968121026261341859012493885273389051769857209250698948632930681987124293447077612297465455324504454761962063619935425557703830024547626516567883168922061108759259138842266924527682275304988350995095803484335078564356187924190413234270055377754389277063263081966659880418592888010961607633527376137656280219274683672749720004511235409360630526668705462567279314677676243037149168427643111010207240564436813340725639498572972890161431264552565210698593042382964670267769683199315313462941004349050478771916148955431819958059252450298527829085501242685410215549519301139506556222445731929168075610076637706894624348829652336573337016480136859938414667796111088128048247975180734420193510859896336388141002457581870662209453255226957556960407674241244645771536650714626053570758587455257158388399761007574879324699145325681745322037981764198032633091725826138107160764825309929132637928304707219823632460604059482494348197135138590006988647127376959581224802567507111726966338265315025943603448111963996692853969829821503025410091724636698315802909987401323659880851992817786682523087170584356502071674873891840722774913751082061594706776908464044143805341778512144162908771897654954561946542149246562420803939568809032000399715129087431574432796312997684740084826880737672714336451374633729205743126547911049264018327949507886314869482002806243483024865538388211761408579097375047512613359026622585647360656523106633500154863982751554604674854453507205597483250497735664852700055086939515500299638509540516750502584509953445351834198327452760163854401239330944949528184159062254504069709356317933681468239674608535984052170801878161026629774648835822624547821197296900248730405750505929885178110413988700457438939732934038462992081048093578568337197180177582160641925745815960222288755188216547569321821560688154259837469057025392669959887522475914147022022579811779827597503944867341386395905406933019515983787313496013481123639718824197569890347712583384157897360158831300775651553447074121081520478033207018703709461726831344258101245696797087327560899490836239895582293356341259655071978801703887995301973345363997434581698144326450154771920161872925498041271902897957219991787161733919193479974001698254512210785513264632593397985579950172595500056111909281234309529223090903677155838811352249880480815770909216243973162482525158884931132369623480613743890420707681806673044066201410227687456225585188707330680739487957906887878003103243321252424924756331950894661536788996506308490083284460013200536824804489326559108008394706254945972499445220812315900795062924151762465086309717413126933973347807635168431974021405449399028968505911435530545569899544946847722953775790743729137644772260137958643854889815518519834277890408622289501378859341334517778231030695999284714866316136065096199178883301968072378152073065300604722765776734633533292351130058590983780992679217295910488148224478618201086922699975976057162246800138076029775280011418141514704800328875187217840460482665854888806313996612658346046186968586415613259406248767323151878003367162720610458464298560893477682434303687505179805016741273448689129383804560805743837250516062934952433011606432097572674178163052060971731906089268728278465404237698299376978862249366846714533180361091114702196887614856165947490367902728294216702421648588613838318964967621906013166166396616312802668935278087626739673743016168971873124076907837177501819943323865936224442124620)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1881894954818052311711613327364, 280497946928769688545794056, 3441145951846078473, 15416433941386695518467224320645131, 15416433932923329121258907739396109, 156864157726813112388487960632583133199, 2139382853850445062220785915920, 309521317409705596817250321, 4305942654895003667, 309519841453954130643523604, 20515247543096229533719, 18012938946956989720468281979475993, 4305942651135793179, 2198841459521073872927258318877, 2198807602513638018746705385504, 2486288279823194147, 309517775130387494726539300, 309521022045592442388617253, 3351084974278973479, 4305942651134744617, 51427804813941701708903501509059122882566402822339047266916396, 33650194217044748310573, 2198832995563516174118632691760, 2139379227072769823420271302707, 3351084974280284216, 32025709650891715680314, 3927616088884123708, 1187047138631998389944036878533286798760000, 4305942642007939138, 4413855324722468935, 3927616095328147529, 7079786172072466507, 10304315859991553287773079585626189, 27098388731365070240011506680109135, 280497504206911915490023507, 280497504206911912000362581, 2337458098938941770038559119446, 2198811229290952912372897814615, 2535586541191152526205646280792, 696962762638935159077171010884909080254553, 1822466577015964885731460782170, 1792730627154911913339083561051, 30992789678531565443993942556645470, 2540324866469927008, 2357289320592044822922542422114, 1881862309983387356484598241380, 33945288083427961575527, 154209109150353389096905698611574347880, 22068054025910384210657657361930345, 309517479982376745077545066, 2179001770810855685107219306603, 265991427100934531873380461, 2703791618643090845805306058864, 2991065041759606170366186559602, 2703767439536114468502194362485, 1862055269059817578851958921334, 2535596212596916686551268464759, 2198841456863986147951077234808, 111947454586, 34536412626486311721083, 696973397760896416411537729026142847670401, 25962752096817538850997489246410883, 2357289321182340631077122414724, 2357289320592044820718416763013, 2198832995563516145540457240710, 2357289321182340650868333090951, 18824235331093906826225240108177545, 696973397761134109360380379437451138308235, 2297868198706238467936451565708, 1822441188097761215870334146704, 2436495720376259437047006337169, 2357267556681097170188370385045, 2436534411020596069551852689558, 4413890509095082150, 2337458098200297247216780974248, 2337458098200405333608374868138, 314498179438777, 2337458098200297176846962661562, 2337458098200405267637139806395, 2540324870765287613, 2337514919485481325738042202302, 3441145956678441152, 4413890509095213250, 2337458098200963779961631414467, 20810179328288281204933, 5709682289067471820298855831950676913814018273, 14898182845067905609940721431034654736486176995, 114095003876, 766334009378279754427088906870863753352285277342013719, 19392301285347209028879287346010395, 113021065500, 22068053984805873055843173353658654, 18824334375979673149183695580829985, 3441145956677916963, 2357306247030339843921498020132, 261155133526670052904671529, 17526101666330588254428186716936491, 28639554696389014273202082770327855, 5962963841819744561, 2297877872327701882032567359794, 7007623012031797555, 7007728578034538804, 24015403003334267585545079154284853, 17850620224824718259678655260956984, 20771623987895505515366604655728955, 5709518951538156823177107816446278963386652988, 22068054023492532535399601993423165, 2297877872622849782814410545470, 2139382856949714259147785771327, 7277944555676768576, 24340129557516400283615395477592385, 24340129594993986135388837072214339, 40731654022604570401093, 24340129557516990669504344874162502, 2297868198411090562763542763847, 2535528504486444589931961522506, 20771346653048008691517574263740751, 32912919032591608125776, 269623075544934613800327505, 20771346662726499518734839623588179, 20771346653048008691517561378838868, 1644317512615320743583565658705881712433493, 24015403061363887644788582022125910, 2535528504486444576722789013849, 80808024410, 2703791618643090845806916671835, 116242422108, 2535581697221642876505220913502, 2535528504486444453572654340447, 2931564124719173209076097358179, 170160332352887205681922275724937697637, 2357289320591918653958152722791, 2535528504486444453568359176554, 7241986135992965486, 2060145019929461539443560683888, 20810413596819610671473, 2060145019929407421477483452795, 22068053984805873055860766882011518, 107653273983, 1049894054456190038320753121665, 2297868198706238496524829202818, 17850382506483415234337193145571715, 2297839181239922582728557205893, 21105489440016006846854, 20771346653048008259132414195669383, 1056670809394777008848722898525227223313122555890964884, 236971304111765484544891290, 2060145019929479483467957279133, 15254204366655058570971726821988766, 26611551472500956498200064340236703, 24015403004543931401038843735185824, 2179031998088632898356312414626, 17850679677379855859502168232827299, 21105489440016006322596, 17850382506481349090705630550563240, 3496039392091609289092491385257, 32617771131804933036458, 32174977073492469225899, 2540324879355222444, 21105561497601454315949, 18986633266889552087657533812775342, 2535528504486444453568359176625, 2129486587091187761173358188978, 17444754154092892712842677080299955, 1203383350700462413157406403466695136778676, 22717170371062339221214503979194805, 16876708003261853747156888519711159, 2357250630833746343725854824888, 4449888520324815289, 285330698061379751861819834, 2178967919116856675133553121723, 227302258719877551475923388, 2535586541190792097476491221437, 259948273562194914059491774, 287751944387946915481131455, 1584727675708891803698334276032, 2535528502123531785898845739457, 2535528502124648722587972803010, 2535528502124540636197451995587, 2535528502124540636197452913092, 251480184870398572672588229, 251480183104978719965977030, 309512756606876439245232583, 2535564769898696760301770906056, 2179035627817570765439863593417, 2426642974946274108458885454282, 1743213024402905162994130786763, 18824235325049277457843757078813132, 2060145019928254499972876605901, 2179036835857532221208899623374, 19310735832789749020599324666763727, 29857776927081897656411192357820880, 24502408643804979296040567402174929, 158861569860352551224172192801498601938, 123631997280780198857489844831465183699, 58492522968075833391388913038505777620, 199392962378917774033081601862299687381, 691518244281343083802676734935060527978966, 1393950784098721268151736959349538272582103, 86239034614555877761875279586408583403406672271832, 110351893526835352873932991820786827777472467507673, 2060145019927750066026674919900, 7350072527049857506, 7350107715717437926, 4278461027105210126285281565159, 4090238520214475998272321460715, 4090296556919147956341553437164, 4129908222390964493297386658285, 4129915476241102157041575991790, 4209143638755366494635119942127, 115168156144, 115169794545, 7007834144037280242, 7079680606069725683, 7079856549407627764, 7079891738075208181, 7151738200107653622, 7151843766110394871, 7151914143445555704, 107652291065, 107652422138, 107652225531, 107653339644, 108727015933, 108727081470, 108727212543]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 315970841429301521321214581300421338445713672695156128734399055779394692102510914888001318792702697167367277180514759548941539774273627722170391440810103808702689701275105237581967713206412827029597823358946550209055720935028787648899643911017437760781035589494832184840559606981985728933016030082620236157654958104737695177814969260345233706006063529102284420179148448781490778987448520196720509236875534470183450473396745335270332678874707902387943805027510422620821936182680521675499586903217993867074553378111920290075304068995077556423166924799116527083404264887244156289207087991797195692730347901771234959584373225985527837557412372726828422199968727001144041465692562379175444693929800122491715591834578124793391047981642470541154897489488578414322510731740576960912256811499893502794287368569877834044058645246793897226732534304819276214612627260973730548922778371052312089222220148730593842463275891314646315545171080364542653272153488705187722686777412032949125128989445645007647164599654954886841122085898315311690048036972016285024054440240524503037767078305720847941741333268432584047425799941632139470034878573537634359623482497790751337110874874059681412964477747866777799186186985221808655985382536382733393605332597779083127588311490137954959435482469168519393306746306969632245661493053290622833390326970675101653092768105573913811274558390997367034172896751000834664767118402591942030963274941310947697819032627338299041035731001842330453614299970210115779557271851336872644274069857349236279640946121273198423107172624215312722067781232490948436976484960444407240201444384925205114638402934978264545760412700631110372912084213582901176773170403697236656710790818377377060650696248595710784499778459752276035603513373480435777282984460442215939208581405146599762861501271158121315312279464967830435450842100946748074599905235289366237591048386560140411484802605631393275658135577531595820393960285247634537240952573009562007886545259712240294705874431874288461104003963167889545128922113248002335041610160425373444706827061722343068040712059258194823403025936501208900755699427475510293955906542893730317320843348089424970958514856324266736053416368950340996979684995923505406048922493254199488203942285330942716799839826567368371483660658851773216641087605738456207138624877334761265705162262198722875260865577652726820202516078421791350372890339435438744006119927577774510741728006197704026614042659203520994832842785971975721186888956516788942479116760917303656017070091810917971994526304003313057277383957044730761946897717674971738118165984316656872948521355711180963829060770423262207077272562666657583611212796394218620028741228597265797462234761691987232904706865223434220100359990212783052803011019210700485185212135637151696785551267581826539772478195354975490536156557689856585261085985546849572520347432958950160220052205234394035027491180738973021864176106505052642753041618522459631648524354427995765793482280775251270021986293582698027292101355746853744461478660170024059600782203901063263640584231655541841380663701933252258640068820506919614471963601511865131320011748821429643414817646764023914758140143887454034922823840003899126811010993232064622770492420506894333098321855425589461679519083527830510015537818596888734433715946295752949504958955375847989548177273446516673333856376874712922160043026473248381539574450912230165442807895032475533755189657703249304426731764814490676030604999943604520899857415256317713078175376386533025419008044071305251891908681034406705600152218119525055434613043671514729708832866214738204910992744484325011451854008717522091014232461806851984440642854379117613659528026744625496404292427057374867200399990474262704466913687244114996032525949112183996996250889613175293335347546952848131752767112383865416462102790197196246600126205)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [108727867904, 7296029331521411585, 109799250434, 109799709187, 109799184900, 109798922757, 2991016680151975009524141038087, 7140190646851837074968698211768840, 18824235244051099969711012697086473, 1295952119826757639775134222402884578712078, 2297874244812192959687752423951, 1295952119826757567239289879605556234033680, 1285051120221969664477587237565871904692755, 2109701312734860569394761439765, 3927616082441673250, 2540324879355746857, 2337496788549017624362499709485, 1295952119826757639775134222442467535755824, 70457359891139639448346089948029590068, 261151591535604311830305333, 2297829508062496411751715969590, 2297880289441291199971204536899, 1301395309280882401827870509148371052272199, 154208379320358784378758921167451724363, 158861569632587293684790358793183828556, 158861894270001339658797598391557954128, 3654495717120137964280116157010, 2060145019929479553840996424277, 10661041265323429516012471510356575942741334615, 20367673724659588143704, 2060145019929479553849586358876, 3852597563151999305749639699038, 20771346662726499518734852510063200, 20771346653048008691517574265313889, 29856974723800044624501207652080227, 29856974723799896564089489206975076, 59179190848616466258534, 2535603467037836549418752875112, 158196955773362262446265723588250442349, 3496097430124663024038861871727, 2576349278864153201, 1188566314940663853926347119219, 4305942654893890165, 2540324879354829431, 116985045767778514696300767818556545661, 158195819156138953943857201824783932033, 2337507670653398358862497847939, 60211920257775645399685, 59621912717379268745863, 218004507406300869633558533587140614795, 155535091881359046060206884837035285134, 297423793991242599276714639, 1049881967854739288435642735249, 696973397761134109364069890414766325111443, 2535569613720560404210083699348, 2060145019929479483472252246679, 24339961177118580614634365438302872, 1238057318815809745032635882139, 5709518951538156823160184921025044604156418716, 25962752021863695096846731642182301, 1393944136092621952717381729553486008687263, 200722352614174895309368239632458848929, 2060145019929479540648467503780, 30992789678532008454115072281516709, 154207973573052918134592383646492531366, 158861894151064789489301169567617522345, 3882325047432937501074916121258, 2060145019928326526778978343595, 34535385709015052229292, 28558900526089675536221342215969453, 2535586541190215636732239944366, 2535567196311643032727208336047, 20771346653048008691517573726935731, 158861569632506294769000117536192469684, 2060145019928326619139565689529, 2357306247029258980010930608826, 8600751951926230260637157810215611, 27452034129870520588988, 5314269552140491453, 71784802737727879904451768548541700801, 990422157095772144947314170563, 3248592836820578435619356940996, 268409131166215599398263494, 5709682289068120867316944045613556802548669127, 26861702303909472508616, 2357267556680538523698763602634, 19313142309340103484510852521376087347143383758, 4209121874843481996410963106511, 47816068490825056787152, 60212424669731884833493, 227301668694489874303720150, 1257898213794832045039337216728, 32912919032586776287966, 22286153118314570455775, 33797984283043448625895, 3486308759976618438091416279790, 10142165555738081548689269575523056, 409066645723889, 18823898572717890104845978829593346, 1010224360840233896951947598595, 752720740753879132505760733956, 3441145973320915719, 2129486587091115738789462350600, 25962752021862809779247380339628809, 19148456740456982623156858487315211, 1285060423195089899066473731450322040396562, 210649694122767395147163452643713338734238766619222711215115737888, 1782846452605762413260702685985, 2183469666696290080701237975186449836940066, 2535528504486444576722788817699, 1049881969330641089073049312036, 2337482279668294830930962815791, 47410361581660087526277683903989332622022621627636877892524859, 2221597245772996049962153511539924748213052, 128617853767427134845028063753459885561071070747455, 2535586541190215636732778781504, 5665042687046370114207266384095218100638849879, 11419244822007820913773619712323046611696753514, 488415624476188987919997837, 3138925047558060227010048978388360043745041290578652044186, 231610242596550443166333589233958924937526437669322990198223532467424606821289, 1187047138469739101024383808493027397999530, 2337511290935981992938405567404, 2535586541190215636732778781613, 383170293469171950439598800309308206180260536280947645, 63437914727407331118786364948989090889647734809426811652068868516176531815400517173515460712367135733, 3289495296654761057447652060955476563594823424560467810228234739260415]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 472928827730465215721401928776001963497916426612817818538496636792030525372298732797361457223441805331426808888613508513393016494761947036788291811194365035170663174484883890922904980956385158932115702392560657596947568798227273604902869005846938712406373621009411140122230825573787272588144657188491173474048439243768840844429245042740245626578026848751723396994241489011925733038686533447386712941488480101664998075962069646196738032927274956524662731321521041887251208984534095399820068585553124692059054186930416390476398123831392149295233213754264523351152404066112044629070971700458609907494906185302007716164858128375343819981755176141138170747734864490928401693736988250154807171452440149852701932138856374720650656635436093198137323997595255203089294867232522933621598686296963199723809021400091150547948133748234227009673704484301872695272572033660310153345446856759809425847868221310601313013289440041445013052989077662341527038845812538496475150967237491838253606720004084665037744328415345263120740550230887881062985037683172045955985824300835430820902203669995772105102976573404597095402803464460492276301016722446504547903943933770009996129968213456315648438626895506600029794403968928733509961627890128581131040705962069066264119945727750779206663152331856773252231355675581687261205307620300370383524411345227568325295620632736433418274833710697289615388137180123557119478272347181501992155609785337111794105637927099444137162687890539941157352486138781901793086564017655907053329225633078518362018333214076516762816334742036128900556349613920312394446634186549992483236049499343244196907939565486468131467551385651937183809678691161556889506398047397433168274012773297943658103115016547699511958770394448771145040696788236252818678231205481949902247726213553290555106962936552831288942337989093785495144098934079861172256425752675595791295600100430830281150031946414165486021355214440903381869195799969221581932728281564689353659875159423604942194965168133913027796381756247289807003723634156476105326868999558330591213104986024632542113813698649399557594681110950454365604682557697856538690455660540155585549798765072022945711456190020360685558967834576901980161438041138483211059404176167759761736859435299418121345897488156929642237762610640772506472173727924393281482706630088574099131009682359636924516418987559729742846498921540853132847466790387958064412069706753096751837779364160806845284046540861796056213162578821216194744721810521254170230796568899454227900705186555052748952116102866730765037850710099882994664621822745868943858815943157593166164752193629070194329806830222580954338927453967523404305618832925377796939924031241564572502455322941199367439152578419769292498333647227975503448943473471292414183358470734658506447764060774682818879594838628111355949124846453994016625018441313032104611896091760728079235987858174298295732753119203736160226589863278658666519880716834231351856538245022399373066462536213641860536005456410059160830490261004583399774205045755468029671050771112766514532869781848706269092846221642958987095153912370601877774429928564387707856876401302798731605375597800060562993346688340177183306331722984150701102770714534986295678925093202829238641526768671177032298335762362749952233456289463902044434981867074329906750)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [17525824338741370083870488637742099, 1862080658273169120918363708436, 4001175750142882057173043289127, 1187031185462100387719855177044268721904738, 2357255467422973085865621789798, 696982701302171707911266300917803156511887, 493260182894448000427859095, 1209342926949068278870900337938651151879196003442891965, 149444252099362591203050127884392834138881806048451, 271853087890112113547679543514526391493, 16950591796611921156712686974605222185096846534, 1296083041676311911945442827232407080636239418980572361, 380176406116236081969838222048108950071172216987589848, 696951461847894521930022254785377018846439, 488424774187363531564391656, 268530017900649823865420025863825530092, 17850382506480462602154978942131437, 139590088019492433168769442833775142369349766683888, 489619236894823281020050678, 3138925047558060167113705692278141663698260707824072137979, 9724148598221007692856542212795180753129053442, 25962752096817538778957488199834883, 25962752096817538760927694648515844, 2357255462403224703492628094213, 25962752021863400147115333083209015, 1301396638833515588692045220786159075204416, 2129508353953830554940956679489, 2179001770810711569919143451970, 18824235331102761263380620692954435, 280501489099779258500554053, 574469466864242175769500130631, 13202618345548826327415823706589357608475434319, 1236260130768426148278836916496093746585183385119300944, 1238057318815809850598638624081, 1862087911827834503760723189075, 493256788495329470823210324, 18012938888921466829241764239285591, 2357289321181493848785470561625, 10527215000108078855226873462924060073766165856, 696951461847934136010689091135018992278882, 14273173909758304645664393396825519311105957219, 4288379048182855850182652730724, 35130401162713954980565709870636389, 238179490944592499980049767, 20515247472727485357417, 287752387290181789961100651, 158195819156070044876919148013293411692, 1247958420835731862951499341166, 2357289321182052295139264503151, 2357289320591756484780558851440, 22068054025910384174628860342934903, 271849193192041206393003192482909429115, 156864157617867130210071266412874571132, 20771346653048008259128027960515970, 1010224359954790181413889121667, 17850679679801250138328677804350852, 18824354134656184083781184285580681, 9902717911299193722984372183793799207047830924, 18824344240809047281115889746582930, 696951461847953957559460510245502218280339, 4288379048182891887777912724884, 156867890106181238792257118623939042712, 18094088334376849759065330410200473, 3892148773182187080211010559387, 84567321636136576319609786814070696877593050361286813704002976, 766334009378279754427088906870864934214121980179717538, 24339961226686310160317237124537764, 5709518951538156823136003305291464479378513317, 24015402994871344126384901338602918, 4129921523083791432059071143335, 24340129593785207889726797573922217, 2198822114050872287524188790186, 469077976342571780782824875, 46773717464498529106247768194574090058582326648249, 484790026870272112745192890, 18012938888921466829241764239285692, 4706053881015238229109443133578685, 5709518937579396707465619949501777752474656191, 230926820894058343805230528, 280502522297692526400511430, 79661384824691772660548164599418053400864955833801, 170478760611187066237656522, 172897202546310252082011595, 1584726472981106215008858807764, 127329259578327804384038119883843124737952713907734877296565391190956600483138891585986047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 135189454964934462765042292003689994433347089571860729710705217463150322554208251502357013946805590624408240899242256379508969881093918077856058889563260987756391058083942403833004568735856511502320139272441885635747804701931713765049978003441934401894363329138888911055633325710357576447674913049882583095703731607485884861759660556413789729669238239422878883232466954448674889128537930091720915538457970831871858783993186856912508903668623821968670313270832810624975439385235854136680795027492693186667703397527601058452234157802775209340835236469039141558137207276199242751046922011034700708089264219730399287740920815221957480369921180102198108675103781478566105047398535040295202453701093176809797929314635235666914735411229165913651659441407231469933209480477145303371335210559183834010130116594210824960330612764754081466286965446696725711958705256511225912023983166133232794401603156450939012389747155744596694264701831767886236474849833648614193920178445963244487855616104654586528988587290793545184544614334239834809690220497995558868413262254139113845743991757515363437154224844778833411414493828674854225657303016351329697062376987181996720075426290617736800591125856794586788259927595318148177246080894577075610532804961056606811084006007002891962277801616106457488637266020103705410311473006621772212964813773107797965753904675059637696695024197406088299099315262896576739157297474816422588329758360464198112165211970368510050079127792918325859301091114229960178055465297093847741544123330378003192596883030948714758562858793151120056735203427795091114582179766764313352146638788918377655646785395578636169868420562652095725681165392496104325255275065761789254699692892083079146807835444388244203719855791749522533592416762437834715839197603646371054557573380266852053010030372402428265217230188649236897579323800535803489325612431812442471635651116588581452292222322837147692822257060633542365194865429742369925896963904599052193102602094610163324997035084017301873454264551748929592477336100326233675429168628031868561627705895378679796798178389039918869874233316751528241496768381438861255537446024550512924473554374650530804082007836930859948440534141486255407697543342727371743286881444046648719821855166351088619572987430197409513703968730385017213982678854247920738387890122521564412489754502910946040366020170832103382702171123040753615498298632955495950265059068005122242820303496258714549928669032624609430587772819938421311002259194528658829084188365709861222160239964716687262955357822059010130876508837600573414989431153876337704021764255881650344082999451901779883710073709053266851103882573559108165017345813693712946768910740911669710625030033219785288106497617382485708190772800268548974198511226422650717333825438101102333586938055031920172909717644659441385497672571580385763037921065428237193895713527319606409310354828278430406288848440779968870320751706898096350411705631828682863530726228712972270752654509071868536985997478788584079376075981502634213836607027817460319733120843009766977843290630231417069791585462343843419567923383468855224429488457560455288015494777460903308462961806784862512936)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [32912919032599661190664, 2535528505667396573371319655947, 102315017151373505933001622186908083332161340710530, 3852578217977395956869144649372, 37044989579769496379037, 2535598631334558231641151446686, 25962742157029449979516414812233375, 32175031259649205346044, 1007320883168722960999050918156153674538789, 2535588959633159482665827835686, 652577296544622908001862468800376721838318154846838650, 2129496259382972242981119008635, 1208789317064591912351326474581679933431682, 155538499742166251331737570870233931653, 1393944136904017372066591376933367990067081, 59178001702577609252747, 489625730148730629444018061, 20771346653048008799656746712178577, 766334009378279754425790644489345255929187571430530963, 2535581703126456656665687891860, 30830530401702795198840683733327765, 20771346653048008799603964785205144, 26611551471292030678585439728967578, 13202607425940841013754258908552256173426089885, 30992789678532008454115071475818398, 1257898213794543779478813417376, 17688390687572143155648903766810531, 154207973573052918134592383642197565348, 80392314343371299885870805710571580308075546419117, 10616439774926368269729400073811279219729375162, 493260478042353177901801404, 1295952119826757564821289567540988198002621, 2139353838154818594820001111998, 5787325789781340085399106633232113701464586359304872304590, 3496068412215102958069067554767, 3138931044099456617995211440474912024995307593132254699498, 86969874559965582008610647941269015329775830900716, 2139385271702120302679136411629, 2317687328741673569109370347506, 14085980018484370907041822600779122992908542146779288298172587977986445420398113234938, 209896906554125185957630076945102757068982328837976137457864344031685570142207]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 50805863862772911989656913769048120639443579820152324799312485728486389288518398829472843486039712922819675180090349000446613921739611890487768432205003023633069386813239177431034411595360894562347164473835022186011573290157813443753079743059658684016320992503981862164659140760802631478997729233989714166179676173969331817923979501528579591322518663012798117618203410481340675168750265407811674911422663199571781688362305760892993071161329326261599180109046579246014512690782146796758740224860442540389300288371570610083523038246183851394889829446478544317270932308917001956801313425644223932212515782142679178604856288711944500027379331999601465375436098272554761991513387651396687257714743965938146448201792678046377589773481645483609164478568352503589755107624148719985675900843401351136638787458486567098566036067681323505999383909779535213855722506855218102273227137524912639831854468858516496021668364464205897528821806915692880910359142098500640228034373115753083695619934429075996773221322499772705672709090228097358413386374451296452021402614696758475192425984371181572784249755031575394706242470042772409014944867713057304703497970000758229373867666810022793310533068746439455768129780183777014299287030237721996781378417760276970749919911712980441505055781557495918119008789136272762119896408767298355662354708548818068300490518121815679489111572931531070285665514837785936984986827016311552256614881959299351273944682924592290438322304581627547616371451006249774089012842949643527821152998426894518192188964640030986730656139061163343893438813891211946831412877092718084303007927980365145959088668606626102526803344025832548033960295375162297575346822172772556414850879887605600432427892979841886701963848886869393226847821308212362458940332347533588121287287866428740376607562561499742266820384013226136328401431308576513257064652518817039433206180010175433554301645063966436800696696894217226958810916058268782214997971610042014164283098207426315253767588455753672127074627752438793419208205993993791199202856481246271690403086668321857835413131352644798054370465642005225214725018391797960088431627575625291306836915331747213993875637483032044155619859521970130029807787430478955463543458719959544497165317108900539312655216489824009370446311042181252918485686789050782151841876424311275126052245964246923917547013635364421071439233117281497727660226272159270158950912229032297873829450892977609340367226569246663711821051475355292083751187917371151096147834108894776142899296012855724810140322868670420981894568594762857260565595219814367767802371878823779419208259829041803326097775014402839592066092589763505606982951249441396100107553115297547698109009364487234177695308810812237445996629773835388064862379342630441257799282179752631305633978411880749916958174335442082687434797240283156753743422259275557632846206448917916211758305901504179992833322894007121099108052330993837054654564922971114501603919201650386083788319469623802796957005449)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [87335250045530199209172126773575656106630930767884, 2486288279822409741, 2198774960040624947600892502040, 147561751989119740298731205860958674970, 22068054018656829292969882313531420, 2179001774795568580009619497092, 170160007794845211404404102277705244805, 488415624530225585842462924, 24502240283960079206180949076451649, 2297868198705950131994298425666, 1274163414519801730410923522777010846310723, 223674152753151596517138774, 489621598078064715842658660, 6277808204826867748256075823841778532078432939102553710963, 28639554700016382027882718621344116, 146167203538756733767747069759451061031002118070648, 2535581703126456656680988713337, 2178019835159183295443569801168635781194106, 1208825874566677072069824054312462682169725, 6277808204826867748256075661532974427673416035671527596420, 2297877872327701745693125517701, 16876549522757570884368575517696391, 2297868198410802226814945599881, 280502522297826688027074955, 147617374796805958016751904861988929550203390009800, 1043081294465661373514040426396126941501957019326958124560754464465064903314435434782285931007]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 186333743375735748708556805406231170749238162058435397262034095860661341730950193497713494134696161338154771165242400455426084567506723867133635715101673682264762962489691008357238822012826470774730266243202302710611777025583473292529626132383916289154381679590800452764294329344642361735020029325972865764357636635874028058332271863582796646037713672744435968871986707188032309676787977396984570359291308796431096462280939255535731303607396749165892591060295138901321689707504228822753681213792785450294064198273772350288066473439063458943987278619124471559835263182091591300900585974945612511961903217018156999371148663949453865143294004434901018538607995233533303725017259609569054424014200720679415281117021731709877942187654222299376225610040837475164048861753426034301962216409233074704402402633312214561560066495595235727929516934949071419557970952470159752096559104752989691123906828409530027187332246202266566558268541024154905062810884984812081337987156915441752127396316794367431569830056168037790824248531707172494589439357135013469922880820276232788854217437346082753156442301646008441825043772299344099893874709470618919763771876658260237894646641650335674564291848745354570977537121838317512554466935751485834051023757099076917892555587378387203079734759974007252331489712999850636653911963239421559035302486236995564637170434060736902608650065670636081791112091192315205065385475483343677904651069065793493800821004672232909653674886875074232304952897145644431687323117370610522026415128064674204008577158132588172564683129969002189416581385798089233824762969077382541712723295537580501664991630297630429904975374538591769540885134644748033910272091903982016774844651338953661882141293153730603344375935429266309079920347496544031188442901455772683780034466291918050253936407797220623412731959571121830304898843445927096776343066204115000826849709343315546541355434385717579841479128602991275868837445032318910398532526967074432708103884613858514216957099365356091655749569410136012051254115718696177731515362455266983928856174843504851545577151279000228424251496884582505580940213760769425341899601047425145982907358716981873591849192927795991048194551641156729507169492458773889039372379723514417703460585169340406703390468320228909212102517730390555619139036262874142824903277883491965241669441622206076174113493486915991726378959896005911672864528454279505074879867523573689677550040091592644111824033594880152251019787205983948104284492317210363775835922858378874757575396100330093543595170184859564041891995441343215829409057828797591429395489526674867359632245260497117545022838670621563012140163221384093558015142305874333745004410330222717548617904129558855824434503021555283530564735660341763100190497531488576128477268109159824535532395787098517791199985212216754788851021757044785424546054922869125712016030986835248733296587404695620421348)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2535581702978324130177254957620, 223674152753226363844829749, 2139385271702120335664485245506, 2535598631334684310440485266031, 24502240267034084713908012895904443, 4288321017234252665028467761852, 2535598631334558090887020094141, 2535598631334558090882188255934, 2576349278864614079, 2535561150205940601794465637056, 336095398351206426211459777, 1257825669390317094057816498883, 2720488672305750724, 170159034140139353899405374532292059847, 493260478006304589136503496, 170160007695808798745458211316086874827, 24015403015423525781686972854837964, 93546632004184540335179502688839650557679144739534, 200722352099173704341413996498289730255, 8113795824219910605059495741760209, 1961097724872049906690747540178, 2297883917399611906962999222995, 2198774960040570770264945468116, 2576349270274679509, 287750321146697551455920854, 59769738840760411366104, 4169581533338403305994565460698, 4215745325804462811, 75439317724, 158861894388856883382917550160143983325, 4881923987912925918, 298636409267707785222496992, 2535530924108971237057254662881, 940943245577839186578260566754, 981857264907189977982666716187461576152843330653528806, 103976180712942802710536936, 15416315097929127623252241193837291, 11419179479152821975757118975689626126056465133, 1881862310573863313040307331822, 4450046858860929777, 29856974740725743968868964479967987, 29856974723799011120373950611497717, 22717219889877116118679628244329206, 21105489440007416390391, 126291670167423157012830460627804496634, 1197920223475507325054061357213522179400443, 147624867988766745431128884486524412158821047476988, 539784954108416922819844632678947078009681358124672872821874238206, 5665004575420869330818056812885946399660974848, 28558890605644399778574334577091329, 21105363297453856465667, 29856974723800339286011030179062532, 1197937503439442625439211091315426973197061, 60211884228978627748615, 144898833639636786141795410726619718422, 14767376987130527579223470704304922, 891420808302442918135768163103, 9590322333005657675802178755672511178514506532, 2109672292907379716632076886824, 534852968050690753680835224361, 766334009378279754425790486026972203759229715147072299, 2159189894479047164416242754352, 2540324870764897073, 4745371909995548414272658358550535402303751247334695190282330220471253, 231610242596550443165941165613231990526260970382091807912962424093248176989183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 326683639613006066041670306227613434480014866733406234995499579828701082078243808558935173794155579682423402178328569042068715724153703190571419226887044285981625181029629063589696673672811227721393547231484977261089070906121275217238939788273972798763631280361075164462618528988177359540586803759890006877728853345775791312950905851857725824100885134126127214511079231208918275709487702067695693747821123990342053532371936970822111427430222781892974724894352682828967328806324906937483011821565536811529239083917412048314851307813613123309793286041953312522953141891407182996935657008296310749391626953997298491639417065902351460544128449211775328174061374824165512516838706241504282042544270068196813991906043969029736253808457875993210965043782317945860088613966606238625601065947140435431269690560255315031497562244571418153790276675836120835013238191110656025173372892796653365466993130371093865464257657998100487161644778835005230576716000339256366844563988152308526400881902088077261462548135259815723301305126858869031312043912342799552123308596995500985538061160892683939208960678513525398169581925823903348315975114794393841137229323799661908285009315930294468318249116789681884794176816746724653901571812546270204769724476264598127603637735253532764458445457754285485171419491158732296874648390621651598262300695069891445065595596282710895031302124809274547824866414053614456139617417309296281116988297903596008637686094254144035172162960597209317262650162146723729113975300780745022696412325877425441281173720434486152211329608596029430934437486571346484607093963466316430892689633361545957952442568240115973270659495687656122751769594691951541391259314929666883586553494451879591482249904058726761940550294809251723910181430175906412523191796586029304151858017472341227008949605986064015918217272010670512910399383058340464288450347052829246551822191009124032241217914007282590295266371189580016655888089524740181916682569989401029749521223251603527074398339575453151566414021610924450317529352030692641419375860000527997792431675738589695055128889285287107563108218526084391581176560560636023429421769007455604000082411352625082218641792504107603350467670050180181313597998735929454414349080448933913628445114649643403914499659279288473017439883274733393985606973390316478388389472484602032471529510095014268023109995462625118207910389628750445563583499591453011737504643825182739772872424091419957684019398319748342973442051100585223958713810136765549357640154988858892519297150386142852343730195077941084183791327841160327645367432494430205544837249846530924206998309322935803436794801015203330622322114718184169012002172858552070486444989603468537330404957137725530461747715976740504408679386025124704372823908399783013514848478944585987547979036193967163087230152996215879733714597208338182727564034475880190837535403102429549243415468654842099882243995571830268648116282297603587291445255372201976751521270901024761315085856429490390263143437089736091470768898907885489890298134928726263638044278554188)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2535567196015630330859839038467, 172895135267945310522450957, 6277808204826867748256075661532951454540419900241543996564, 1247920940150322620389877818518, 9367612506434016898967695942514409375543174525041206502556, 2060145019929515569440654632097, 282494051254665993213933847909470905510, 2139382853850354990227701638314, 1611646414299419069061651573182691723715755, 2337458098200855832109577020589, 1188531254173361584019180627118, 20771524945423015372510596271940784, 2297839182273679039108884997297, 22068054023492532463342007955399859, 489626320444547584414065844, 10141848604399298868258665431966901, 488424479039453955238864054, 251480184870600876369552567, 488424627658340623101797560, 26611551472500956498200073198609594, 2183432447663301632406951179011397819442366, 2178967920002192299881434457281, 280502669871783670918161603, 2198842669184871376483120981188, 18012938956630758649625435167401160, 59621047916287302739146, 25962752021863399948941552289359051, 766334009378279754425790486026974417368511962955064525, 15253956767765983728719339501528270, 2535562359131760216436525442255, 15253956771393203855371202919670992, 2198811229290898735036950783185, 5709671388733048858518411170995801035949483219, 280502227149925902694229205, 9813504028175913987601644039442366691516622038, 148226447641596433802723394729297061080, 19311013166427875645453376517252315, 51427804813941700593713771819278126511500624254275554361746657, 18012938951791512731574037644059874, 26611888251432549219758815087961316, 285338962094704360897914086, 696973397761134129918908723650136883864807, 1049894059179133052320036922600, 2535567196015630361646165075177, 24340010744287881575528233089508586, 29856826163741184678979127223952620, 766334009378279754425790486026971613247242164737975534, 262354613460210500804846831, 394124723712977288820892912, 25962752021863400039028940415706353, 29856974738307892221553315073533171, 2337458096871104787223955121397, 1049900105283736312432264619255, 2337458098938293084566450349304, 22068380834827200525276064625665273, 29856974723800044138097054733083898, 1644442456963958651839307561939773518324989, 696973397598874832531167016045873664894207, 1393950783043520879307047952550132590585092, 10348754601982894166673997038414440651701888261, 1263275043392448492318360031339652200015110, 391706724553847431879599367, 1786017204974875056503006061899835175478537, 2535564769899237231840549152010, 40640933751461916939304914773988904531501112298202052675402412980183803147, 29856974738307892383742283876934924, 13387747208951238062999271328949518, 59769702803164881659152, 268533912123291314218844622687231780115, 3179184780067605682460779095316, 2337458096429535850959532729621, 2337458098938293044984031749398, 2337507665929914912907929593111, 6409964477578573530874482452997401, 156867727757770297386263191064871707931, 89935815964, 4238861453695891197774429431071, 2773052184675291287109280998689, 3783443383625320961897528239394, 3654495717119867741704867292451, 696982703006230879047802849658493180847396, 1188550599347946925081322857766, 2535569614457565335287692141867, 488422708890709986844648748, 8844170577728779311229943918241071, 17688400557238106874589214168327477, 170160981390137193494027351115397604664, 3248479194251489555949652550970, 25962128096455789640779783964763452, 26936040305926591007009837739812158, 20771346595012485367905909341955391, 19269477289976623650069089407219652898909988165, 30992789678532008598265456809157958, 14809458907400877568325343530398266568638342472, 2199829808114022253121994010948559221073228, 2703815804982019656899515393358, 32617771131810301748559, 265991427100947696216089936, 29856974740725743986883371311048017, 1881896164924355289143328515410, 1862087911827978722332151522643, 22068054023492532463309021801260373, 696973397598874832531167016045873128023382, 229721881805248140513060183, 35274300214702169892185, 3927616095326578010, 2179025955526218734787832980827, 1634252530835008564875901543775, 489621007782247759798805856, 144898833758498373021741891138355996004, 2183432447663262018326284342652958679442793, 18012562555148341752397725535315309, 17525824364132058995003374994990448, 696973397761134109362889677149202493220210, 17688380755033181875220115165685107, 2129479333535945748254441612661, 3179184780067605673664686073206, 288967807318378921994986871, 17688380750197478272388057833153913, 22068054023492532301205824300590458, 766334009378279754425790486026971613247228970598442364, 2535530923518675409106363491709, 4209150892753042062380757427582, 17688083615570287614787753702335871, 144900781176851225354445751981615883656, 2535598631333927586947778160009, 696973397761173744000165855818933655840138, 19489294676246695683891267642925702388865890242905901178809461834231053420047222220193, 696973397598874853089695360258558873576867, 36886383738807850238940407584776370986933575435007254736138265753446458791, 88325137832, 615303635371268062556386343978194703263146, 20771346595014551835627324342543787, 1897351107350941230415390028703602312888426274390047402608354915491594828335850935, 483579921197730470684304824, 1119225957147443119766388745657, 3852592727448072258510338237883, 25962128094038233149460105430836669, 27098359020803094355197977560556991, 1039990534141997083506195441089, 147561995378043447339112745236609902020, 1897351107350941230415390102278356609246709445518031034205243620194768365028320711, 29856974723800339286002233817474505, 69429535443914703761133684873986220675630479386062, 483588776337526568178623951, 1393944136741520431304230647253891581224401, 1584732519972468424298797213138, 251480184762250602253559252, 271192368114861145964760323198849164762, 3704061686203061237807553160670, 11419244813363295205992229915311923060334667239, 2060103913500061472294699541992, 488422708890709986308826601, 2188941567310937922095941428714, 271853087890109695696076343053195945452, 147562239341434204127787271652483802606, 158196063307713531111017728134726559218, 2357305028214831481828751713783, 10616417990208826480381573954390360116999759359]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 52446730768212036105371971773376041638275117311361095529101300476062477575232077217066492805916115080106096962993675357907123273411853045246150095149053848644941291244665454924136743941254757770154214202429149170619624315157625157841622311575874880907892426853912853000929135752669982391248397491879190742679004995566217194245724172230382070779350291277551274347301375947622625527033994302320410646888889624211594771125574244629487306829745319095906906031567884735294816118391502053351706022126686534631558631254076568080383681515798524828869604222831324390723734218675636861908994660454605722444066166440889097656847997647040424407739746719436512513220119017174359527336382705376885176010066899326673988093685211387012115820134298613386851852090841115095328230167200951250354066750833989318008915417633727028019493520199007996615073520158891523658596541468065241088158999673715824160594024693615651200893957862098791262625656779121933199649536167529175996881289049333158739867033270489317519048656875677290839470086927163540825123805319550792056863736930202897377424800224723649179662703079661382150026172375744879397185502968415101665151048871477289504064493935941431986263708133597796591412092425091199548276683842594259974247277567610986815773660274222974653793792896757683453409145985753672246727654140805827510714381149761464163676548685942231779293849532242231067127663659953897301554724740419053957414725267439986048371584032020314017142729509871749649940872709111578365857567087391493786150419192021539162099628297866300810675750792323393654744214413656359350778152707361504364020417359691732772423123743987880613559210424894173708531812825294529729180867356129851054099146076841107985799924042874607084939475270433308580411629054973485347995345009875630283779293654013389563249182167833176118033184479854703745279442020621783944467516829203324430979565190311464166069948141078743845292404751305060737052438018424574602004837145627728024669581864933988400065339509241044941338001020365097943850883278505221121017771611578001439391316032869969860415364536291340047883487935796547779404913906247170987366321662696143767915848392698814468076770304642580284312643764078979828147981960444215458490643728593590702133573397185717845092685213967086527890987149933322386963403408436360673503323144302259149728019145175504531557326062580995668618689930191871583825052354339620239772719293434609194095239670912801596721877320773274769926947019942402186509705194296954421250895431706443097581385561424159749930217178621374608491470991502677299627794407780044140293657278522334926055050740864301802579851785097763092306704282128474415991654198870121377411320851410584312056348420990618075042073768302860465658326335116217613877679062173981760536332220038866831420526499363848113992135465585944469507718800423818251332919114771767490569242816189324374486919096529604892296148371994842758237099726436615120147052975635774590475252401910132851469120125832857174129962019686714276828109446710488194645432647638599877901270450060221605434444711008077496166501462082701039298305756791467588686967267144771593388144281638945629490181962258727038212154110442232235595238396160765455010633148012695860878657065593091396009801733081477037273510735265962019191866837772189646391421518698669160084161240164844037223483934317198810644883149814908821019979125736785988028926542812947136662045776451355424938871514261577286194901325624713950299437625249539277462848)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [24015492193046716192168374759073312, 99061900845, 696956778759917275674180706363260918834736, 156867727737844772876997165706520307258, 4209150892753042071176850449979, 99063473724, 266540070129599432856967707581415433789, 268412230975796130821383743, 2159160878783384650640748455565, 25962742190879372712553246100465300, 139587948095300148512998662095176100030937361262234, 2060103912908684798025424971488, 6277817185755053730874215034202557537605936295888757991154, 59621912706385495500553, 18243642999545695564901849634080149630733133604, 6277808204826867748256075661532951455278631934562583193432, 20771346595013665959526639637899097, 29856974738307892329692482688755547, 24339961188000683932649103533713251, 489633405435599714052155249, 127329198869924922330004671751208691556181998935934607787493412415876233274003107124357036, 6277808204826867748256076878527077919161047574188344747954, 6277808204826867748256075661532951455278631987339141326803, 6277808204826867748256075661532951456901981521010879899640, 14450215605337714396191969318844524489983602623875574350453429709110181837170673461247]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 39599757817980329945362833042668897723902309697130153068880963781486553326346604979285424025542872766111876896904065500729405271631744839128653622559978605621528098375427943055188021796576560722197078573946920025553463948461639601764113915858249675125237889067619698864813099657516834299660823577739885272806111118175389159013104202913052930786315644245992496292997981959917209616092350774679119331053481134424783649500745943240392880432308302370329893889027644211585930035154520255589517384910958043048754365122587500182053839954999339121683130917979750140309487838917004475918613503790093464543163543629975009726388257846302244538340179949019303489000751999132790704632159184504834657185183162903410419672843753513691035934677993709381644278612660360379782436417193755087343718303759699599290004909064035087169785374604682443219992203369316646897112684674012106560495740408244076983383042661232278290187143197598477394413348937295758755548358165564743227203288152019910325659508168122489135121362117609575596180500285175847779597052567275001518314029223217009000270353675295710423736172305932455917438233324434544535632298916725855273373649041420429333435708844780286486770781478453980243242272237102147237438786729003545793263266192846221264951547714958665285974673208153118304374963756297963650102188100855668566541004933903025047322617061500187324648737090128387251646953870287838906863170745682022945364581024159434763995963916855534453382986817529643736567922506743627129740887270354802619391143356021503522166966847438198517377848645915359846942955628271078713632820546686852643280712956495445780488859645025801447583591083683861184628325961849439013840052370199172845000843666847469671356354925280358102466908304964683715426313308200541709186813591431734905500846530430991680624977635922686710356774580901937041460713343851821462819986031245907664308212005836661394027338672876412866265832003264578496594106219845412202254587677328185497461984396272919281114698890366218639523490558812366427519277607502250163383588036220130714644220684899259308005443840912020362264290318758447549511505992555636961466157119802877920666040721297974442785421521161678338482644720647683443770398097972700864224087269113509581264916452599217123401341503157834038388355616869522379614488629970805032658065490274989394627795378608715191962363440430009938143417568566466589523337918489749512253074229675915670721836719193651671590139490303093381245558049902329707360027210808624422883819909215671104037893775126210919149172193817488244233341062656316567204482502739725302938429651965760982673293339404957986930169505609338737938232993118310402746455564667620689311097860624616068473446281543784608624923898135296497958952939558870054586074263507571561531439891118187262459571663135001653641579407236339067352880679296539317973438275217931916304111832357095667024638579872587208835783116043566669233588614900829605175050271768414905865763693817071156418778237510170578478715740)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [766334009378279754425790486026971613193192372139730977, 143877817174753163081918499, 14273173905106006680224228322780475583086995496, 696973397761173723444146809326795358218303, 2139417916241583265550804199492, 17688380750200577757825990891677766, 298639951474963872143059029, 29856974723799306268347300490553431, 29856974723799896564153261149890656, 29856974738307892383680710420473954, 1881862310574007507380335028339, 1393934827601656282996547479041105613039787, 2535569612686677956992963455169, 13471272607448749275867607547464667857569425602, 2535562359131760282412054948045, 51427804813941701485896049522779286280167082921006093778299154, 2208748597904042783677034014995, 40640933751461916939304914773988904531501112298202052822976365569860184362, 1296104966386426581354152136503131743961725065587075404, 969913925733045972748273917880576894188287114634645079566029094990237033806141143707147246825488955746653, 1034583355853405326512539021271391437334906, 766334009378279754425790486026971612580601666136975752, 6277808204826867748256075661532974427082273478202857367947, 26611521761940013613044678600698253, 766334009378279754425790486026974565014555134434158990, 766334009378279754425790486026974564942471149969680783, 6277808204826867748256075661532956293195609806693534017936, 212794557453841707422984593, 212794558606776417443654034, 251480184834374173700139411, 2535564769899129145450029263252, 2535564778163991066412287666581, 2535564769898696755903724464534, 251485792392441372626332055, 251486382688251731331983768, 20771346595013665959522229243357593, 261155133526654661889370522, 17687845917776000616043925442668955, 126945771375725736804624796, 20771049489403056300104414994901405, 3666974043309522822485977755053413296485332985805150352783319429949854, 19148456740462296168221590138300831, 3666974043309522822485977755053413296485392406929249714379550378797472, 2337458092001164351764633495969, 19310914119123520318114772540139938, 1881874401602676711822782835107, 3666974043309522822485977755053413296485332985807659164031534573529508, 4745371909995548414272658358545090884433174693080898609555444499163557, 2990996126346934166977589488038, 3644650234838746474654217841063, 4961051483332753532629994479246692447693006872339117758225630028671400, 2971192717808579287289579317673, 2337458096429517876143978850730, 2060125674459962513368306592171, 2535586541189332929005179349420, 2693894144876241131035811064237, 4961051483332753532629994479246692447693006879592672567827016973232558, 3666974043309522822485977755053413296485392406929544862284729731656111, 3169205089604276505301820123568, 2535586541189062680033597335985, 3644650234838350142494383319474, 8762793302945150229888919503481267, 45168695067440758947795528340495907974136542506289938866860072059043097012, 271191070030742989582080679766865750453, 142907263503649847917448714821995080118, 296747268521985542383862454214532161435736455930489439271420261173263396481463, 231610242596550443165941174594525953168275248565967604531416360343000861387192, 231610242596550443165941165613232570351093943464969642808814923173095056615865, 231610242596550443165941174594525953277186211286361200408946746856656578849210, 231610242596550443165941165613232570351093943464930028727557791004298284640699, 231610242596550443165941174594525953277186212178985313926611659992103515466172, 19392321077881022745172397273655741, 85077082745109147462242305299882322366, 85077082745104311316079868223661812159, 231610242596550443165941174594525953277186212179024953402985858448679106456000, 266532281208899125049676657594164783553, 1263275708249864998482799170202884926351810, 231610242596550443165941165613232704171898688991070401036974394992376765262275, 231610242596550443165941174594525953277184882951029168487112954641618826111428, 231610242596550443165941165613232704242684732794977171986477397547228420942277, 231610242596550443165941174594525953277186212503543507061412585231835127032262, 2535588959633159482657773857223, 1897351107350941230415390102284344747142381351509862262161519598034521728244525512, 2357561317058118101136135882990632535599561, 79660314519607288574416380706321484078056251075018, 1611647747259378212586655877662698369067467, 12489626117111023673462112083362803141132429772, 696981370694952253237110738640348077369805, 35272462746054202730959, 20809314522793436031441, 766334009378279754425790486026972203759229703603923411, 766334009378279754425790486026971613247242176281127381, 89687159699224425361418424057082395708917149143692927691093005257223531147686365552544055511017073110, 2297841599092120517846920079831, 2297829508062208075816005020121, 25962752021863400039013544836508122, 93546632004184540335179502688839650566479801166299, 2535588959633159482657773857244, 85077001734319021993924960791541590494, 12489930943643326132671102526129054540544289249, 81844556019205991473138958552337815900897134449583733884577801223238240017662085871275477056237680141529459122656875425441422400945823661454660345211391]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 452211368260320803507171883672313574890381404445853863334011845725866873403993608128039232779944882977238606681534907706960966349750066949636378467162081497406792466290694486020025837252184942994687766003714445260381843671184409766421933028235383263571847186604281948339609951761393263097860658574999569491059840718775692250125027251610805227482521978590893105971415601220299139057255210125066106269752240018091910502885549192286977708936271776870591397340378184373166260560119130557210703455075519117806640409283439290028729705348095162408190981665520139027347911956513950567577124008680149391228516586614499066904004050712531210475524648246598567256555016059414529809652024040413850752065003786928032361549780598006961458288838431124712965487445226802842645628297189673676030739836729614038620189502892664277014398392062280173376328244764493222787265910909120830621402419889378350459403214537560968259655956352839632042492887911215748518065030564658419981304119096051373729159203701939655912651325688806824946330170324108895111909895943196206590442141989237048399042722091064193826362137724558882235861039216136129669877795771686408563316549905495668659421893167124436703940156365477219397869437926561463888429942091677122921922743245623119249727873574699456835298989271742502756785521774968567761618839713742602605127880875489672252876802318637869789472781795802903912253121648171257127196456808254852757214424727552108677583238434126618593737918358168465030567980777904277367637664342020059434190771402742248901118857886349737183854028409577725758978574279767123393307038215705805854168223980052126398014103243279706203088594087313678537437098062954142749606295173910544740210849408545060695844272108710049484790478986017439655908158371996787901827561547133962039692057793354214278796307062419386116336689991850607540249270053655674121564050751060148880204865422092757192200694406367806547951388858991818002383115792347442461237158394197911291191958264235488803424035897245823723693897198431690933841137257126940258517811943124879871359783687546520611681697309936953058878907370050961464073637208177929388015183239179849739691697304140298984313780937605852760797287699552764993732575081013899357928710124681411936141708515247972633631852847323151612416015278659024783857540184313981733084141752164669482505576577865164060895508401097758195307585572595333502089954881600498391632055537022702698403311911091737426026448891000164715380705656766752714770219528674698167112843844217150723323361513819824341724110970740312430343305594312104777984450015131487668000455465826365268155550529942035598105204560593039871329144904864886848662305955630390127476161282242494976305061521683213249566355791317897411959002068491174806155519328282650961239413907823623068884437638503527366427770386643794631843977086735319353710842596239787189947717787768621461571952937452501115614832003602838349056422128689866564432328561442524377235666100423739672023640189072205545320690152862876599074310574977661167061509252417196015175226052739662505097626674652922509991474773749378055763038856728047059560323902167935823718951584312364297042748513418941565193278249865056801277812462511432238212421863033607727274109341569376537347487642475281538816)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2535569614458610311150005398077, 30992789678530975202226778574138002, 2446436722407437998918493678227, 2535562352047345801003602487973, 11419244813367757771899824172063608570794224345, 20771544731919726676854928321751787, 51427804813941700593713773813525847627243868072574982241921782, 1897351107350941230415390102278356608354559846883994752115786720678480181752769287, 93546632004184540335179502688839650566479801166622, 6277808204826867748256075904971416946685042489328000772916, 212686864563104973119707074282973342517, 25962752060549764262560811954514742, 30039851362791610961805129769397561727467926711105360520204747426528373559, 146230495752388967991933858112086747963, 24502240267034675009718372675300157, 229721881805127176785472318, 18012938925194554404259429281082177, 172896169510627725837642563, 1187027199563222591386551627663300679707462, 17688380750200577757825984449227592, 9858116426217908842985648500739030877219859275, 20771049522051137988274004175891276, 93546632004184540335179502688839596514475294796622, 2535603464676202919431473965904, 231610242596550443165941174594525953277186211286361189527581190514082056710994, 574469467897367886309168917331, 222465965307936186829646676, 180151051026528380409097045, 1633485637572625071307347150075098951920472, 148226609653247774029852590385908165467, 265994379228487062647057248, 148226609930546341206464293475797445474, 18012938956630757784793563854809956, 1862074615119720486296429669222, 18012919081877148085581336191445864, 22068054025910384210624670670793577, 170478908239262021648427882, 146230333493098830265206691066362473334, 231610242596550443165941171601370600023488394823390641662685608529499930372985, 30992789678529794610632452932053884, 2535567196311643032720763530109, 9724159487256749182689578850685293258900777862, 29856974723800339790420785245891491, 11419168571503912865840401237520481727501839288, 4961051483332753532629994479246692447693006877174820928599957647076281, 11419179480480021730626403478993820906049776572, 766334009378279754425790486026974417368481165355002859, 27451998105472085011436, 17525844174799464983669766884174831, 3666974043309522822485977755053413296485332985807659127974148910066674, 15254194463128692386585550665591796, 144901105497323594948805149569607019511, 9902707010299589232201730415498668104133389309, 9724301048711181987792615455918060837056293887]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 176065140306638849173240095940526965180045158709954736956140554426939104543521606144365462616277198541868682639445165261088874864026945826299359083961198091385820344700464874025019289446114013399125256539123203385618175285766247824991786249633369647587339846558229103052959665879177232472268862200245943779910640618566906287062929115982173964593693583128659333378146506278418191800491258296932089070460775627812569158805097540397670568026640703876315335393911255775122287249358585276284052097385503898776152936486868815268206569590879416293687109824633707692056397139084574651348873943206515617601574570393647580472311822431589773291054651908040151494523811649922207994460864846163132204209442923073842299877630611698835389238079299572822583438137653422447670251636943291104654986809086935885240033413109894404228725417322931067173924397138642516327870639929666102894596666024746270444775457780991380683679861501587187370820828610532475907401218417289690689921176574881053658036863920753460331723638764718819779799157179142635670617844291724552788307049817674833363465462325616198183203339941172479947180984384119498198435697334370153890861222364348190402392754732570344293585709723956899505895748491022831900444610928734271059214475320242325625608439720698967766280559785066596228413256585518061971552943363444532302477957970182170926802121524771202297248775695088375469630677502974127936958100334610409750725556113391475759038286933955787830265929421950284705907082809549349023966855277094814777255620331328958952028755271643113668029360302056554958457117286959208292023692877302063067968170301896756210155974618370711992841177550737983683064013948839970267329339672821500224467642914767850979489629070476608160783667538115884366994148782848313295415583906768558501419419583250201398169769404085406522002218342773433496030752775150493425733508263268624625974402111272245208332894455395613486094904097605037039743489692707247744854130112280965939617684743324283996924175673884744116835466661051249014803497082255631708853598199180233680265519060686259658608549195329942041327663193715695128030524296603797490556954142861941154847942010390156122470359098406473744295227687866731517491581881267706217263354378291883685263448815228557345052155375006129331844256227958394579130101113507749663254377979516027277580655560874652831924280457355928386708949488074543619146821500520817728490547688298588618190035550480708558768215070733274990040822054568173979912522979025913748877518778717187520196460651218792326373547686524834343229589540616415269939316582887882403554733818651852809407206577684736906228856031993205104689373408935434056368319391781942209635399688207463719040149999204970579288253855631564067759226848155896393648919998833892917918394459984787589736494203537566553978284888480050590517531520916989297428785250055593915243754871539021225528872503265700019394016499640050883290636722008323015795659384762113340981740492740966232582529156130211190763567675340996439214942414452354602344956493527853321473937341225940442539450217725618393303726337393091253784546016)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [280497946712530902448319499, 24339961188000683932649097091263500, 59767973253762607426574, 59031292601663609875473, 3654524737243631633256155458578, 75110388201605818484186083177116347417, 17525844174799465019931660905098303, 7302519261623057190411338866895937, 144903377384730629611498784473513471045, 93546632004184540335179502688839308220323441945709, 13202618345552396130547314615342479799828622446, 24502270028370945004517164621180016, 9024237724308664408337404064228688608002211668509069880435, 2486071357913990386234073492596, 34683157846375538142325, 2535528504486444576722788822135, 24015403000916416018380011912572024, 2535567194835038727734615616633, 99063671930, 1897351107350941230415390102278356609246709445518031034187105895869675413017767035, 18956918471200479021700222156656656530574617724, 142907425762926676245476477252198214796, 1104543023064403281535540553116696672395774853913259149, 137030676045535508822126819015865232312780002405526, 60212208516744200105112, 421296577035810411995703189504201212506601029624909278073469152418, 170160007646282733217133738487533808804, 18824344240809046091967676027514028, 193439643203820104695950509, 10348678362113946048503470939955362113843899567, 4449923704697629873, 1584731309569936475454673136819, 59769198393410351574197, 11419244814694470550782374227247696705353428152, 3451261559077358889072256767946968369910432616381194230128008275471828, 766332547341424520145700071645089928434761932473118177, 59768765887296219426274, 3666974043309522822485977755053413296485392427481283759676040038067684, 20771346653048008259119220593143271, 13202618345548988665922024655256732356879592938, 93546632004184540335179502688839650566479801167339, 8519581642559772592184549204385501970422509038, 266532281208864066053171735778673700344, 421296577035810411264773845074505077045115975574197366543023549947, 17886678611255414203265035853831731160713342463]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1783324670486166536193854258952201755985788512505363269477435427284619961666016236613691887148607315702049798318854080283270609079110537632883257621763561380758940792290963720951873449598943620009295336247858809552063148343045065151117371406930429798338311990913792112238204110281418869575617779183229427439822318532286474072651899158588514244846882789585748411861737848466775998324273594409617123998514920650129508298072260525380874882254568431305199633301533569576461386368809739469271449656155374256095677076088047061612424192748515595755692648238605467527537854310465604399189174233537943130447373981867863400305584967953591565690898989136430754170287591828457796332635993474308849028219351825571295773676835039378579579271646981018413143391911493691062326580696964616211323084691583633447965073757603848726936082219788752435375322486958911256527297126286608919637670327305193935118069279010231968017480107323426862664707105009006635357515690913633775549509427647003130824839454251053497073550227010205817228067327143660226995326696598693913093359307751953360536571042292460089432265444731948925780890012411193995329731841765979864965634394252822331447399936876239026530201277712119775956298497012430873053449753260821827437920450655176486918317410765139352747972588272154531576689799772347913435383667861359129926879842676383897283993851639973499381489254068324262840619053523544477375299609192775316898737731771840642732166807784447652965128542460660352527929527582806046018212222567715153877172741649462007336744669891824155734325139931765479308579995704457826038183127208551487161884628428353363958597628070138585655231705667455475057976418860711945439829091190154026664765036192116437203008736028177809171635009186554211159286624749852963537742715716897165395976863958476350082746982056479466402674192927371314640793820279850546461270761565437671656394961423834203232617641790969778938157578353207798419617004609091573467481717239579123081780705074900416722200769533212300707960205637920914340782294781013417750444140027035483336807361902626373019288087841811333357598377808137335941545591197943558800963815504058496340353247791128351751483046465789924507246503765582409549764308132313236199005959872587952184793911019350859647632981519701715735163570324386499790725176661582849550802662254541904611499828230141193713260654335423690437976705039117494109916144856022011276845448771065248238941137440286633102271793339323477073241299545337249457579853126961849555256996408774413039855586196854597900291099046057802973462216407071542858767843551392311826388391248414734154397208801371536591110500274642409588866636939767141671842421015195066257740486957538841950659521759081268118731146790522918085937041337235749284066157803286604380101768767859810583293737504070024057272659238151976626883902576912142212822100078064734320042646433658670852738852647640331932257938477215880801394467167285131228543028594425489840807002070280158199829546260763884576458059722507611340297674)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [266532281208864066053405938354607402497, 284130332594069354269060615, 9048227853136927643060434404144085126215705104375164972557, 19797929651032077652298384639766041, 19148486465525920535197362986888739, 2337482280554747352785014369828, 696973397761173723441637511606248447159930, 1862084285049006462236143595131, 59621912706385494453954, 59621912717379269799620, 2535528505667036210634339331792, 1263276372619701406806742044173955173854981, 2416724952245188772319488814854, 86238945357123260008592123072701929453177952677645, 2535528505667036210634339331880, 398961164933265145106706246, 1818688300370109772279662160124057900756809, 696973397274118590758420271626216265756491, 2535528505667036210634339331916, 2535528505667036210634339331917, 391668254031304560337219423144111661134327033614691550502211301207, 158196955713848035563546795585378856797, 3451254974849589874218135084932403843267235991801312673213061091831654, 51427804813941700593713771819277977953859616128054149073645465, 15416433932923329066987012449906587, 6277808204826867748256075661532956293195753921881609908124, 17688360972177268600057402129067971, 421296577035810411263703218743525195398017977387883622983824879559, 1285060425629375262436123669375944691232720, 5709682299703729923327091353373306856221454289, 10527215006754381043882873994678302779867181011, 15543100271418910761826662452123176233535441988469757768378166357986449138923898449884, 1285060425629206832473083320010066277314526, 15543100271418910559562875717864297337102278959457897305097554439645153958603146932205, 1897351107350941248521565300652142063693924815373031752864256234058436996978487295]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 53011725165211599908534612178559518370241024220898875405641048896004631186184382959420648050547810971066542669094706918087217373506674074433209994748591930065875154091437327768420168217583025682063394334503538277091945604768766894282792021444819015670527203049158371755874725894144177354002774477144642791474876497345672892383235007628045698694547863039326681973769754311686133536200557318519185355021205781428403383245557575898488489894120883239442210127095820981827899982254698459210455991509750644087833864021378369647740193186412275403737360406067214129684793642272881573129718399763293782987379385516190636794261074090615894565400850726595775821479524292996055927866863891366540204926741214145176140858737905752051586836626331309634430587910859695207584547880145271502898794023109577926688896520360203644507531344953664695853252712704139025648639312208537402793842765499990845560517958821801425107116326205064571673207773977171772876257775290557083926130928835078166492588440605508302479273617520021374039955769698116193612138008814253605713746940231574459216169419015816510819131334596025950306151864248822247096894741210112743058522849792354100178262094751606337728419189549191547916581506310191510233565403191376612298344857206974831327918126448416491613772438196327230445573142675432006943046898427344161469838617394196949632829545377217044079459496727503176991935259139192557444211447155088863069447736422525645572344157786065344236065613233386988078260471817221364860076081523173392163152594938965373269419990682473945862027624788863256218145126376184259037284814137790137869218319573140558261932816843577455618020536696945383417301750109425688870918796622785337262505247899334775495329871004513877579149648421738111092047832258356565279902790477704961239613868714113657835396304866114518139663684854949932294551429765351436803302404684613860390324029214830157582949691710660740212012750164696565389512551454880806532031128003758382925040523169648466560659283707711403704638244363267188758695385966570808473042168506431909400617591084184514599753806547712395637770648408494891571040961632327747059115684519352481723462495622602732995138738206204205901917343414799910731677658756124827246015043399638293160507760938517736057919100606164018895760757446441594585561905748988298735457552461854523567676382313048315976616779338653657180336708671260255940240692685640299540829518758440281680577499807668857163075151569627780849670284918139576953406278655549666350159467324347749007918082327760543156065245494216271022307525101433529481750779571428997774010929847449707456446125155184252371033882471553864627760460745628787065129966666276734768263120939205812391809142144484545640691410659835246223614656936013597527422922864930594884412726860446254590120823434767577858226015992963009272121574206074369818355177004752257276452151757553080417639462930145177735945145801443914909033205078758881882353566112)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [24339961197672090489566136931364892, 25962752096817538760927692232372253, 19797929651036504582645698779721761, 29856974723799306268279130501197859, 11419244813367189715846681892244395234781868075, 2183432450340609445712305338034396812849202, 2337458092000623915410228391989, 268530017900649823865420025861409386552, 59622128788995844026425, 268530017900649832719947253234541572155, 22068054025910383940426286556753980, 1634253748024645260954664120381, 16876272146808663562314183925575747, 99385679871564377615921090039223795551063079301191, 156864157261301713416687553557602185290, 18199411749658153023428416570924750509144584268, 2931509719957967308404639838286, 60359998551944226091088, 1584655139273730809241371422802, 269190737200471374646961355993326694487, 10029608687605193034255687827929734802329189513336147423323, 2357255462404665859772507238500, 158861569315635957263347276583548498023, 1301392646118856747139855271109110810292332, 29938104304179127352035213541421165, 1247919730486561180818625998983, 957856486669431157861724954343188208287084616757325965, 24502269994521022055307546924101800, 588061104027466789758089083147088388436140, 60358917672639419691438, 29856974738307892329639714452156848, 10526975424037259309540273466269918857163715034, 6277808204826867748256075661532975636599235678876730175998, 2297839181240481224804011356671]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 676454657066786810355360803692288180245748625190795190241023603297080836331143413531672663732487120734991582106988447681111108742749863555199245681535142459858904810265947128979809963594885880814055090800936418193640525429911713187527134742267956968784622699421366446391270378270989101887359604228546938676106326979507221989369447717772656603755250908074454485245498604954776983167657015707612771297405208568960846015267476556443527481024407550609288285052779340751459104569515014519135484278087512889543641988650739938960607168222547913351074600314844607720225926988869226783569936779732630212495244621968022449464379549159837865067640988135126846015928914954188276715119609064437303545133569692856517485503835056566438424335439559235219091239108963206588297838013887016220338897660211295749029381334911139886581220585166098366187638390673681908114961144019968345899161474171169080867243915878798606579675067260355939148170399144121941871373999786469084808409955889660800244620003582108241003819818882445082739684606467472292846751729987990395363458107248394170238566323769487312038624171787872930045389217333468210400357360700372925519332803263474542681847594294207387110348743531113669854420629825230467631718229128592134636319925836273856478814666052298748919903223949578575191392982817146233189697732485953487924511806166924239920903921311576383580464314982745067351938236777625750965694387557268564529105728290394294533078700163748710789271799698755961286476535105202224813915204162595713097991521868279565707461938029676138745745899499998933060898003303550950241068348901271859320424283145513378288870679633297748720943926764564792961209215242853855111436476820395794042993511758924502112038063618955180057285580214422284414138439251478112323821949366533398273776473391648433745828083722793910174529967844077257873062657723663628114030641125512485190210063349023888054791380913875349759063401721430138921595319246022171586876779106539394561355660337035767169540078907734708549956344720454813027453149829332494270100812287621017164175750038617563292242589870179787594146048151899474390486380080948173868348192588307780170583566333189718734371828019965145177814250664483291765147452846590968256019608877836100087885336395961765612816803515292146886371954463310934311667422375913528991736085066253811732649320103659847838285420155716425559830650588350577162439512784005492773702455373767618954461194221017883578058898915177700628624749569849823229310237163097165175638248794623330626778164533678456947101903692556649104468813417689949693855334394769980298624259440732712555548062439427441204271066357664917322391001304132025023335543215571475390354082711324390878078981329693436892888143973870146708203707744464353745238568201638772567284241033887884478134343344634170874077942742286817378438170920104313879435417300200573584455259103654614765509975949536051507055334929822407103267020521245)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2297839181239922639904772993536, 59768837944891062563329, 766334009378279754425790486026972203759247295790232067, 244588337076025290608459886472533029380, 268530017900649823865203846482225836550, 18823918384599829795783226015625736, 2060125674459962511164720034313, 1897351107350941230415390102278356609246676775751214678928021365874364986415133196, 158213261923366617904213225703501481361621985309206, 2199851091338855307828227602078066115883545, 279810850257851382497834853717804069405, 20771366402054294813880982635557406, 1197918894166381925902983607718794446516768, 22717219886248567772404664603259425, 26611551480964470271198206395429411, 32779543199553696984775579398877732, 93545918304113605664857596685232567987183932715568, 14604919593947878272028596987769394, 143571552982975335369657292573794644561, 1208826538856354488515300857182894311617106, 2139382853850210652909822816853, 766334009378279754425790486026971613175136198362870419, 231610242596550443165941165613231812049523308273572744736829259398584648282774, 11419244814697066936937233547598078377332716186, 2297839175630509098455463113372, 269190737200464121092313899589083476639, 366403447203808566193354374883820981003711869272142785925761787825123085562529, 25962752094399687193756031947649698, 16514582935026048044045841598028614301464767826879910497280278166553777777696586642088, 1208827866136931914557383375600689940804266, 3783298311050687153974434837164, 156867727846865718932683342016377270962, 117291216001875430144654031266762057298339415995080, 25962752021863400075057739045581514, 309513052259395887928488767, 332930529291976023566785861828517105922057111054316429058102412672981671654232, 20365738087149918550626082799661914, 51427804813941700593713771819278136431945899705640403944256360, 3451261559077358889072256767946969034849087711781957641623659803882346, 108816016368347191775507308, 289508495827982450282946742449162791094604129459308260962098173568097075344257, 2139420336158699309939745567618, 3666974043309522822485977755140534889609677675993520773305853947720583, 59179443065590373299081, 1140875435060781799538935826594122934309473995787640040518469787688485531109277142212621382544, 766334009378279754425790486026972203759124150487659410, 10527215006749675574400232049056778404999476128, 18824265053752961605999608635601827, 40640933751461916939304914773988904531501112337816133932984943941669303204, 2337458096429535850959532733349, 9590333222041642534799031387416055550250103719, 2198832996153541711333948339114, 1897351107350941230415390028703602312888426274390047402587800667368582350893233110, 421296577035810411263703218743525195398002260614142690477525119996, 568767850571980228194185049401777895334392671710786559]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 48733070885725789500893738476574649873366123170171347170797154372247706570564271372675084025224575263764572964979238794978605495726315035073024491077068796369893754659498919330779647301249517365154136545433318886880307047891826196567047428590916769198584622026420167453494848402031417545738513592278889859396030488388232166828883613953123921846069343136943581207821828258825712285486198294940217818790651366113884575717315660194629362873699361205554692005553430246702491423462117392683669591996706222525634832408662323166366719463043076375171483115121376123276478833340859261330080273881572325287801597072990446961671191495093493572813935229743979262300041074451288997987764805291848166758234835782583637166473405749113829806714809978133743874791144366455593524145370660658468900407108915725399442839970729548302652808891203702044441138640077508497580094903540198344743581720301432274086404109936823873833980241039486777622640234584170020503067191432384965960066184147602853380103839306274574225341519637813795691914690608228393576710925804941768372161886505773026612232090289713638078269025143834015586337294830183003834959041585276524912920375321457762427709818489766850971076292671094997296436294455355653544235562742628840198979017717616892965860100912959136647596067830204675900966371893819355462410637772419397842359211489095017308508154583312344734938142191552523820511807989333161972662487918067272507946728257340360250307417550666189894570443726952536613624662555811475558484248614588178454762536337752959833040703895658807058483115743966247336803886215090155233678338835315585902358466161154358954867539524707354802204778156525900239714070887109393566417472243571052623554989822238292874840717028013521043173917932234951517743356796419157545223334102400763852606952027059638410417822202798413392503507297188966227219213510957946462306315405912564431832641359863403083916199319235316009927647946882948881127840349379438885909751560110206991492619056933756824116002118024098290663660956825707141981580263168039800486542367606035171721039173331766425702528125008285293307866913632940335208968432883456650791650265537655781215377667695054510609706823220023880960522810624312602278125089480363019428090604396822512803862587257780224833664502207321849227343829894796051433488619838254629332967742703654471760624631113791441856022350309349755050780608062093128366068868103242281034479649178162769175434796688279912029046902641639200747722675003400549703987117088704894533990694990299638352130177582620910377146255944155259405817422936422030447957067773250649659498282911119426157868328727846020268588030389806687026326126765498969348636382209012353173843152638878421462559219000999947640025186741266298595286715841870118567100121513191786162197056524254903950812211941630829752636711141650715563864793663140134527769013623188295298326412515222879606691532647210916819866477139335794162217004330089437376857799848707818344273667290678912914301685775201307977569807511923739239509500647204)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [24015403003334267693638067280950338, 2994265859024761508383566475736319932475232307059359518548100936388155039780451590, 22068054025910384174595873383396616, 11419168571503912816293782937677356394781488455, 6277808204826867748256075661532951454983430038967213307231, 1897351107350941230415390102278356609246709445517949855031089717772764228658705776, 1203383348265909625718852542304647620867450, 5444082734993578353134168863381164074656090346270392858044, 9724148582267513058355504137342368970647025104, 3451261559077358889072256767946958400700434518948400589240871842002403, 231610242596550443165941171601370600023488394823400537932101575270709175727606, 652576565793804243214043660578603373091284457897080313, 1187011246311937448339259689011241905042940, 9724301044721388223770566035098090422913480191]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 468209774093576377205762674077184884678007599429380781673364035238315502714300957548010146817836324984031862353916308560480239630586987226714165462693427854605311387727217853883633425428104356289379037504375979861923305873075541151903266326228668698434186359288120915780925868840994087277594447346658466583102312874141850134308567825741624729464409204530067372458862417367491463750605246638230758970714914644486517482019733950916422223390983263488348901576612482881115870536640603029153319863458288906819146407847759006700845573523859146433680548253849055620745935081606801588120603335915796799282402137179735436941861901604090834389710812810801131900263714127242805758645687976834544784204188002358429671749530107049168648861769899467022842027945879294259385206272597696004881310788882666169233963276014518192659690746736608226932351662003445386553580055917178203251693301319442980805076778769566142289268623513966726713121876085710363120111544746342193414636188125279285430239672933433920875380867845959309083638091959891747841181330544956366251759830333572894463586447598336762322330178439497122952183851718412885380108552277104470445785470485322651007664252308863322902840975729974453417227267551366658957840733553607266101606391968407384601326856748506911710132587024039043551302434156547437138131470124316938062725202872859866210711444222579975752971170498317449634212721957736839173875606362272500855356940441217380359012521118114453577425021693872665080762197107626708963896496113203712214499886188298167654847053387863484895235471888111318738007686667488684942625144085023372641490777495613945125138123173070607194693464321491551198971021090069838782743762741119731021083039454878281797139401920111902556582660740388751995193269159314729119312590376799182650278587702613697164276707678194859754611386854647805638387827186712706749505639284147689914159876530177644696961251700211435562305199096311659947289219976659700594121254060474307420500276995000422206880294465238973931674899454911493173131827753284999560883373197695643593033526206988400347421301812644338312544284943642885631897434575543695013522917718850933910494379309236045228221740797659502102147399821035992508369098793183130145783037564192277401131179752203390977291582091260852331067053458364606344062798950860444957780295119006217818122638709019660260190316549658645698898259487246424454839255676586014462425810178176606359183762033978719216871357715838925853406200239515668548507055105782615128985547781561600045168845227389467361040033426883769405273252849732612268132495746734487919548865709384708340627621757569252474767162850959082023024354547818591578605489110191582450630526511386340664069579353665892367736363956907473806927546061881635275661577995688191911716759167659148912927498156981141349941109743841)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1187029856234104600385982681645239040226819, 15543100271418910559562875516997041803266814418972309464172568832235384328192636008024, 2179035620732868011873547531935, 20771366402055180401711710380766978, 51427804813941700593713771819277938319224258464864054716970803, 2971186669342558453410262529851, 2971186667128732985177879721789, 14898531221095979463317269803175672619704104767, 9902717899333058656380080407982212407618189162, 1187011244283419108393390027044624527800180, 2118545765133047220568832347217024470107059660534231193917742917883790999532321422856362649627889462222537950105247100796272766367743]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 24491728617303235642398532418231224490313029619443762399800231457720477519913866817268356845603624658648712186113657523974036899884255992492300002854030777118692104943514454193355991245280634758251708337473492580046697265558361927176201258059507404081996000743212632186883207339044170628906416723859432905431117964553887985919247331833379159764821618033446226533511279681105459959822655571985794148076623797230891981640739092741475154204676781157573483536959297461407845292674349999313145595500680291886740609935174505849035464135036514186325114878988422779972318606824798017556234219872215671080472704101247155802586324555083853043706528049779467230267619003917322689641540710762212212478197526590898850755476046570707652202769093924501716973287180769946269225549930898853499853387475610799653497471633325724447221187019154917447441497589546447035441695032688884596546273255621766961348045064941614647388101787530809351571464972299642139432107222830493376653037849773734179664942721488355738687844989839910416478242193656593894311366897921284069796181900595721138410807878271008648540067225835592966598072677677877624029262991330746904457030993372580743374457761369030752763477297839386357409186212447255197688552704392097955254803503409050707931299529884214371611696873382856755835503812459438584851104936913130401997070314937711197686708468383317616345499732185345460995416765701657816155057677172283300055132678195092507718600047398077890902851348594094083192265580718124062825069288121323854324293990557669740178538262232518282561476760485392979186966356996668145226984109802225065958342628335147727365204977193721807306401931843536621372454887761299104374168452327611219241283498602892419474769158395570357538384295994883104628394575186847182417635272122735260408832006772748248395843304434054401522828736362704013716565428427314338251189758963500039140153764316083609878404466236377932604989135805314096076227645199457388868306095804407711159242731063739557635921673570727263711314924790128086045682628188744133253918489433399604184991618731559597515199392908152448737483747604618499757937179355249825255717606616030830567605188573674007431072024294600622351836192991740013886351087652943963649620403238918999787256597929635260525061269540512178685173202314959275876231880616288032275262881504634291867947169681160427770826235327365521778863760339184640875453954328660293545859716065042567071718278455316529011489705548199720546465921177509115607617395609314129537813165635675575810374011008891014594906648420288146660721380805470117374684239251143551927226660876355458097284990403164481395649201886421722143522108379744975144499569547508857764124931367903257047619151019696737712640889021002815211269140133751048987905600239661889650789468467170089513597290883316715151448187565823973)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [289508495827982450282946742449162791116393499623680658366894917845966471837856, 1197938832667200711356298125125742469331127, 7258216194011797559698950397774651983712568793436791191736, 2179035620732868011873547532491, 766334009378279754425790525647101484190370223086319901, 766334009378279754425790486026971613157156981004253610, 696973397761134109362889677157998586247595, 231610242596550443165941174595256927141417267881496995248570186677906450626989, 1197938832667200701681349252914601553312179, 1897351107350941230415390102278356609246616876749472577141019680039701222286473672, 231610242596550443165941174595256927141417266988833254346298460795956605434316, 2208748597904583215632318478797, 3451254974246252345114101285553704465511179254407966297818012156967389, 202932469255711289233891012099051240200504911733551400767250590761819132760361067436325359, 149078876690059776998092535884286139020415842925042, 156864157261287199223302453703037893109, 149085656105692483913644391452936627576578131540472, 45060005831805258622790061563616799629796644348044542271599951893298952703]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 91926462824159561437912792046056138744886701867403452507298392367118825958565229480698302318509597572011464421510531064636802918702394877007773331930122597797319892073911350160124831382977695838364640651708917562071674356863227905221254787885606431278783933836524462100512570731701970132854237547236596733601212065587941744242943570802358874524859248920507363971661087701402535900481173115421822419298686456847473013062041955349688144105809688811330174142092772190645860738438790467406389804804605372836300549871027805160948495743485370452013951640546895681656236640412030563133889973448769259329836188048141953966154823686198676298835150404162521203154009152157147985213201632871732087574272689670547848250100992482847183205472470693232592406618647231323474330404575054216561790450551803330547082270261907132608101857495839418441446405100248143222894912117066544030560055154693170564859922424600236311170794053664229468939457406883717300131122350047223078083945387407213271927383458419663366163516136240044409041488963453239903146524560086110660328982778127696968620149542332281814230980789375379284905283097755202548822999228311277786049955768714392466580000608531369956647953294950710663915474063890567564066213260041982827725906727204051305589677550816645151728682906537998735587204773427957767997208941251277852816623932519020279109799824329783709097391945603222181051212900162508081071922802826831249330087835294563212348307027899050069649630089702059069658959635043558098964094867934705981518043225267940617576385468166590180663056218563713913169704815347011793640241722657937396076673914192070654592231322591705104671423794987765054416723189076228842645862815060655018054543069276415430973049563536526232939390542736938152191960802287047283839064301842538712171231230684414974414678864533717121834454381512622092234341745327179302220870461056669475430411964401422793182203539526416931183306356718532155171288518867475919533918526959415303975533044264229866837902447957661251527182694648070295353234790065473151539757703300374111220080767456330535222552292615931673068119861017097052155860756050468153214461550683468616741282072306822090828458039348976501280501623030578086352303630130903342416349048752338805432159213529147280670254220731031979919814594132502519787638070476913040619626693875227223389098279411333716829228946892883536683501641992810589918023903317434033596736710188853536041129019016009047306490248656887772235777316387529817363672718330852447283803910733958906347244463704511110390769728011451304733987056806450350808423420970107333746221738001769544777992491596887595861733772584791302195423713199686744212213325797227138220136397556722253590481601855006941530302438788677156656062296305558463101923115541756411193700739855176369632486263131250252556)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [60212208527737974405696, 362784944415142435086367781602299483883297182251361325340157268380477167286850, 421295773223419484493399315864703635581909158926549305052382378565, 1043079802253014755769868899039110833692850030657888820130303807362341757054927867914140007037, 231610242596550443165941171601370600023488394823242071934338324080990467177159, 51427706686326369013306503710720623128770433052420260173200079, 79660225316626493234830625082127213200122055506657, 15543100271418910559562875717864297337102323582726367228596721170457898017877112666862, 752720740754023254291980172065, 1043079802253014755769868926002349514466049399855115616829320792646840899822764320942784265009, 3351084952804145972, 17850382533080668709365656979258167, 15173025229983464511158774962010936, 1584726472981538507796528249658, 80392314201795223052785104217919743774065150409535, 9813514917209708148221977491538778959637134145, 1043079802253014755769868926002349514466097290341035312023111027782701814128811790102711712597, 1301393980296008099628418603436498260081511, 2535569614457565388069080415227, 51427804813941700593713771819277938319224258897277790276074492, 1862084285049006462235069856766, 1285031179854664101441491367699753051569151]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1098428339400258799506099270915916150609312476325004800596292937835710998425834067503066996090094206375846355490684295358109467184786899313104439824750964139390086165630146461056810517014261071960201968119990131401521121999423789266605202719279834013982154607598724256052834748411657068690599282623835311175332792477175143907776305214250343376584768484582208743177422449298425060667164380221130018822651480994198313356963072268699041108224297566903378014145280524011751363950921666988045270554070404438717261637933873477422125514232018837299066408685301083685220014831845840991304170328319299072328860890319431342646083420817210446400188113167143373849082721058355329731127718794200654714579542340871442771354655512483219230615351636504501234316489657564677981555638260171724262404461980735122349504034861532552683530192930543065375161005092648850789462901607227514447493704092852018940580010963045523590861927160479911666921484820658428924980480250989242302673146000653778911484636606958068036798113304820062379275024983221014489914955339001210725680666987932900117423408561664109643768870056009313766371400099343346797478781537848839629658186912270186474014598499528534787856321638639744603787672996304933089897009343309992373333480377102883765409056553412828275303278303800292204523058164789092790477911596129793228791612815680113457688923066514930396735867510813401724613823003496190349353415009260389048104186163797144835678235879065977969384677926327622769313284389261457286281810246002432941534208063981267301506369641612280493078478605356398483181563715275517252586410002068440658605884301551514941892460455246276883255180688496883832783730602340970542329082578766312066990124142487756285010059951620846184710935740041648289816410608499706689653108612801243417704527958500574080372734039797254124990074127991029421737936058071134945633419902927230162207554189772121868679854150491350074677071788748512948699544448405827547835766749072993665962900640818100052120395166676398731392920427898895250461310553009922337694984637493604205612707780243089111289648106568487221617091533699689061147206661076443339779294080834562664366718872987410585642295917448931434202697815192546107201221641912521188618300060813387584929651396035204931081098836377929539996621350224598019969145756583645771108554323781946339214611592444691502031867585826111043024325350603334502734354196833476994164479160035641341654330434013106360621483842103238653169994167812356600252525360191538667668737136302447278047789777533930486073661286006936375622421646843053558063825999291529007057327976455176256157582859195007639438984784899008746944733614430774201440608922718975004883063022576050147895885345369077386786429502083071210438298037521848264078979693051566886476706335190665520473605805296366240513911052682952929480698127212731359219849941787163251582250242967881962707775694617)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [15543100271418910559562875717913352168591280159396666013680807400183051516934529530893, 1897351107350941230415390077758427955392416930392567099413957751736787248812932124, 8386098439134141770852947902618874742041263164, 28272734691961724019279927443021570338136349236816874184968645513507519550, 147562157914664787188977175756691881028, 1393921535321757834402799540958217857023049, 156864157459297154200360060998560267356, 766334009378279754425790486026971613157156986372963428, 156864157657444936756098746479203531886, 271853087890112113547679543512110251121, 1897351107350941230415390077758427955392416930392485910355631956388176132756520062, 19392321039183884434080800395508863, 69999900590544460834953349052807309305219492771559617174769375855683665408242672510465126262177742072, 1140867475824735672025633524582194996332765974231065809192307194887605584488941090169243778333, 696982702600493519017820012839601997626690, 9813514917209708237341568406207384192792935748, 1197938832667200701681349144828210496421193, 421296577035810411263703218743524870711085128886193413169768611183, 1897351107350941230415390102278356609023631212140488724409424086259411379444006280, 15543100271418910559562875516997041810575036327485797146514157630990836969960521907608, 254228093638487671989827457954328194192350301333157296075194175818990833155516, 1897351107350941230415390028703596466391157099271501925482549561624017691019361752, 9345986361956234625233989833390829612220525135341013757338437338354003060393669171461042584436208, 1764284536094608656533324096969196239973480940647288709435796967150296357594627220966583057919]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 349686314517140688254334908792108392007779951984194283495126398761273052222278877011854702123194416576234478375694764061245444943367647993325899793168173043791797240942300138950455384823129080768916034406465099940091160836590932863536416260940182572751140929151478220331607881626767763261082622035785800294132259452437301887358274418876735843640741406141914167235709749799139564822440331529741889810495786979127411443772236798182938814192209028313702720002532695808719015103873352901728673382780990653886792491172831774620720963516591414990209036358235269653642066383676280984195891746576280685098108768716637708054688718280881607778819402980476369858724135598766832769820999368606507697962313439104921923572660965213805086896340030280605397643497924966188241535140586837302149949557879648914033964391040774516369501071188198113215204159939048326908265563820069630990444227046877006231517466755950091800653959773015510568800769825793045404295749605492724290164788784735080109868059632966907774596297736279454820942282503947099345464412179331009104682822032602674420526349790917746548566445216319061709715147613115332136671449924279867741591852535038416266278571850734679051986716515652569090394022313819676489278020274149751388949322102581283423598068164518113027148085454204929657515517768410216251001602079149840871724286963934935493766404851696518172090469542638959634798571203912024776511997031093424314139438785406171826838825581308124202776595214984847331238068758071435329211538759279723939458619901592130986434135756729563668419985409923958456765967298824056437597380239836720144884973056631776531090675501979327406537661393774962549241744370286096810407123186999581460930220450379688924729612082036673360095849898353986806952716000255081654103598734450349938103140953774287393940360624634560821106127674005364224953188145579401412675346036779684289674735224953758522349112318353291494959071385571233657131558081759713479036286759283284117304650519700737424412832146827094579814270884799181083273877524876633550285547010361383140102508499036681253301151182652970325496266992635103674698083137100067020061797805140574316588727612528420388471209765388576460661680853387997766296875767981963198588977646042127825591350365396472010883611471474984763953170915756394898430085609556281980507643606309075928935890320271287613813311571959805302568031541444064316073691857100265403928720989600774921433828547057505813622292707784521356280179331796286436867308890780081688366982234441076443510796846991336322514572814068317114405850981675272981531107634998251069629553962564618267560529476643822105438154402161730396203682984878655677916593157336039821915846056867541630023236149492771853926331218981209951293913366848813635799560296644179237196988350750438148316262812728504945650368090926529548707301360842124935672573745476)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [9724301047381791495017357685003238823485521504, 1187029858181503148604174435494069671837401, 1187029858100145688114432717200736236879583, 231610242596550443165941171601370600023488394823311413502680371601908527546099, 6277808204826867748256075661532951454983429964196932534035, 1296083041676219343840930480387898683124428914892783381, 1295952117392591113813550745191674431880984, 383170292934024854375744192723772197138398216743862065, 1296082676211454583156732945201374608968340444696166254, 183033165417017207874161767688796641925074245304238627648232032296436590606697106363531181, 6277808204826867748256075661532951454983430041163283349481, 20771346653048008259128016686039019, 2535494646297624477092943970286, 6277808204826867748256075661532951454983429999381841494000, 28272734691961724019279928539370843905905140560204243884785052078226063359]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1319748828877500000118220873098368957487662365072250226618906469896049415053197576752734668831180129474827872792491368747045940508848647767973507177245402169967458977148176222233472651724517706825742551074235013149515095371493685224019498921652183987462319978458508759388328764168987181873714466358539628444815186718946349241151274889297594335259025281104543160595845928772058411225609359594122202367381054358854854760786109985340337088580471740587400575357050098768095617998773600333378045728208153941908698494685021494868225034453344470774842074067087944635830645459445211879833981458851612957190546390323565928194892118864976179980842324539400167336416824511156291104623925604917685740535700818521600293928396489145640057432753484112079968757740391663794664617917314776836527803407973575885267363490862880347713271677056081989706131567914669127123979388854042306837236393733125196758852148422213902717799190130970044754769611633103241347967751344174209941050500902402824389206246012144152720624242017171885969881942832525506548649823732396299136818902410813555335605244019840870866843728947034040328685517911619308749686825663041517415670909546537214367959850494468302155861031214363587073629555034951181937900730002873793596148758655231798242593050133861323048865578293591270587219313420561398049371632385308978792650093590267977842611566003340139281036986436824675130492249783347457975449362467423845622465725591225581902238441360576681893670732630772663768659214000548034953694935339654219155169166883353464492229088431023618098994497113495422774012960602156235303116944664594550806008896855696002953034049870140708693601968473040422041811154015138663085271834176638225560538519957300493956494870279392148876109395614939157441839620905564518035302163891710503965764234356786547866675929324969964206157283096196426775661386242597094920999348292440904480509589765314401321909836799096340433925806504300585181527186417330729766113775433541806368501732489869399320884184006147201100330053876563610028334876331877371583727947248733285096753006906257211507758335106151151222924763323023907878170785603018001534324640342858707365801207873209467488650166046723859246731720384694461688978862894360804154602306088813318124388756678065247585678366510675758364147609926608703167632507511770712437227742927607770513236133224448198742791094712072389554164835674672027812770318343627927924155966716011217174303633484008072937620713777987598835329702559214873556561303452432123812271802919174373216488962609934381997686516302655042329707662660137123404912299328114203834984172939496073402436738208636921439043542752326203877097588788567723538910333871174316520118753709631400644796231274152197898710975529974738989576670293274877062563479276347504629757241310554427485095029362954224396382166856385194052072340486835373518121924329793281662913038934504)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [86238945171981733504463450288178295236468782612529, 139590088019492433168769442833036984305649240981655, 18336161110103917174305001492532065518568714334173369461121211344877027167788459376842, 93546632004184540335179502688839308246723263938766, 19148456746493051891543448723800271, 18986633224572425998730596078338260, 2060145019929407621592894685397, 14273173909762199323939141288564241091968123186, 6277808204826867748256075661532956293195555789890579808744, 421296577035810411263703311303653933894141261707843011913821667839]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 17428177072519582812973826148191671063274438334478655843374145059696289049236691631304947591542237927230486502968515953342116271765959424377422918005511516739139792906640285690781810188262675402995613618241857210348473579250837967612622718622495499829205167268258917463254236360505665203245438708936652989604619773642215924625502960171347149038565234103624383183309648461717354615774935665125143136781185022773818792714613807753487563726205574066803738011623983506917393743082142243484818229583977073886668704162502898717561227729991833701442887627130436037769034763825194555889209490881913735047896021276740682035532768884832015597960733933010725920979589034865813558692652974394227767848568976001593564391661682277149698411451780485533496417769893182046455960021136461662194625663234211231145571261583211112058660646916450902250609208591089604120386656668558990820251561343585859667655722391201572200616021200785135673413674722923150671519699630659058950068302439851388511694021049398109610617196464468585392651474504783783493649939865118040987369925120492675412311915113455200384398787798537334978568349755698418825784626719496358338848563942234717414243621883748132419352277902960150895524639857850493356617430829428702343079937771168044646989338338337164712974976026261434520379803898107754141460743299723618377581436411032435664017760908614100290037608259436824033744290964071900915060682271395201713360452378603663253912547736579425495366212045145291700659359642503082233486242620762047441311628245866890860210175017344257716171310109213839324038091757446092187550256413295413138417197536878890393136586506628525026613861261450772204582224217244986787392941288729647999085829600661197292017012339750524478521475255892731403748760477400587001739373541753654038777026456091320896851092980585849950656378418386985115849383116461293449533627369719184849478524755199938852559873464719565796585235623402757547553153428875756394995547110924245203189747044746554882524953936185428613369775161875142670901478521890174781012845980188791976114860615094058040504847455829489667582660842089885713562687798581166481984193027138638868604200467527321836168857281255766649279694941928210123732529865533589962215490047516156777066389169837541831534519640071273031973880421782942592760600813902000703968051286272401754470921139463841129524697600944723132816028818349051386031538058599451682976297942346439594518992254274615107548107395718780794935526979262898958603607642102145685492869714650658719516974810427476914221275989865195402430320762232914494438676463865128193338401401206499711291999550385505201577293714544177442483538558428390127058028899882528565216185685384633348050648403180672667509807677516648376246675429429488206224101068530186332331127569182704686443808795517207466972888483603610842832562965440917712271610947194484642130285117714199093795218872090033229)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [766334009378279754425790486026971613193192376435163650, 1187029857937886428213723251794465247740420, 1897351107350941230415390053238499301538271422568715632095256873288581811263816309, 244588337056218254407364587944131707510, 19428586273364641650425034458288427565725606656499446057276534102709441675470385201796, 652576564723183348778043789495658919265493917352346276, 766334009378279754427088906870864933871811012755735223, 6277808204826867748256075661532951454982835489046119858891, 51427804813941700593713771819277938319220273769981351802979046, 28272734691961724019279928173995434562545587042994037020742989671962526445, 1187011244283419103557686928734492044313331, 1897351107350941230415390053238499301538195196658933396699550699933979184961471261, 22068053988433240810515013111563084, 135287463403733385576823534371653157339564010442816242075537083301254587160901612854625123, 3451261559077358889072256767946958400700434509276994104381432750719873, 3451261559077358889072256767946958400700434509276994104381433556288394, 2060145017273076472787749061515, 231610242596550443165941174595256927141417268206015548906996913461062471205776, 11419190370845315714966794386580884635878572952, 6277808204826867748256075661532951454983267869795256124331, 6277814192599700477185038553056020135248878066879553291181, 128983229176759861872821559439508606046407060636598, 128983229176759861872821559439508588032008551154637, 3451261559077358889072256857177177070623240605834233034725678771651566, 24588800518339234495054855148312919590148353973684033382912955416197818964298252731391]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 36080670814936651492446923498678640349156771995756871069566998153366118735946348149176213224980488251971047969907771395686962860425782624743125765875837057617732101782004626781309746591250172973732627138231866355773272189011538471932324738652546534052917392330946827281080459019225505858423438202017444214726866116144484601141196039737656563387945127522738880220342780945586386883056196830880324107560782628330412780402737796977979676069616167877156725421803137062187138257998850217677456858799723493955849211089392170717643547490182267378656717279251974331389558485946319024839769862858007184357957578274184396316209228787615179600848505282839249825230802879052988522909052870182228213874065804139934201587869715222826289443657267853917604123618972915733561233363130144119927478523193161310835587731492979197370697432131859431853789838721771414461774881917314921694798552522028475982310275341500696506429729523448873498512979122632678350787907080611309280466921879178539781334284030723028337494649791977617753779425928053133013656779817527784685478938583022993081229017090949711805944447826697621734073212540373303885030015055813854449651770576883331599994442329765963630951033039392845632039499759671826111856186817098161235170142779189241401466419895589737418849930515550704248224532631297741614208605168823033425491304460081273798102754332476259093766670310336344586785795243955037354571976485763969905178759591549185703096367015075100496940331364130541238712527410144982937618031183925540446453566459341534472084005178719914358291497709832099477089006975981928267230183281241604000395958669194424032106999999457679798206617818557322333136713097727649045096008354056831772316151547671205518013438659374225525798737022471933809351857772674162151566494122432783637744908002779441322125654470788879594910935201256675656557158577518556543886386035861767643800397176728395548495279070805922137825081181302738765290355579533102623202091976067766753367837616107490673382802969250834823075478151063810601590122827216754618552169637659482629001633313085650993938637332770248307075218841563236278417252089003382342507817931148328950257966709240696289854131458294195510606330729078670882599357984844410134846947694162172163280819685333253859819679467278866799849067153554304535052300569497325909950977521277578590884790749600873987659569635424607563275676465713553248042510087251695516237225117946117059701832242184162711520303944787728453946853295288383791888903033767493573591967944632322570782155923896741353752878401711231235044154305307656861089348633081191580302170158924265578012438361952075332475985430509332011428360231865570978697927092937313847149052760515955828019608532493889544936309876554376800864322824068888643533639923277563975066977870135000284223745800076547898152332707541158183702723974720917301203371936)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1897351107350941230415390053238499301538265978050844897079841459294862902972433441, 93546632004184540335179502688839362327302993036434, 93546632004184540335179502688839308246716016182419, 21431963568472424754810729549749221295507404959581995530785402744201496132991362548895, 478750268451303939046196389, 231610242596550443165941174594525953277186211286430535933545266140550284657831, 28272734691961724509762321658359480524741006980819455352357979798748284326, 2297856097936553338147858564562, 93546632004184540335179505107429303665073952081363, 421296577035810411263703218743525195398004678908521789703852705270, 51427804813942432682729618944850850933954994014239794830198265, 51427804813942432682729618944850850933954994014239791071905279]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1778795975986064701289233401252328455522686952648561026297626767418890016876981675764314401705917702754627382691987087929682319619090550670351956475339332405964115614348702522154005364413616874264098748518760101589094129415026258502319435789209142391774337293254263943155472841510869268796925135092585585986194473722514138517757995144248134107133896786096997674891229787037232694785141541026749752084343574000208741691673233709452591197006155270168536775004950335412865757054145825078212403019666900178606974437552609800318384987013746196864808104580071164393309244126199413707717933163353009963026364244181179799907266977442704029241173243917532125439321222384051036723319795489833489423069647851378276489119910831492941769583307607924550315965351182589647779720726260513095738357100342548444857936367124459018607894764681899125245245795152353027677452878593705753689968217397576697116444522674022739631575414667936692151111075376179744412037330304635944241656016624755488838143090053135853387185840799820989991145476121544941878205962232932727203513880792411009990693313560670160141710229928795173304249183895618423410815918138755267357541755467858683409360459207070283914945554077514443229397966996265657955460237215079481143619548925991654687980704422599076307725735437406883698995305695213599385393647179656095381600877437737815072894456225863347357788238345810191626734934681240484024066478261930357232831838518518160987798489507129264673137588797509783053402516680749932710820680616749396819052060351452114790905319876775954287175192766219395378214206670407800903252712056250003255912150714757129613180285560169486895250125675325357638940447904043247139969280740883180662516974623711621290761798308049264620561077186622646810088678248864777719586442856545892583332116211868546401270198628612264047316764453368358168248673813706406830224700886269020508388764842737531927635703978114324559398959529926320632571509454170659104458467492508861889116733982557283113473470308791455998814356654997932811971414913055357274155738793618062503155474308200374013127297657801218592622941664734235049320660263431405264290137686043007918903215398767378188187249501886355003452803514048171985093819891083134573226106450644621152267725722772236874318128900841956891982423913384139709613110729872530184580337592787289208245083414380266589881811258883151807649846415101175944507801778092059178959557010581164353495103383892694502370145197439659563360261488079595146100547563508400819017468709359447372377338647343422490779679065263365069311286891735392304021852565266335722288646897697466006189266485428538369532914608602442749028807136605783109376955749149297824976263022662802178868255412586019036671952986785707872345114436155027624371052073524229144261526301796388888002282796516717357201831311470383573492162354831875701788230365455170468475436365243365109428848848865999078931179939384)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [144901105725115440444088661122376025634, 421298585708359758558296794977091742225368006588763277707669620425, 11419266602073308146384216636821204619959945055, 18094048720296182922698096250734433, 1197920223231870797607929748812515735521124, 1208826538856156389094795525587810258798437, 2327571497534934537014283749224, 259938974997882737368450924, 147559723748173881652111123637238024046, 16876708003262002384051355137886063, 156867727440763348162463707555383166852, 144903214867918747945845160468196247436, 447628667396181985166745331427418615293619751752820179874909570994, 5871929896120220858850646380625526107716730656844240028602205811370942271318529318677606518434643107992094647, 34682959615423629707192, 231610242596550443166333622171456842155354740704281022004092206858113659750330, 28272734691953287153206823695180834601921138547018444181637417831814809556, 1897351107350941230420614048662894958235285755396587424166235319637811580067268569, 231610242596550443165941174594525953168271260881980249783945186834617561663450, 28272734691961724019354769115884345258099087335778496221170623942698256354, 15543100271418910559562877525890300441825568730737644679559698927411230177963325048821, 69999900598699569087060669674180976108376436486605752515455189203188235315537584203351279874725169147, 573440005990318258463200885615484432301524427626611200487137580526537341571043283222310977171796303038463]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 25364110159298301996680877211886758616992818950984413512310077440752127470203663531744981221639062065429568006593592512609879522574688196176669644081234498744327487285138188738651307172303862672762991773992997722519255732180995342635421268641224247070392446799519032962197597237494401529899040613989719050629761891791030263627222586216987864236172836822160254278711875760982590550339494220671035495888347326501076066327219708521813320733927917741729285909757179924896825346425855135741503233217345969228904229756971907265919649838250508824183412452394931217503503639843158812043987473258596322494560352049558324588827540801834276112361275266819329297388157128474483589348660530891850894012787591894054806196102485829451916006373245385189181239429970726096121260288184375239366982093688752439793651688475799141773369079691211133573868122628110834721364219742288262550245798435762378493563806189127022640738854148556947615987850427273406590873617186364777492666831211450375397002732457657961343068695889473943334052760675915649014940338846049436980537841352764262676499253060332827875988543571112594496840943311231669426881199189362037939538551046000667924354109903275442690777670878343257156748470155587650387938956450947734840833228254420223252631047583707369008797271157642416893509929607344845245474137368369516001804386782123620537102153152006843305778530308111945521345905663140941568275341880928508998927937645386130062039967006730485600906932739856927462459343956355250904111302232323024583928125711037613624505659660885918492650816626954867364059129543379519159214212004252499787202805434837693128465722696765782123219069909139794084860857421738101857061400866631228623711137805909618262115789274320717778496373329830035023711508851378745592442701710262907196404190992289049682085622120665324540422295665744217398479436144948135499012562387844862461736607753681015407674955362903511972658157827496810782227239368973761349144398689371386706534895137874685664281479618114886449879104937662250390980726459030502711065573323946487221904093732454875542358502994114779596747095891705532803651691399481925812894915107953274091540646693530980551588363833605420146637505274365369457529255857460304240896762378155491673130908141130128771447734977595534540972992640145349151516609243962701762605701842029821032436099205710070252590695604868361318151920138552937831571941910130891702732030028124070195809487437483861189250913709177488731889921681210245295700945289081159201977954873048107903058428516319784964706715342208218147153638005270371128505130371272774754539187450810543639983931360623981192416257430750004404163331707565046548190868411518991535385404325413683679100258020480089468176460978215953717744536608968515342059544915292566983769071378004365086976551480535601446654048076034466770203636252583342114696009331380159844361127858275238970)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [421296577035810411263703218743526493472213266362657060733856565422, 1897351107350941230415390322984655815652535240797451984281183098289269994970204462, 20771346653048008259026861079415088, 1034583358044331439259095924807168682641715, 26288635799036747432109384316808024550252210031182747795676335725638597408210465376571, 9724126804197165933255825491231469373009709404, 51427804813941700593713781788893822313766563317578010416695645, 1187031187734057101261796801243773986949472, 1187027197778073363273159480575987211323751, 20770772142477224166873189696948584, 3451261559077358889072257436996552233636416593095871065511487487920493, 421296577035810411263703218743526493501948007888438219329470253432, 1897351107350941230415390102278356609246698553822129572867871516387539465290697090, 127329077423463715303939077880744323833437835697445973695643531304552630438334477076318617, 15543100271418910559562875717864297342948285421659254809868096011081740026481874618805, 3451261559077358889072257436996552232338312643721523874957011414731218, 24771051726871442639340023110191103468049269958410033853047008658687303489671578143214, 28272734691961724019279927443021570330823647871347883533976490944343099890, 10005331192842270136912181825141586666292746616602303416820, 127329077423463715303939077880744323833432354174232616731667418500655678007001669070899711]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 41888773699208332596376400543264669888678135191648351236044317135825112650267652264894887993814832619026609926407258687447842279800986464729073045193509003365088398246582768679160627602376698117205961415811961880839523876675172886977711549241962375335713248930327868029549583071611575963973664615596166069682945700063434642553953578312094498796921475328601419495155225121580132904855871682472063185574018284079728129650024048038565030418824912893386496495537711852790458010819669937920115009315237929883295920912626688939101695185011682228767550984173225508718403300835917216180785251110525330725281699662984960356471898529507924527375184600554611800456774401755676123940465664266805844332930992338644889347869461194072909896706864571464818721425072238621163255176193736619827645549075127047380045056377241171581345068669448111238967053200287176349513105517849233514056460848347718775826345981447400930288658707353338575942871300434284931370886936690932498956104227444866389434522771804178800179937404005880501648627524139163866849985702112124164130075084586521697800671438707817079440232646015661461981449452894848579053406830824907370827428890745265822781012521678139969696755118787206115071016779447051913001749736552582414673167230966199489666929626727994309447776089974552543661908362578871830908163322723692102861352851783302403155326025754202567479916762687337465425880288102417793754817217516547057914991363786887525619159575241647088331806295433277099782718415675466173435843707712926834749110026151492030247960758216829083605258425946614988281927654558488613247662967021839824793723694904043678021862601475568985374377621562732517533731415088724808214601493922155866888852585693004344532622957681364378587475864041328261463401316378009239103317524430364083996684253474904969964622465425804098652636964551058296332447245645276422191604359587992294599277566097865120608762849340502564180563959642466562721877985843760278203821879221131631737849731072076752726994479554587700314931634138849859615257283549008912301293749646766946619109933100687142997173761913511764169248737405345393565263264723471782763488169852825859839462307381780586669778199144011605650551523650774942853337637480551028917806874569090578801398441366115675803180365403530818828540464792302129090884215490808129697099040406366195422799810643945277843605444433777290772547872417253798508171589100807796748976199190288880387868786130115853977186862228682942962334778599488360783117497052987921562155633178590963408587569198556711240524311728579387460821171426917658339589845201373317703970139023271372304966054121206020496934860536249272678172995564599892113973663335038200813631129435097456289729469599361697439165837432514236262505528091408089911045082688005092559249654298535897354049821534120661008737113867455611783713248720721353505254552246427552)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [24771051726871442639340023110191103468049269958410033853047008658687303489672383449615, 51427804813941700593713781788893822313766563659851582096853539, 981857273292313738079527888432429347350117158687623719, 231610242596550443165941174594525953277174911225725037004934852726002968742444, 2535528502124396521007765998125, 1897351107350941230415390077758427955258590677142135244069452205355476822406744657, 231610242596550443165941171601370600007152182592845579593446473488591476771413, 93546632004184540335179502688839668607266589723222, 421296978868449097191624859639012291486340509508025875563277142616, 11419266602073308146384216636821204607611882073, 766334009378279754425790486026974565230727906884274779, 766334009378279754425790486026974565230758706094754396, 766334009378279754425790486026974565230745511955221085, 11419266602073308146384216636821213420616370782, 766334009378279754425790486026974564942471138426538591, 766334009378279754425790486026974564942471151580301920, 766334009378279754425790486026971612598616065988545121, 766334009378279754425790486026971613103104986429180514, 766334009378279754425790486026971612328371496748763747, 766334009378279754425790486026973679498751214401571428, 766334009378279754425790486026972794055022480592947813, 766334009378279754425790486026971612328371496748960358, 766334009378279754425790486026971613211204571625802343, 766334009378279754425790486026971612598616061693512296, 11419266602073308146384216636821204623986477673, 766334009378279754425790486026971613427386161912826474, 766334009378279754425790486026971613319286575105788523, 11419266602073308146384216636821204622375864940, 93546632004184540335179502688839308231318557870701, 93546632004184540335179502688839308244512697404014, 766334009378279754425790486026971612598616062767319663, 766334009378279754425790486026971612328397886101834352, 766334009378279754425790486026971613139133783448406641, 421296577035822394848519782516065373498755588327693987173662411378, 766334009378296107922041993014657051919004736072632948, 51427804813941701530497539919840532563238520096901324232772213, 51427804813941700593800907368484902757637821422782319501429366, 421296577035849333246877526125422603442448254185874931739070843511, 421296577035840353780996192810846303978157837909707931361035111032, 493702795001175754347084468539024429433112174965410953631275305593, 189997754812452210701474971091128133681307076868356240102056405388130204153020815163673210, 51427804813941701485896049524158648604051520253343679237245563, 11419266602073308146384216636821213420616370812, 5729660084056702822373640527131928066065775868720757315664960914672254, 47708915162313026530528643836025071615468630703857381528875074408331758207, 3666974043309522822485977755053413296485402310448973665554005739358849, 605597104899017765213622372954918511681275253856527426259229035138, 6277808204826867748256076959656716333767134693671198837379, 51427804813941700593713782454562673904152292493371757348571780, 4961051483332753532629994479246692447693006875965895235086119649364613, 4421852549989740736736654177489962955996408255723837771547889505684102, 4044413296649631779611315966271688127133395668855870708587317195623047, 3451261559077408018744688907035428144165275172786255116293796939745929, 2015940299685796880376689648196852331721773403739429455066939023981944658100537994, 9931337438820338081916514526420030481461757883246490897035, 11419266602073308146384216636821204607611882124, 93546632004184540335179502688839308204936453376653, 93546632004184540335179502688839308204936453376654, 11419266602067060490728870452030791689316485785, 766332547251905744687408988228152251122304732885699229, 3451261559077358889072256901778667468901461196238632521950811344390835, 45059561203332133157906716263423668846048532377200622549877200365087050424, 28272734691961724019279928539460074113942537583185711341680119945168997054, 1214272388551312946289798497851092000066241, 17688360950410404732143796786842306, 17525844145781701808674257547053763, 1034583355853385515835243902209332844710598, 20771346595014551691512135193414345, 10348732820587529465321964357802519838686333644, 207399332683152448689353960352339430172165519992673073789583690149497544423272700055014101, 27098557074284270877397181882911447, 1699015333340384859663187643206364611970391912767256926303612918944815588839554733064132643550, 22068054025910384102538279613876961, 1303853232014567122196646725583818080880002278294886332555893792519859855627203305223215303401, 3451261559077358889072256767946955739972684313235438963365417937226477, 144902241312250512616394278193687579377, 1187029856234074882567057119792423817202431, 44726983301246162865399703965310178345179671542012031584580489995384048385, 2371668074042599671151732880600999988634592044555809633562051793684252600264346370, 3451261559077358889072256901789559828362126156522224477883523433810698, 1187037169259770711731877616633569533119248, 6277754322183253790807470890745582932825479499233893436260, 421296577035810411263703235080403743772285290369082683897088985973, 10348732820583634608782641882969271070846897017, 93546632004184540335179502688839308251121042017146, 1187047800811710923859761106405836823743357, 24340129594994871579099974668274558, 3451261559077358889072256901778667468982590834653091179312054213692346, 15543100271418910937048209613404000027724786898920685574774838539455690020060674804695, 1187029858262404957690091270990930255825886, 9724301044721388154421747974515217103959378916, 13236032708219347920298677549545515702020731583625305403051651987137599239696373304319]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 181819531935160983991842908981727812363020902785742014198543544744629900197157374654990757356583727736658713451053734575372861513345847746639386197025086880053007404107065974891156354933994610064041018261476074840967867833390662403683252289012853305535757094587869729834360510890217435676396443448159257058703770967035976338317421719644371883916122986137084539212203136437720273947866267092416515212080495423763647559051662559789044348473042113183611633692902524749535286806949389256471622781614985910102610862973870665280636797775037913544048254998785846046374868111982721461435520456336318865014384428851725628851141139313867437395440681521971805289917555995541568755809941296831292133058865730258143740028125736967220905891835104888142515334864010724952220270809750177996477311818232186651649845014315726928981015435046917157187134117807480482328815891207172032068601387698177919203399386628947342737803170681653265601886538921506496223187865699364168911957843661152373709083176450791270633870294606774546757786006929808317330111124199075923353496600647649257598522267541085575884574308248845508393855395042306553143726840455648215207171202829210590187096810884899393649065006413216464429604870010678663477150828786698863993531721007564815430143463876189495776089640772277372494765084686361770208952682260777995115749557533401769209618187499903674047330017422668420095174776068075315766563360398544740843362819600564346855185383857193958397923443467625660353137530402207004137036328086282603769664406785260805897538003089003738984270169057645978389148180403711070800218367417948296716426779514935345070288541221863354326024161718514062492292809918097150540208062938082129721037114765508121664935061082705142451439515385625445062338287621758308749444775224314901107056515841646598075494690911471952932413971829660009541362033462866916510114910612826733514304149168440445618142258505331750108201328063400187236342587179458077196895737570695190001339163327051868639240315231336930851557596055987196419440253409527566905231743215119393060346430022124956054479405029802656749736297396125937013931811253064189169214268308693033191129575147552994023688067970392134980148256312229498636934108512509257672777558228023303341376017131460587408993340482729700452791374132854575223982951272446628052313323331887160899952844582802447014395265083468777316191305232137059776537464295143641138291647814642057723608326560925459717756962590870975918323618197358257312376719220147796224794425805364992033568893998722431573290289768277314840822110042683808681676907784469988468344398150372480553692866606040212217669118962908493321316394173293366662573678080320689017030571290043494883576850361523348051628575331878759804717077727040716470993942971783132919561901630837483163957759157700025195392312862090735882596693909160690525272522820708425269439959379493520378008740485796373877920404870433697155795579382248824459749203796571386473277873322707673778312609741222788123146636877961177462178766439702747413154472471567671550780722840738563303033867195967054540354974652173153214351031670667837928503573196193647128303482489228424670397948520088221379449588575701379018)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [7486886683664545758415329057683878128957045939133087276406381251984937787547735146398625773488359819240950800, 25962752021863695096846729762884838, 19428704862556976506074995757883394900049931282690367863442217333586436151696968699115, 124962442171621311898807423658462301455, 22068054008985422627951064696442214, 93546632004184540335179502688839308237915627769279, 20771623987893144151897621851491776, 2535586523479900099315469012419, 17688360950410404732077826089176516, 421296577035810420399337484354236560951834897878787388160625888712, 144901105497323588454614486901351796169, 28272734691962126489556491526434227357000554981844569010648278235397803471, 4421852549989740736736654177489962956239797161295218187982704698641872, 2357250625668369733126999461329, 51427804813941700593713772484297851822985182505337798368579054, 766334009378279754425790486026971612940920424262847991, 93546632004184540335179502688839668572065305775614, 2535528502124540741755401096703]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 488728836807221904294787951350665950487348047106074584207525946859588811453425360923335573098310728239216807615429198485672970240229804888808458304560834049273439700787671272009874122255493283728056833280592039129863873872349921750728394502559592006306617309400712735592992717630958702710177304557322563823229780544492923389545669491212977003780615363870632871634882067598693160482853854987161821307463653936473934150780862524101901452605361848624402706825191530859023153579889586166110736194012884820293724055229348338983948097061844463541601254771131135060912515939235112954713066609071823789848546677768059989525616953641302712357961162292343362155634385223538022959950745756583109157793176897402481683805712100522484504981080623479800481851497987870894471376238610395751400678612147155831062000780480851274758904702988287611906483420055871836485109611770419785979517816214365628813328923657898031485859273054402901053911440934510004452763293694507265590411227606772296894817971318790069286465531123992600184411023194103656368193750075234684999561278520470842935717342651984310939166723688638595697028333690723067535278040265926104612809699396574117123241282905189028146439973069360874618610505831117767136349217209855001465334875799387727792867801059852681564112390977458547493596247675152408646243454373570784305622505181541461665852353385605002178249522463282621731925463608221456671277768034376385973978929507813860823926374973974355459276768170024272386061938942511643589466054014551085832770475090947571447675094299697155535992509212699473009122735110546520395284079621486099300221245299684893564729205369408640565879842886963980267854624823227995517120901246185775550272056364247941149613147414726087117546468425815586255015680744186376031468447822031155552285666201290039734110622919371886984653376582715288156370817915347571790662771328592230217254218010834473815898235308795076782319597376654008319993990797532351254802554067090951590439324143666626486929409094840054154645198348351972022798697851929037342054565885907950698817974626727234233230894290401988607572710649938642066517083536166128463644557528094156248908082251670504796170861488411762280499774796553351266636916983298461008951755631497354867921060818112650423269817505353384807270053954340557298926893447454350016555223081316754542909538032250829834294361207051823216773645527856393945116200204757481343682854997582581390037221591373994104763840286768289907211306719074675031376754168842670536802235556730524185436132442609358022397291251683635750883908142518157270840036755150893173699112440353693667781177019079508796506808716533593304074427494299616228489954560195675207941527870553349366431950337845385415851037302657349169449004791913409071852605626456344464716175231810116897583189715860625365282886217140476930876352912189679327424296001939361871809006950060343613380748663704)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [5621570176677944207599336348862336521460039002129478125751636821691954, 11419277484462909657297508876429650707925061174, 93546632004184540335179502688839308220323441724991, 183033165713463049277535093821103641990743915174375926952118418176554567332737002863087197, 421296577035810411263703229635885873037269873183589033368241983171, 3451261559077358889072256857177177071840214913167195976654088332431067, 6277808204826867748256075661532955084269123606542950125289, 51427804813941700593713771819278136410180512171725658698338044, 2139379227073022200921264508681, 6277808204826867748256075661532975636451661627331007008676, 766334009378279754425790486026971612886846442140389285, 380877900070239285217383143834282155214999574794021544920981458869207355903916, 149084586274354170964922237153697689209527763685294, 3451261559077358889072256767946957736086288041044457416034806137245642, 4697613808744367908126210687213556436494404787739928018076394838014066398804470955873906160772695579477299199]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1047620550685829828226598754260068518845369431884149039413119039633899596942809726590971369917733828626887784653107452703880200750800067475584386574053491082690114947060055955953935337720048611880597681329732364602898421419068920836703220567267182242879773818710083583165633524948054975171798262191947441563825021810028534942419550562194984842378662595344597249339876119483147323089402046752555947988413925987788088235438172520469417960370966270658281195587824241869681538015709825495499030305752763598644875854860773292740969207026221522440076244294062806586964223454890809714301395420519963314167110746611283571305114699288740655330516856628618876516405414555725829241483057196980933376198411625895833497885248568500353431469537981936301969800259235446545563924969082370847969424069626559568973608245175526799081552311460410907229433122696157886769038541961513891413471883716254349610092316123024337666550533214998411600270272009402181211264820963861701008864501177337355950757944562841969668630566927867334421603132938118905935206918102755900066122616006808393948148094443781517194102910137563447776789732680856762811512831933039664492876002609540666982558843080283842499753273645325408974325398257397137491897018127845500664935683569179288181177350509638046595170938927704551982583613283682656570625605169224206998270952748560597997555482815193985552171835028973089506001517438404358128015181353692169207113061201371586182929050802483229586837336439853426201162829539236977333256439667206286909674555139652880457267049899380190819841742167184273476861631227868471108270277040504836235851493072991800175314395628064006676466191183027335317761509528529248029352561420568586192547841539230969992469328349567802530135626857747540412490840097351475072617532298728039049372285800782318919967740983895157138082855381941712278511578636510955116434391413996170158399393128457158488572588814612762560051858960551651805344795780371838938814053135891324515218317017685592315271477238475725994694472428586811718677986170038619268493830894035011313978162467580600509146087768497981459072709502387521613793673544662415866687970521971819483008163750270794617690493484853815278918467750236448799619406562090101279611192869530973897007689401656013967441632118111164337854992881640968025835863660097349933632071131713919290147317322211111832765971213930127732981903634082303470244827064589341894728647411752312112864596509771890620055249308531066741593432324257377195791833934232768668183468098219758479100648904757943335682860605036133939687151198976065258321619986596790602969627132688855596011048299664216141799281671200233018272081554323436819791460222605120743127663394495335498218855375366100805076688345025504814828405202415361267034167492333993619380594870737706972310109900648892067542726345734)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [493702795001175754347084468539024429433126682075246318186255503657, 51427804813941700593800907368322534536036980073050630184194384, 93546632004184540335179502688839308220327200248149, 149090205474066478627063658817185438561553394389346, 230932134889452249451286883, 6277808204826867857165046406182005371364941804017497887082, 6277808204826867857165046406182007789216581033275847299435, 766334009378279754425790604884936143367813934850462061, 766334009378279754425790604884936143367813943440396654, 54240436801945748667289476692175770786574906476903638742815087, 766334009378279754425790644506270955417670503986254192, 57856047401528476787258891399943386645883576701606710647476593, 6277808204826957114591017937831667580350442723033335353714, 93546632004184540335179524450242417499132694319475, 766334009378279754427170036509279540553480417777242484, 766334009378279754427170036509279540895817765963649398, 766334009378279754427170036509279540895817760594940279, 766334009378279754427170036509279540895817761131811192, 766334009378279754425790664304849103246452502444331385, 6277808204826867857165045107929527372000939911807941693818, 766334009378279754427170036509279540895817759521198459, 766334009378279754427170036509279540553440833748029820, 766334009378279754425790614793292160929314650742280573, 766334009378279754425790604875263998454628642397639038, 766334009378279768384956418292802201989720231293964671, 766334009378279768384956418273456879884452182818247040, 766334009378279768384956418273456879596215203959624065, 766334009378279768384956418273456879596215205570236802, 766334009378279754425790644500226326319597358112723331, 766334009378279754425790604875263998454699013826367876, 766334009378279754425790604875263998454699011141816709, 766334009378279754425790604887353995007043193199874438, 766334009378279754427170036509279540553480416166629767, 766334009378279754425790644489345255586806235262767498, 766334009378279754425790614793292160929314648057729419, 766334009378279754425790644499017400499982728938017164, 93546632004184540335179524451275525298639220986253, 766334009378279754425790664308475880705296389968449935, 766334009378279754425790604887353995007043201789809040, 6277808204826867857165046406182000534038259735635029873041, 6277808204826867857165045107909702195123319743042861093267, 6277808204826867748256077121935806252223523730818128105876, 6277808204826957114609629401521357329630091534028797596053, 6277808204826867857171693519716572789760587161592186818966, 766334009378279754425790614793292160929314659332215192, 51427804813941701485896060159443007795963309452636932358951321, 51427804813942432682729618947203739227596581179010621920530842, 93546632004184540335179502688839308176342976844187, 6277808204826957114591017937603863641612466345267556012444, 6277808204826867802719866400410989188098264042848549556638, 2238300916760732076941528502506355654122157511495772639297022869247683980442947999, 6277808204826867748256076878636022691232025981456233746848, 981801364120051349846444947738339083362501017095917992, 343786037657974416887745641673081597294194861373248858554657416124736950194610, 51427804813941700593713773813688156431346502850532700828160444, 421296577035810411263703235081733377485611103534065943149613634031, 2238261111021443975589945939458436292532871945533829431169813645977621540897772023, 15543100271419242247832802228254026676517982464556371157186632232910495792082528817661, 1897351107350941230415390739841404055858531411357092755636448444931445608841794047]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2872161961449241500371109649066024400290332483531225159473530248341862128216247546575100682939174491974382691076773235070320999898244973512424844110795781288852917610179255855567384141227236275728880634944547852453019753741623935871525670149954634102944317834248909610566478623587793081973125537785492758385253269493131899627914369867001102867689553365540011053956335196740974014921104196532594227866633329033144835532128710974523948225286656045604253928962233287529490840403030566395152195898016799389675558535027912232059024875452766920992244626106812327262852723673531098465981878318209843879041005485424388577442924031691512933623697012995938316830747363593797583852759236004288501119178986251007179925738287571738522104699557876134230691547444708284813043398965484018657458693809366124204985147404408237851895408271726995423632513769242356172647831786674267476562680219086197959225101295959189252611372884565201706933788825971596482490581345715492521654023518728253217740871090762855819865673423874065878648899722511270874275035962235080663365692276589267735062347854913763047522749294245847823543821138614302488961056764276701741153357548751731674507665438467939499433857826430781398132575430932248599789026076979760322782066572963273906832092910933450452057688474117851598636408725364375119903455176654834150427425231275625883316339059602659609421144279306528061604159966281289048722221934578672773495015984285998199483344858365152558569981206853935607444150655371605379582583543517524438110894573309044720214938272317801644486710054767434643773756272068015036652874636808868793446210061352237243637491242855992453851713928750695592593201070155426312448654075069275637384713225442093016494906150096636191246912423326957394974732496658008459403742969607242457423067385393873254261337986587038423233564407933327634777536510047534983008145706683485413362109668303700044268304562045625672005948267758765881990072455264671778971201555818375499178544205506653274955224010015309885353799229175732674229973927349326747228667316021417032427495365057388923308984581819541933643418964540223158840241874915518491527918763906843699268427459700954451205179603006102157886436360790289296649705335439448858890530194885214837274751927505431793777527831431317284673320475701612761435790131973479765475973410333167884141219945423354622954497119984369691657117561610585321382515143441600763085680041281453455306402447979869277135180006681568057746120453563098976270149352417793956033815007310653460726680659102256333281213165732360738825490478378127413507430161463771234135419857405042849577639249421165399771567548230170017031154494172999132579682746272722554443490006767228709806714489375884028229658166101965185744580986030436577463361629662435458991712942184801130103638753628814993020821270871528162828531167009289994283634563693041869682184997317632899983813088219859809789035464527790878582691330671711901253376667464721855631884667529925110337524127250908772599875194575418519850815489284195537390100350027212151123677066306157822992918229185203548670373359059891655880503965255080)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [29856974740725743986883367552930405, 766334009378279754425790515745999759902746368139022950, 11419266602073308146384216636821204620496818793, 4044413296649631779611315966271688127133395668855870744624910307807883, 766334009378279767720342420380998943432542047823680172, 766334009378279754425790515745999759902746373507732143, 766334009378279754425790515745999759902746368675894149, 6277808204826867748256075661532974427525842074277168239515, 4314012763321138177557986117158222641159428717501099843291903133963184, 766334009378279754425790486026974417422588135242421170, 35340392557126763950555022272295383206990279467386433989054926682852316094, 28272734691961724019279928539460074113941158270378224568700826247914017791]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1393202795220886439714177896205502350101556010354141296175872350135281846825364673628236425559035575064388984080956139745910956565545197746304287131842200024552701660522133909696216819352317503138311160580726076087194710906320799798979408125258124982009864041173795227740160486324614167929973804425821298764334745385616479862878444095658629827293424880226634893111625212429466697643186545196483529987749609784626927051955878203458296710524943955036549285769948126537402700904373480071401369897244285028776410855484414007186619558057875268276452673594180195601113334014701845464204922658429028231710053127378684938543810270847740399490816149011977366288133479536563344647808726061439667846379668747316994102194959231101801273780468014232650177132637154960360718016658442238897247941696301760500986818244755761261635999847643340781697851940934857474412066924351046441145159084618208589985028497218903845632020301147251750389814295030198572289621548145063283571161333001689684682280440220066960364808207122316828497398383756433256775650421305396360855004244771616939170630598609620180657255724251411110105561552991804925997229875446680155516132577014755666707531566285851978786644375398666777646667900178036193065711664430968172572359754417089916232031704143528352824574455919220757198503009158208320300769704997667747909031290279442523356607077321539081561849609076377405835786137095332068628982368089975933216490456553863908448811967937192686748230566046080182873253653889487057247403693965620862644792150773257488637197823444813247818456110226480455558531003030629753447431250467730844691369579398541099436680516932370483812157048630332899918208159326889169496438553639810938917542405125563001085822983962362827183485840475638059647776156740730957847324627483242949803838834965510764593610451151336186400385373571441852769231636022787258609707984403903449316749804425556330401229245417940166902185197506431187997116233591154396691739366125458315746333429342904894324829371219791810782016305313903551607259585879807575551070741416307655280422341712950357204231195996572631336917817918762187354669911329430080480084687978063178588376138219602234939865414666327246825153538789986472908791316125252394550040463174731217006619076919978182520031535270136403798714323974831048298134985299485428965607517510505830014673547208911615581170129270262811682243793760590872062247119715602493290630983469785664527440553381545300178022837458927754078273182065752873850655523154376367302179607565652418423156483019372446024117949751417620498405548505057425327924782262701014715497767248378664568203212689974101675640648625641023175381481000456160982883794111557138473224172707740761969113703480597270386771362886643612366990335494093613936650954801458344790800897218633954036262640682529461116498703974740887963711166416922694146936)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1393953442635901873337917069924463453099166]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 159 s34 21504 (Replay.Compact.unpack 159 21504 4619048539602271243490562005460169791458415678941787078780104261072835249067160762604188700097304554763968077616568607732287452885149968350633736215853756736694108514853628387514892612913938919872224466256617913753794190374719777573115539197199449517597668625921479990596531554577872965339916321959744794058064762439891707782207457377714128867893241134676024225016762820209831137106520804142007956418875007005490386582166163695798982205251035281640191289659713856954908684105379859705872096339906004888671302161956206419385963547313538246474107446746058696104535644799837511859709187596328068556400309760260572034906892488042142398562670440082806328012309820173622792017141127711554525964018183936916904894956026684042159223107675979194090023326792831287117281216174318986035092692156990938533245091510458683705548030227801559689506588219958532566680290261284382021633296255677)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert000356.Roots f) : Sat f 115792206567425340030221919006252407858551862344793641045474007125966630944768 := by
  have h := (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))) 21662
  rw [show get s35 21662 = 115792206567425340030221919006252407858551862344793641045474007125966630944768 by decide +kernel] at h
  exact h
end Public000356
open Q7.Orbit000356
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Public000356.last (assign z) (Cert000356.link (h.model cut))
  have bit0 : assign z 116 = false := by
    have eq : assign z 116 = true ↔ Seen z 51 1 := cell (x:=51) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 118 = false := by
    have eq : assign z 118 = true ↔ Seen z 53 1 := cell (x:=53) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 109 = false := by
    have eq : assign z 109 = true ↔ Seen z 44 1 := cell (x:=44) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 80 = false := by
    have eq : assign z 80 = true ↔ Seen z 15 1 := cell (x:=15) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 46 = true := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792206567425340030221919006252407858551862344793641045474007125966630944768 : Nat).testBit i → i=30 ∨ i=93 ∨ i=120 ∨ i=125 ∨ i=160 ∨ i=188 ∨ i=218 ∨ i=232 ∨ i=236 ∨ i=256 := by
    intro k hk
    have bound : k < 258 := by
      by_contra! e
      have lt : (115792206567425340030221919006252407858551862344793641045474007125966630944768 : Nat) < 2^k := lt_of_lt_of_le (show (115792206567425340030221919006252407858551862344793641045474007125966630944768 : Nat)<2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 258, (115792206567425340030221919006252407858551862344793641045474007125966630944768 : Nat).testBit i.val → i.val=30 ∨ i.val=93 ∨ i.val=120 ∨ i.val=125 ∨ i.val=160 ∨ i.val=188 ∨ i.val=218 ∨ i.val=232 ∨ i.val=236 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit7,bit8,bit5,bit9,bit4,bit3,bit2,bit0,bit1,bit6] at ok
