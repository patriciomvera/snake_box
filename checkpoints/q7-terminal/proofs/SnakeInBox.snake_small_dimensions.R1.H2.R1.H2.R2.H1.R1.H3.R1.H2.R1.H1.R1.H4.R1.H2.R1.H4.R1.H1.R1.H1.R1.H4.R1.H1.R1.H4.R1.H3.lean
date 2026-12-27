import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit003355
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 60 z).toNat +
  (adjacent 12 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 60) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 60 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 12 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,60,12,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,60,12,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 60 (by decide)
  have h2 := bound 12 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit003355
namespace Q7.Orbit003355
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
    (ports : Ports p a b c d e len = [0,60,12,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003355
namespace Cert003355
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
end Cert003355
namespace Cert003355
def RootsLLLLLL (f : Nat → Bool) : Prop := (((Valid f 4 ∧ (Valid f 1361129467683753853853498429727072845824 ∧ Valid f 57167437642717661861846934048537059524608)) ∧ (Valid f 25108406947392819186041555504221542509420207914052143284224 ∧ (Valid f 10889035741470030830827987437816582766624 ∧ Valid f 8744))) ∧ ((Valid f 2097704 ∧ (Valid f 137438954024 ∧ Valid f 590295810358705652264)) ∧ (Valid f 2105384 ∧ (Valid f 137438961704 ∧ Valid f 590295810358705659944)))) ∧ (((Valid f 137441050664 ∧ (Valid f 590295810358707748904 ∧ Valid f 590295810496144605224)) ∧ (Valid f 1852673427797059126777135760139006525652319754650249024631616492031858147594528 ∧ (Valid f 2975429016356685924523747567383381240971264 ∧ Valid f 713811682219520298560974767508049904244097024))) ∧ ((Valid f 46768052582424759922875946478703839931325894098944 ∧ (Valid f 200867255532373784630581128083003357147058157525185157136384 ∧ Valid f 716425050797473105960373484493125884108079104)) ∧ (Valid f 46768055195793337875683345877420825007305758081024 ∧ (Valid f 200867255532373787243949706035810756545775142601165021118464 ∧ Valid f 46768766032046541039295982328440765673828761206784))))
def RootsLLLLLR (f : Nat → Bool) : Prop := (((Valid f 200867255532374498080202909199423392996795083267688024244224 ∧ (Valid f 200867255579141836850945449602000778500731415149109674246144 ∧ Valid f 100433627789571276722388150533946108376024856780575407603712)) ∧ (Valid f 43556142965880123323311949751266331066496 ∧ (Valid f 33416 ∧ Valid f 8389256))) ∧ ((Valid f 549755814536 ∧ (Valid f 2361183241434822607496 ∧ Valid f 8421512)) ∧ (Valid f 549755846792 ∧ (Valid f 2361183241434822639752 ∧ Valid f 549764202632)))) ∧ (((Valid f 2361183241434830995592 ∧ (Valid f 2361183241984578420872 ∧ Valid f 7410693711188236507108543040556026102609279018600996098526465968127432590377344)) ∧ (Valid f 11370875573030079695092125881939966554013696 ∧ (Valid f 2854715888385684530240896205644606058566516736 ∧ Valid f 187072209798858547294839782911950972131745166524416))) ∧ ((Valid f 803469022129495137991484019935349425585368242507182218674176 ∧ (Valid f 2865692036413086321318370816981925173995241472 ∧ Valid f 187072220775006574696630860386562309450860595249152)) ∧ (Valid f 803469022129495148967632047337140503059979579826297647398912 ∧ (Valid f 187075064120019387351081406190642072116952607752192 ∧ Valid f 803469022129497992312644859991591048864059342492389659901952))))
def RootsLLLLL (f : Nat → Bool) : Prop := RootsLLLLLL f ∧ RootsLLLLLR f
def RootsLLLLRL (f : Nat → Bool) : Prop := (((Valid f 803469022316567347395615021601900590879804670018076259909632 ∧ (Valid f 401734511158285106628215744340503693564227728614703644016640 ∧ Valid f 174224571863520493293247799005065324265984)) ∧ (Valid f 33686144 ∧ (Valid f 2199023387264 ∧ Valid f 9444732965739290559104))) ∧ ((Valid f 2199056810624 ∧ (Valid f 9444732965739323982464 ∧ Valid f 9444732967938313683584)) ∧ (Valid f 33686048 ∧ (Valid f 2199023387168 ∧ Valid f 9444732965739290559008)))) ∧ (((Valid f 2199056810528 ∧ (Valid f 9444732965739323982368 ∧ Valid f 9444732967938313683488)) ∧ (Valid f 9444732965739324113408 ∧ (Valid f 9444732967938313814528 ∧ Valid f 9444732967938347237888))) ∧ ((Valid f 11462800812759569695365975751890014145729265664 ∧ (Valid f 748288883132693406010933534038733200116892129296384 ∧ Valid f 3213876088517980595903195296572972104732402281618640337895424)) ∧ (Valid f 748300256512744656628735717255052250781260179308544 ∧ (Valid f 3213876088517991969283246547190774287948721332283008387907584 ∧ Valid f 3213876089266269389615127193632012456011702642385754787938304))))
def RootsLLLLRR (f : Nat → Bool) : Prop := (((Valid f 11462768145652345285273483267927700695980965888 ∧ (Valid f 748288883100026298786523441546249237803442380996608 ∧ Valid f 3213876088517980595870528189348562012239918319305190589595648)) ∧ (Valid f 748300256480077549404325624762568288467810431008768 ∧ (Valid f 3213876088517991969250579439966364195456237369969558639607808 ∧ Valid f 3213876089266269389582460086407602363519218680072305039638528))) ∧ ((Valid f 748300301070678910724101877003176846326716860203008 ∧ (Valid f 3213876088517992013841180801286140447696845927828465068802048 ∧ Valid f 3213876089266269434173061447727378615759827237931211468832768)) ∧ (Valid f 3213876089266280807553112698345180798976146288595579518844928 ∧ (Valid f 1606938044633140426169858351505708803085829310167592218918912 ∧ Valid f 2787593149816327892691964784081045188255744)))) ∧ (((Valid f 537010208 ∧ (Valid f 35184372228128 ∧ Valid f 151115727451828646977568)) ∧ (Valid f 35184909099008 ∧ (Valid f 151115727451829183848448 ∧ Valid f 151115727487013019066368))) ∧ ((Valid f 35184908967968 ∧ (Valid f 151115727451829183717408 ∧ Valid f 151115727487013018935328)) ∧ (Valid f 151115727487013555806208 ∧ (Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783086096 ∧ Valid f 182735104638945483819667198318852193041774542848))))
def RootsLLLLR (f : Nat → Bool) : Prop := RootsLLLLRL f ∧ RootsLLLLRR f
def RootsLLLL (f : Nat → Bool) : Prop := RootsLLLLL f ∧ RootsLLLLR f
def RootsLLLRLL (f : Nat → Bool) : Prop := (((Valid f 11972621460414729288543630356206019813836984175034368 ∧ (Valid f 51422017416287688864742759537536247487304725117864955512619008 ∧ Valid f 11972804148108506615666935785979281361776624583835648)) ∧ (Valid f 51422017416287871552436536864659552917077986665804595921420288 ∧ (Valid f 51422017428260310277746627207719363606085687627448538321911808 ∧ Valid f 11972804103517905254347159533738672803917718154641408))) ∧ ((Valid f 51422017416287871507845935503339776664837378107945689492226048 ∧ (Valid f 51422017428260310233156025846399587353845079069589631892717568 ∧ Valid f 51422017428260492920849803173522892783618340617529272301518848)) ∧ (Valid f 5986402075801943544339407841337532664657873825955840 ∧ (Valid f 25711008708143935777965958668835716406886885316671859494748160 ∧ Valid f 25711008714130155140621003840365621751390735797493830694993920)))) ∧ (((Valid f 25711008714130246484467892503927274466277366571463650899394560 ∧ (Valid f 25711008714130246462172591823267386340157062292534197684797440 ∧ Valid f 11150372599265311570767859136324180753022976)) ∧ (Valid f 2147647616 ∧ (Valid f 140737488519296 ∧ Valid f 604462909807314587517056))) ∧ ((Valid f 140739636002816 ∧ (Valid f 604462909807316735000576 ∧ Valid f 604462909948052075872256)) ∧ (Valid f 604462909807316734869632 ∧ (Valid f 604462909948052075741312 ∧ Valid f 604462909948054223224832))))
def RootsLLLRLR (f : Nat → Bool) : Prop := (((Valid f 1897137590064188545819787018382342682267975428761855001222775287840622743132341312 ∧ (Valid f 730806614084590751539819578965772881998062288896 ∧ Valid f 47890485707854445962990782575609769619457767664254976)) ∧ (Valid f 205688069665150755325166566958961251100004590835569653014593536 ∧ (Valid f 47891216458629555271484004294702815811216329299460096 ∧ Valid f 205688069665151486075941676267454472819097637027328214649798656))) ∧ ((Valid f 205688069713041240977182037639693715575128440873903984251764736 ∧ (Valid f 47891216414071621017388638134954691215670872618565632 ∧ Valid f 205688069665151486031383742013359106659349512431782757968904192)) ∧ (Valid f 205688069713041240932624103385598349415380316278358527570870272 ∧ (Valid f 205688069713041971683399212694091571134473362470117089206075392 ∧ Valid f 23945608235260191150584638980983489046656018840289280)))) ∧ (((Valid f 102844034832575743043916251648569873243180899654711961515458560 ∧ (Valid f 102844034856520985869923986988936105480742824673879127134044160 ∧ Valid f 102844034856520985847645019861888422400868762376106398793596928)) ∧ (Valid f 44601490397061246283071436545296723012091904 ∧ (Valid f 562949953585664 ∧ Valid f 7588550360256754183279148073529370729071901715047420004889892225542876343354675456))) ∧ ((Valid f 7588550360256754183279148073529370729071901715047420004891101151362209497552670976 ∧ (Valid f 7588550360256754183279148073529370729071901715047420004891101151362490968234414336 ∧ Valid f 7588550360256754183279148073529370729071901715047420004891101151362490972529381376)) ∧ (Valid f 7588550360256754183279148073529370729071901715047420004891101151362490972529377536 ∧ (Valid f 7588550360256754183279148073529370729071901715047420004891101151362490972529365248 ∧ Valid f 191561942666775563440936264140319908418044339226148864))))
def RootsLLLRL (f : Nat → Bool) : Prop := RootsLLLRLL f ∧ RootsLLLRLR f
def RootsLLLRRL (f : Nat → Bool) : Prop := (((Valid f 822752278852164963741472561569795188738995876450753225712205824 ∧ (Valid f 2923050837969924577502038722081694422145389559808 ∧ Valid f 822752278852164963730496413542393397661521265113434110283481088)) ∧ (Valid f 95782432857412970107848719143175012664192719713730560 ∧ (Valid f 411376139330302972092037212099789656191964655096416490414407680 ∧ Valid f 411376139426082481894517934844268141704026262789568029618339840))) ∧ ((Valid f 411376139426083943396068153461254585142212355173085152888750080 ∧ (Valid f 411376139426083943394761469172278181442512996680547162956759040 ∧ Valid f 411376139426083943390580079447553689603475049504425595174387712)) ∧ (Valid f 713623846352979940529142984724747568193470464 ∧ (Valid f 572522528 ∧ Valid f 9007199827263488)))) ∧ (((Valid f 38685626227668134163120128 ∧ (Valid f 9007199290392608 ∧ Valid f 38685626227668133626249248)) ∧ (Valid f 38685626236675332880990208 ∧ (Valid f 9007199793709088 ∧ Valid f 38685626236675333384306688))) ∧ ((Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492018995216 ∧ (Valid f 194819320943399265234486865657843523932827680768 ∧ Valid f 3064991276551087771080217818756653197093564360612118528)) ∧ (Valid f 13164036458569648532059063514822327804317921754924725023033786368 ∧ (Valid f 3064991093863393993753094513326879935545624720203317248 ∧ Valid f 13164036458569648349371369737495204498888148493376785382624985088))))
def RootsLLLRRR (f : Nat → Bool) : Prop := (((Valid f 13164036461634639431103136565176157083157936032626825810409422848 ∧ (Valid f 3064991265133117118468280240321196269485041086132912128 ∧ Valid f 13164036458569648520641092862210390225882464827316201748554579968)) ∧ (Valid f 13164036461634639602372859689891342810152252366566242176339017728 ∧ (Valid f 13164036461634639419685165912564219504722479105018302535930216448 ∧ Valid f 1532495638721564234028592107224456377993468318717050880))) ∧ ((Valid f 6582018229284824266475552105899647100005090656909048649927884800 ∧ (Valid f 6582018230817319715997588631076561739425097795760099043615703040 ∧ Valid f 6582018230817319801632450193434154602922255962729807226580500480)) ∧ (Valid f 2854495385411919762116571938898990272773881856 ∧ (Valid f 2189426816 ∧ Valid f 36028799208390656)))) ∧ (((Valid f 154742504910672536551817216 ∧ (Valid f 36028797060907136 ∧ Valid f 154742504910672534404333696)) ∧ (Valid f 154742504946701331423297536 ∧ (Valid f 154742504910672536518262912 ∧ Valid f 154742504946701333537226752))) ∧ ((Valid f 485667223056432267729865476705879726660601709763034880313030473687199421967018229824 ∧ (Valid f 485667223056432267729865476705879726660601709763034880313030473687199421968075194432 ∧ Valid f 745023339148654023792548599364586212458124804096)) ∧ ((Valid f 12259965071950406459377834129627749521586374169262555136 ∧ Valid f 52656145834278594093982309434346274071872823752911016818949226496) ∧ (Valid f 12259964341199631350069340907908656475394615607627350016 ∧ Valid f 52656145834278593363231534325037780850153730706719258257314021376))))
def RootsLLLRR (f : Nat → Bool) : Prop := RootsLLLRRL f ∧ RootsLLLRRR f
def RootsLLLR (f : Nat → Bool) : Prop := RootsLLLRL f ∧ RootsLLLRR f
def RootsLLL (f : Nat → Bool) : Prop := RootsLLLL f ∧ RootsLLLR f
def RootsLLRLLL (f : Nat → Bool) : Prop := (((Valid f 52656145846538557690158601635761591187232880863719419968451772416 ∧ (Valid f 12259965060532468473873120961284785077940164344531648512 ∧ Valid f 52656145834278594082564371448841560903529859309264806994218319872)) ∧ (Valid f 52656145846538558409491438759565371240609009466264968705356070912 ∧ (Valid f 52656145846538557678740663650256878018889916420073210143720865792 ∧ Valid f 6129982537491675681260482378499965259308151300203479040))) ∧ ((Valid f 26328072917139297048507627168744702349622502374970472625046814720 ∧ (Valid f 26328072923269279211971160824106607518162077453470553480615690240 ∧ Valid f 26328072923269279206262191831354250933990595231647448568250236928)) ∧ (Valid f 11417981541647679048466287755595961091095527424 ∧ (Valid f 8625586688 ∧ Valid f 1942668892225729070919461906823518906642406839052139521251812409738976342803580190976)))) ∧ (((Valid f 1942668892225729070919461906823518906642406839052139521252121894748725630278267044096 ∧ (Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872304971776 ∧ Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687868010004736)) ∧ (Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872303923456 ∧ (Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872300777728 ∧ Valid f 14986274997984442271605295927018703997343105024))) ∧ ((Valid f 49039857322694544240879683619921896555019350841894109184 ∧ (Valid f 2937275925813437298738445818374859995741016817664 ∧ Valid f 210624583386154230717816975761867568317182944371392825782324690944)) ∧ (Valid f 210624583386154230715676104222808628495595515417218583077750571008 ∧ (Valid f 210624583386154230714962654601027512075559665680292840574883463168 ∧ Valid f 24519930128557987334452531298125571495490178155072716800))))
def RootsLLRLLR (f : Nat → Bool) : Prop := (((Valid f 105312291668557188172621793284389411182615719958139463454446059520 ∧ (Valid f 105312291693077116826475927905837031856774020272139786876721561600 ∧ Valid f 105312291693077115364974377687220045413335834179756269753451151360)) ∧ (Valid f 105312291693077116826119203094946473646756095403676915625288007680 ∧ (Valid f 105312291693077116825048767325417003735962380926589794273000947712 ∧ Valid f 67108864))) ∧ ((Valid f 22835963083295358096932575511191922182123945984 ∧ (Valid f 2818572288 ∧ Valid f 959110449498405040071168171470060731649205731328)) ∧ (Valid f 421249166772308461909569736932051666679269559968706640420393713664 ∧ (Valid f 182687704666362864775460604089535377457528438784 ∧ Valid f 9263120384)))) ∧ (((Valid f 9261031424 ∧ (Valid f 2305843018474717184 ∧ Valid f 9903520314283042208454017024)) ∧ (Valid f 673193984 ∧ (Valid f 2305843009886879744 ∧ Valid f 9903520314283042199866179584))) ∧ ((Valid f 2305843009884790784 ∧ (Valid f 9903520314283042199864090624 ∧ Valid f 9903520316588885209077776384)) ∧ (Valid f 31082702275611665134711390509176302506278509424834232340033950315980763005892372205568 ∧ (Valid f 3152076529341112397317224563529210008701295919104 ∧ Valid f 3151365693087909233704588112509269342178292793344))))
def RootsLLRLL (f : Nat → Bool) : Prop := RootsLLRLLL f ∧ RootsLLRLLR f
def RootsLLRLRL (f : Nat → Bool) : Prop := (((Valid f 784637720074698000974233095277653722557279691691108859904 ∧ (Valid f 3369993333393829977484739791372213251581338473362056821271055826944 ∧ Valid f 229076042272456377237747590061428050434619080704)) ∧ (Valid f 784637717152408350158780238810813200109438399947435147264 ∧ (Valid f 3369993333393829974562450140556760395114497950914215529527382114304 ∧ Valid f 784637717151697513905577075198176749089497733424432021504))) ∧ ((Valid f 3369993333393829974561739304303557231501861499894274863004378988544 ∧ (Valid f 3369993334178467691485071612189881093074927109942285212517195055104 ∧ Valid f 1684996667089233847272903538395480937166157031695755806767591718912)) ∧ (Valid f 730750818665451459101842416358141509830113755136 ∧ (Valid f 10880024576 ∧ Valid f 10871668736)))) ∧ (((Valid f 9223372047726411776 ∧ (Valid f 39614081257132168807643611136 ∧ Valid f 2290122752)) ∧ (Valid f 9223372039144865792 ∧ (Valid f 39614081257132168799062065152 ∧ Valid f 9223372039136509952))) ∧ ((Valid f 39614081257132168799053709312 ∧ (Valid f 39614081266355540835908452352 ∧ Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023556603920384)) ∧ (Valid f 3702280514879259931465193804751990383776844742656 ∧ (Valid f 3699437169866447277014648000672227717684832239616 ∧ Valid f 3138550871392766401411742723306910440864269115736096505856))))
def RootsLLRLRR (f : Nat → Bool) : Prop := (((Valid f 13479973333575319901032933563003663348521649444083377634055884374016 ∧ (Valid f 779288390590053360369394907178560668645732646912 ∧ Valid f 3138550868472617622135348806661657347370602066696996913152)) ∧ (Valid f 13479973333575319898112784783727269431876396350589710585016784781312 ∧ (Valid f 3138550868469774277122536152211111543290839400604984410112 ∧ Valid f 13479973333575319898109941438714456777425850546509947918924772278272))) ∧ ((Valid f 13479973336713870765803270670259752223718112986701989316976036544512 ∧ (Valid f 6739986668356935384707109241589214994053573628634174168102569246720 ∧ Valid f 2923003274661805836407369665432566039320455020544)) ∧ (Valid f 10771103744 ∧ (Valid f 36893488158190075904 ∧ Valid f 158456325028528675197858873344)))) ∧ (((Valid f 36893488158156652544 ∧ (Valid f 158456325028528675197825449984 ∧ Valid f 158456325065422163345244422144)) ∧ (Valid f 9160491008 ∧ (Valid f 36893488156579463168 ∧ Valid f 158456325028528675196248260608))) ∧ ((Valid f 36893488156546039808 ∧ (Valid f 158456325028528675196214837248 ∧ Valid f 158456325065422163343633809408)) ∧ (Valid f 158456325028528675195711520768 ∧ (Valid f 3665216676359302035803961440982848806953905291264 ∧ Valid f 12554203474438533602540483820973011201751014399158962356224))))
def RootsLLRLR (f : Nat → Bool) : Prop := RootsLLRLRL f ∧ RootsLLRLRR f
def RootsLLRL (f : Nat → Bool) : Prop := RootsLLRLL f ∧ RootsLLRLR f
def RootsLLRRLL (f : Nat → Bool) : Prop := (((Valid f 53919893334301279592999202248908166321831967214627448472438113828864 ∧ (Valid f 12554203474427160222489233203170827985431963734790912344064 ∧ Valid f 53919893334301279592987828868856915704029783998308397808070063816704)) ∧ (Valid f 53919893346855483063761145795038097489198833759076563400275120881664 ∧ (Valid f 3117153562360213441477579628714242674582930587648 ∧ Valid f 12554203473890470488541395226646629389482408266787987652608))) ∧ ((Valid f 53919893334301279592451139134909077727505585402358842340067139125248 ∧ (Valid f 12554203473879097108490144608844446173163357602419937640448 ∧ Valid f 53919893334301279592439765754857827109703402186039791675699089113088)) ∧ (Valid f 53919893346855483063213082681039008894872451946807957267904146178048 ∧ (Valid f 26959946673427741533347805826365974032950476391850635348700529950720 ∧ Valid f 26959946673427741533073774269366429735787285485716332282515042598912)))) ∧ (((Valid f 46768052394588893382517914646921056629127280328704 ∧ (Valid f 9044720089038848 ∧ Valid f 37520834297888)) ∧ (Valid f 2535301200456458840514240708608 ∧ (Valid f 9009535716950048 ∧ Valid f 2535301200456467812529123360768))) ∧ ((Valid f 2535301200456458805329868619808 ∧ (Valid f 9042521065783328 ∧ Valid f 2535301200456467845514472194048)) ∧ (Valid f 2535301200456458838315217453088 ∧ (Valid f 2535301200456467810330100105248 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186123377143971856))))
def RootsLLRRLR (f : Nat → Bool) : Prop := (((Valid f 3077758760035500484610121444999227815697192471062642688 ∧ (Valid f 12767678303733656929168860729440276447152043278204928 ∧ Valid f 862718293348820486197022786507396074983779320130746779109542223413248)) ∧ (Valid f 3065786138622496616939938328880446853187608888253349888 ∧ (Valid f 862718293348823539215483105270356085753247471137323519566387198558208 ∧ Valid f 862718293348820474224401373503528404800663201349784269525959414120448))) ∧ ((Valid f 3077010471197197951351742628395707906778566450183405568 ∧ (Valid f 862718293348823550439815679971690497557546986398377110523949128613888 ∧ Valid f 862718293348820485448733948204862816604962716610837860483521344176128)) ∧ (Valid f 862718293348823538467194266967822827374430867617414600940366319321088 ∧ (Valid f 1538908610050502304881295531211683647502708262473564160 ∧ Valid f 431359146674410243127741426005760613726698372135113043666798053949440)))) ∧ (((Valid f 431359146674411769636971585387240619111432447638401413895220541521920 ∧ (Valid f 431359146674411775249137872737907825013582205268928209374001506549760 ∧ Valid f 187072209578355573530071658587684226516509121314816)) ∧ (Valid f 36172283286388736 ∧ (Valid f 143486267424896 ∧ Valid f 10141204801825835355459893067776))) ∧ ((Valid f 36031545798033536 ∧ (Valid f 10141204801825871243519423676416 ∧ Valid f 10141204801825835214722404712576)) ∧ (Valid f 10141204801825871382057888776192 ∧ (Valid f 10141204801825871241320400420992 ∧ Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744493457036279872))))
def RootsLLRRL (f : Nat → Bool) : Prop := RootsLLRRLL f ∧ RootsLLRRLR f
def RootsLLRRRL (f : Nat → Bool) : Prop := (((Valid f 12308790173627061671558124920093859052070578371864559616 ∧ (Valid f 48825846699994360834314583014708895070416660726808576 ∧ Valid f 3450873173395281942543224631089317417574257377470776398246656507641856)) ∧ (Valid f 12260899687975046200877392455618735202032244040627388416 ∧ (Valid f 3450873173395294154617065906141157460652129981497083360074036408221696 ∧ Valid f 3450873173395281894652738979073846736841792902346926359912325270470656))) ∧ ((Valid f 12308041884788791805406970513582831627114265800733622272 ∧ (Valid f 3450873173395294201759262719886761990230187945593508442095796514455552 ∧ Valid f 3450873173395281941794935792819451266419850866443351441934085376704512)) ∧ (Valid f 3450873173395294153868777067871291309497723470469658403761465277284352 ∧ (Valid f 6154494468924891115248983250677215889255501422510735360 ∧ Valid f 1725436586697647101353157890438593540613087858596829919416420401152000)))) ∧ (((Valid f 1725436586697640971370994426904938178707919319021751419335564832276480 ∧ (Valid f 1725436586697647077407915064430858200246855621034904900249254782566400 ∧ Valid f 1725436586697647100979013471303660465035884603083117441260134835683328)) ∧ (Valid f 748288838313422294120286634350736906066036485259264 ∧ (Valid f 127314748520905380391777855525586135065716774604121015664758778084648831307550155771740416 ∧ Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977974103023026176))) ∧ ((Valid f 127314748520905380391777855525586135065716774604121015664779060494252482905916508985098496 ∧ (Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977692628046315776 ∧ Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977974034303549696)) ∧ (Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977973828145119488 ∧ (Valid f 192544071708522474055826254601373990141551176941830144 ∧ Valid f 49040839436808729834228137745017479217988860696544149504))))
def RootsLLRRRR (f : Nat → Bool) : Prop := (((Valid f 982129100460591332896396700878589988213851993145344 ∧ (Valid f 49232354611364571352629548605496620944884574096975724544 ∧ Valid f 192497303656302109734307257180020316883927252424720384)) ∧ (Valid f 49040792668756509469906618747596125544731236772027039744 ∧ (Valid f 49232214307207387585949401051752680181714687127451598848 ∧ Valid f 192356999499118343054159703436079553714040282900594688))) ∧ ((Valid f 49040652364599325703226471193852184781561349802502914048 ∧ (Valid f 13803492693581176615521876323705529559509891303232306872669785626247168 ∧ Valid f 49232167539155167221627882054331326508457063202934489088)) ∧ (Valid f 13803492693581176807037050879547047960920751782374033768383186057822208 ∧ (Valid f 13803492693581176615475108271485165237990893881878633615045861109137408 ∧ Valid f 24616574834127726794194457465269455925323135994801684480)))) ∧ (((Valid f 6901746346790588404009589989916707360976813994979687978795986363351040 ∧ (Valid f 6901746346790563884080936135782085913356139836679373978472564087848960 ∧ Valid f 6901746346790588308228618685885765999511885044731987902127323889008640)) ∧ (Valid f 6901746346790588403986205963806525200217315284302851349984024104796160 ∧ (Valid f 6901746346790588403916053885214641860143538412332469765040539342733312 ∧ Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910786747161641984))) ∧ ((Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910839523719775232 ∧ (Valid f 27606985387162353238438950932653877028857468846595501422808720568483840 ∧ Valid f 27606985387162353256397883052176012087744348071013187168340819656572928)) ∧ ((Valid f 11972621413014756705924586149611790497056583764148224 ∧ Valid f 2305886989678813184) ∧ (Valid f 649037107316855759453301719957504 ∧ Valid f 2037035976334486086268445688409378161051468393665936250636140449354381300916579336905035776))))
def RootsLLRRR (f : Nat → Bool) : Prop := RootsLLRRRL f ∧ RootsLLRRRR f
def RootsLLRR (f : Nat → Bool) : Prop := RootsLLRRL f ∧ RootsLLRRR f
def RootsLLR (f : Nat → Bool) : Prop := RootsLLRL f ∧ RootsLLRR f
def RootsLL (f : Nat → Bool) : Prop := RootsLLL f ∧ RootsLLR f
def RootsLRLLLL (f : Nat → Bool) : Prop := (((Valid f 2037035976334486086268445688409378161051468393665936250636464967908039727643362492925607936 ∧ (Valid f 2037035976334486086268445688409378161051468393665936250636464967908039726490440988318765056 ∧ Valid f 2037035976334486086268445688409378161051468393665936250636464967908039727643362424206135296)) ∧ (Valid f 2037035976334486086268445688409378161051468393665936250636464967908039727643358094879100928 ∧ (Valid f 784652729468153758514249466151559963671972336297085763584 ∧ Valid f 15012544821450627925604578494353623961986784269697024))) ∧ ((Valid f 220855883097298041212924732411527849254223737711114028943106514243026944 ∧ (Valid f 784652682700104151518505899961538008715699788352432635904 ∧ Valid f 220855883097298825850594887694228739834519120754769120680908082405965824)) ∧ (Valid f 220855883097298826039163674949211157952831352611154821008995122830901248 ∧ (Valid f 220855883097298041209931577061061753227558919066403046102932209583259648 ∧ Valid f 220855883097298825847601732343762643807854302110058137840733777746198528)))) ∧ (((Valid f 392428132016088898485700000221998028037602890565969510400 ∧ (Valid f 110427941548649413027088109883937096364309801606408240093450430956175360 ∧ Valid f 110427941548649020708229648217783153202379015073603216088275674548142080)) ∧ (Valid f 110427941548649413027064725859133598492526706595430761957176458629611520 ∧ (Valid f 110427941548649412931307138581212839291821276355859898509319758413824000 ∧ Valid f 110427941548649413025591532208704048350977392284052748673363278626291712))) ∧ ((Valid f 47890485652059026823698344598447161988226335056592896 ∧ (Valid f 8148143905337944345073782753637512644205873574663745002544561797417525203665459728550477824 ∧ Valid f 8148143905337944345073782753637512644205873574663745002545859871632158910572592352632766464)) ∧ (Valid f 8148143905337944345073782753637512644205873574663745002545859871632158905960906334205394944 ∧ (Valid f 8148143905337944345073782753637512644205873574663745002545859871632158910572592077754875904 ∧ Valid f 8148143905337944345073782753637512644205873574663745002545859871632158910572587954586271744))))
def RootsLRLLLR (f : Nat → Bool) : Prop := (((Valid f 242632655823127178868502941188226441791199297054703616 ∧ (Valid f 51070713226041444172974874365205652975181087534743552 ∧ Valid f 883423532389192164842719463586350329487451511232247272899660007428063232)) ∧ (Valid f 3138601751334356845006494156406539826019926387360186499072 ∧ (Valid f 883423532389195303390406929375050575231417208440232551362935110984794112 ∧ Valid f 1569420695417413359248093089100595324757046665653696593920))) ∧ ((Valid f 441711766194597651816519792593513690750327419028845567008905113643253760 ∧ (Valid f 441711766194596082541085945928897918102604272897625470988206088011120640 ∧ Valid f 441711766194597651816426256494299699263195038984935654463809224336998400)) ∧ (Valid f 441711766194597651815023214922462032461719501545528022764939529095741440 ∧ (Valid f 441711766194597651720738821294970823402563385617335172600896008883273728 ∧ Valid f 191561942608236107294793378393788647952905340226371584)))) ∧ (((Valid f 741070837121024 ∧ (Valid f 36894227019232968704 ∧ Valid f 738871813996544)) ∧ (Valid f 10384593717069655257799864472305664 ∧ (Valid f 36894194033884135424 ∧ Valid f 705886465163264))) ∧ ((Valid f 10384593717069655257766879123472384 ∧ (Valid f 36894191834861010944 ∧ Valid f 10384593717069692151252827519320064)) ∧ (Valid f 10384593717069655257764680100347904 ∧ (Valid f 36894088480767868928 ∧ Valid f 600333348896768))))
def RootsLRLLL (f : Nat → Bool) : Prop := RootsLRLLLL f ∧ RootsLRLLLR f
def RootsLRLLRL (f : Nat → Bool) : Prop := (((Valid f 10384593717069655257661326007205888 ∧ (Valid f 36894086281744744448 ∧ Valid f 10384593717069692151147274403053568)) ∧ (Valid f 10384593717069655257659126984081408 ∧ (Valid f 36894053296395911168 ∧ Valid f 10384593717069692151114289054220288))) ∧ ((Valid f 10384593717069655257626141635248128 ∧ (Valid f 10384593717069692151112090031095808 ∧ Valid f 252173338511623313118536595776198337343513224695250944)) ∧ (Valid f 12554454895823034837562403262724474679805148338315302273024 ∧ (Valid f 251425049717911381221477555424919036982746110245208064 ∧ Valid f 3533694129556768659418020051159146922479384102893085516680661789818486784)))) ∧ (((Valid f 12554443671490460136227991458424959418751557380753372217344 ∧ (Valid f 240200717143210046809673255909657983391788548315152384 ∧ Valid f 3533694129556768659406795718584445588067579803377824463089704227888431104)) ∧ (Valid f 12554442923201666424296094399384608139451196613638922174464 ∧ (Valid f 3533694129556781213609518203107659837352305932076305930894529318495453184 ∧ Valid f 3533694129556768659406047429790733656170520763026545162728937113438388224))) ∧ ((Valid f 12554407753626221091957873684666510583380066316555196039168 ∧ (Valid f 204282852904165776691899497460822611900724350138974208 ∧ Valid f 3533694129556768659370877854345401317949806044928989091598640029712252928)) ∧ (Valid f 12554407005337427380025976625626159304079705549440745996288 ∧ (Valid f 3533694129556781213573600338868615567234532173627470559403465120319275008 ∧ Valid f 3533694129556768659370129565551689386052747004577709791237872915262210048))))
def RootsLRLLRR (f : Nat → Bool) : Prop := (((Valid f 12554395781004852678691564821326644043026114591878815940608 ∧ (Valid f 3533694129556781213562376006293914232822727874112209505812507558389219328 ∧ Valid f 3533694129556768659358905232976988051640942705062448737646915353332154368)) ∧ (Valid f 3533694129556781213561627717500202300925668833760930205451740443939176448 ∧ (Valid f 1766847064778390606906900527983612061823572091627028553124978472811233280 ∧ Valid f 1766847064778390606906526383586756095875042571451388902944594915586211840))) ∧ ((Valid f 1766847064778390606900914217299405428669140421693758376149116134621184000 ∧ (Valid f 1766847064778390606882955285179883293610253542469340690403584035533094912 ∧ Valid f 130370302485407109521180524058200202307293977194619920040733757946114542495662656973827211264)) ∧ (Valid f 130370302485407109521180524058200202307293977194619920040733757946114542495676167772709322752 ∧ (Valid f 7067388259113537418711653775783146590187461173153201097736509377950515200 ∧ Valid f 7067388259113537423309140398380813165262502254604128648592726744501321728)))) ∧ (((Valid f 3064991081731777716716694054300618367246485443621945344 ∧ (Valid f 2317102145721073664 ∧ Valid f 2317102008284217344)) ∧ (Valid f 11259136509476864 ∧ (Valid f 521481209941628438084722096232800809229175908778479680162851955034721612740649309049476612096 ∧ Valid f 521481209941628438084722096232800809229175908778479680162935031784458169982705796990743085056))) ∧ ((Valid f 521481209941628438084722096232800809229175908778479680162935031784458169982705796922024656896 ∧ (Valid f 521481209941628438084722096232800809229175908778479680162935031784458169981552875486137286656 ∧ Valid f 521481209941628438084722096232800809229175908778479680162935031784458169982704671090837291008)) ∧ (Valid f 788469002543552212214262927986748721892897907353304694784 ∧ (Valid f 788468955776213441471722525409363217956566025931654692864 ∧ Valid f 56539106072908299335134475799273210131849030168853881631732676804827152384))))
def RootsLRLLR (f : Nat → Bool) : Prop := RootsLRLLRL f ∧ RootsLRLLRR f
def RootsLRLL (f : Nat → Bool) : Prop := RootsLRLLL f ∧ RootsLRLLR f
def RootsLRLRLL (f : Nat → Bool) : Prop := (((Valid f 3831285620930740581142230026319562864828224363491753984 ∧ (Valid f 56539106072908298550496805643990509241268734785810226539994875236664213504 ∧ Valid f 56539106072908298550496758876651738498728332208424722603662993815014211584)) ∧ (Valid f 836742565313488940510010456764597957240556308280438161408 ∧ (Valid f 56539106072908299383408085336548709170136961524088620915722959153610620928 ∧ Valid f 787702754773832891631436734413702710285813285360404267008))) ∧ ((Valid f 56539106072908299334368274796892660291563239173193373960979936233576726528 ∧ (Valid f 420286925466853028622399853425194188560329892537869271040 ∧ Valid f 28269553036454149693619685478382912952463105804939520397913217974455500800)) ∧ (Valid f 28269553036454149693619662094713527581192904516246768429747277263630499840 ∧ (Valid f 28269553036454149301300827017072177135902756824724940883878376479549030400 ∧ Valid f 28269553036454149669099756824885503141906043340799144952375765803613552640)))) ∧ (((Valid f 28269553036454149693236561593523252661050009018416514594370906978005286912 ∧ (Valid f 12259964326927110866866776217202473468985941774487781376 ∧ Valid f 9261652633695813632)) ∧ (Valid f 38281146596851712 ∧ (Valid f 2085924839766513752338888384931203236916703635113918720651407820138886450962377685716072136704 ∧ Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930603637481138028544))) ∧ ((Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930603637206264315904 ∧ (Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679925991951462714834944 ∧ Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930602511581235380224)) ∧ (Valid f 3199850689330830431637640512451962147334826277392126836736 ∧ (Valid f 13026399172424129037031399564552787683884788770691612672 ∧ Valid f 226156424291633194199688479264663203677537418602515442384551392263381450752))))
def RootsLRLRLR (f : Nat → Bool) : Prop := (((Valid f 1606438544250200032644629996127199181539906037945026478080 ∧ (Valid f 113078212145816598699769584296319569964883005646180508890239339691371397120 ∧ Valid f 113078212145816598699769490761642028479802200491409501017575576848071393280)) ∧ (Valid f 113078212145816597130494150451076626698641609725322190834099973711745515520 ∧ (Valid f 113078212145816598699386460412530345442999378770451217563784150047208243200 ∧ Valid f 113078212145816598675249655643892595923855413092833847921789008872816508928))) ∧ ((Valid f 49039857307708443467467104868809893875943767097951125504 ∧ (Valid f 37082639331768664064 ∧ Valid f 189153383372816384)) ∧ (Valid f 189151184383115264 ∧ (Valid f 2658455991569831745996765304910249984 ∧ Valid f 37073634331537178624)))) ∧ (((Valid f 37073632132547477504 ∧ (Valid f 2658455991569831782881246253074612224 ∧ Valid f 180146184151629824)) ∧ (Valid f 2658455991569831745987760304678764544 ∧ (Valid f 2658455991569831745987758105689063424 ∧ Valid f 37046612733772955648))) ∧ ((Valid f 37046610534783254528 ∧ (Valid f 2658455991569831782854224655310389248 ∧ Valid f 153124586387406848)) ∧ (Valid f 2658455991569831745960738706914541568 ∧ (Valid f 2658455991569831745960736507924840448 ∧ Valid f 37037605534551769088))))
def RootsLRLRL (f : Nat → Bool) : Prop := RootsLRLRLL f ∧ RootsLRLRLR f
def RootsLRLRRL (f : Nat → Bool) : Prop := (((Valid f 2658455991569831782845219655078903808 ∧ (Valid f 2658455991569831782845217456089202688 ∧ Valid f 2658455991569831745951731507693355008)) ∧ (Valid f 12618568283489728859722629421555645817916697932059780317184 ∧ (Valid f 64365561005205645473344695426947336448893106969173295104 ∧ Valid f 64364812727785313592698254188779273467583004222773264384))) ∧ ((Valid f 904625697166532776811013133096741612154722330340629892270249418193532616704 ∧ (Valid f 12615504040696835395428206847787979550286366517652875116544 ∧ Valid f 12615503292419415063547560406549811487305056414906475085824)) ∧ (Valid f 904625697166532789362151612788371362109584482701662106107722828877234438144 ∧ (Valid f 61300569934891849298275680421113005837251589815868063744 ∧ Valid f 904625697166532776807948890303848147860299756572963624639918003786627416064)))) ∧ (((Valid f 904625697166532776807948142026427815979653315334795561658607901040227385344 ∧ (Valid f 12606309067451640062278056765625077695184654082919773503488 ∧ Valid f 12606308319174219730397410324386909632203343980173373472768)) ∧ (Valid f 904625697166532789352956639543176028959434400538760251006010394144132825088 ∧ (Valid f 52105596689696516148125598258211150735539155082766450688 ∧ Valid f 904625697166532776798753917058652814710149674410061769538205569053525803008))) ∧ ((Valid f 904625697166532776798753168781232482829503233171893706556895466307125772288 ∧ (Valid f 12603244076381326266102987750619243364573012565766468272128 ∧ Valid f 904625697166532789349892396750282564665011826771093983375678979737227624448)) ∧ (Valid f 904625697166532789349891648472862232784365385532925920394368876990827593728 ∧ (Valid f 904625697166532776795688925988339018535080659404227438926564051900220571648 ∧ Valid f 6333804444548846799077019162879778175142499804449089781760))))
def RootsLRLRRR (f : Nat → Bool) : Prop := (((Valid f 452312848583266394707128604733324948358031200955703484543833011434469457920 ∧ (Valid f 452312848583266394707128230594614782417707980336619453053177960061269442560 ∧ Valid f 784637716923335095479473677900958302015100273567218008064)) ∧ (Valid f 39208373540259627008 ∧ (Valid f 39208338356424409088 ∧ Valid f 42535295865117307972130164284858564608))) ∧ ((Valid f 39199366341541756928 ∧ (Valid f 42535295865117307972121192269975912448 ∧ Valid f 42535295865117307972121157086140694528)) ∧ (Valid f 42535295865117307935236711321811550208 ∧ (Valid f 42535295865117307935236676137976332288 ∧ Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515259093883977063202816)))) ∧ (((Valid f 13341918151399841415624475142956741364375239819129832603648 ∧ (Valid f 13341906178961116105534132083146052356674278175187432112128 ∧ Valid f 14474011154664524441288279304864416882526517301575662257516940798719581749248)) ∧ (Valid f 13338853160500797342574121313677901350097537718342456967168 ∧ (Valid f 14474011154664524441285226286404098119566506532107511250940200341874606604288 ∧ Valid f 14474011154664524441285214313965372809476163472296822243239238697932206112768))) ∧ ((Valid f 787714680809167592619259161316869136260064307658755145728 ∧ (Valid f 14474011154664524428734087806712468369611644379746479037102726931190904782848 ∧ Valid f 14474011154664524428734075834273743059521301319935790029401765287248504291328)) ∧ ((Valid f 14474011154664524428731022815813424296561290550467639022825024830403529146368 ∧ Valid f 7161357648868348994820090052554199922990384117392164782080) ∧ (Valid f 7237005577332262221134544211819999383316282661769004873411715429158239600640 ∧ Valid f 7237005577332262221134538225600636728271111131863660369561234607187039354880))))
def RootsLRLRR (f : Nat → Bool) : Prop := RootsLRLRRL f ∧ RootsLRLRRR f
def RootsLRLR (f : Nat → Bool) : Prop := RootsLRLRL f ∧ RootsLRLRR f
def RootsLRL (f : Nat → Bool) : Prop := RootsLRLL f ∧ RootsLRLR f
def RootsLRRLLL (f : Nat → Bool) : Prop := (((Valid f 7237005577332262221133011716370477346791105747129584866272864378764551782400 ∧ (Valid f 7237005577332262214857442476524662471813674670949068759354127673422700871680 ∧ Valid f 3138550867693340381917894711603833208060401094268872032256)) ∧ (Valid f 46153029718781198336 ∧ (Valid f 46152888983440326656 ∧ Valid f 170141183460469231777840192697176948736))) ∧ ((Valid f 46117000923909718016 ∧ (Valid f 170141183460469231777804304637646340096 ∧ Valid f 170141183460469231777804163902305468416)) ∧ (Valid f 170141183460469231740946845287246200832 ∧ (Valid f 170141183460469231740946704551905329152 ∧ Valid f 170141183460469231740910816492374720512)))) ∧ (((Valid f 533996758980227520598755426542388028650676130589163192486760401955554931445188113936995565174784 ∧ (Valid f 533996758980227520598755426542388028650676130589163192486845472547285166061035510844779797676032 ∧ Valid f 15705062193279281079483164032580966960886826609735123337216)) ∧ (Valid f 15705014303524379839121791793338210930082980033965521371136 ∧ (Valid f 57896044618658097727490506807137582947091332667056650533453630528094119919616 ∧ Valid f 15692802229683104787281748715465606903776018206585620791296))) ∧ ((Valid f 57896044618658097727478294733296307895251289589184046507146668700714219339776 ∧ (Valid f 57896044618658097727478246843541406654889917349941290476342822124944617373696 ∧ Valid f 3150858723236670370477036645267476545040257230635020582912)) ∧ (Valid f 57896044618658097714936351226849873478446577518985916148410907724763619131392 ∧ (Valid f 57896044618658097714936303337094972238085205279743160117607061148994017165312 ∧ Valid f 57896044618658097714924091263253697186245162201870556091300099321614116585472))))
def RootsLRRLLR (f : Nat → Bool) : Prop := (((Valid f 28948022309329048865412608552396253960772273628618782866683074183896802263040 ∧ (Valid f 28948022309329048865406502515475616434852252089682480853529593270206851973120 ∧ Valid f 28948022309329048859135530762252399226449896054583415674161712782231551868928)) ∧ (Valid f 12554203470773361527671578846415332832241604377075488129024 ∧ (Valid f 48566818381563428864 ∧ Valid f 680564733841876926963787381148984803328))) ∧ ((Valid f 2135987035920910082395021706169552114602704522356652769947041607822219725780683280457705849880576 ∧ (Valid f 2135987035920910082395021706169552114602704522356652769947381890189140664244146655065133323124736 ∧ Valid f 2135987035920910082395021706169552114602704522356652769947381890189140664244146654783662641381376)) ∧ (Valid f 2135987035920910082395021706169552114602704522356652769947381890189140664244146583007543580164096 ∧ (Valid f 2135987035920910082395021706169552114602704522356652769947381890189140664244145502143633011245056 ∧ Valid f 2135987035920910082395021706169552114602704522356652769947381890189140664244142043379119190704128)))) ∧ (((Valid f 15741985757717018589164235456266369722779640605460234502144 ∧ (Valid f 15741794198697413627718746499295345599564254302381826637824 ∧ Valid f 13388072606947013302725814422563494816741257313786221559808)) ∧ (Valid f 13387881047927408341280325465592470693525871010707813695488 ∧ (Valid f 231584178474632390860529851062380220773158488960466229107008472987222207889408 ∧ Valid f 13339032752562308133920153154102054588298023701188211376128))) ∧ ((Valid f 231584178474632390860481002767015120565798316648975813001780625677702605570048 ∧ (Valid f 12603434892946681481908146581069906180161028922540082331648 ∧ Valid f 231584178474632390859745404907399493913786310075943664593643630899054476525568)) ∧ (Valid f 231584178474632390859745213348379888952340821118972640470428244595976068661248 ∧ (Valid f 14540413474168359243488546908495015261214855982129086464000 ∧ Valid f 115792089237316195438111398481394765459427628655931894467956156970386283560960))))
def RootsLRRLL (f : Nat → Bool) : Prop := RootsLRRLLL f ∧ RootsLRRLLR f
def RootsLRRLRL (f : Nat → Bool) : Prop := (((Valid f 115792089237316195438111302701884962978704884177446382406348463818847079628800 ∧ (Valid f 115792089237316195438086878554202412875024798021701174353734540164087278469120 ∧ Valid f 115792089237316195437719079624394599549018794735185100149666042774763213946880)) ∧ (Valid f 115792089237316195436542123049009596905799584218333662696646851128926207475712 ∧ (Valid f 200867255532373784442745261542645325315865670033207810064384 ∧ Valid f 38846776983896060233515008))) ∧ ((Valid f 2535301361607215030920049328128 ∧ (Valid f 161150756227926642917408 ∧ Valid f 2535339896117715247224993087488)) ∧ (Valid f 38695661256444231586676768 ∧ (Valid f 2535301210491487579091402489888 ∧ Valid f 2535340037788709733314349498368)))) ∧ (((Valid f 38837332250930320943087648 ∧ (Valid f 2535301352162482065180758900768 ∧ Valid f 2535339886672982281485702660128)) ∧ (Valid f 34175792574734561318320347298712833833643272357706444319152665725156783282509512090115524756766736 ∧ (Valid f 13218873219329986380392622916859946213672957102231476712293531648 ∧ Valid f 862718348185581233767387635654084582698562432591475482233121032634368))) ∧ ((Valid f 54836760760338043152880345436883643841901005150275622087426048 ∧ (Valid f 862731460800022387128036058064758086585399013767904749822657091862528 ∧ Valid f 13167451201913698691575291018940770480423077434417865158146654208)) ∧ (Valid f 862718296763563817479698818322186663522829182711807668621566885756928 ∧ (Valid f 862731509008163714897744324323620856820277089433994563306442150903808 ∧ Valid f 13215659343241468399841549881711005358498743524231348943205695488))))
def RootsLRRLRR (f : Nat → Bool) : Prop := (((Valid f 862718344971705145249407084581049433757707258377897482105351944798208 ∧ (Valid f 862731457586146298610055506991722937644543839554326749694888004026368 ∧ Valid f 431365756236561936415596052980488309215454475561247384325294601011200)) ∧ (Valid f 6609562151699700923811593618736307995180216012218346545128407040 ∧ (Valid f 431359174218332651591427433109202597684169560033198843724749497958400 ∧ Valid f 431365730525553228271751644314539349627587850621413477519517527572480))) ∧ ((Valid f 431365754629623892156605777443970734745026888454458384261410057093120 ∧ (Valid f 803469022129495137770981046170581301263462680132831240257536 ∧ Valid f 155358773736687023062777856)) ∧ (Valid f 10141205418094661226462326030336 ∧ (Valid f 616268826014488700387456 ∧ Valid f 10141359556136662091682101067776)))) ∧ (((Valid f 154754310826879708475424896 ∧ (Valid f 10141204813631751419147738677376 ∧ Valid f 10141360151154838933257397993472)) ∧ (Valid f 10141205408649928260723035603072 ∧ (Valid f 136703170298938245273281389194851335334573089430825777276610662900627133130037826999533214512447552 ∧ Valid f 52865851249054391579917239894885737879076695190963210092162318336))) ∧ ((Valid f 3450873383100696669515608889364565776747274115232683966235727118729216 ∧ (Valid f 209705414775798230958269609193487599752470802638405731337895936 ∧ Valid f 3450925833558461282958202579007259792294620439938401036593871355641856)) ∧ (Valid f 52660163179389240824647912303209034946077176519708763875574808576 ∧ (Valid f 3450873177412627004364853620036974100044341115714012711789510531219456 ∧ Valid f 3450926036032654859590977297294483427281108357735978253225768603615232))))
def RootsLRRLR (f : Nat → Bool) : Prop := RootsLRRLRL f ∧ RootsLRRLRR f
def RootsLRRL (f : Nat → Bool) : Prop := RootsLRRLL f ∧ RootsLRRLR f
def RootsLRRRLL (f : Nat → Bool) : Prop := (((Valid f 52862637372965873599366199526844021433994974096925395772822781952 ∧ (Valid f 3450873379886820580997628338324197735030829033511589928421407779192832 ∧ Valid f 3450925830344585194440222027966891750578175358217306998779552016105472)) ∧ (Valid f 1725463020050108392060773216130037486759838097685152290619231483985920 ∧ (Valid f 1725436691977191252764098736644894640634698435572958128217051071774720 ∧ Valid f 1725462917206073559485395581466241648408371597925816663396123190231040))) ∧ ((Valid f 1725463018443170347801782940609853465901615556824605271712071814217728 ∧ (Valid f 3213876088517980551083924184682325205053850720531324961030144 ∧ Valid f 40565440604619355733029591973888)) ∧ (Valid f 546812681195752981093125556779405341338292357723303109106442651602508532520152488589753575461093376 ∧ (Valid f 546812681195752981093125556779405341338292357723303109106442651602488250110548836919329628209807616 ∧ Valid f 546812681195752981093125556779405341338292357723303109106442651602508532210667478768408506736312576)))) ∧ (((Valid f 546812681195752981093125556779405341338292357723303109106442651602508532518943562770138946286387456 ∧ (Valid f 546812681195752981093125556779405341338292357723303109106442651602508532520152193441848396108267776 ∧ Valid f 546812681195752981093125556779405341338292357723303109106442651602508532520151307998132858049790208)) ∧ (Valid f 210628801549480553245309353017833260189621811583956902339814621184 ∧ (Valid f 13803493520350751346120008490893547414430376942014213411571962210156544 ∧ Valid f 13803703322181809799890383249464323476619762240837081693004539157807104))) ∧ ((Valid f 211450750359119026771249066628065764860811918415276800875071275008 ∧ (Valid f 13803493519748149579522887137565311629802440966068387288903414896918528 ∧ Valid f 826167022004653375413185485296763743515020861977583431773585408)) ∧ (Valid f 6901852074174415902271879331237792100759992631282347935791452803563520 ∧ (Valid f 105727383852114837123469047878934240643905758585280131461241896960 ∧ Valid f 6901746761882747345085181413297220716259433982833571286182731154718720))))
def RootsLRRRLR (f : Nat → Bool) : Prop := (((Valid f 6901851662798276571970368792582608747354126632245005426899019628544000 ∧ (Valid f 6901852074073982274505692439103531755920430215271334148182560913489920 ∧ Valid f 6901852073772681391207131762439413863606462227298421086848287256870912)) ∧ (Valid f 27607406674920550847643128457629719009141485581846925287670128972922880 ∧ (Valid f 27607406752053576972074661683643899441517290502912668989244185067388928 ∧ Valid f 51422017416287688817342786954917203280861611528501199376482304))) ∧ ((Valid f 9906089281649723286189252608 ∧ (Valid f 8749002899132047697490008908470485461412677723572849745703082425640136520304301502923260079464513536 ∧ Valid f 8749002899132047697490008908470485461412677723572849745703082425639812001750643076196476923443941376)) ∧ (Valid f 8749002899132047697490008908470485461412677723572849745703082425640136515352541345781738979868020736 ∧ (Valid f 8749002899132047697490008908470485461412677723572849745703082425640136520304301207775354900111691776 ∧ Valid f 8749002899132047697490008908470485461412677723572849745703082425640136520304282613457328600883662848)))) ∧ (((Valid f 220855883161776430223804172398986043433624636535655764890735337678045184 ∧ (Valid f 64478389025891984808908822105005477318895359909615607704715264 ∧ Valid f 220859253154908956798246131991429175625916195853393307088072626524913664)) ∧ (Valid f 3370057610915600333944401351954297297036636632902106952896551583744 ∧ (Valid f 3370867507689906865043274500848837242988307823210973480485543477248 ∧ Valid f 3370044956278501794395981459002820110381141770553530913402973585408))) ∧ ((Valid f 110429627014642060065334607835349649560525648475393505540067389016637440 ∧ (Valid f 1685465993039466378514040311038896216068867013303049507524029972480 ∧ Valid f 110427942017975363150347441148300507408516710100213079146327842635120640)) ∧ (Valid f 110429627014541626437568420944522073504662489759081850244996487058554880 ∧ (Valid f 110429626603265920735033097298001150496096186176055521523712945773608960 ∧ Valid f 110429627008214307888298646734575597766069162011650675956976740269555712))))
def RootsLRRRL (f : Nat → Bool) : Prop := RootsLRRRLL f ∧ RootsLRRRLR f
def RootsLRRRRL (f : Nat → Bool) : Prop := (((Valid f 205688069665150755269371147819668813123446446114004797505929216 ∧ (Valid f 39614723498973839068521070592 ∧ Valid f 34996011596528190789960035633881941845650710894291398982812329702560546081213522565836401994591371264)) ∧ (Valid f 34996011596528190789960035633881941845650710894291398982812329702559248006998888858929269370509082624 ∧ (Valid f 34996011596528190789960035633881941845650710894291398982812329702560546061406481937270317596205400064 ∧ Valid f 34996011596528190789960035633881941845650710894291398982812329702560546081213521385244781277180084224))) ∧ ((Valid f 34996011596528190789960035633881941845650710894291398982812329702560546081213503676370470516010532864 ∧ (Valid f 13481014629427999723032058734945652410185006598810257490309080416256 ∧ Valid f 13481002577392667780604992170229959851465487682287804119362815655936)) ∧ (Valid f 1029243817347883271495777092743779958486238876654202991763521536 ∧ (Valid f 883437013390966088437299860225858506827422832624230665368031067044315136 ∧ Valid f 883423533417632513117402526729465369611351325622787254218114695992180736)))) ∧ (((Valid f 13480192680618361249506119021335419905513816491978937591773823762432 ∧ (Valid f 883423532608539207833000922982937083518310643682090187712154322664947712 ∧ Valid f 883437012581069314130768761352709612287476880953040356501503478052421632)) ∧ (Valid f 883423532607735738810871427856316475071405373951596945351587107000287232 ∧ (Valid f 883437012569017278798826334286144896594918161434123834048132531787661312 ∧ Valid f 441718506805156565739326016418668166215995763934255687009691144531476480))) ∧ ((Valid f 6740610560483343501641238513723558757445500734877047451684584816640 ∧ (Valid f 441711766818489778079377349670471597607960010433533981434732959005409280 ∧ Valid f 441718506804754831228261268855357861992543129069009065829407536699146240)) ∧ (Valid f 441718506798728813562290055322075504146263769309550804602722063566766080 ∧ (Valid f 441718506393780426409024505885501056876290793473955650169458269070819328 ∧ Valid f 822752278660603021077484591278675252493785784456019190023716864))))
def RootsLRRRRR (f : Nat → Bool) : Prop := (((Valid f 3182875009454140874031104 ∧ (Valid f 158459498458805163588671504384 ∧ Valid f 10384593720243085533549394242043904)) ∧ (Valid f 3173430276488401583734784 ∧ (Valid f 158459356787810677499315093504 ∧ Valid f 10384593720101414539063304885633024))) ∧ ((Valid f 3031759282002312227323904 ∧ (Valid f 10384752176416998334772752683106304 ∧ Valid f 158459347343077711760024797184)) ∧ (Valid f 10384593720091969806097565595336704 ∧ (Valid f 158458903440628322013374578688 ∧ Valid f 10384593719648067356707818945118208)))) ∧ (((Valid f 2578412099646826286809088 ∧ (Valid f 10384752175963651152417266742591488 ∧ Valid f 158458893995895356274084282368)) ∧ (Valid f 10384593719638622623742079654821888 ∧ (Valid f 10384752175821980157931177386180608 ∧ Valid f 158458752324900870184727871488))) ∧ ((Valid f 10384593719496951629255990298411008 ∧ (Valid f 10384752175812535424965438095884288 ∧ Valid f 1083076241830559445715282450237943594099964817809602370993127424)) ∧ ((Valid f 53920973196667021630799194372565314608543183765492966998992543023104 ∧ Valid f 3533694130636631024908636466650035557708229062646158328065249187907764224) ∧ (Valid f 1079862365742041465208800016450322515177991848367333508334485504 ∧ Valid f 53920924988525693861090928113702544373665108099403153515207483981824))))
def RootsLRRRR (f : Nat → Bool) : Prop := RootsLRRRRL f ∧ RootsLRRRRR f
def RootsLRRR (f : Nat → Bool) : Prop := RootsLRRRL f ∧ RootsLRRRR f
def RootsLRR (f : Nat → Bool) : Prop := RootsLRRL f ∧ RootsLRRR f
def RootsLR (f : Nat → Bool) : Prop := RootsLRL f ∧ RootsLRR f
def RootsL (f : Nat → Bool) : Prop := RootsLL f ∧ RootsLR f
def RootsRLLLLL (f : Nat → Bool) : Prop := (((Valid f 3533694130588422883580866758383776694937994184570492238251765402848722944 ∧ (Valid f 1031654224414271756942541153680087637102325758553849723275444224 ∧ Valid f 3533748050478543308771938111862866810014659133654292913409162024398618624)) ∧ (Valid f 53920921774649605343110421631268756752586186126433711246344825339904 ∧ (Valid f 3533694130585209007492348777877294261150373105648519268809496540190081024 ∧ Valid f 53920770722473444998024476085341679622055265967915750367095295049728))) ∧ ((Valid f 3533694130434156831332003691931748334073242574728360750848617290659790848 ∧ (Valid f 877388172165408690490512792815336027260194271150701611086512128 ∧ Valid f 3533748050324277256523075045410838449149907523812161426006013912209686528)) ∧ (Valid f 53920767508597356480043969602907892000976343994946308098232636407808 ∧ (Valid f 3533694130430942955243485711425265900285621495806387781406348428001148928 ∧ Valid f 3533748050276069115195305337144579586379672645736495336192530127150645248)))) ∧ (((Valid f 53920719300456028710335703344045121766098268328856494614447577366528 ∧ (Valid f 3533694130382734813915716003159007037515386617730721691592864642942107648 ∧ Valid f 3533748050272855239106787356638097152592051566814522366750261264492003328)) ∧ (Valid f 1766874025677965740468673401154389056216466957315707874007283456236584960 ∧ (Valid f 26960899581410885375900433771285587513683581624634158325616449945600 ∧ Valid f 1766847065731298589828878734161602781784323943312821051707450714132316160))) ∧ ((Valid f 559936185544451052639360570142111069530411374308662383724997275240968736983741329988476602973149200384 ∧ (Valid f 559936185544451052639360570142111069530411374308662383724997275240968736983799358427818105173535096832 ∧ Valid f 7067388690235756444896114594385858217287583216211079910996720304668016640)) ∧ (Valid f 7067388709981811132750587100245488407975789276003910298599678664851324928 ∧ (Valid f 13164036458569648337239753460458804039900572551296307040379469824 ∧ Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935202269414550879210838163456))))
def RootsRLLLLR (f : Nat → Bool) : Prop := (((Valid f 2239744742177804210557442280568444278121645497234649534899989100963791871185465712172494391269571690496 ∧ (Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935202269119402974031486386176 ∧ Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947930250509257409358111242715136)) ∧ (Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935197433711272420694140387328 ∧ (Valid f 56539109459356677513707554778699970209506823954490218133798757212801204224 ∧ Valid f 56539106089363544987133112819107527077314532395172480591601419923954335744))) ∧ ((Valid f 16455246440467592796047758417188027635681816916434769050781876224 ∧ (Valid f 223788820662939554107573875419414191263506535986265831832706613248 ∧ Valid f 56539106296696918342349541757562825180632133318201027370783007424966033408)) ∧ (Valid f 56539106086072535872490700735511212558552811325736151845059007765448491008 ∧ (Valid f 28269554841572749088323554442780110891284017638733805567669920738658222080 ∧ Valid f 1805118599814990794431250226561220765258988473730086595302071992320)))) ∧ (((Valid f 28269554841572648654695788256244701441829736286335719422345183098201702400 ∧ (Valid f 28269553156576082391408567276448479875733590506676850651246514453778268160 ∧ Valid f 28269554736260457419766367745218895130790075290103281659483183268442931200)) ∧ (Valid f 28269554839927244531002348400981953631903157104015641194398714659405299712 ∧ (Valid f 52656145834278593348959013841835216159602290205185228161517879296 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739866115518904106087081836544))) ∧ ((Valid f 8958978968711216842229769122273777112486581988938598139599956403855167484740919886550678154322015944704 ∧ (Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739866114338312485369674727424 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791720059074890338021688700043264)) ∧ (Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739861279815625647570387206144 ∧ (Valid f 13743254062746712864081157108104403337377926521710558008960348061696 ∧ Valid f 263281532640415096242787335575634171140655571541768659804960587776))))
def RootsRLLLL (f : Nat → Bool) : Prop := RootsRLLLLL f ∧ RootsRLLLLR f
def RootsRLLLRL (f : Nat → Bool) : Prop := (((Valid f 226156437827553682710902982861870065742683192788064457341393549671113162752 ∧ (Valid f 13535920488524240902769630991102177173750101802640726946178423324672 ∧ Valid f 226156424347581152604605215023500293213914026550793507172604200515725688832)) ∧ (Valid f 226156424347580349135583085531217017618279775731608818010006299392073531392 ∧ (Valid f 226156437824263477065282700272697898358614662359400246711623281340833595392 ∧ Valid f 113078219045417607675659039550901452966452722083301728472131609601654128640))) ∧ ((Valid f 6899601010582327999504781915646199712564320401121798307855309209600 ∧ (Valid f 113078219045417205941147974804759815168635596673709383890832659039828049920 ∧ Valid f 113078212305430940887999090885574928904251013555073908806437984462134312960)) ∧ (Valid f 113078219043772103118337833510173731476601331459377278575947524874688266240 ∧ (Valid f 113078218940105316007101852854410672975488249645464919041031993483725897728 ∧ Valid f 210624583337114373395836055367340864638409160820740912646071517184)))) ∧ (((Valid f 159268723179309705992490450944 ∧ (Valid f 812407595513996544692977664 ∧ Valid f 2658455992382229896588644925963239424)) ∧ (Valid f 812398150781030805436104704 ∧ (Valid f 159230046997815003598190280704 ∧ Valid f 2658456150799869298889651979460542464))) ∧ ((Valid f 159230037553082037858933407744 ∧ (Valid f 2658455992343553715093942531663069184 ∧ Valid f 773721969286328411135934464)) ∧ (Valid f 2658455992343544270360976792406196224 ∧ (Valid f 159113990119131999197418487808 ∧ Valid f 2658456150683812420206647578688749568))))
def RootsRLLLRR (f : Nat → Bool) : Prop := (((Valid f 159113980674399033458161614848 ∧ (Valid f 2658455992227496836410938130891276288 ∧ Valid f 657665090603324010364141568)) ∧ (Valid f 2658455992227487391677972391634403328 ∧ (Valid f 2658456150645136238711945184388579328 ∧ Valid f 159075304492904331063861444608))) ∧ ((Valid f 2658456150645126793978979445131706368 ∧ (Valid f 2658455992188811210183269997334233088 ∧ Valid f 54196338099931242204416064996708896232111388470507586379249786814464)) ∧ (Valid f 276447979506051133062585906593819567162304669832428982628236918784 ∧ (Valid f 904625697442977542376610935462409102773306640037416531984703792104387641344 ∧ Valid f 276444765629962615093452804211282563885565913182037378133628289024)))) ∧ (((Valid f 54183177277348761074059376327172622110396731627988505305928668545024 ∧ (Valid f 904625751349706840219320876459199523352109183271843490140780115404819267584 ∧ Valid f 54183174063472672556090243224790085107119992871338113701434059915264)) ∧ (Valid f 904625697429816719794129805105720433237032518322759689465622718783269371904 ∧ (Valid f 263283943047481484736764134675008442170909070662956304812510019584 ∧ Valid f 904625697429813505918041287136587330854495515046020932815231114288660742144))) ∧ ((Valid f 54143685167973052129047657066791245698277145967213299389208301928448 ∧ (Valid f 904625751310214730843611931447480262970732771152257829365574198684452651008 ∧ Valid f 54143681954096963611078523964408708695000407210562907784713693298688)) ∧ (Valid f 904625697390324610418420860094001172855656106203174028690416802062902755328 ∧ (Valid f 223791833671772539725044874293632030051323409887750388092143403008 ∧ Valid f 904625697390321396542332342124868070473119102926435272040025197568294125568))))
def RootsRLLLR (f : Nat → Bool) : Prop := RootsRLLLRL f ∧ RootsRLLLRR f
def RootsRLLL (f : Nat → Bool) : Prop := RootsRLLLL f ∧ RootsRLLLR f
def RootsRLLRLL (f : Nat → Bool) : Prop := (((Valid f 904625751297053908261130801090791593434458649437600986846493125363334381568 ∧ (Valid f 54130521131514482480721835294872434573285750368043826711392575029248 ∧ Valid f 904625751297050694385042283121658491051921646160862230196101520868725751808)) ∧ (Valid f 904625697377160573959851211768179400936844981211778429520944124247175856128 ∧ (Valid f 452312875786749336945546708086413208052046767137350306136467271202950348800 ∧ Valid f 27203482948572222547901935058771034729061424996735134064217570672640))) ∧ ((Valid f 452312848826802669794906913425107111803239933024439027473692770644871086080 ∧ (Valid f 452312875780167318716261883923502322092641204641652506551730932295086899200 ∧ Valid f 452312875760421264028407411417642691901952998581859676164127973934903590912)) ∧ (Valid f 3369993333393829974333376885877453834214546573131854602337144274944 ∧ (Valid f 168398682084766837348518330368 ∧ Valid f 42535296033515838901961211448842518528)))) ∧ (((Valid f 168398530969039385520408363008 ∧ (Valid f 42535296033477304391460995143898759168 ∧ Valid f 168359996458539169215464603648)) ∧ (Valid f 42535296033477153275733543315788791808 ∧ (Valid f 42535295875059664989159988090401456128 ∧ Valid f 42535295875059513873432536262291488768))) ∧ ((Valid f 42535295875020979362932319957347729408 ∧ (Valid f 573374653997517877902705223825521735199141247292070280934397209846751986670064921550195645172951386423296 ∧ Valid f 57303102126171095499693464156164128902722074495319586210622690295808)) ∧ (Valid f 14474011211967575132100052338090635295035922068723864289755983162241101856768 ∧ (Valid f 57303050704153679212187334518043536850294254388913320538708952219648 ∧ Valid f 14474011211954462517658898977442212884362418181887283113326715572705042628608))))
def RootsRLLRLR (f : Nat → Bool) : Prop := (((Valid f 57289938089712525851538912107370032963457673212484052949172892991488 ∧ (Valid f 14474011211954411095641482689936083246241826129459463006920449900791304552448 ∧ Valid f 14474011158047733219816189036445422463783615638652856155170639249404611002368)) ∧ (Valid f 14474011158047681797798772748939292825663023586225036048764373577490872926208 ∧ (Valid f 14474011158034569183357619388290870414989519699388454872335105987954813698048 ∧ Valid f 7237005608090059110429878046848086872584847139341474408136874330892135301120))) ∧ ((Valid f 7237005608090033399421169903095022053524551113127564354933741494935266263040 ∧ (Valid f 7237005608083477092200593222770810848187799169709273766719107700167236648960 ∧ Valid f 7237005581130112443279238252272415637898397898092060287641069538517020835840)) ∧ (Valid f 13479973333575319897333507543509815336858186292527418409348577099776 ∧ (Valid f 198225753253481323832809619456 ∧ Valid f 170141183658694380522258820234106372096)))) ∧ (((Valid f 198225148790571516520369750016 ∧ (Valid f 170141183658540242480257955014331334656 ∧ Valid f 198071010748570651300594712576)) ∧ (Valid f 170141183658539638017348147701891465216 ∧ (Valid f 170141183500238659956639952361605824512 ∧ Valid f 170141183500238055493730145049165955072))) ∧ ((Valid f 170141183500083917451729279829390917632 ∧ (Valid f 2293498615990071511610820895302086940796564989168281123737588839387007946680255972380664724550980848320512 ∧ Valid f 67452728501780543230771766102538731569065431446034909955869099687936)) ∧ (Valid f 57896044686110620525496370584360450658025904233072590623780497762342745931776 ∧ (Valid f 67452522813710878080747247550056363359354151020409847268214147383296 ∧ Valid f 57896044686058170067731757141766761015331888685726265918063427404198509019136))))
def RootsRLLRL (f : Nat → Bool) : Prop := RootsRLLRLL f ∧ RootsRLLRLR f
def RootsRLLRRL (f : Nat → Bool) : Prop := (((Valid f 67400072355946264638153557907362347812007826314692776910069910470656 ∧ (Valid f 57896044686057964379662091991742242462849520476014985492438364716543556714496 ∧ Valid f 13532835167479263642168486747164921680892985017311906503489845460992)) ∧ (Valid f 57896044632190727191195090995757171302652094344900144195057494309963491704832 ∧ (Valid f 57896044632138276733430477553163481659958078797553819489340423951819254792192 ∧ Valid f 28948022350216648940244906563016285897076451348627723220119190545205978726400))) ∧ ((Valid f 28948022350216546096210073988004026620835267243772083007306659201378502574080 ∧ (Valid f 28948022350190320867327767266707181799488259470098920654448124022306384117760 ∧ Valid f 28948022323256702273094266768714646219389546404541500005757688819016351612928)) ∧ (Valid f 53919893334301279589334030174039261347432745170109673637394308399104 ∧ (Valid f 198689376305303534129899372544 ∧ Valid f 198072824137300073250799222784)))) ∧ (((Valid f 168981233214093636782079868928 ∧ (Valid f 168978815362454407532320391168 ∧ Valid f 680564734000954639826559809446423298048)) ∧ (Valid f 159077712899810594591476809728 ∧ (Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721043696563287464288317484302336 ∧ Valid f 9173994463960286046443283581208347763186259956673124494950355357547691504354122758099824089680890011058176))) ∧ ((Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721043695354361644673692604563456 ∧ (Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721043387078277642943253054488576 ∧ Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721038744803130322767222182772736)) ∧ (Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721023889522658898203923393282048 ∧ (Valid f 70770682753549090064021992088017809193549995477101819552828651208704 ∧ Valid f 231584178542242882098355683877439189479456386880011779326067697441093906857984))))
def RootsRLLRRR (f : Nat → Bool) : Prop := (((Valid f 57501334003310884540084320599875334721369213456632631534785468039168 ∧ (Valid f 231584178532132902098174193954439058821824025377397850167614982760680053014528 ∧ Valid f 231584178531923100267115740184064300251047963188012551344746701328103105363968)) ∧ (Valid f 231584178528763731517059024583126759420537850218445698482730227990473776037888 ∧ (Valid f 231584178528762908764780363983028685210608377379600576780229977239853966819328 ∧ Valid f 115792089299766795759164727022063837011982190368371601295949615376685376471040))) ∧ ((Valid f 62450600335593742014837430796043108620934722089208314388428179374080 ∧ (Valid f 115792089299766384383025396722014799907017453948949040444699490001375471861760 ∧ Valid f 115792089299661483467496169836827420621629422854256391033265349285086998036480)) ∧ (Valid f 115792089298081799092467812036358650206374366369472964602257112616272333373440 ∧ (Valid f 115792089293026809092377067074858584877558185618166000023030755276065406451712 ∧ Valid f 316912650057057350374175801344)))) ∧ (((Valid f 107839786668602559178668060348078522694548577690162289924414440996864 ∧ (Valid f 13310331302396408715715383656448 ∧ Valid f 4529271040081307485504058534619297953171040262986816176825406521868288)) ∧ (Valid f 7097367719807433938191807116478044559388385737505336223639268499635830784 ∧ (Valid f 862718293348820473429344482784628181558923922721754778198308934385664 ∧ Valid f 692771053024727367917948301737984))) ∧ ((Valid f 166197233418822358027327518795628544 ∧ (Valid f 43733945708464210161994966237184 ∧ Valid f 43733945707873914351773699538944)) ∧ ((Valid f 166805705706931908140045936334209024 ∧ Valid f 652206233818014322880412504817664) ∧ (Valid f 652206233817424027070191238119424 ∧ Valid f 166156668599615644982289982998708224))))
def RootsRLLRR (f : Nat → Bool) : Prop := RootsRLLRRL f ∧ RootsRLLRRR f
def RootsRLLR (f : Nat → Bool) : Prop := RootsRLLRL f ∧ RootsRLLRR f
def RootsRLL (f : Nat → Bool) : Prop := RootsRLLL f ∧ RootsRLLR f
def RootsRLRLLL (f : Nat → Bool) : Prop := (((Valid f 166156668599615054686479761732009984 ∧ (Valid f 3169126501160869314237902618624 ∧ Valid f 146783911423364576743092537299333564210980159306769991919205685720763064153087113717501259459451329957593088)) ∧ (Valid f 235737773657565194364568379920899650610283190830694765774769968019144704 ∧ (Valid f 56553987963468565699832176216101427342611332403741049055900967634221400064 ∧ Valid f 14881890560468020422188566112477581393390349046557671383792041961979904))) ∧ ((Valid f 14881890560267153166702960380429425025230221635889317066198182698942464 ∧ (Valid f 56761040353872282613455218891969738106184865672906160652555843360935378944 ∧ Valid f 221934280964184934045231241980788344966923618211669268038667768675958784)) ∧ (Valid f 221934280963984066789745636248740188598763490801000913721073909412921344 ∧ (Valid f 56540184470775185439512839078161316036967972831122023558164865434878214144 ∧ Valid f 56540184470774984572257353472429267880599812703711355203847271575615176704)))) ∧ (((Valid f 1078397866886892847365822440318119381870649016863819330095983355756544 ∧ (Valid f 28387745442643038111820369776946608981190430172778302297918283367487373312 ∧ Valid f 3450873173395281893717377931138512726235695690887019112793235737542656)) ∧ (Valid f 2647488278576657105025864644427776 ∧ (Valid f 664665337741767179742664146619990016 ∧ Valid f 51339849311604474002051302424576))) ∧ ((Valid f 51339849309243290761166235631616 ∧ (Valid f 667220921351827290216081500282028032 ∧ Valid f 2606923459371714947419404964462592)) ∧ (Valid f 2606923459369353764178519897669632 ∧ (Valid f 664624772922562237585057686940024832 ∧ Valid f 664624772922559876401816801873231872))))
def RootsRLRLLR (f : Nat → Bool) : Prop := (((Valid f 10775030104301133154706555666432 ∧ (Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612287607641194082826533478076514304 ∧ Valid f 900893577829505779378592976147847978590258818023615770028558240087801856)) ∧ (Valid f 226173894337073507801249024320869958746594455669665032930533348904896823296 ∧ (Valid f 17470045441117083609073720914159701722687450887067392464646535859142656 ∧ Valid f 17470045440313614587131297985967076250046941244393975194271098806992896))) ∧ ((Valid f 227043514376769118838465803559516863953603295400158501636483826957095534592 ∧ (Valid f 887090085136728120825852959561064908731527181380536098415124588057853952 ∧ Valid f 887090085135924651803910536632872283258886671737862681144749151005704192)) ∧ (Valid f 226160090844380730142696284304283175676735724033021953258919915252866875392 ∧ (Valid f 226160090844379926673674341881354983051263083523379279841649539815814725632 ∧ Valid f 3666552747535956034391281399184006391315304601314303580837446777044992)))) ∧ (((Valid f 113530276531531780755919174840199604848404367364196698032007645897278095360 ∧ (Valid f 13803492693581127574869511724554050904942782763548076451172942950170624 ∧ Valid f 2668891291310910530240734981347344384)) ∧ (Valid f 10435299741088229166086600077082624 ∧ (Valid f 10435299741078784433123059809910784 ∧ Valid f 2658506697593850319716639727979331584))) ∧ ((Valid f 2658506697593840874983676187712159744 ∧ (Valid f 50706024018573909027806441897984 ∧ Valid f 2668883685407309160864326001128112128)) ∧ (Valid f 10427693837486859789677619857850368 ∧ (Valid f 10427693837477415056714079590678528 ∧ Valid f 2658499091690248950340230747760099328))))
def RootsRLRLL (f : Nat → Bool) : Prop := RootsRLRLLL f ∧ RootsRLRLLR f
def RootsRLRLRL (f : Nat → Bool) : Prop := (((Valid f 2658499091690239505607267207492927488 ∧ (Valid f 43100120417204532618826222665728 ∧ Valid f 2668881150106118149138488747012128768)) ∧ (Valid f 10425158536286403330876825474695168 ∧ (Valid f 908176645661956521815283502271515809698957850766498570440893493774966063104 ∧ Valid f 3550948495426958944723699871692613519470777891386708288618684298815340544))) ∧ ((Valid f 3550948495423745068635930179979843017580215852816014619537182550606741504 ∧ (Valid f 904642951532402967032205425250581056591487565297952376930637846958051426304 ∧ Valid f 904642951532399753156117655558868286089597003259381683261556345209842827264)) ∧ (Valid f 17254365870190285557853159045089910109930384269821109281535733692104704 ∧ (Valid f 908174057507076475353863214238067455814413181600634006545935307828382138368 ∧ Valid f 3548360340546912483303411838244259634926108725522144393660498352231415808)))) ∧ (((Valid f 3548360340543698607215642146531489133035546686951450724578996604022816768 ∧ (Valid f 904640363377522920570785137217132702706942896132087813035679661011467501568 ∧ Valid f 904640363377519706694697367525419932205052334093517119366598159263258902528)) ∧ (Valid f 14666210990143824137565125596736025565261218405257214323349787108179968 ∧ (Valid f 3547497622253563662830730782599788429038672623534973832247166874165444608 ∧ Valid f 454095224577326658409473819026314880548170777798141153178448724123273134080))) ∧ ((Valid f 454093930499886635178763675009590703605898443215208871230969631149981171712 ∧ (Valid f 220855883097298041197912187592864814479084524216769223218767087202729984 ∧ Valid f 42546332031242894898091256227077029888)) ∧ (Valid f 11036166125738080896882126752841728 ∧ (Valid f 11036166125586965169465482478092288 ∧ Valid f 42546329495941845557359905062317457408))))
def RootsRLRLRR (f : Nat → Bool) : Prop := (((Valid f 42546329495941694441632488418042707968 ∧ (Valid f 11033630824537624438114317718519808 ∧ Valid f 42535947437525976358561647063065427968)) ∧ (Valid f 42535947437525825242834230418790678528 ∧ (Valid f 651572408668425639856318466490368 ∧ Valid f 42535944902224775902102879254031106048))) ∧ ((Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423102114462374245186845619317255438336 ∧ (Valid f 14477766567395471843467211062619549968133063042874552716516525809482415996928 ∧ Valid f 3755412730998837538254224222378829261269876872762922080128857864004435968)) ∧ (Valid f 3755412730947415520849909154974501231020884255631823374824829892666851328 ∧ (Valid f 14477765704677229916664153920963884526291836403689211905714007463537617666048 ∧ Valid f 14477765704677178494646749605896480198261587411072080807008703435566280081408)))) ∧ (((Valid f 3754550012705488717792767499309059389794245070291012572306483947868520448 ∧ (Valid f 14474232873265966496825460755306881473888362992284082189096083646450560401408 ∧ Valid f 14474232873265915074808056440239477145858113999666951090390779618479222816768)) ∧ (Valid f 14474232010547673148004999298583811704016887360481610279588261272534424485888 ∧ (Valid f 7239021318624697444018062370271429195969058002218360121237266679911048806400 ∧ Valid f 7239021318624671733009360212737727031953933505909794571884614665925380014080))) ∧ ((Valid f 7239020887265550769607831641909894311033320186317124166483355492952980848640 ∧ (Valid f 7237254471559919059688485059081392784831583480614559308174393584409452216320 ∧ Valid f 883423532389192164791648750371459257916338096867076892875068348810919936)) ∧ (Valid f 170154174343820370626593841930332798976 ∧ (Valid f 12990883351743357816345529036046336 ∧ Valid f 12990883351138894906678951937048576))))
def RootsRLRLR (f : Nat → Bool) : Prop := RootsRLRLRL f ∧ RootsRLRLRR f
def RootsRLRL (f : Nat → Bool) : Prop := RootsRLRLL f ∧ RootsRLRLR f
def RootsRLRRLL (f : Nat → Bool) : Prop := (((Valid f 170154164202616173263668437271294509056 ∧ (Valid f 170154164202615568800758770694195511296 ∧ Valid f 12980742146941531981274292898758656)) ∧ (Valid f 170143789750103905434246588252261711872 ∧ (Valid f 170143789750103300971336921675162714112 ∧ Valid f 2606289634673702559425273865961472))) ∧ ((Valid f 150306725297525326584926758194517569752043683130132471725266622178061377692408214460581736927337389902006321152 ∧ (Valid f 57900465187193217067891344465473742361437287268116957152317373600721908269056 ∧ Valid f 4420568535325044175517111885057805950114604109797974571785794248262025216)) ∧ (Valid f 4420568535119356105899851615440493829118633641273579750569682362911686656 ∧ (Valid f 57900461736320249360679115898851080594072380711375593909107300216942714945536 ∧ Valid f 57900461736320043672609498638581463281951384740907069514286084105057364606976)))) ∧ (((Valid f 4417117662151648893671284992778726464212076899910336540496298583718363136 ∧ (Valid f 57896931493063865987301843021227525895553451969136328756384334585802241605632 ∧ Valid f 57896931493063660299232225760957908583432455998667804361563118473916891267072)) ∧ (Valid f 886874405768275516398407369224027945283334660645183817530667443245023232 ∧ (Valid f 57896928042190692592019997194335246816067549441926441118353045090137697943552 ∧ Valid f 28950701912348293136318050371513140704023320143875147583436039950749631774720))) ∧ ((Valid f 28950701912348190292283241741378332047962822158640885386025431894806956605440 ∧ (Valid f 28948935065283514751988491019255223815020904509150571188058912387347123273728 ∧ Valid f 3533694129556768659166595001485837031665352387468307571500273395243679744)) ∧ (Valid f 13629779256071774164121811213615104 ∧ (Valid f 13021306967962224051403393675034624 ∧ Valid f 13021306965544372412737085279043584))))
def RootsRLRRLR (f : Nat → Bool) : Prop := (((Valid f 11074195646011663690704457551577088 ∧ (Valid f 680575767472703731287099071426585427968 ∧ Valid f 601226901190101306339707032778070279008174732520529886901066488712245510769634155916541581416256410757130878976)) ∧ (Valid f 601226901190101306339707032778070279008174732520529886901066488712245510769634155916540372490437077602932883456 ∧ (Valid f 601226901190101306339707032778070279008174732520529886901066488712245510429351788995603117952882084800339378176 ∧ Valid f 601226901190101306339707032778070279008174732520529886901066488712245510769634135634131977764586268284856303616))) ∧ ((Valid f 601226901190101306339707032778070279008174732520529886901066488712245510769633831397987922989529909076087013376 ∧ (Valid f 601226901190101306339707032778070279008174732520529886901066488712245510769632857842326947709349559608025284608 ∧ Valid f 231588816448177434106007126173315265867644016476510426578680237232104652406784)) ∧ (Valid f 4430921155462294230193716284659334931752287212624756101231130483353452544 ∧ (Valid f 4430921154639541951724675206190086447768405338527176816366682941952098304 ∧ Valid f 231588595592294336807966119823070281238936832834401710914958424373719763779584)))) ∧ (((Valid f 3768353506170400106599979721880740488316980751296398991935528157868720128 ∧ (Valid f 3768353505347647828130938643411492004333098877198819707071080616467365888 ∧ Valid f 231587933024645044913842526086507502644493397527940382557849128771394279047168)) ∧ (Valid f 231587725972254641196928903043831634333729823994671217446252473895667565068288 ∧ (Valid f 3547497623073102065593629476896111781133338642580735270122669772980092928 ∧ Valid f 231587712168762770368079988777340987264270197767705764473412180360550791774208))) ∧ ((Valid f 115796181972900253604036264120424776871658927510887306762651203779743679774720 ∧ (Valid f 115796181972899842227897029599885542247416935569950257973008771555972979097600 ∧ Valid f 4092735584058180465374892708173136442590241935939617517595943025686609920)) ∧ (Valid f 115796175071153906813472572466640218712687122456467531486588624788414592450560 ∧ (Valid f 115796071544958704955015760945302284557305335689832948930790297350551235461120 ∧ Valid f 115795740261134059007953964077020895260083618036602284752235649549388493094912))))
def RootsRLRRL (f : Nat → Bool) : Prop := RootsRLRRLL f ∧ RootsRLRRLR f
def RootsRLRRRL (f : Nat → Bool) : Prop := (((Valid f 56539106072908298546665520023773392506645638199492921144004374323898875904 ∧ (Valid f 45359907891461454619301218925473169408 ∧ Valid f 45359905356198939789070084065657356288)) ∧ (Valid f 45359905356160254162851423131321499648 ∧ (Valid f 2824612026382832312607061130092740608 ∧ Valid f 2824612026344146686388400195756883968))) ∧ ((Valid f 2824609491081631856157265335941070848 ∧ (Valid f 42701451899930308499721272938503077888 ∧ Valid f 42701451899891622873502612004167221248)) ∧ (Valid f 42701449364629108043271477144351408128 ∧ (Valid f 166156034813000566808454208786792448 ∧ Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166870952336377673210092891251710063804416)))) ∧ (((Valid f 9619630419041620901435312524449124464130795720328478190417063819395928166890890756314446948186448357614268973056 ∧ (Valid f 15435176820622258852060160395834618938897080879494028739448671169807854338048 ∧ Valid f 15435175957917129539698256614827375907729358127145269105075420413399115235328)) ∧ (Valid f 15435175957903965503242751957571867931985616017159707836517589252736693567488 ∧ (Valid f 961165665970898460572356918085870210698791600328820121441541807725502005248 ∧ Valid f 961165665957734424116852260830362234955049490343258852883710647063080337408))) ∧ ((Valid f 961164803252605111754948479823119203787326737994499218510459890654341234688 ∧ (Valid f 14530551123468890111772081723791484412253867928333573719815477433652821884928 ∧ Valid f 14530551123455726075316577066535976436510125818348012451257646272990400217088)) ∧ (Valid f 14530550260750596762954673285528733405342403065999252816884395516581661114368 ∧ (Valid f 56539968804365683828773588787227708311836539182803833250516910908047884288 ∧ Valid f 7752925351613279130851030972100787716495319519704457692349302028383174000640))))
def RootsRLRRRR (f : Nat → Bool) : Prop := (((Valid f 7752925351606697112623278643473033728623448464711677058070386448051963166720 ∧ (Valid f 7752924920254132456442326752969412213039587088537297240883761069847593615360 ∧ Valid f 515919774281016916879376904598659364524303825129072749066821767010787000320)) ∧ (Valid f 7300612503030012742479239307451466465301841989131449548253789579974446940160 ∧ (Valid f 226156424291633194186662080095093570026582552797971684576017497295595503616 ∧ Valid f 173464263591136323239782033340210610176))) ∧ ((Valid f 173464253450086263918857493900947357696 ∧ (Valid f 173464253449931521413982850163603931136 ∧ Valid f 3323080130821834013005402158688894976)) ∧ (Valid f 3323080130667091508130758421345468416 ∧ (Valid f 3323069989617032187206218982082215936 ∧ Valid f 170805807599721233998885091754012311552)))) ∧ (((Valid f 170805807599566491494010448016668884992 ∧ (Valid f 170805797458516432173085908577405632512 ∧ Valid f 664624139252002267233816835147169792)) ∧ (Valid f 38478521676166483605741250097796497856523182881313912761668255277583712667563500717695485374814251064501125251072 ∧ (Valid f 59026830190989437078000696622197352915277308252375164238119897554045953376256 ∧ Valid f 59026826740168919828553081498168380790606417242980125700626894528410996965376))) ∧ ((Valid f 59026826740116263682731062869146348887631448803037880626395569885761310294016 ∧ (Valid f 1130785572383995512049482711202358002484151135714329766091380105716544045056 ∧ Valid f 1130785572331339366227464082180326099509182695772084691860055463066857373696)) ∧ ((Valid f 1130782121510822116779848958151353974838291686377046154367052437431900962816 ∧ Valid f 58122204493875560447088326895165937649015471713334294879261909734611287539712) ∧ (Valid f 58122204493822904301266308266143905746040503273392049805030585091961600868352 ∧ Valid f 58122201043002387051818693142114933621369612263997011267537582066326644457472))))
def RootsRLRRR (f : Nat → Bool) : Prop := RootsRLRRRL f ∧ RootsRLRRRR f
def RootsRLRR (f : Nat → Bool) : Prop := RootsRLRRL f ∧ RootsRLRRR f
def RootsRLR (f : Nat → Bool) : Prop := RootsRLRL f ∧ RootsRLRR f
def RootsRL (f : Nat → Bool) : Prop := RootsRLL f ∧ RootsRLR f
def RootsRRLLLL (f : Nat → Bool) : Prop := (((Valid f 226159875217462735315094355148910833247346156731215333002067643632191537152 ∧ (Valid f 29633560695925976746329151837823674423635840639254847982062355276524452577280 ∧ Valid f 29633560695899648673418142523312658472148356419283725444946692955199609241600)) ∧ (Valid f 29633558970489390048694334961298172409812910914586206176200191442382131036160 ∧ (Valid f 685538386596927890442535567815161015751777860953308208932434231034904576000 ∧ Valid f 29181247847342710357961957659796950839017438149763290765517699045482276323328))) ∧ ((Valid f 904625697166532776746648320380374280106330211191886738304069989182382014464 ∧ (Valid f 3489223489554374186015183670685466624 ∧ Valid f 3323110554900467005243055682652995584)) ∧ (Valid f 3323069990081259702046322976226279424 ∧ (Valid f 2824609491661916249707395328621150208 ∧ Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335177780887728225158152175533162496)))) ∧ (((Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335177780578243215408864700846309376 ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335157498478124573559785822319804416 ∧ Valid f 153914086704665934422965000391185991426092731525255651046673021110334850669914052810859949264761855602337802878976)) ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254252101031151170983173721828303568896 ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254002870781941499257004258004501004288 ∧ Valid f 1187321227741698852817090293895077298003410043338206130658817589777262444544))) ∧ ((Valid f 1187321227531074269529015777806949686103536283569225833733519019178515759104 ∧ (Valid f 232714960596301181401412394791247119612036899889919314402914094207162157891584 ∧ Valid f 232714960596090556818124320275158992000137026130150334105988795636563411206144)) ∧ (Valid f 1130795924950859552109925127294900847647961701087150367846737945785599524864 ∧ (Valid f 232545343277871831922484323715087671822617587676050274686009121441239319707648 ∧ Valid f 961178606942759239758003083311708282028397006756071244792362321060254711808))))
def RootsRRLLLR (f : Nat → Bool) : Prop := (((Valid f 961164803450065658679468071107692171444959209406936797895051647921682382848 ∧ (Valid f 232488817975502241788353307580663750596061886853337179517047638938445150158848 ∧ Valid f 232488804172009548207274772568459734485478449055988045070150328265306577829888)) ∧ (Valid f 116838069601516658028916641750581495919348978016018797728452679152856895324160 ∧ (Valid f 116838069601411345737272604492537432113399041136134307579990029867557521981440 ∧ Valid f 116838062699770311238377374244479487864057259117344230505004023816287609159680))) ∧ ((Valid f 1045980364200462605370176670547442287812726902812638635932994970898703319040 ∧ (Valid f 116809800048480203879667828919223463444829471826103192772060633279591151042560 ∧ Valid f 116724991389370841431847830639187803356069752599053163062070796181929105293312)) ∧ (Valid f 5316911983139663491615228241121378304 ∧ (Valid f 1809251394333065553493296640760748560207343510400633813116524750123642650624 ∧ Valid f 223310303291865866647839586127097888768)))) ∧ (((Valid f 75988558561988753246718458911951439528708427436826620150894039505192991326208 ∧ (Valid f 39810625670993192043198317487169978104396292907850535215296047326459198439424 ∧ Valid f 14474011154664524427946373126085988481701283379070187812865119826918112231424)) ∧ (Valid f 733900007172746676327014473157285249024 ∧ (Valid f 733734502710380878696355063586791358464 ∧ Valid f 733733853683177082157184539473943199744))) ∧ ((Valid f 733733853673273561845207340283963899904 ∧ (Valid f 53335922367977066253718824605789978624 ∧ Valid f 53335273340773269714548300492941819904)) ∧ (Valid f 53335273330869749402571101302962520064 ∧ (Valid f 53169768878407472083888890922447929344 ∧ Valid f 53169768868503951771911691732468629504))))
def RootsRRLLL (f : Nat → Bool) : Prop := RootsRRLLLL f ∧ RootsRRLLLR f
def RootsRRLLRL (f : Nat → Bool) : Prop := (((Valid f 53169119841300155232741167619620470784 ∧ (Valid f 2462625387274654950767440006258975862817483704404090416746768337765357610718958564277450938677530601697476480073728 ∧ Valid f 249733231524035954680621601945007074701119883919987486016740306915504049618944)) ∧ (Valid f 249676913273846143680116134337170894173427882870774575662450180717837847363584 ∧ (Valid f 249676692421333039715468766399316678194490858269492109262897987077200637067264 ∧ Valid f 249676692417963046382859574141906636404092878113188424512093209947620690100224))) ∧ ((Valid f 18149273905286661131520829839818851859394393024193467390194904100452951916544 ∧ (Valid f 18149053052773557166873461901964635880457368422911000990642710459815741620224 ∧ Valid f 18149053049403563834264269644554594090059388266607316239837933330235794653184)) ∧ (Valid f 18092734802583746166367994294128455352765367373698090636352584262149539364864 ∧ (Valid f 18092734799213752833758802036718413562367387217394405885547807132569592397824 ∧ Valid f 18092513946700648869111434098864197583430362616111939485995613491932382101504)))) ∧ (((Valid f 130294480374643719316900523696507935454267675464991999851319793303858511347712 ∧ (Valid f 57896044618658097711785492504343953926805133516280751251460479307672448925696 ∧ Valid f 862004355266517943578118878591803457536)) ∧ (Valid f 861342337417054753055481240309827895296 ∧ (Valid f 861339741308239566898799143858435260416 ∧ Valid f 861339741268625485650890347098518061056))) ∧ ((Valid f 181442217573070284065183928976431644672 ∧ (Valid f 181439621464255097908501832525039009792 ∧ Valid f 181439621424641016660593035765121810432)) ∧ (Valid f 180777603614791907385864194243063447552 ∧ (Valid f 180777603575177826137955397483146248192 ∧ Valid f 180775007466362639981273301031753613312))))
def RootsRRLLRR (f : Nat → Bool) : Prop := (((Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874813410009040939319732282967610615660544 ∧ (Valid f 293324882306248252860100717883336360323615566623702756951516575113795564732416 ∧ Valid f 293099609305489008858078847451991638212847562426851115534356070323130755710976)) ∧ (Valid f 293098725895436592999489375700574774297099464021721249936147295760581914525696 ∧ (Valid f 293098725881956619669052606670934607135507543396506510932928187242262126657536 ∧ Valid f 61741587255148251205123539514710916076333511034370066682080467901069951762432))) ∧ ((Valid f 61740703845095835346534067763294052160585412629240201083871693338521110577152 ∧ (Valid f 61740703831615862016097298733653884998993492004025462080652584820201322708992 ∧ Valid f 61515430844336591344512197331949330049817408432388559666711188547856301555712)) ∧ (Valid f 61515430830856618014075428302309162888225487807173820663492080029536513687552 ∧ (Valid f 61514547420804202155485956550892298972477389402043955065283305466987672502272 ∧ Valid f 173801653786626290996889139759968018257260747863046307286906421191694656471040)))) ∧ (((Valid f 231584178474632390847141970017375815707220534065123005005841917230689795702784 ∧ (Valid f 853374757887633060059501193692639657984 ∧ Valid f 853364373452372315432772807887069118464)) ∧ (Valid f 853364373293915990441137620847400321024 ∧ (Valid f 850716302054519553342222254759166869504 ∧ Valid f 850716301896063228350587067719498072064))) ∧ ((Valid f 850705917460802483723858681913927532544 ∧ (Valid f 725768870292281136260735715905726578688 ∧ Valid f 725758485857020391634007330100156039168)) ∧ (Valid f 725758485698564066642372143060487241728 ∧ (Valid f 723110414459167629543456776972253790208 ∧ Valid f 723110414300711304551821589932584992768))))
def RootsRRLLR (f : Nat → Bool) : Prop := RootsRRLLRL f ∧ RootsRRLLRR f
def RootsRRLL (f : Nat → Bool) : Prop := RootsRRLLL f ∧ RootsRRLLR f
def RootsRRLRLL (f : Nat → Bool) : Prop := (((Valid f 723100029865450559925093204127014453248 ∧ (Valid f 683233574427163828364707378124174655488 ∧ Valid f 290388382484586578104333277437101629750310288387095478243118465607247230664704)) ∧ (Valid f 290384848844376914669975390431434174087317894766576015850283367357051865923584 ∧ (Valid f 290384848790457021348228314312873505440950212265717059837406933283772714450944 ∧ Valid f 289483756841339938661887908706055285644245877979169450181641348194392629837824))) ∧ ((Valid f 289483756787420045340140832587494616997878195478310494168764914121113478365184 ∧ (Valid f 289480223147210381905782945581827161334885801857791031775929815870918113624064 ∧ Valid f 246966349020593004820494158058843664305334044137480266728321871604279807049728)) ∧ (Valid f 246962815380383341386136271053176208642341650516960804335486773354084442308608 ∧ (Valid f 246962815326463448064389194934615539995973968016101848322610339280805290835968 ∧ Valid f 246061723377346365378048789327797320199269633729554238666844754191425206222848)))) ∧ (((Valid f 246061723323426472056301713209236651552901951228695282653968320118146054750208 ∧ (Valid f 246058189683216808621943826203569195889909557608175820261133221867950690009088 ∧ Valid f 232492337919848373726849064522091705997714557401549485068470818565497886343168)) ∧ (Valid f 232492337865928480405101988403531037351346874900690529055594384492218734870528 ∧ (Valid f 232488804225718816970744101397863581688354481280171066662759286242023370129408 ∧ Valid f 231587712222681840962656619672484693245282464492764500994117267079364134043648))) ∧ ((Valid f 260986280506569431149165365257292418579280548956033113999659744737104389734400 ∧ (Valid f 239275263774572644507245805568163435856792426831225508242261447735620677926912 ∧ Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640)) ∧ (Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840 ∧ (Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040 ∧ Valid f 1652639921975621497379788270081927599571011707410703048211621988186014478090778364562973026099288212118978030062558395760640))))
def RootsRRLRLR (f : Nat → Bool) : Prop := (((Valid f 10576895500643977583230644928524336637254474931133846364148498977944764180058994584507666876335942606824102080653593881346048 ∧ (Valid f 42307582002575910332922579714097346549017899713419344889811641151116242159401939184116748977442276279508480257854715079950336 ∧ Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840)) ∧ (Valid f 676921312041214565326761275425557544784286395359129315403074484614545801746260831176298390999568949733196043801877139052036096 ∧ (Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440 ∧ Valid f 108307409926594330452281804068089207165485823256867834967596858617758644836157250899999000238442952269429344178179827024569303040))) ∧ ((Valid f 173291855882550928723650886508942731464777317210992241295010567906667386009371879453049705021018024129136213327775976459459362816 ∧ (Valid f 1732918558825509287236508865089427314647773172109885359481549737884138317378516014399984003815087236310869506850877232393108848640 ∧ Valid f 27726696941208148595784141841430837034364370753758165751704795806146213078056256230399744061041395780973912109614035718289741578240)) ∧ (Valid f 2644223875160994395807661232131084159313618746678512299515068195314709246057297588519314878960853336440935601112974027128832 ∧ (Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240 ∧ Valid f 169230328010303641331690318856389386196071598853677379559246564604464968637607756736466995909769105118033921031418860319801344)))) ∧ (((Valid f 676921312041214565326761275425557544784286395370245355969856839375208616307094870330212309527470443880983971866636799497469952 ∧ (Valid f 173291855882550928723650886508942731464777317211003357335577350261428048823932713492203618939545925623284001255840736119904796672 ∧ Valid f 630432099142311667396464641602297821829844623359541419597066203659102889477943084163555760689395178445730405855264768)) ∧ (Valid f 157608024785577916849116160400574459014594137210238878311367210381668251621939699969367067464485775334523944002650112 ∧ (Valid f 10576895500643977583230644928524336637254490104529220022062747282686639718522439677006457461875454337345910477590101898559488 ∧ Valid f 169230328010303641331690318856389386196071614015956712650378458148544029615237162675051867967407122700767801363595707891580928))) ∧ ((Valid f 2707685248164858261307045101702230179137145596598796594703429832002262267962672730643778436055913816515518055539685403779923968 ∧ (Valid f 10830740992659433045228180406808920716548582340863884217273194228334160630674466548143703453939135236722718868903172430622621696 ∧ Valid f 173291855882550928723650886508942731464777317226165636668668482154972127884910342898142203811603563640866735136172912967476576256)) ∧ (Valid f 2772669694120814859578414184143083703436437075390993675890993088981179603952684364498118209534234418107170995412488761557139849216 ∧ (Valid f 630432099142311667396464641602298063714887356543581011619911047407794878644810251300068416554709867615941698495971328 ∧ Valid f 157608024785577916849116160400575426554765069946397246402746585376436208289408368515417690925744532015369114565476352))))
def RootsRRLRL (f : Nat → Bool) : Prop := RootsRRLRLL f ∧ RootsRRLRLR f
def RootsRRLRRL (f : Nat → Bool) : Prop := (((Valid f 10576895500643977583230644928524336637258360265212950966696219648204139697594266346881131646077948182380937200970784149864448 ∧ (Valid f 169230328010303641331690318856389386196075484176640443595011930514061529594308989344926542151609616545802828086976390142885888 ∧ Valid f 676921312041214565326761275425557544784290280693208420005622205284805177263796102938671855769310955308752878922194329320554496)) ∧ (Valid f 43322963970637732180912721627235682866194333188084918438496885286027271581500713644813278199656223411396557149080501220244717568 ∧ (Valid f 173291855882550928723650886508942731464777321096326320399613115627337645384889414724812078485787766134711770162896293649727881216 ∧ Valid f 2772669694120814859578414184143083703436437079261154359621937722453545121452663436324788084208418620601016030439212142239391154176))) ∧ ((Valid f 10576895500643977583230644928524336637316640331979722838823803505408845264793538552052695831715502554673104329526940404809728 ∧ (Valid f 42307582002575910332922579714097346549080065114265221364486945678580323244136483151661777932821836227357482506728061603414016 ∧ Valid f 2707685248164858261307045101702230179137207746826247097520190888224984473508943829518824674425753864732845249391622242286174208)) ∧ (Valid f 43322963970637732180912721627235682866194391468151685210369012869884476287067912917018449763841860965768849316209057376499662848 ∧ (Valid f 173291855882550928723650886508942731464777379376393087171485243211194850090456613997017250049973403689084062330024849805982826496 ∧ Valid f 2644223875160994395807661232131084159562280350062018198216286305171033584995473458699430700479093127836944596606360120983552)))) ∧ (((Valid f 169230328010303641331690318856389386196320260457060885457947782714321292976545932606647111731287344909429930026912246413656064 ∧ (Valid f 2707685248164858261307045101702230179137394243039900767510999156568039531323981500575373679819794038724180184203001942301999104 ∧ Valid f 43322963970637732180912721627235682866194577964365338880359821138227531344882950588074998769235901139760184251020437076515487744)) ∧ (Valid f 173291855882550928723650886508942731464777565872606740841476051479537905148271651668073799055367443863075397264836229505998651392 ∧ (Valid f 2772669694120814859578414184143083703436437324037434780063800658305745381216045673268049804777998298329379657541152078095661924352 ∧ Valid f 630432099142311667396464641618212164446389000876419378627870961351146145169470496740723107338739754157307115861966848))) ∧ ((Valid f 41315998049390537434494706752048205903618857798440125177522490402917245166866284629201283747329465884078355152631976951808 ∧ (Valid f 157608024785577916849116160464231829480771647277750714434586241149841274388049350278036454061864078180830784029458432 ∧ Valid f 41315998049390537434494706752048253646649553137957772094218312497717894810656761174582158031871247627390068355836028125184)) ∧ (Valid f 165263992197562149737978827008192823614475431193760500710089961611668980667465138516805134989317863536313420610527907807232 ∧ (Valid f 10576895500643977583230644928524336891883971969239260292110091775562762791214530741445058696553000726859121862817462005792768 ∧ Valid f 169230328010303641331690318856389386450701095880666752920425802641420152687929253739490469202084669090281012748823067998814208))))
def RootsRRLRRR (f : Nat → Bool) : Prop := (((Valid f 676921312041214565326761275425557545038915892397234729331036077412163800357416367333235782819786007853231063584041007176482816 ∧ (Valid f 10830740992659433045228180406808920716803211822728594257543241572827036753747158639208142055173812783112232080288399790729854976 ∧ Valid f 693167423530203714894603546035770925859363898340995954553403450864706499221537839309201843557364412080517100402821310045516464128)) ∧ (Valid f 2772669694120814859578414184143083703436691704872858385931263136325672480075757056589182648135469095653560508623873988917247082496 ∧ (Valid f 161390617380431786853494948251206760133773855094960692396120898864316210572885542789670904804685805114625616601388417024 ∧ Valid f 10576895500643977583230644928524340711326427596400672045445757543146814762717768865075528639316343266324058919073786099662848))) ∧ ((Valid f 42307582002575910332922579714097350623089852378686170571108899716318292742060713464684610740422676939008437096274907298267136 ∧ (Valid f 2707685248164858261307045101702230183211217534090668046726812842262722443006868059831847507233354705444496203981169087981027328 ∧ Valid f 10830740992659433045228180406808920720622654278355755669296577238594620805718661877331772525116576125651697017344656114823725056)) ∧ (Valid f 693167423530203714894603546035770925863183340796623115965156786530474083273509342547325474027307175423056565339877566369610334208 ∧ (Valid f 2644223875160994395807661232131100455601429407745815024704102456122911576692394710790761930882455974440762954793742900396032 ∧ Valid f 169230328010303641331690318856389402492359409514744682284435598865273170968242853858738442961690707756033748385099629193068544)))) ∧ (((Valid f 2707685248164858261307045101702230195433433392097584564337486972718991409315678421827465011050197401570784002561189325081411584 ∧ (Valid f 40347654345107946713373737323287665507215872055317665504379457060535573483252983747514186162362959985893085453549043712 ∧ Valid f 41315998049390537434494706752308930594246106904309937253406950109264949906658698954155751629999566109344157849955434758144)) ∧ (Valid f 10576895500643977583230644928525379599674358184304668952746846326008951011598538492563353070945514000786938220793939632324608 ∧ (Valid f 42307582002575910332922579714098389511437782966590167478409988499180428990941483092172435172051847673471316397995060830928896 ∧ Valid f 676921312041214565326761275425558587746706278612300137991672831962609988577800375084354077194178521127158879942017484803014656))) ∧ ((Valid f 693167423530203714894603546035770926902071688727211019962064087619256945409758223316952961851738804593791028219179286523142995968 ∧ (Valid f 2644223875160994395807661232135256008993151759361802653908457587571456572215473220742059657399138912292280161674357031043072 ∧ Valid f 169230328010303641331690318856393558045751131866360669913639953996721715963765932368689740688207390693885265591980243323715584)) ∧ ((Valid f 676921312041214565326761275425561716633965928382928646324250228767465363633253045962435054305908729456835316427198182501384192 ∧ Valid f 43322963970637732180912721627235687038044008835774638664815513309509931767870170587837041398192821185544639586585505073425547264) ∧ (Valid f 693167423530203714894603546035770930030958948376981648470396665016061800784813675987831042828850534802120704655664467220841365504 ∧ Valid f 630432099142311667396731639981787934641575206040718340701498032533226129940198749983606037543881230321658918105776128))))
def RootsRRLRR (f : Nat → Bool) : Prop := RootsRRLRRL f ∧ RootsRRLRRR f
def RootsRRLR (f : Nat → Bool) : Prop := RootsRRLRL f ∧ RootsRRLRR f
def RootsRRL (f : Nat → Bool) : Prop := RootsRRLL f ∧ RootsRRLR f
def RootsRRRLLL (f : Nat → Bool) : Prop := (((Valid f 41315998049390537434494707019046569479389052984645289476484564029988427246851055357454526630259671025554519504434220761088 ∧ (Valid f 157608024785577916850184153918534910261516467934946562729094525878161213470962363249568174882429982838237993004695552 ∧ Valid f 41315998049390537434494707820041707949730333882778429290066607006002623130595844087595129563592068193294725763045003362304)) ∧ (Valid f 10576895500643977583230644932796310709096295092218542920893484953595901704494287073097110582679884009122740492446297906741248 ∧ (Valid f 169230328010303641331690318860661360267913419003646035549209195819453291601209010071142521088211552372544631378451903899762688 ∧ Valid f 2707685248164858261307045101706502153208987401586485917602260569673171529948644578039869089176718246187294885554541599788105728))) ∧ ((Valid f 43322963970637732180912721627239954840266171122911924030451082551332663343507613665539494178592825347223298952371976734001594368 ∧ (Valid f 693167423530203714894603546035775197833181110664118933836032234257884532360451119065533495609250538963799364021450938881417412608 ∧ Valid f 2772669694120814859578414184143087975410508917195981365213891919718850513214670336345514300187355222536842772242503617753148030976)) ∧ (Valid f 630432099142311667464816226751766943517916522924872814354459239183344436982260701232939291303139147853640834626879488 ∧ (Valid f 10328999512347634358623745039597196966441459812011491476990304712707305900956003083850031724151776306241213422677771943936 ∧ Valid f 157608024785577917122522500998450945766881735471564457340939352478634441639210168246901189919461652966165659089108992)))) ∧ (((Valid f 10328999512347634358623950094352645373809369734095283753993306572341452139621917999844382657245451247734015627038117855232 ∧ (Valid f 10576895500643977583230646022149699028760437113679613067365063400975208106387199746088330572011944157249421004156962244395008 ∧ Valid f 169230328010303641331690319950014748587577561025107105695680774266832598003101922744133741077543612520671311890162568237416448)) ∧ (Valid f 676921312041214565326761276519182907175792357541675082106291049037576245672589036337879054695244951283621362725380507415085056 ∧ (Valid f 10830740992659433045228180407902546078940088287873034610318496544452449199062331308212785327049271726542622379429739290968457216 ∧ Valid f 173291855882550928723650886510036356827168823173174787061713784471090416453298207658211285684713700130686638646699479827822411776))) ∧ ((Valid f 11090678776483259438313656736573428439108139807465452551795477133141161815937949098378110509719763288889164531807226043904408158208 ∧ (Valid f 10576895500643977583230662426530134901349869907446316449525303549745939805480472939367878646659438152568845180505789917298688 ∧ Valid f 42307582002575910332922597212103144813113294689731814975188445722917417784823417538976960747765771825253223357706911115902976)) ∧ (Valid f 2707685248164858261307045119200235977401240976401713691130892388269321568049630763906139857240697800330740990242601091798663168 ∧ (Valid f 173291855882550928723650886526440737263041412605968553765095944711239187184997300931404565232788347624681958070875828655495315456 ∧ Valid f 2644223875160994395807731224154277215695198651928392641022286482519411747743211007960161960254835519419908000521758170939392))))
def RootsRRRLLR (f : Nat → Bool) : Prop := (((Valid f 169230328010303641331690388848412579252453178758927259900753782891669671139293670155907842991063087301012893430827644463611904 ∧ (Valid f 2707685248164858261307045171694253372193527161341767141953805156745387909486729238124634411079569781115763147606917340351954944 ∧ Valid f 10830740992659433045228180476800943909604963905606854764523569553077286272198523055624559428962791201322963960970404367194652672)) ∧ (Valid f 173291855882550928723650886578934754657833698790908607215918857479715253526434399405623059786627219605466980228240144904048607232 ∧ (Valid f 10328999512347634359743549059100949602597544311601116190383460174779915255517359329000477348710631798434051434526793531392 ∧ Valid f 10576895500643977583235124418008692245675589811989636397110624015384961958850781511404954950777804879452221147386916947099648))) ∧ ((Valid f 42307582002575910332927059203581702157439014594275134922773766188556439938193726111014037051884138552136599324588038145703936 ∧ (Valid f 676921312041214565326765754915041900392707510239985105436036609651985999525052618103195679074010812005824162868610462117789696 ∧ Valid f 2644223875160994395825579190068506592998078270101672431363568345075500361224445296108467176728302426953411868046266290143232)) ∧ (Valid f 169230328010303641331708236814326808629756058377100539691095064754225759752774904444056148207536554208546397298352152582815744 ∧ (Valid f 676921312041214565326779193383494967217970854893668516101705339524969407422262018037801461825237892971496448133570091760484352 ∧ Valid f 630432099143458416704459677358103231328926871797845429181756835029800342763648831220672502482193659529461110688186368)))) ∧ (((Valid f 10328999512347635505372984683047803302729270822360364449605132010303152356861784471980019457362955360752889242953833250816 ∧ (Valid f 661055968790248600098664616027806795633815130615324689682931289858546353105105765518650648483957688882600488580086201581568 ∧ Valid f 10328999512347638945620908668155070718960613775490775644452615762724837963245043552364333590090167465780718908142363082752)) ∧ (Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040 ∧ (Valid f 10576895500643977601578633856444908730141042089845195034926900637736741649681692248298410375743323022121607817281379225305088 ∧ Valid f 169230328010303641350038307784309958288958166001272687663242611503594131546396415246343820881274991385543498703286985218326528))) ∧ ((Valid f 2707685248164858261325393090630150751230032148584112569716293985357312369893831983215070388969781685200293752879376681106669568 ∧ (Valid f 43322963970637732180931069616163603438287215869909550682565115967016804183452801070714695478385888786236297819696811815320158208 ∧ Valid f 173291855882550928723669234497870652036870203778150952643681346308327177986841502150713495764517431509551510833512604244803321856)) ∧ (Valid f 1732918558825509287236508865089427314647773172109885359481549737884138317378516014399984003815087236310869506850877232393108848640 ∧ (Valid f 11090678776483259438313675084561262734317841188070428717377444694978398577471492392870612719799567020268029403994039168321389068288 ∧ Valid f 10576895500643977876798467775253490123439549526095627930514699337930476498192352974729155506361499990523834190496461611859968))))
def RootsRRRLL (f : Nat → Bool) : Prop := RootsRRRLLL f ∧ RootsRRRLLR f
def RootsRRRLRL (f : Nat → Bool) : Prop := (((Valid f 42307582002575910626490402560826500035202974308381126456177841511101954477535297574338237607467833663208212367697582810464256 ∧ (Valid f 676921312041214565620329098272286698270471469954091096969440684974531514064394189566519879629594507116895775911720006782550016 ∧ Valid f 10830740992659433045521748229655649870034767400285450625181646180389404467454136461441426151983621282375896792616078790335922176)) ∧ (Valid f 693167423530203714894897113858617655012595453918552810921041855472268866935244817131435127654174220579780765115148989045122531328 ∧ (Valid f 11090678776483259438313950304395181542899234486577864967810340282777098771206340903531339150544697638444997806220412383403775623168 ∧ Valid f 2644223875160995570078952619047698104053917126525638564979869635257558518590731149405269399063082871239864040484444949184512))) ∧ ((Valid f 169230328010303642505961610243306000140811897233524505824711366044407817910141190297352950429871334652832849470790331241857024 ∧ (Valid f 676921312041214566501032566812474158729026693750092482235321640815151465579628303891098264047572673415782900306008270419525632 ∧ Valid f 693167423530203714895777817327157842473054009142348812306307736428109486886760051245759706038592198746079652239543277308759506944)) ∧ (Valid f 11090678776483259438314831007863721730359693041801660969195606163732939391157856137645663728929115616611296693344806671667412598784 ∧ (Valid f 630432174295674316159127934065676918140060704349288711753408557101242637374644173450098450916526598565504544866828288 ∧ Valid f 157608325399028511899769330254090844255458461169228046936736624150227243208744057115537828373011455813620500048904192)))) ∧ (((Valid f 10576895500645180037033025131137016051320031067986515858019421784164294792758406024223886046558497971448632393976326083575808 ∧ (Valid f 169230328010304843785492699059002065610137154979414008486335132650021684689473129022269296552090166334870523279981932076597248 ∧ Valid f 2707685248164859463760847481904842858551211137562253890539386506503739923036908696990995864640596860149620777456071627964940288)) ∧ (Valid f 10830740992659434247681982787011533395962647881827341513109150902835638285748702514490920882523818280356821590819558654807638016 ∧ (Valid f 108307409926594330452281804068089207165485823256867834967596858617758644836157250899999000238442952269429344178179827024569303040 ∧ Valid f 693167423530203716097057348415973538538523334400094701808969360194715100753539383184484622384714417577761689913352468909594247168))) ∧ ((Valid f 11090678776483259439516110538952537426425162367059406858698267787499545005024635469584388645275237835442978731018615863268247339008 ∧ (Valid f 630451338403149750638267512227346719130204089918887803643553528595570340200289108654997114700353418278121285456232448 ∧ Valid f 157684981828930249816327642900770048216032003447624414497316510127538054511323797935132483508318734664087462406520832)) ∧ (Valid f 10576895500951805756639976797370266638036846910280684971604892026483838702001651234542849324937118512677747795844175514042368 ∧ (Valid f 169230328010611469505099650725235316196853970821708177599920602892341228598716374232588259830468786876099638681849781507063808 ∧ Valid f 676921312041522393500170607294403474785068767338276154010530877663084876268203487826333573448170125639049689517067720684732416))))
def RootsRRRLRR (f : Nat → Bool) : Prop := (((Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440 ∧ (Valid f 43322963970638040009086130959104528796195111674729986172501793958405551280505121029700939917335082581726853959675374611608895488 ∧ Valid f 693167423530204022722776955367639771789110051215936995978082945664957420297448626429694941347992796198302919028754336759024713728)) ∧ (Valid f 11090678776483259746141830145904203659675749083875249152867381372969787324568544712829598964238516214063519960134017731117677805568 ∧ (Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640 ∧ Valid f 10576895505569228357779954830059216649772426653063466917362561557884029335311696754640178693462227839422073847501202231656448))) ∧ ((Valid f 42307582007501161107471889615632226561535851435348965443025703731055507314654641354249260794568561512106452024702323430260736 ∧ (Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ Valid f 2707685248169783512081594411603765059149663533147330841598729646277459657579461987721412157287500590017594218909596504113020928)) ∧ (Valid f 43322963970642657431687270937137217746206847254472768954447551627936951471138431075221037246703607691053598285727031638326509568 ∧ (Valid f 693167423530208640145378095345672460739121786795679778760028703334488820488081936475215038677361321307629663354805993785742327808 ∧ Valid f 2644223894861997494004900838270604209385425634396994512371318515071769867068106269049362147465994266832822668503407428370432)))) ∧ (((Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240 ∧ (Valid f 169230328030004644429887558462528906246143405741395861772102814924222029258618565416997043178274246048425808098809293721042944 ∧ Valid f 2707685248184559264405242341308369699187217388324235743825154188777940267606054133385723611266780939863176062274898989609385984)) ∧ (Valid f 43322963970657433184010918866841822386244401109649673856673976170437432081165023220885348700682888040899180129092334123822874624 ∧ (Valid f 693167423530223415897701743275377065379159340650856683662255127876989301098108528620879350131340601657475245198171296271238692864 ∧ Valid f 5444517870735015415413993718908291383312))) ∧ ((Valid f 21778071482940061661655974875633165533248 ∧ (Valid f 2048 ∧ Valid f 696898287454081973172991196020261297061888)) ∧ (Valid f 22300745198530623141535718272648361506045952 ∧ (Valid f 524288 ∧ Valid f 178405961588244985132285746181186892047843328))))
def RootsRRRLR (f : Nat → Bool) : Prop := RootsRRRLRL f ∧ RootsRRRLRR f
def RootsRRRL (f : Nat → Bool) : Prop := RootsRRRLL f ∧ RootsRRRLR f
def RootsRRRRLL (f : Nat → Bool) : Prop := (((Valid f 5708990770823839524233143877797980545547763712 ∧ (Valid f 91343852333181432387730302044767688728764219392 ∧ Valid f 365375409332725729550921208179070754915056877568)) ∧ (Valid f 34359738368 ∧ (Valid f 11692013098647223345629478661730264157247460343808 ∧ Valid f 374144419156711147060143317175368453033018242629632))) ∧ ((Valid f 5986310706507378352962293074805895248528291882074112 ∧ (Valid f 23945242826029513411849172299223580994113167528296448 ∧ Valid f 1532495540865888858358347027150309183623242721810972672)) ∧ (Valid f 6129982163463555433433388108601236734492970887243890688 ∧ (Valid f 576460752303423488 ∧ Valid f 196159429230833773869868419475239575503198607639501078528)))) ∧ (((Valid f 6277101735386680763835789423207666416120802188537744064512 ∧ (Valid f 147573952589676412928 ∧ Valid f 50216813883093446110686315385661331328818843555712276103168)) ∧ (Valid f 1606938044258990275541962092341162602526925360265662480515072 ∧ (Valid f 25711008708143844408671393477458601640430805764250599688241152 ∧ Valid f 102844034832575377634685573909834406561723223057002398752964608))) ∧ ((Valid f 6582018229284824168619876730229402019950286275648153520189734912 ∧ (Valid f 26328072917139296674479506920917608079801145102592614080758939648 ∧ Valid f 2475880078570760549798248448)) ∧ (Valid f 842498333348457493583344221469363458551160763204392890034487820288 ∧ (Valid f 26959946667150639794667015087019630673716372585054836818697154199552 ∧ Valid f 431359146674410236714672241392314090779461961360877389099154467192832))))
def RootsRRRRLR (f : Nat → Bool) : Prop := (((Valid f 1725436586697640946858688965569256363117847845443509556396617868771328 ∧ (Valid f 162259276829213363391578010288128 ∧ Valid f 55213970774324510299478046898216203619608871777363092441300193790394368)) ∧ (Valid f 1766847064778384329583297500742918515832676193734153785750136697621839872 ∧ (Valid f 41538374868278621028243970633760768 ∧ Valid f 14134776518227074636666380005943348126619871175004951664972849610340958208))) ∧ ((Valid f 452312848583266388373324160190187140053165105595943369152034994591191007232 ∧ (Valid f 7237005577332262213973186563042994240850641689535093906432559913459056115712 ∧ Valid f 28948022309329048855892746252171976963402566758140375625730239653836224462848)) ∧ (Valid f 294003573513404116426776597471421012042064412389644705407969955724898215133184 ∧ (Valid f 69937961031261907967459303605810979294390735229129992462825169544 ∧ Valid f 294003573513615014993001154353727653339250456563400113263813282939544990121984)))) ∧ (((Valid f 16283704182932219339817817249192959312688578127047172744 ∧ (Valid f 293098725885326882977453716320885319835626621482477452437925498204243250642944 ∧ Valid f 17470256068110843881085563580246155535438942487223457554388480673448584)) ∧ (Valid f 293098725885395724203318619759668854424090062561360581244587052444654338310144 ∧ (Valid f 17470046266279769398968257931444772043348349148336869114347758588789384 ∧ Valid f 293098725935877335753278696569010543217921500497518328581905445731858691129344))) ∧ ((Valid f 17470114551705938373735980888784564785354686959440482393261833805890184 ∧ (Valid f 293098725936087137584353178686316192019304992588111667468493885772580775788544 ∧ Valid f 17470045710480073470297197354196101344275803830633820839021422718222984)) ∧ (Valid f 293158799760556951419161763405429877424866763446603913737378090441539095363584 ∧ (Valid f 210898566273660534948662762144025216976770901154989252542332011144 ∧ Valid f 293158799760626889380176741609214404509132756608649111513294531855874873360384))))
def RootsRRRRL (f : Nat → Bool) : Prop := RootsRRRRLL f ∧ RootsRRRRLR f
def RootsRRRRRL (f : Nat → Bool) : Prop := (((Valid f 49103652642021464957981043221363045311662037895557022344 ∧ (Valid f 249906386202936983077424060734972523327655429999801652538675791171587999268864 ∧ Valid f 210897963671893937279254715355708668078473150495725881613395034664)) ∧ (Valid f 250582205205425613047145282402944561514494512001934275829133698926159041921024 ∧ (Valid f 16283563332852825780215239600747127712131585914840318504 ∧ Valid f 249676692431443289693796086866175539799629981821302903791201195078801910923264))) ∧ ((Valid f 14882101188064382460937832148237165220749026355923543479072657518887464 ∧ (Valid f 249676692472093564302867972459374154103354306453830768384339382627689042018304 ∧ Valid f 14881890831036213816606285250840340240070494938083150629284794043728424)) ∧ (Valid f 249676692471883762471793490342070637810730920367462436243702742815247448408064 ∧ (Valid f 14881959672262078720045066652920043575145153060143860383296924640346664 ∧ Valid f 249676692431512130919660990304956941879333316895961025851910949090932507541504)))) ∧ (((Valid f 14881891386233307978820528631944541834662658023782906839260215925277224 ∧ (Valid f 69937358429495310300183765577103921234002337629688621102891303464 ∧ Valid f 250582205205214715083522491977455116361777572308590810539289256090659993944064)) ∧ (Valid f 67469800611562750743688241984480441467479509399623921248272449019944 ∧ (Valid f 18997377966425725939077256636438057817103424861059553862767698826803055427584 ∧ Valid f 18997378034036487140140548954830893959121708958142372973186588976489256976384))) ∧ ((Valid f 15709037103817520055382208382106900369131916898897244463144 ∧ (Valid f 49103511789809562638768974735007860651283046114347057704 ∧ Valid f 249906386203006920435837272481939854267452318681434907748593348206776050253824)) ∧ (Valid f 62475712264694187814858435663023260070225583431912663012760664733681612488704 ∧ (Valid f 3758216565671568248026531996006094493920001588035253346246684326886514824 ∧ Valid f 19223296118919339424305399694614672630457051084586659187029884117922971910144))))
def RootsRRRRRR (f : Nat → Bool) : Prop := (((Valid f 4418196060082813308433383403983039484133242963519194587800154176124780584 ∧ (Valid f 961168470002815605009620196745888245775651159463890889611040538926386249864 ∧ Valid f 61518301970817126197193600736621661012044508320040360623750533118058456817664)) ∧ (Valid f 62420071467414492271460351858618058986897374922948090141996868143186521882624 ∧ (Valid f 13355123953597718721814827658141902211832351668435104596104 ∧ Valid f 1130783200066660454188196328479602918310972028860337897015037952688226566184))) ∧ ((Valid f 18096931064362864807296585172474406618006032356194282043670974118131300204544 ∧ (Valid f 1130783199925144049282688978896911456720221944604810114039876826041359007784 ∧ Valid f 18096931114913317583121565420599630000300911371235158187650921645746740690944)) ∧ (Valid f 961168469861299802705879303980392928654005555590595109927944763193507709064 ∧ (Valid f 61518302011257598975191004212516759023145446866199893076252080854503994302464 ∧ Valid f 19223296068227926043270840767967335035242121057835572963123050789996534431744)))) ∧ (((Valid f 4418196060638613004362054464560288154832315508836897636075480511995346984 ∧ (Valid f 3758216566226765342188746239387198695514593751120953102456659748768063624 ∧ Valid f 62475712224112754431651453508606047846204593874042920480332231196925078011904)) ∧ (Valid f 62420071409913711068224636312455348216073031294776325285763196812903961329664 ∧ (Valid f 57359820611381260821238315279719120274603456988139137198406668157064 ∧ Valid f 15741857052276609301000371608079070455130890358665754312744))) ∧ ((Valid f 18152604281048361527316136210317645129004009003391371222667837892819140214784 ∧ (Valid f 67610761216805149370669445443018655705161889565549780508351955861544 ∧ Valid f 18152604213578560931462422570446923199905775918018762192175833543443935657984)) ∧ ((Valid f 13387943902054675458673381393276162944771503128634611335304 ∧ Valid f 61744252464995799660152341937613351739855181602448722061456517423803530215424) ∧ (Valid f 57500781216623659448217386229497725021447927801005174458917171888264 ∧ Valid f 61744252407635979062126205069972755181950888985987167285149731893831966654464))))
def RootsRRRRR (f : Nat → Bool) : Prop := RootsRRRRRL f ∧ RootsRRRRRR f
def RootsRRRR (f : Nat → Bool) : Prop := RootsRRRRL f ∧ RootsRRRRR f
def RootsRRR (f : Nat → Bool) : Prop := RootsRRRL f ∧ RootsRRRR f
def RootsRR (f : Nat → Bool) : Prop := RootsRRL f ∧ RootsRRR f
def RootsR (f : Nat → Bool) : Prop := RootsRL f ∧ RootsRR f
def Roots (f : Nat → Bool) : Prop := RootsL f ∧ RootsR f
end Cert003355
namespace Cert003355
open Q7.Orbit003355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,60,12,48]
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
  filled : ∀ x, x ∈ columns true → mult x < 2 → present f x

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
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x < 2) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert003355
namespace Q7.Orbit003355
open Cert003355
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
end Q7.Orbit003355
namespace Q7.Orbit003355
open Cert003355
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
end Q7.Orbit003355
namespace Q7.Orbit003355
open Cert003355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 60 12 48 = [0, 0, 3, 3, 5, 5] := by decide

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
    let forced := (columns true).filter (fun y => decide (2 ≤ mult y))
    have nd : forced.Nodup := by decide +kernel
    have len : forced.length = 8 := by decide +kernel
    have fresh : x ∉ forced := by
      intro hxf
      have := of_decide_eq_true (List.mem_filter.mp hxf).2
      omega
    have sub : x :: forced ⊆ (columns true).filter (fun y => !(walk t p).contains y) := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact List.mem_filter.mpr ⟨hx,by simp [no]⟩
      obtain ⟨m,k⟩ := List.mem_filter.mp mem
      have ny : y ∉ walk t p := by
        intro hy
        apply cut true y m
        simp [bad,hy,of_decide_eq_true k]
      exact List.mem_filter.mpr ⟨m,by simp [ny]⟩
    have bal := balanceBoth _ (by
      intro y hy
      obtain ⟨i,rfl⟩ := (h.mem y).mp hy
      exact col_lt p i) h.nd List.length_ofFn h.pairs true
    have cap := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨fresh,nd⟩) sub
    rw [List.length_cons,len] at cap
    unfold missing at bal
    omega
end Q7.Orbit003355
namespace Cert003355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 18] (by decide)), ⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 6] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 7, 11] (by decide)), ⟨(m.upC 3 0 [2, 7, 19] (by decide)), (m.upC 3 0 [2, 7, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [1, 7, 11] (by decide)), ⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [7, 11, 35] (by decide)), ⟨(m.upC 3 0 [7, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), ⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)), ⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [7, 13, 21] (by decide)), ⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 1, 37] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩, ⟨(m.upC 5 1 [7, 13, 37] (by decide)), ⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)), ⟨(m.upC 5 1 [1, 21, 37] (by decide)), (m.upC 5 1 [13, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩, ⟨(m.upC 6 0 [7, 2, 14] (by decide)), ⟨(m.upC 6 0 [7, 2, 22] (by decide)), (m.upC 6 0 [7, 2, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)), ⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.upC 6 0 [7, 22, 38] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [2, 22, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩, ⟨(m.sepC 7 (by decide)), ⟨(m.upC 7 0 [6, 3, 23] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)), ⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)), (m.upC 7 1 [6, 5, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 7 1 [6, 23, 39] (by decide)), ⟨(m.upC 7 1 [5, 3, 15] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 1, 25] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), ⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [14, 26, 42] (by decide)), ⟨(m.upC 10 1 [2, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)), ⟨(m.upC 11 1 [10, 15, 3] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [9, 27, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 12 1 (by decide)), ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)), ⟨(m.upC 13 0 [12, 15, 29] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 5, 29] (by decide)), ⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 15, 9] (by decide)), (m.upC 13 1 [12, 15, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)), ⟨(m.upC 13 1 [12, 15, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [15, 12, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)), ⟨(m.upC 14 0 [15, 12, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)), ⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [15, 12, 10] (by decide)), ⟨(m.upC 14 1 [15, 12, 6] (by decide)), (m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩, ⟨(m.upC 15 0 [14, 11, 7] (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)), ⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩⟩, ⟨(m.upC 15 0 [13, 11, 7] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)), ⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩⟩, ⟨(m.upC 15 0 [11, 7, 47] (by decide)), ⟨(m.upC 15 1 [14, 11, 7] (by decide)), (m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 11, 7] (by decide)), (m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), ⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)), (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 1, 49] (by decide)), ⟨(m.upC 17 0 [25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)), ⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.upC 18 0 [26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [22, 26, 2] (by decide)), ⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.upC 18 1 [22, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩, ⟨(m.upC 19 1 [18, 27, 3] (by decide)), ⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.upC 19 1 [17, 23, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [17, 27, 3] (by decide)), ⟨(m.upC 19 1 [17, 27, 51] (by decide)), (m.upC 19 1 [23, 27, 3] (by decide))⟩⟩, ⟨(m.upC 19 1 [23, 27, 51] (by decide)), ⟨(m.upC 19 1 [27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [23, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [20, 30, 6] (by decide)), ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 21, 7] (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 21, 55] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)), ⟨(m.upC 23 0 [22, 31, 7] (by decide)), (m.upC 23 0 [22, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 7, 55] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)), ⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 0 [21, 7, 55] (by decide)), ⟨(m.upC 23 0 [19, 31, 7] (by decide)), (m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)), ⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 19] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 21, 31] (by decide)), ⟨(m.upC 23 1 [22, 21, 7] (by decide)), (m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)), ⟨(m.upC 23 1 [22, 19, 7] (by decide)), (m.upC 23 1 [22, 19, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), ⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 29, 9] (by decide))⟩⟩, ⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 29, 17] (by decide)), ⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 29, 57] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [27, 29, 9] (by decide)), ⟨(m.upC 25 1 [27, 29, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩⟩, ⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [27, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 25, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 25, 11] (by decide)), ⟨(m.upC 27 0 [26, 25, 59] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [26, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 19, 59] (by decide)), ⟨(m.upC 27 0 [26, 11, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)), ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 19, 59] (by decide)), ⟨(m.upC 27 0 [25, 11, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)), (m.sepC 29 (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), ⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩, ⟨(m.upC 29 0 [25, 21, 61] (by decide)), ⟨(m.upC 29 0 [25, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)), ⟨(m.upC 29 1 [25, 21, 61] (by decide)), (m.upC 29 1 [25, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [26, 22, 62] (by decide)), ⟨(m.upC 30 0 [26, 14, 62] (by decide)), (m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)), ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [26, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [26, 22, 62] (by decide)), ⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨(m.sepC 31 (by decide)), ⟨(m.upC 31 0 [30, 29, 27] (by decide)), (m.upC 31 0 [27, 23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 27, 23] (by decide)), ⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 27, 15] (by decide)), ⟨(m.upC 31 1 [29, 27, 63] (by decide)), (m.upC 31 1 [29, 23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)), ⟨(m.upC 31 1 [27, 23, 15] (by decide)), (m.upC 31 1 [27, 23, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [35, 41, 49] (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 41, 1] (by decide)), ⟨(m.upC 33 0 [35, 49, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.upC 33 0 [41, 49, 1] (by decide))⟩⟩, ⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), ⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)), ⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 49, 1] (by decide)), ⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)), ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 50, 2] (by decide)), ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 50] (by decide)), ⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 1 [35, 42, 2] (by decide)), ⟨(m.upC 34 1 [35, 50, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), ⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.upC 35 1 [34, 33, 43] (by decide)), ⟨(m.upC 35 1 [34, 39, 51] (by decide)), (m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [33, 39, 43] (by decide)), ⟨(m.upC 35 1 [33, 39, 51] (by decide)), (m.upC 35 1 [33, 39, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)), ⟨(m.upC 37 1 [36, 33, 5] (by decide)), (m.upC 37 1 [36, 45, 53] (by decide))⟩⟩, ⟨(m.upC 37 1 [36, 45, 5] (by decide)), ⟨(m.upC 37 1 [39, 45, 5] (by decide)), (m.upC 37 1 [33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [39, 36, 46] (by decide)), (m.upC 38 1 [39, 34, 46] (by decide))⟩⟩, ⟨(m.upC 38 1 [39, 34, 6] (by decide)), ⟨(m.upC 38 1 [39, 46, 54] (by decide)), (m.upC 38 1 [39, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)), ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 46, 54] (by decide))⟩⟩, ⟨(m.upC 38 1 [36, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.upC 39 0 [38, 37, 47] (by decide)), (m.upC 39 0 [38, 37, 55] (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 37, 7] (by decide)), ⟨(m.upC 39 0 [38, 35, 47] (by decide)), (m.upC 39 0 [38, 35, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [38, 35, 7] (by decide)), ⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 55, 7] (by decide)), ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), ⟨(m.upC 39 0 [37, 47, 55] (by decide)), (m.upC 39 0 [37, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 0 [37, 55, 7] (by decide)), ⟨(m.upC 39 0 [35, 47, 55] (by decide)), (m.upC 39 0 [35, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)), ⟨(m.upC 39 0 [47, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 35] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 37, 47] (by decide)), (m.upC 39 1 [38, 37, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 37, 7] (by decide)), (m.upC 39 1 [38, 35, 47] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [38, 35, 55] (by decide)), ⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)), ⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 1 [37, 47, 7] (by decide)), ⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩, ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), ⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)), ⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [43, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 42 1 [40, 46, 58] (by decide)), ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 58] (by decide))⟩⟩, ⟨(m.upC 42 1 [40, 58, 10] (by decide)), ⟨(m.upC 42 1 [46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 47, 35] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), ⟨(m.upC 43 0 [41, 47, 35] (by decide)), (m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), ⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 35, 59] (by decide)), ⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), ⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [35, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [47, 41, 37] (by decide)), (m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)), ⟨(m.upC 45 0 [47, 37, 61] (by decide)), (m.upC 45 0 [47, 37, 13] (by decide))⟩⟩, ⟨(m.upC 45 0 [47, 61, 13] (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 37] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 37, 61] (by decide))⟩⟩, ⟨(m.upC 45 1 [41, 61, 13] (by decide)), ⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [47, 42, 38] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)), ⟨(m.upC 46 0 [47, 38, 62] (by decide)), (m.upC 46 0 [47, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 0 [47, 62, 14] (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [42, 62, 14] (by decide)), ⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩, ⟨(m.sepC 47 (by decide)), ⟨(m.upC 47 0 [46, 43, 15] (by decide)), (m.upC 47 0 [46, 39, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [45, 43, 39] (by decide)), ⟨(m.upC 47 0 [45, 43, 15] (by decide)), (m.upC 47 0 [43, 39, 63] (by decide))⟩⟩, ⟨(m.upC 47 0 [43, 39, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 63] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 55, 35] (by decide)), ⟨(m.upC 51 0 [50, 55, 19] (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 55, 35] (by decide)), ⟨(m.upC 51 0 [49, 55, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [55, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 0 [55, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [55, 49, 61] (by decide))⟩⟩, ⟨(m.upC 53 0 [55, 49, 37] (by decide)), ⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)), ⟨(m.upC 53 0 [55, 37, 21] (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 61, 21] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 37] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)), ⟨(m.upC 53 1 [49, 61, 37] (by decide)), (m.upC 53 1 [49, 61, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [61, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨(m.upC 54 0 [55, 50, 62] (by decide)), ⟨(m.upC 54 0 [55, 50, 38] (by decide)), (m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 62, 38] (by decide)), ⟨(m.upC 54 0 [55, 62, 22] (by decide)), (m.upC 54 0 [55, 38, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [50, 62, 38] (by decide)), ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.upC 54 1 [50, 62, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [50, 38, 22] (by decide)), ⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩⟩, ⟨(m.upC 55 0 [54, 53, 39] (by decide)), ⟨(m.upC 55 0 [54, 51, 39] (by decide)), (m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)), ⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩, ⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 63] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 23] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 23] (by decide)), (m.upC 55 1 [53, 63, 23] (by decide))⟩⟩, ⟨(m.upC 55 1 [51, 63, 23] (by decide)), ⟨(m.upC 55 1 [51, 39, 23] (by decide)), (m.upC 55 1 [63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [61, 41, 25] (by decide)), ⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 50, 26] (by decide)), ⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [62, 50, 26] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 42] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [62, 50, 26] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨(m.upC 58 1 [50, 42, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩, ⟨(m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩⟩, ⟨(m.upC 59 0 [58, 43, 27] (by decide)), ⟨(m.upC 59 0 [57, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 57, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 57, 27] (by decide)), ⟨(m.upC 59 1 [58, 63, 43] (by decide)), (m.upC 59 1 [58, 63, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [58, 51, 27] (by decide)), ⟨(m.upC 59 1 [57, 63, 27] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.upC 59 1 [57, 43, 27] (by decide)), ⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 63, 57] (by decide)), ⟨(m.upC 61 0 [60, 63, 53] (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 29] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.upC 61 0 [60, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.upC 61 0 [60, 45, 29] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 63, 57] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 63, 53] (by decide)), ⟨(m.upC 61 1 [60, 63, 45] (by decide)), (m.upC 61 1 [60, 63, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.upC 62 0 [63, 60, 46] (by decide)), (m.upC 62 0 [63, 60, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩, ⟨(m.upC 62 0 [60, 54, 46] (by decide)), ⟨(m.upC 62 0 [60, 54, 30] (by decide)), (m.upC 62 0 [60, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [63, 60, 58] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩⟩, ⟨(m.upC 62 1 [63, 60, 46] (by decide)), ⟨(m.upC 62 1 [63, 60, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 63 (by decide)), ⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 55] (by decide)), (m.upC 63 0 [61, 59, 47] (by decide))⟩⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)), ⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 59, 47] (by decide)), ⟨(m.upC 63 1 [62, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 55] (by decide))⟩⟩, ⟨(m.upC 63 1 [61, 59, 47] (by decide)), ⟨(m.upC 63 1 [61, 59, 31] (by decide)), (m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 47] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 55, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨(m.conC 2 (by decide)), ⟨(m.conC 4 (by decide)), (m.conC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.bitC 1 0 (by decide)), ⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩⟩, ⟨(m.bitC 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩⟩, ⟨(m.bitC 2 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 2 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 2 2 (by decide)), ⟨(m.bitC 2 4 (by decide)), (m.bitC 5 0 (by decide))⟩⟩, ⟨(m.bitC 6 0 (by decide)), ⟨(m.bitC 7 0 (by decide)), (m.bitC 7 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 2 (by decide)), ⟨(m.bitC 7 3 (by decide)), (m.bitC 7 4 (by decide))⟩⟩, ⟨(m.bitC 7 5 (by decide)), ⟨(m.bitC 9 0 (by decide)), (m.bitC 10 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.bitC 11 0 (by decide)), ⟨(m.bitC 11 1 (by decide)), (m.bitC 11 2 (by decide))⟩⟩, ⟨(m.bitC 11 3 (by decide)), ⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 (by decide)), ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩, ⟨(m.bitC 13 3 (by decide)), ⟨(m.bitC 13 4 (by decide)), (m.bitC 14 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 (by decide)), ⟨(m.bitC 14 2 (by decide)), (m.bitC 14 3 (by decide))⟩⟩, ⟨(m.bitC 14 4 (by decide)), ⟨(m.bitC 14 5 (by decide)), (m.bitC 17 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 4 (by decide)), ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 4 (by decide))⟩⟩, ⟨(m.bitC 18 5 (by decide)), ⟨(m.bitC 19 0 (by decide)), (m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.bitC 19 2 (by decide)), ⟨(m.bitC 19 3 (by decide)), (m.bitC 19 4 (by decide))⟩⟩, ⟨(m.bitC 19 5 (by decide)), ⟨(m.bitC 20 2 (by decide)), (m.bitC 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 (by decide)), ⟨(m.bitC 21 2 (by decide)), (m.bitC 21 3 (by decide))⟩⟩, ⟨(m.bitC 21 4 (by decide)), ⟨(m.bitC 22 0 (by decide)), (m.bitC 22 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 2 (by decide)), ⟨(m.bitC 24 2 (by decide)), (m.bitC 24 4 (by decide))⟩⟩, ⟨(m.bitC 25 0 (by decide)), ⟨(m.bitC 25 1 (by decide)), (m.bitC 25 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 4 (by decide)), ⟨(m.bitC 26 0 (by decide)), (m.bitC 26 1 (by decide))⟩⟩, ⟨⟨(m.bitC 26 2 (by decide)), (m.bitC 26 3 (by decide))⟩, ⟨(m.bitC 26 4 (by decide)), (m.bitC 29 0 (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨(m.bitC 29 4 (by decide)), ⟨(m.bitC 30 0 (by decide)), (m.bitC 30 4 (by decide))⟩⟩, ⟨(m.bitC 31 0 (by decide)), ⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 3 (by decide)), ⟨(m.bitC 31 4 (by decide)), (m.bitC 31 5 (by decide))⟩⟩, ⟨(m.bitC 33 0 (by decide)), ⟨(m.bitC 33 4 (by decide)), (m.bitC 34 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 4 (by decide)), ⟨(m.bitC 35 0 (by decide)), (m.bitC 35 1 (by decide))⟩⟩, ⟨(m.bitC 35 2 (by decide)), ⟨(m.bitC 35 3 (by decide)), (m.bitC 35 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 5 (by decide)), ⟨(m.bitC 37 0 (by decide)), (m.bitC 37 1 (by decide))⟩⟩, ⟨(m.bitC 37 2 (by decide)), ⟨(m.bitC 37 4 (by decide)), (m.bitC 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.bitC 38 1 (by decide)), ⟨(m.bitC 38 2 (by decide)), (m.bitC 38 3 (by decide))⟩⟩, ⟨(m.bitC 38 4 (by decide)), ⟨(m.bitC 40 4 (by decide)), (m.bitC 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 (by decide)), ⟨(m.bitC 41 2 (by decide)), (m.bitC 42 0 (by decide))⟩⟩, ⟨(m.bitC 42 1 (by decide)), ⟨(m.bitC 42 2 (by decide)), (m.bitC 45 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 4 (by decide)), ⟨(m.bitC 45 5 (by decide)), (m.bitC 46 4 (by decide))⟩⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 47 0 (by decide)), (m.bitC 47 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 2 (by decide)), ⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 47 5 (by decide)), (m.bitC 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.bitC 49 1 (by decide)), ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨(m.bitC 49 4 (by decide)), ⟨(m.bitC 49 5 (by decide)), (m.bitC 50 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 1 (by decide)), ⟨(m.bitC 50 2 (by decide)), (m.bitC 50 4 (by decide))⟩⟩, ⟨(m.bitC 50 5 (by decide)), ⟨(m.bitC 53 0 (by decide)), (m.bitC 54 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 0 (by decide)), ⟨(m.bitC 55 1 (by decide)), (m.bitC 55 2 (by decide))⟩⟩, ⟨(m.bitC 55 3 (by decide)), ⟨(m.conC 9 (by decide)), (m.bitC 55 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 5 (by decide)), ⟨(m.bitC 57 0 (by decide)), (m.bitC 58 0 (by decide))⟩⟩, ⟨(m.bitC 59 0 (by decide)), ⟨(m.bitC 59 1 (by decide)), (m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)), ⟨(m.bitC 59 3 (by decide)), (m.bitC 59 4 (by decide))⟩⟩, ⟨(m.bitC 59 5 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 61 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩, ⟨(m.bitC 61 3 (by decide)), ⟨(m.bitC 61 4 (by decide)), (m.bitC 62 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 6 (by decide)), ⟨(m.bitC 62 1 (by decide)), (m.bitC 62 2 (by decide))⟩⟩, ⟨(m.bitC 62 3 (by decide)), ⟨(m.bitC 62 4 (by decide)), (m.filledC 1 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 2 (by decide)), ⟨(m.forcedC 4 0 (by decide)), (m.forcedC 4 1 (by decide))⟩⟩, ⟨(m.filledC 7 (by decide)), ⟨(m.forcedC 8 0 (by decide)), (m.forcedC 8 1 (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨(m.filledC 11 (by decide)), ⟨(m.filledC 13 (by decide)), (m.filledC 14 (by decide))⟩⟩, ⟨(m.forcedC 16 0 (by decide)), ⟨(m.forcedC 16 1 (by decide)), (m.filledC 19 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 21 (by decide)), ⟨(m.filledC 22 (by decide)), (m.filledC 25 (by decide))⟩⟩, ⟨(m.filledC 26 (by decide)), ⟨(m.forcedC 28 0 (by decide)), (m.forcedC 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.filledC 31 (by decide)), ⟨(m.forcedC 32 0 (by decide)), (m.forcedC 32 1 (by decide))⟩⟩, ⟨(m.filledC 35 (by decide)), ⟨(m.filledC 37 (by decide)), (m.filledC 38 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 41 (by decide)), ⟨(m.filledC 42 (by decide)), (m.forcedC 44 0 (by decide))⟩⟩, ⟨(m.forcedC 44 1 (by decide)), ⟨(m.filledC 47 (by decide)), (m.filledC 49 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.filledC 50 (by decide)), ⟨(m.forcedC 52 0 (by decide)), (m.forcedC 52 1 (by decide))⟩⟩, ⟨(m.filledC 55 (by decide)), ⟨(m.forcedC 56 0 (by decide)), (m.forcedC 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 59 (by decide)), ⟨(m.filledC 61 (by decide)), (m.filledC 62 (by decide))⟩⟩, ⟨(m.cycleC [24, 25, 26, 27, 31, 32, 49, 51, 52, 56, 58, 61, 62, 83, 84, 85, 86, 87, 92, 113, 114, 118, 124, 125, 127, 128] (by decide)), ⟨(m.cycleC [1, 3, 4, 6, 12, 13, 14, 37, 38, 39, 44, 47, 48, 65, 66, 72, 74, 77, 79, 80, 99, 100, 104, 105, 106, 107] (by decide)), (m.cycleC [40, 41, 42, 43, 47, 48, 49, 51, 52, 56, 58, 61, 62, 99, 100, 101, 102, 103, 108, 113, 114, 118, 124, 125, 127, 128] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.cycleC [1, 3, 4, 6, 12, 13, 14, 21, 22, 23, 28, 31, 32, 65, 66, 72, 74, 77, 79, 80, 83, 84, 88, 89, 90, 91] (by decide)), ⟨(m.cycleC [13, 15, 16, 21, 22, 23, 30, 40, 48, 55, 56, 61, 62, 71, 72, 77, 78, 88, 96, 101, 102, 103, 110, 125, 127, 128] (by decide)), (m.cycleC [1, 3, 4, 20, 28, 34, 41, 42, 43, 49, 50, 59, 60, 65, 66, 75, 76, 82, 89, 90, 91, 100, 108, 113, 115, 116] (by decide))⟩⟩, ⟨(m.cycleC [13, 15, 16, 25, 26, 27, 30, 44, 48, 59, 60, 61, 62, 75, 76, 77, 78, 92, 96, 105, 106, 107, 110, 125, 127, 128] (by decide)), ⟨(m.cycleC [1, 3, 4, 20, 24, 34, 37, 38, 39, 49, 50, 55, 56, 65, 66, 71, 72, 82, 85, 86, 87, 100, 104, 113, 115, 116] (by decide)), (m.cycleC [13, 15, 16, 24, 32, 37, 38, 39, 46, 55, 56, 61, 62, 71, 72, 77, 78, 85, 86, 87, 94, 104, 112, 125, 127, 128] (by decide))⟩⟩⟩, ⟨⟨(m.cycleC [1, 3, 4, 18, 25, 26, 27, 36, 44, 49, 50, 59, 60, 65, 66, 75, 76, 84, 92, 98, 105, 106, 107, 113, 115, 116] (by decide)), ⟨(m.cycleC [13, 15, 16, 28, 32, 41, 42, 43, 46, 59, 60, 61, 62, 75, 76, 77, 78, 89, 90, 91, 94, 108, 112, 125, 127, 128] (by decide)), (m.cycleC [1, 3, 4, 18, 21, 22, 23, 36, 40, 49, 50, 55, 56, 65, 66, 71, 72, 84, 88, 98, 101, 102, 103, 113, 115, 116] (by decide))⟩⟩, ⟨(m.cycleC [21, 22, 23, 28, 31, 32, 49, 51, 52, 54, 60, 61, 62, 83, 84, 88, 89, 90, 91, 113, 114, 120, 122, 125, 127, 128] (by decide)), ⟨(m.cycleC [1, 3, 4, 8, 10, 13, 14, 40, 41, 42, 43, 47, 48, 65, 66, 70, 76, 77, 79, 80, 99, 100, 101, 102, 103, 108] (by decide)), (m.cycleC [37, 38, 39, 44, 47, 48, 49, 51, 52, 54, 60, 61, 62, 99, 100, 104, 105, 106, 107, 113, 114, 120, 122, 125, 127, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.cycleC [1, 3, 4, 8, 10, 13, 14, 24, 25, 26, 27, 31, 32, 65, 66, 70, 76, 77, 79, 80, 83, 84, 85, 86, 87, 92] (by decide)), ⟨(m.cycleC [21, 22, 23, 28, 30, 32, 49, 50, 52, 55, 60, 61, 63, 82, 84, 88, 89, 90, 91, 113, 115, 120, 123, 125, 126, 128] (by decide)), (m.cycleC [1, 2, 4, 8, 11, 13, 15, 40, 41, 42, 43, 46, 48, 65, 67, 71, 76, 77, 78, 80, 98, 100, 101, 102, 103, 108] (by decide))⟩⟩, ⟨(m.cycleC [40, 41, 42, 43, 46, 48, 49, 50, 52, 56, 59, 61, 63, 98, 100, 101, 102, 103, 108, 113, 115, 119, 124, 125, 126, 128] (by decide)), ⟨(m.cycleC [1, 2, 4, 7, 12, 13, 15, 21, 22, 23, 28, 30, 32, 65, 67, 72, 75, 77, 78, 80, 82, 84, 88, 89, 90, 91] (by decide)), (m.cycleC [13, 14, 16, 21, 22, 23, 31, 40, 48, 54, 56, 61, 63, 70, 72, 77, 79, 88, 96, 101, 102, 103, 111, 125, 126, 128] (by decide))⟩⟩⟩, ⟨⟨(m.cycleC [1, 2, 4, 20, 28, 35, 41, 42, 43, 49, 51, 58, 60, 65, 67, 74, 76, 83, 89, 90, 91, 100, 108, 113, 114, 116] (by decide)), ⟨(m.cycleC [13, 14, 16, 28, 32, 41, 42, 43, 47, 58, 60, 61, 63, 74, 76, 77, 79, 89, 90, 91, 95, 108, 112, 125, 126, 128] (by decide)), (m.cycleC [1, 2, 4, 19, 21, 22, 23, 36, 40, 49, 51, 54, 56, 65, 67, 70, 72, 84, 88, 99, 101, 102, 103, 113, 114, 116] (by decide))⟩⟩, ⟨(m.cycleC [13, 14, 16, 24, 32, 37, 38, 39, 47, 54, 56, 61, 63, 70, 72, 77, 79, 85, 86, 87, 95, 104, 112, 125, 126, 128] (by decide)), ⟨(m.cycleC [1, 2, 4, 19, 25, 26, 27, 36, 44, 49, 51, 58, 60, 65, 67, 74, 76, 84, 92, 99, 105, 106, 107, 113, 114, 116] (by decide)), (m.cycleC [13, 14, 16, 25, 26, 27, 31, 44, 48, 58, 60, 61, 63, 74, 76, 77, 79, 92, 96, 105, 106, 107, 111, 125, 126, 128] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.cycleC [1, 2, 4, 20, 24, 35, 37, 38, 39, 49, 51, 54, 56, 65, 67, 70, 72, 83, 85, 86, 87, 100, 104, 113, 114, 116] (by decide)), ⟨(m.cycleC [1, 2, 4, 7, 12, 13, 15, 37, 38, 39, 44, 46, 48, 65, 67, 72, 75, 77, 78, 80, 98, 100, 104, 105, 106, 107] (by decide)), (m.cycleC [24, 25, 26, 27, 30, 32, 49, 50, 52, 56, 59, 61, 63, 82, 84, 85, 86, 87, 92, 113, 115, 119, 124, 125, 126, 128] (by decide))⟩⟩, ⟨(m.cycleC [1, 2, 6, 12, 13, 15, 16, 35, 36, 37, 38, 39, 44, 65, 67, 68, 72, 74, 77, 78, 104, 105, 106, 107, 111, 112] (by decide)), ⟨(m.cycleC [19, 20, 24, 25, 26, 27, 49, 50, 56, 58, 61, 63, 64, 85, 86, 87, 92, 95, 96, 113, 115, 116, 118, 124, 125, 126] (by decide)), (m.cycleC [35, 36, 40, 41, 42, 43, 49, 50, 56, 58, 61, 63, 64, 101, 102, 103, 108, 111, 112, 113, 115, 116, 118, 124, 125, 126] (by decide))⟩⟩⟩, ⟨⟨(m.cycleC [1, 2, 6, 12, 13, 15, 16, 19, 20, 21, 22, 23, 28, 65, 67, 68, 72, 74, 77, 78, 88, 89, 90, 91, 95, 96] (by decide)), ⟨(m.cycleC [1, 2, 4, 8, 11, 13, 15, 24, 25, 26, 27, 30, 32, 65, 67, 71, 76, 77, 78, 80, 82, 84, 85, 86, 87, 92] (by decide)), (m.cycleC [37, 38, 39, 44, 46, 48, 49, 50, 52, 55, 60, 61, 63, 98, 100, 104, 105, 106, 107, 113, 115, 120, 123, 125, 126, 128] (by decide))⟩⟩, ⟨(m.cycleC [10, 12, 13, 15, 28, 32, 41, 42, 43, 47, 61, 62, 64, 77, 78, 80, 89, 90, 91, 95, 108, 112, 122, 124, 125, 127] (by decide)), ⟨(m.cycleC [1, 3, 6, 8, 19, 21, 22, 23, 36, 40, 49, 50, 52, 65, 66, 68, 84, 88, 99, 101, 102, 103, 113, 115, 118, 120] (by decide)), (m.cycleC [11, 12, 13, 14, 28, 32, 41, 42, 43, 46, 61, 63, 64, 77, 79, 80, 89, 90, 91, 94, 108, 112, 123, 124, 125, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.cycleC [1, 2, 7, 8, 18, 21, 22, 23, 36, 40, 49, 51, 52, 65, 67, 68, 84, 88, 98, 101, 102, 103, 113, 114, 119, 120] (by decide)), ⟨(m.cycleC [1, 3, 10, 12, 20, 28, 35, 41, 42, 43, 49, 50, 52, 65, 66, 68, 83, 89, 90, 91, 100, 108, 113, 115, 122, 124] (by decide)), (m.cycleC [6, 8, 13, 15, 21, 22, 23, 31, 40, 48, 61, 62, 64, 77, 78, 80, 88, 96, 101, 102, 103, 111, 118, 120, 125, 127] (by decide))⟩⟩, ⟨(m.cycleC [34, 36, 40, 41, 42, 43, 49, 51, 56, 59, 61, 62, 64, 101, 102, 103, 108, 110, 112, 113, 114, 116, 119, 124, 125, 127] (by decide)), ⟨(m.cycleC [1, 3, 7, 12, 13, 14, 16, 18, 20, 21, 22, 23, 28, 65, 66, 68, 72, 75, 77, 79, 88, 89, 90, 91, 94, 96] (by decide)), (m.cycleC [1, 2, 11, 12, 20, 28, 34, 41, 42, 43, 49, 51, 52, 65, 67, 68, 82, 89, 90, 91, 100, 108, 113, 114, 123, 124] (by decide))⟩⟩⟩, ⟨⟨(m.cycleC [7, 8, 13, 14, 21, 22, 23, 30, 40, 48, 61, 63, 64, 77, 79, 80, 88, 96, 101, 102, 103, 110, 119, 120, 125, 126] (by decide)), ⟨(m.cycleC [1, 2, 11, 12, 18, 25, 26, 27, 36, 44, 49, 51, 52, 65, 67, 68, 84, 92, 98, 105, 106, 107, 113, 114, 123, 124] (by decide)), (m.cycleC [7, 8, 13, 14, 24, 32, 37, 38, 39, 46, 61, 63, 64, 77, 79, 80, 85, 86, 87, 94, 104, 112, 119, 120, 125, 126] (by decide))⟩⟩, ⟨(m.cycleC [1, 3, 10, 12, 19, 25, 26, 27, 36, 44, 49, 50, 52, 65, 66, 68, 84, 92, 99, 105, 106, 107, 113, 115, 122, 124] (by decide)), ⟨(m.cycleC [6, 8, 13, 15, 24, 32, 37, 38, 39, 47, 61, 62, 64, 77, 78, 80, 85, 86, 87, 95, 104, 112, 118, 120, 125, 127] (by decide)), (m.cycleC [11, 12, 13, 14, 25, 26, 27, 30, 44, 48, 61, 63, 64, 77, 79, 80, 92, 96, 105, 106, 107, 110, 123, 124, 125, 126] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.cycleC [1, 2, 7, 8, 20, 24, 34, 37, 38, 39, 49, 51, 52, 65, 67, 68, 82, 85, 86, 87, 100, 104, 113, 114, 119, 120] (by decide)), ⟨(m.cycleC [1, 3, 6, 8, 20, 24, 35, 37, 38, 39, 49, 50, 52, 65, 66, 68, 83, 85, 86, 87, 100, 104, 113, 115, 118, 120] (by decide)), (m.cycleC [10, 12, 13, 15, 25, 26, 27, 31, 44, 48, 61, 62, 64, 77, 78, 80, 92, 96, 105, 106, 107, 111, 122, 124, 125, 127] (by decide))⟩⟩, ⟨(m.cycleC [18, 20, 24, 25, 26, 27, 49, 51, 56, 59, 61, 62, 64, 85, 86, 87, 92, 94, 96, 113, 114, 116, 119, 124, 125, 127] (by decide)), ⟨(m.cycleC [1, 3, 7, 12, 13, 14, 16, 34, 36, 37, 38, 39, 44, 65, 66, 68, 72, 75, 77, 79, 104, 105, 106, 107, 110, 112] (by decide)), (m.cycleC [1, 2, 8, 10, 13, 15, 16, 19, 20, 24, 25, 26, 27, 65, 67, 68, 70, 76, 77, 78, 85, 86, 87, 92, 95, 96] (by decide))⟩⟩⟩, ⟨⟨(m.cycleC [35, 36, 37, 38, 39, 44, 49, 50, 54, 60, 61, 63, 64, 104, 105, 106, 107, 111, 112, 113, 115, 116, 120, 122, 125, 126] (by decide)), ⟨(m.cycleC [1, 2, 8, 10, 13, 15, 16, 35, 36, 40, 41, 42, 43, 65, 67, 68, 70, 76, 77, 78, 101, 102, 103, 108, 111, 112] (by decide)), (m.cycleC [19, 20, 21, 22, 23, 28, 49, 50, 54, 60, 61, 63, 64, 88, 89, 90, 91, 95, 96, 113, 115, 116, 120, 122, 125, 126] (by decide))⟩⟩, ⟨⟨(m.cycleC [1, 3, 8, 11, 13, 14, 16, 18, 20, 24, 25, 26, 27, 65, 66, 68, 71, 76, 77, 79, 85, 86, 87, 92, 94, 96] (by decide)), (m.cycleC [34, 36, 37, 38, 39, 44, 49, 51, 55, 60, 61, 62, 64, 104, 105, 106, 107, 110, 112, 113, 114, 116, 120, 123, 125, 127] (by decide))⟩, ⟨(m.cycleC [1, 3, 8, 11, 13, 14, 16, 34, 36, 40, 41, 42, 43, 65, 66, 68, 71, 76, 77, 79, 101, 102, 103, 108, 110, 112] (by decide)), (m.cycleC [18, 20, 21, 22, 23, 28, 49, 51, 55, 60, 61, 62, 64, 88, 89, 90, 91, 94, 96, 113, 114, 116, 120, 123, 125, 127] (by decide))⟩⟩⟩⟩⟩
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
end Cert003355
namespace Q7.Orbit003355
open Cert003355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 60, 12, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003355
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
namespace Packed003355
open Replay
def leaf (v : Nat) : Store := .tip (readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 9060786307))) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 7305658333200028598407) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 7379454317793767399556) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 6346382602072256233604) (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964))))) (.fork (.fork (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 6420178585566483398790))))) (.fork (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842271574581174410) (leaf 7600842271574514024582))) (.fork (leaf 1187857) (.fork (leaf 26939175854089) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 97316511015053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114910844559503) (.fork (leaf 88520417976457) (leaf 114910844559497))) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 6641530511650192507012)))) (.fork (.fork (leaf 7822122132367603810436) (.fork (leaf 7822230218758660702340) (leaf 7822230220957683957892))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 6715326495144419672198)))) (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 7896026205551489900690) (leaf 7896026205551422750854))) (.fork (leaf 1253401) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))) (.fork (.fork (leaf 101715094462613) (.fork (leaf 88520954929289) (leaf 119309428007063))) (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 6789122479188201341064)))))) (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 10671595675))) (.fork (leaf 65893320069447223409262730) (.fork (leaf 1286173) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 18143888236557) (.fork (leaf 33537319477275) (leaf 51129505521691))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 8117414157133615890572))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 105014166282395)))))) (.fork (.fork (.fork (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 53328528777233) (leaf 53330676293661))) (.fork (leaf 53328528744465) (.fork (leaf 88521357598865) (leaf 106113677910169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (leaf 123708011454623) (.fork (leaf 88521223381137) (leaf 106113677893785)))) (.fork (.fork (leaf 123705863938201) (.fork (leaf 106113677893777) (leaf 123705863938193))) (.fork (leaf 123708011454621) (.fork (leaf 8265006124671624741008) (leaf 8265006124671490523280))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188))))) (.fork (.fork (.fork (leaf 8412526037914533249156) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88859811120685952352403462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 6715398561535624495238) (leaf 8486322024707362447522))))) (.fork (.fork (.fork (leaf 8486285992611741450374) (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670))) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 97318121824421) (leaf 101716168335525)))))) (.fork (.fork (.fork (.fork (leaf 92919941079177) (.fork (leaf 101716705222823) (leaf 97318121824393))) (.fork (leaf 101716168335497) (.fork (leaf 101716705222821) (leaf 97318121808009)))) (.fork (.fork (leaf 101716168319113) (.fork (leaf 128105521160357) (leaf 101716705222793))) (.fork (leaf 128105521225897) (.fork (leaf 128105521160329) (leaf 6789194545579406164104))))) (.fork (.fork (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 33538124898317)) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (leaf 130304812916909) (.fork (leaf 130303739076749) (leaf 130304812884109))))) (.fork (.fork (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 97318524510375) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (leaf 105015105904783) (.fork (leaf 131404458745999) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))))) (.fork (.fork (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (leaf 62125695688749) (.fork (leaf 35737416622121) (leaf 26941189333009)))) (.fork (.fork (leaf 62125695688745) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (leaf 62125695688721) (.fork (leaf 35737416605737) (leaf 26941055115281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (leaf 62125695672337) (.fork (leaf 35737416572945) (leaf 62126769446953)))) (.fork (.fork (leaf 62125695639569) (.fork (leaf 62126769446929) (leaf 97318524526761))) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 97318524493969) (leaf 132503030849705))) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 132503030849681)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132503030800529))) (.fork (leaf 132504104607889) (.fork (leaf 8855301943827497320616) (leaf 8855301943827497320592)))) (.fork (.fork (leaf 8855301943827497287824) (.fork (leaf 8855301943827363070096) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 8929061900174174208146) (leaf 8929061901273685835922))))) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 33538661834773))) (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 134702859460787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322573461))) (.fork (leaf 103916265447573) (.fork (leaf 134702859493557) (leaf 103915996881045)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))))) (.fork (.fork (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 30239992635415) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 105015777091735) (.fork (leaf 100617327796375) (leaf 135801968418983)))))) (.fork (.fork (.fork (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033))) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305))) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 101717107875993) (leaf 136901614297257))))) (.fork (.fork (.fork (leaf 136901614297241) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 7084382990303170461848)))))) (.fork (.fork (.fork (.fork (leaf 9150449853405433594024) (.fork (leaf 9150449853405433594008) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905971869))) (.fork (.fork (leaf 139100905906333) (leaf 7084401006900703232156)) (.fork (leaf 9298023808194401697964) (leaf 9298023808194401697948))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9298023808194401632412) (.fork (leaf 9298010295745849426076) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263))))) (.fork (.fork (.fork (leaf 96111964126363120197550110) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 105015642808479))) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223)))))) (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (.fork (leaf 9371810785588751483038) (leaf 9371806279240076607646))) (.fork (leaf 1581121) (.fork (leaf 35738356260921) (leaf 70922862534705)))) (.fork (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))))) (.fork (.fork (.fork (leaf 106115691389105) (.fork (leaf 106115691389089) (leaf 106115557171377))) (.fork (leaf 106115557171361) (.fork (leaf 141300197728441) (leaf 106115557105825)))) (.fork (.fork (leaf 141300197728433) (.fork (leaf 106115288670369) (leaf 141300197695665))) (.fork (leaf 141300197695649) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9445602264933595545760) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))) (.fork (leaf 9445602263833815416992) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 55531042021381))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))) (.fork (.fork (leaf 8412670172895966150788) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 56630151012359) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 127008023044231))) (.fork (leaf 8486466157489772093634) (.fork (leaf 8486430125394151096454) (leaf 8486466154191170060422)))) (.fork (.fork (leaf 8486466157489704943750) (.fork (leaf 1646665) (leaf 57730333810761))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 119310502125765) (.fork (leaf 128107132035271) (leaf 128107668906183)))) (.fork (.fork (leaf 119311039013061) (.fork (leaf 128107132035269) (leaf 114912455598217))) (.fork (leaf 8560262142083443769540) (.fork (leaf 7969930299079227113608) (leaf 8560226109437932765320)))))) (.fork (.fork (.fork (.fork (leaf 8560262138234951729288) (.fork (leaf 8560262142083443769480) (leaf 8560262142083443753096))) (.fork (leaf 8634058123378647646346) (.fork (leaf 8634058124478159274122) (leaf 1679437)))) (.fork (.fork (leaf 51132727140365) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (leaf 121509793849485) (.fork (leaf 121510062301325) (leaf 121509793800333)))) (.fork (.fork (leaf 8707854109071898132676) (.fork (leaf 8117504253868195217548) (leaf 8707800064226900869260))) (.fork (leaf 8707854109071898132620) (.fork (leaf 8707854107422429315212) (leaf 8707854109071898083468))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (.fork (leaf 52232104534031) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945547) (leaf 122609573945543))) (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 131405666967695))))) (.fork (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 131406606491851))) (.fork (leaf 131405532717199) (.fork (leaf 131406606491847) (leaf 8781650092566125297862)))) (.fork (.fork (leaf 8191291231262545068174) (.fork (leaf 8781587041621250719886) (leaf 8781650092566125297806))) (.fork (leaf 8781650092566125265038) (.fork (leaf 8781650092016033906830) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 114912858317001))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (leaf 123709085573321))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 8929206032956583854226))) (.fork (leaf 8929206034056095482002) (.fork (leaf 1744981) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 134704470319301)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 119311307415701) (leaf 134704738771093))) (.fork (leaf 134704470204565) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))) (.fork (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 122610110881943) (leaf 119311441649815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804116164807))) (.fork (leaf 135804116164759) (.fork (leaf 135804653068487) (leaf 9076798002144061571270)))) (.fork (.fork (leaf 8191327264458147414166) (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734))) (.fork (leaf 9076798002144061472918) (.fork (leaf 9076798001593970114710) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348821) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)))) (.fork (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121517887267174711324) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 9298167940976811344076)))) (.fork (.fork (leaf 9298167940976811344028) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 105785658223678075989245982) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 122609976598687))) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 9371954918371161194654) (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726))) (.fork (leaf 1843297) (.fork (leaf 53332690018337) (leaf 53332689952801))))) (.fork (.fork (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 70925010280529))) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212113) (leaf 141302345490649)))))) (.fork (.fork (.fork (.fork (leaf 123709890961617) (.fork (leaf 141302345474265) (leaf 141302345474257))) (.fork (leaf 141302345441489) (.fork (leaf 141302345441441) (leaf 9445746397716005191888)))) (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 15504023779))) (.fork (leaf 73148646198864834995962018) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 64328209031237))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 9076870068535266164902) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66528037642341))) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66527500738633))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (leaf 62129453998121) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 9150666052579047833768)))) (.fork (.fork (leaf 9150666052578913616040) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)))) (.fork (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 9372026984762366017742)))) (.fork (.fork (leaf 9372026984762366017710) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 62129856913457)))))) (.fork (.fork (.fork (.fork (leaf 62129722695761) (.fork (leaf 70926084186193) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))) (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 141303419363505))))) (.fork (.fork (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 141303419347121))) (.fork (leaf 141303419314353) (.fork (leaf 132506789224625) (leaf 141303419117745)))) (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533))) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434528969722038816768052))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 9298276040563618513108)))))) (.fork (.fork (.fork (.fork (leaf 9298276040563618513076) (.fork (leaf 9298276040563618382004) (leaf 9150688575524852891828))) (.fork (leaf 9298262528114529304756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))))) (.fork (.fork (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (leaf 140204310192311)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805189939383) (.fork (leaf 9372063017957968363734) (leaf 9372063017957968363702))) (.fork (leaf 9372063017957968232630) (.fork (leaf 9150697582724241866934) (leaf 9372058511608756486326)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528440164409) (.fork (leaf 66528305946681) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775554745) (.fork (leaf 141303956299993) (leaf 141303956299961))) (.fork (leaf 136905775456441) (.fork (leaf 141303956283577) (leaf 136905641238745)))))) (.fork (.fork (.fork (.fork (leaf 136905641107641) (.fork (leaf 141303956185305) (leaf 141303956054201))) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 76776087835078665290072250) (leaf 2072701))) (.fork (leaf 70926889607285) (.fork (leaf 70926889607277) (leaf 70926889607261)))) (.fork (.fork (leaf 70926889607229) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))) (.fork (leaf 141304224768237) (.fork (leaf 141304224768221) (leaf 141304224768189)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 70927023825015))) (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 70927023824959)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 141304358985919) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 9445881518900173848766))))) (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926621089857) (leaf 141304358969585))) (.fork (leaf 141304358969569) (.fork (leaf 141304358969537) (leaf 141304358904033)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751857))) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3187075))) (.fork (leaf 3252619) (.fork (leaf 3318163) (leaf 3350935)))))) (.fork (.fork (.fork (.fork (leaf 3375365) (.fork (leaf 3391749) (leaf 3416479))) (.fork (leaf 3424517) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (leaf 3490053) (.fork (leaf 3514795) (leaf 3547567))) (.fork (leaf 3358983) (.fork (leaf 3383707) (leaf 3408135))))) (.fork (.fork (.fork (leaf 3424519) (.fork (leaf 3490055) (leaf 3178765))) (.fork (leaf 3162383) (.fork (leaf 3375377) (leaf 3408145)))) (.fork (.fork (leaf 3440913) (.fork (leaf 3457297) (leaf 3490065))) (.fork (leaf 3522833) (.fork (leaf 3178773) (leaf 3162391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3375385) (.fork (leaf 3408153) (leaf 3424537))) (.fork (leaf 3473689) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (leaf 3375389) (.fork (leaf 3391773) (leaf 3440925))) (.fork (leaf 3473693) (.fork (leaf 3490077) (leaf 3359007))))) (.fork (.fork (.fork (leaf 3408159) (.fork (leaf 3440927) (leaf 3473695))) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3178789)))) (.fork (.fork (leaf 3309861) (.fork (leaf 3162407) (leaf 3309863))) (.fork (leaf 3326247) (.fork (leaf 3375401) (leaf 3408169)))))) (.fork (.fork (.fork (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3506473))) (.fork (leaf 3522857) (.fork (leaf 3244331) (leaf 3375405)))) (.fork (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))) (.fork (leaf 3506477) (.fork (leaf 3359023) (leaf 3408175))))) (.fork (.fork (.fork (leaf 3440943) (.fork (leaf 3227955) (leaf 3309875))) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (leaf 3506485) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3178813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3309885) (.fork (leaf 3162431) (leaf 3309887))) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))) (.fork (leaf 3178821) (.fork (leaf 3293509) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3293511) (.fork (leaf 3375433) (leaf 3408201))) (.fork (leaf 3424585) (.fork (leaf 3457353) (leaf 3490121)))) (.fork (.fork (leaf 3539273) (.fork (leaf 3375437) (leaf 3391821))) (.fork (leaf 3440973) (.fork (leaf 3490125) (leaf 3359055)))))) (.fork (.fork (.fork (.fork (leaf 3408207) (.fork (leaf 3440975) (leaf 3457359))) (.fork (leaf 3490127) (.fork (leaf 3293523) (leaf 3375445)))) (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3359063))) (.fork (leaf 3408215) (.fork (leaf 3424599) (leaf 3178845))))) (.fork (.fork (.fork (leaf 3293533) (.fork (leaf 3342685) (leaf 3293535))) (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (leaf 3440993) (.fork (leaf 3473761) (leaf 3490145))) (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3375461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))) (.fork (leaf 3506533) (.fork (leaf 3539301) (leaf 3359079)))) (.fork (.fork (leaf 3408231) (.fork (leaf 3424615) (leaf 3506535))) (.fork (leaf 3539303) (.fork (leaf 3178861) (leaf 3162479))))) (.fork (.fork (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3506545)))) (.fork (.fork (leaf 3539313) (.fork (leaf 3178869) (leaf 3162487))) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))))) (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3375485)))) (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3359103))))) (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 1081348)))) (.fork (.fork (leaf 1097734) (.fork (leaf 11) (leaf 139))) (.fork (leaf 1179664) (.fork (leaf 19) (leaf 147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1245208) (.fork (leaf 1277980) (leaf 1294366))) (.fork (leaf 35) (.fork (leaf 163) (leaf 1376296)))) (.fork (.fork (leaf 1409068) (.fork (leaf 1425454) (leaf 1474612))) (.fork (leaf 1490998) (.fork (leaf 59) (leaf 187))))) (.fork (.fork (.fork (leaf 1572928) (.fork (leaf 67) (leaf 195))) (.fork (leaf 1638472) (.fork (leaf 1671244) (leaf 1687630)))) (.fork (.fork (leaf 1736788) (.fork (leaf 1753174) (leaf 91))) (.fork (leaf 219) (.fork (leaf 1835104) (leaf 1867876)))))) (.fork (.fork (.fork (.fork (leaf 1884262) (.fork (leaf 107) (leaf 235))) (.fork (leaf 1966192) (.fork (leaf 115) (leaf 243)))) (.fork (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))) (.fork (leaf 17568485282429103360485741542138338589836648491465564300517637425062587166825810859398518765672357937) (.fork (leaf 14697368230032626129951398775645259267497768778873805638864316970100368704158823668422273132698591235) (leaf 17568485282429103360485741543021869975178152851613673520124543567330437513844519893740071918489985105))))) (.fork (.fork (.fork (leaf 12509850474273569398849032891260219013672703816166822880198230049945125387034471278991100186799955971) (.fork (leaf 17568485282425621642473381830437550115612567579102735259630747667853156208891367492673081177559785499) (leaf 15927846965608815983520169690630418899871137977083322293694483327175118869792450790838517937595277315))) (.fork (leaf 17568485282425621763905010791219414814105374534636058023165002629808298964612416724894273369970827291) (.fork (leaf 15927846965607821337032526920451481442906364865673978818127399549997559887787399207949086360785182723) (leaf 17568485282426118996034343950329929191516189829385225395795276733064411225598096647718444254632337435)))) (.fork (.fork (leaf 15927846965608567504079051918118203321423792225463674741762303302945910498123204691839059608643624963) (.fork (leaf 17568485282426119117451151523910273300092077740035348294717177951460787476233965530555024802941493275) (leaf 15927846965607572736174605193082593265058203430881040361793352292353141858320730950211039549183811587))) (.fork (leaf 17568485282428606097957734637495022925475920248405905254214276194409499560634043506283846324816551979) (.fork (leaf 14834021332023556065036551092750302116999604843068506485238150941762640587606780210694770262594871299) (leaf 17568485282428606097957734638378554310817424608554014473821182336677349907652752540625399477634179147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12646503576264499333934185208365261863174539880361523726572064021607397270482427821263597316696236035) (.fork (leaf 17568468595030136627469626166564615285227652596715656189002292118621890375766516494264982005547900971) (leaf 14834021332023556065032845745839494027971826507136480939085661592932748134504354326848407403013120003))) (.fork (leaf 17568468595030385258733629619797401376922404083620857143124770399800416485109593942913988477940555857) (.fork (leaf 12509850474273569398845327544349410925467577325267634168231003919763136863760755690265409734597189635) (leaf 17568468595027152171981568012651548357933497934552811202444943543170307785525852454391185653115363355)))) (.fork (.fork (leaf 15927830278210097851410150979523346190231809009746388189111081342116635806892936658501330099501047811) (.fork (leaf 17568468595027400985344838159658787969542488956585652022507279792428559883747869395643916811873001499) (leaf 15927830278208854604064586934288362398698596049208317780643318604222867986293564388074943770771103747))) (.fork (leaf 17568468595027400863928030586078443860966601045935529123585378574032183633112000512807336263563845659) (.fork (leaf 15927830278209849371969033659323972455064184843790952160612269614815636626096038129702963830230917123) (leaf 17568468595027152293413196973433413056426304890086133965979198505125450541246901686612377845526405147))))) (.fork (.fork (.fork (leaf 15927830278209103204922508209344408733267035898337044713543997564939076824887885075611898522690953219) (.fork (leaf 14697368230032626129947693428734451179292642287974616926897090839918380180885108079696582680495824899) (leaf 17568468595030385258733629618913869991580899723472747923517864257532566138090884908572435325122928689))) (.fork (leaf 15380967522595477444562814271010868878530414455505751304015411145295259342981505707693592791635501059) (.fork (leaf 17295045564995262598970728360362035644709609611278867538122531862225483091946837175589796575485173799) (leaf 17295045564995262598970728361245567030051113971426976757729438004493333438965546209931349728302800967)))) (.fork (.fork (leaf 13193449766836420713460448386625828624705349492798768545349324225140016025857153318262419845736865795) (.fork (leaf 12646503576264499333930479861454453774146761544429498180419574672777504817380001937417234457114484739) (leaf 17568468595030136627469626167448146670569156956863765408609198260889740722785225528606535158365528139))) (.fork (leaf 17431748735295195369274077988836593929230320086178139871232510754808984975897195011999165115374182421) (.fork (leaf 16474709713076038712806716134359442492839946708383256917221572593013597367452497368757516645989146627) (leaf 17295045564996505785619001040649971701753432046103168458793570325664205386675007536411622751980429335)))))) (.fork (.fork (.fork (.fork (leaf 16474726398437720868582248759142862283282139382921355714956596962085715997756369825020730940260917251) (.fork (leaf 17021589143866664374103508523365656231288783511232183548783441925287030947425500386714390496481959939) (leaf 17431748727146056787090589061915633316417362312136183182460329336640112112836435394050725025098637325))) (.fork (leaf 17431748735294449505858509296905895198269539412097626083254070201969483206825038914144776575664070725) (.fork (leaf 13193433079437702581350430127831604498332509307893832164013359953754224702055870871404020226389499907) (leaf 17021605829228346529879041148204289991682548417409157372339197906700083197014763539701314937537208323)))) (.fork (.fork (leaf 17295045556847367173081311125014842939090270351267889043920922099473837098207601106508421401757753359) (.fork (leaf 17021605829228346499547078121132450121616819981648461614581393685837782815730580935632589680206192643) (leaf 17295045556847367233793415734648618864270434367655862980705121870423588255801011112401662342668099599))) (.fork (leaf 17021589143866664343771545496349030331174627307110362816846369316765664185426708479369375385934422019) (.fork (leaf 17431748727146056817448492682835241091747322407730834393144062299568367845023198587989204706061852685) (leaf 17295045564996505724906898240267563149692154372372040615742843742427290972763947773052471612069322775))))) (.fork (.fork (.fork (leaf 16474726398437720898929033173416222743264786863565251337326754926506620624853739268353105983363391491) (.fork (leaf 16474709713076038743153500548577588982871021957388277513770998945093568375264476115366181542308143107) (leaf 17431748735295195338916176177168353527019246333240334754282250979593565987392782060594775235410206741))) (.fork (leaf 17431748735294449505858509296022363812928035051949516863647164059701632859806329879803223422846443557) (.fork (leaf 15380950835196759312452796012216644752157574270600814922679446873909468019180223260835193172288135171) (leaf 13193449768872710613866599429283222163959896743675494575504110019367494733334988739807999497292783619)))) (.fork (.fork (leaf 17295045560921687969538165975350831034658053529171218679958755512581714959397849981962514287743803463) (.fork (leaf 15380967524631767344968965313668262417784961706382477334170196939522738050459341129239172443191418883) (leaf 17295045560921687969538165974467299649316549169023109460351849370313864612379140947620961134926176295))) (.fork (.fork (leaf 13193433081473992481756581170488991298423142049771212548491858584352710252738968590623270633094569987) (leaf 17431748733257662191142228103958527200161783720473286171073925286503018510496255741305667704033189957)) (.fork (leaf 15380950837233049212858947054874031552248207012478195307157945504507953569863320980054443578993205251) (leaf 17431748733257662191142228103074995814820279360325176951467019144235168163477546706964114551215562789))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem exactSeed (f : Nat → Bool) : Claims f s0 ↔ Cert003355.Roots f := Iff.rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem start {f : Nat → Bool} (c : Cert003355.Roots f) : Good f s0 := init ((exactSeed f).mpr c)
def a0 : List Nat := [36243146752,234555518615963271040206849,46182978193410,81367350282243,81369497765892,151738241943557,151742536910854,310099059050503,327691245094920,362875617183753,433244361361418,362876690925579,362878838409228,433247582586893,50581561640974,85765933729807,156134677907472,85768081213457,156136825391122,156141120358419,314497105627156,332089291671573,367273663760406,437642407938071,332090902284312,367275274373145,437646166034459,437650461001756,42686384157,263573280277788891220871198,204516948084767,204516947822624,354084893394977,415658618554402,486027362732067,345286652626980,415657544550437,486026288728102,415657544288295,486026288465960,486034878924841,68175895431210,138546787354667,138546787092524,208915531270189,354085430331438,354085430069295,420056665131056,490425409308721,420056127998002,420056127735859,490433462372404,62016096309,292594584795459331124430902,257313909934135,257314983675960,257312835143737,257312834095162,222119872071739,521231064533052,538823250577469,512433896720446,512433895671871,538824324319296,521229989742657,521229988694082,538822175787075,538822174738500,261711956510789,230925093013574,261711418591303,261711417542728,525629111109705,543221297154122,512434433656907,512434432608332,543222907766861,525628573190222,525628572141647,543220759234640,543220758186065,34095401042,68459333715,283707558234196,283707557972053,283707557447766,283707556399191,274909317466200,274909316941913,274907169458266,565216898877531,565216898615388,565216898091101,565216897042526,556418658109535,556418657585248,556416510101601,556416509053026,556412214085731,283708095170660,283708094384229,283708093335654,279307900389479,565217435551848,565217435027561,565217433978986,560817241557099,560817241032812,560817239984237,560815093549166,560815092500591,560810797533296,547619341633654,244598154812185644884581698225598630017,424454711183495,247859458556355526090983562,30256281599442808244393,18012839908125889452119630935394486,494823455361213,530027156637891,547619342682313,285338963392015964777613520,1990830052530616537968529344722,512426379610328,30256281599440929196249,336489485732063,442042601998565,280502669871799082336651505,442044749482231,17526062080058315060770170739493115,494823455623425,354081669384451,28558900518836120726619945607923980,14929438221361849663244353890191634,27585632098643255314123209092532547,4558058480440707396,371673857821004,2413997576703150416,3134753843432556881,61755492002252891023133465818322569399590651431345,88324475330,16876549545729081071534225879370182,110876395975,102822349256,305886717558491373078841802,27383695820,266112150571470,61754912084872419220647298310080171434247373982197,113023683062,101211736567,46773717442731091771980734213873414384504429087229,233350872675105924703488511]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 2048 (Replay.Compact.unpack 512 2048 284054690050782158983470259510537643704440971666371296907145608597137795465576060932513048650944708953897579996713953819018855334106723172336116204837197340034221383690101344412499734363378106142615336010598407747670062808908515814853614651680252351038151160001194932430949683582510116257413055492771538903934320682988503711100189208281065462963012852098582147788509186714412692525382832095390519410560099105820468865535700265699646378846171211830089816366260805782241851798463658132386322795118030942842634590636646605041893801151106247581485453575554436237915190540339984782854465651746752476207785228085250648416888492952467479830860149100299667997384251798050758061330647819251985997828960849029904776376814685092797568408064317861660673481486957498267806611894857048395109986570993726563675051247306433348954663556147962092583460715216932925322056067965327962755713364021758170701784258251288535123264125572313734849934627916289719595319736369506335645269020281876918882860753288363966399750354867154546035471004880595886019404907761680449240000373569229752782945463701453893286167005659146106543417850599496344812437913489135401059814837502434209153101301719242899868236481154427746671962709955247300191798523447034714064468605778064013492540417385140060576191982966938335356155348368490059967927229459177432645584899031035921949059147522254414006434151972571161252074514107104719592377267381378637999546253923550149398505250482740405149167608995059071152406045572409287339685582500189916376394143068483371081615738741245218108903363059712611529682994072352108850638120870714120128201288829025360970149520670693131327711259688898158144286795524007473962046007438844543400285839950844813136775612177995170936543483932175036227225184119161018000965967359033841685011546102640352174948522939753343059120380597977817104870025972808220926435445315533298057670604627854403860254898363079492597166948152203538158167864250463340274377808091688133291762910811871962340471000870308733681837383610705019695411787210003088229912775825890213441421743123712250721772313591692336276583575731306454090231998794921552435816680261949366032376293686015376070728550823683914680974279482966715339822712339484877135491116721252848873972498732641341645105666638793186343752682131918812743395381296321612539525194696576044330987516133180202368009423235679598534423440454121610340233021936873640117813919088116051144783376060553417337092524902968482462943973355818020641018209931055305133875674129245602380197731136371102681731231186338108971748342492428584021605441696070701844101760692946965421595226539441255786509903254925136565160163548697633939092136792889377404094623306237958974062759221320258762503614144561024095432635530346081184907511008859115617496122001019382010905325838554891179049980212377984077614127923208268407443627224785843755746442273659359972903053845123094068253215803747718928253581483188671136348988740786044311918728670842742961900518533862602168051109134280940587644512388406676883602870098574355815092708693011953565389038419531557219348144423662307821055622286542774089987200787848215679664324030404437906986368176084848898787336366110021822337753913579850877936259520470251593176826849514521055741070916899352550112382382076838810433185961757275440760437951468723642408335412830010781030411667604908762132704059430452555505841197153956741894899714)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [112486025754,696978715322154376899253864519884861082140,35974679072,25385530408289024739873,30403369086298055969314,42417916454,33650104160454225037863,33945288098829449792040,33945143970446964886057,33945288098829180275242,46176504366,46713375282,48324250166,48861121082,37192041169787110165051,37487225108162065402428,33650680682787769551421,33945864616764678277694,33945864629958817811007,54767487555,55304358471,56915233355,57452104271,37192617700916747700816,37487819673483570776657,37487819673481421720146,37487801639291702938195,61747628631,37192905966477272025688,37488089904852227263066,37193050081667495627355,37488252071828651706972,37488252071828650658397,37488234020042450864734,68190866019,2783043965134812478701619382929,696967415180368752322052281940828366310063,2505891696874272311319564520113,696978715322154366013312596787349443316405,2505891690527853662861123390135,4169536812676645629491620350649,10304662541237928727738535979780795,28484817531671318923969,5665048142199444197643813588992296408176397005,99064253292,67236033841257672837620251977314180401606154259321,36238920570,1610746747,99061631869,3654495717120137964279579282302,696973397761134109360380379437451138304895,4053593749255621505,82216425623899427749208011841249524425049069849497,1822441189426233069149610609570,67236033841257672837620242305907623484572756609974,30506011848043777960030392737762234,16815458862395339468512222609923563308931091390,137392572941560772999981988826583195465872215641031,371676005305304,20771693296817832648659932332133338,20771693296817831801882025302297564,522472537993710557,2052652364262844462893944919671055497563111,272037974642330760713571314,20528027033432169659465668090268662,168165597457876333851369595702071823352,3723877189607999008713250868222,9220250524371636744666983746078470653385188370145061112831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 2560 (Replay.Compact.unpack 512 2560 158738929286841405130666066344259994847234124849859928277804299418636321095417514601009769028949543747025976573575322706336908755836438595819425783638061770506620989230566997776179974574123507987862329124182981096280554112644738953424835064784961840749119204011384226014477354507102275511627351040930065495370810417241245496748029494275286280524220691386320720853143758382995838132112037707416160200714322646685898783406206887644689484312682541099569618727117352452838532377549287179418148776866884514560956258998721162797902683054474894284639053050912011109284203310374100549191468502812193737593818968089950906923562167662696381716988511408200606134657682174098376547501056195036681777564377958306997566368201430412114620219569742521945846182324689564790607358459619820208231085009935984463561663597317610312276828090846119976942557358670504175766781896120685819569283462642313601681506654965592745566521353171436613577314240252649515317849874320727111588419432372689602697582251567678805224725894088835130866038835727524210265491228066322909531748054976941090547655116452998815508030198200706324338633627131221011524979803411800883028228718039862275804912627531052222670043984898999481674426514300215703301404764664452549285688656419972329009265890282959027168492342665152626514552478126346593865724219619322412131903961856192594680049604276356370878353898390707851690422305467143697051535716584441705201958100953059827620046075136524436183495896639826905648355821898784260721359465934983311566191772621444661810861333529678586746100066759748373139566056703256245650905157901968059039814650787442868020461895215248981916334310047461914177329939193608328547269831372691538904776431916665906978506765593172173240404046220513724622346478337094731865464616163235865973059647452682480304403091768754394212683883807539490720775892930251376228287259915160158708230608605012960634614489771049892451230046563002848742663890264895138256764027311635509710303124539127301090963848336543413128571162038448037761413784057555076328594791307174750813715361503892490202725071852798888158093972256126958611723880794141683325496353756299115487536138515611125758076687311359228702214699486918265872360035895162976077717284224539792882383125436110867235526413061358234791369000609072485453099224636511142242129378442743713341360320862955518172928676806189132388180254488019924258820255965205919701710805363014539528566024400670812714533465362954366350230333194058515604520557359158303797779776289349418563702087259586662751005540694833077451429216498245466707141750217469574212685888358070262764353211823045858843380428170927278055548520411801277170246606647120429470847248256926134407248228037845127571889624563203974679858294111636389706603276489583554847073137965992610884306264634845358102416256868484407200140112977319745607668808384795802608340507106592718190271303375875330166660589677860231672182959855710392378805769465200245075409427870750830460656459897164540143667468690693282984302948818925975775017)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [168165597457876333851369595702072347723,605597104629262628501983949110838942273398854268013259438934723745,2416744297419774078198332198051,93546988837890442229133402973690553353442318093485,2003666992226023493986701436378785915079857,134468677784108962916090238896375729358251632889017,8207523662262899516311061044916758287774649595,4486080067346369788,2535607091895825174726181162244,116241763589,261155133508662255495154951,248517815995657,309521760131561166825327883,1785967368742878111219861060066677291748622,2535602256931173240053027540247,2505885645898683543114985639192,1911601890016676494735480950043,113022111004,85079760468869098271367417503945067809,18256308063624433580857868604443944,20771415992205435796194275495284012,421289545725487771109282956849147143435382328882149881893938793878,6277793233568355280759376711920999007427560804840307428785,550786993073059706319398001572267733974457325812190652,110875086269,6277751320623998181370407950480731155146970910761421114847,2505867516586614146731310878186,421299991607511975194686296676425209781352305560981832689268035071]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 3072 (Replay.Compact.unpack 512 3072 124716758402081415993288764507754599681713447397946434359013413063599255233413248981443097099764735557960003336703077964203915460570661459823481742471770263299513448882464375903893016359536684457570954888503702914961000618419991932627896054196224847886105561367113223756851676876770706137917981544455920403213239615116578375210265444648005263967469324297582594075178008845258214534472857348883687304355104475318616518115321194747387477134178546962558007680821863580160842224970542678250194081298610166610605372190665157622862430737400728765083145568024406415416628489860533436599413804360067293648350565390759348859779318651372743837464216332948349063976887448245145009516482649497448505751961494156141575799548533453083708052415410741132933129201925170048608280545730795763533823140656713619324379798845959161975729123884850677456311889541855515962149930506442343455672239389373317682457545784751172447152491233172339251592737369195380040415465642788605869387760999664554439381457228901817992009153387158168339711244462480865591631912962289003030085339461567112653759824118802689421349436066464350121092137676683312908710484934947692927693947892552038457012282493850982856885074719318791033409464396795958330599077452297387264287906355223736267129424989999366872037765675660806246674912866286947311932592495953643859618186615179197140542116981932798563501682506862653522116436725401067268553329967893478764041966885319991369983931460623406177198890769332006213878006824536412281811779533741261936821032592745867369784894826799473692545962370806588317597206996805063177470116209477373963076461208188479046734156886669580582142710730615814751080674697493360639418754817972089911754020563194767295995055737806991267850867661310564936380072844151604467517040655516559516662849333324210516655170088625131516749238338132549973867239205913182142094327060535326548565384579199299814019521413282130371848820782140442537124091332452842020924146107988548314861104126116763281723169102167385764107344762191936116881617739584949944333012076823108095983820503335590921188801514183492852347778529024066825449961341005306583109809445641425208420457465403471738391201400125093571715198823143014369034428004087359185295729012457664371654427072620766557398894601511220535233498283631684645719703130694461167073542496205769265412956242797861953047263724602641508516023697583712656544534292919375645468370286566397580232633901003976623609751892034529103568690497106403519286212723259792352974216971480303228730322436856738153991873712753271651522048625072356433175199180179559504177977415626968812070175084147058440207743726907254298851789102011325512849251506008089260203353279633727472132283358274247691609267702860379866821708127852077467778702654517016766007731880094746775898567645892125412085715785618044790547824727971105217085)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [19311201345403106390616665829314063,3729299388225424913,19148773673666749066709399214001697,9679525291866301224084050042735679579328089649,511837853999435835054732829576838108155549,113021062855,3654495717120137964280116154056,2505891695841092480619895459529,613664083317043067660288921530472272747717624166878935,3006396105773294539121198451544528779297600550695631662313399549955815,5665048142199444197643812408112403529681637100,730416144603881465990802144439474373446077394207936257,20771415992205584361145521446752003,22068054025910383940439480696311558,43191487102580622714839972961249222189329066542996576618680260,51427412378337754664451583130995660832285942326995699066212296,1882545099007155360684617267284893188590831791277968834842205973255757640940425168,15360982462610730776072560089497822994030710945620588177242682489292400123619664203775]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 3584 (Replay.Compact.unpack 512 3584 6297800026535575650521704317400907854523753578951777462549400851624988309197606472634731942912147217506778742229850365225695442739239573591060144366653302311410618478529420287115856378246435241715052714575441153464733935114715763946924248772465700814633089194704561840166904652655122700821863928030571488392017575461551951649026061861033290086086240569653603905942074205537161052542689442827779808826063468797058993500906141701330672211120527978802801309974652493127446897007119456844431946427040095642829142627173547248533704634099335159300463462295568851803168824967151330155397710879362092990157707498357843512585116060081260525553552057761025195518496733270749831412232554655841297223675877523604401735632284796523481185954361575565090592601858835371576759459707784981196952539306333065605035444228459023253541385657376233153168084991862118692850870638099743248379806293032466210083641181091767245877517018709807005574484261199980476928800492219313222023098667914563148255964388021496992185072377853892923365906972602032990043296341271520297492052558692676729458438953718591493451166761213539563228256940108588784843645712975078344189906525479154226582481782591005232850426490865646709234122893403462476924989962978212225341221789829187305466778356898677908490347288108139820737275525652319308811273639231372832060804273299907216368643652631420652914528326111084113160122564079501483634468571879148690862353267894893352278952331989031982381378786573919524498573683272213922353095745830193016845621525302031615700403080716665635487113087051592990490982674854766728014745128975653594766331880576521517659415967325090714877483047477265003719121892124035908626282822776244767210658094081464166967768037223707055878838010932262647801657086825084556187495679466361538038353869488096193565666252887934474569096582180664134348699560633624637167793978226728056664129318293475533479236299001732506716163261718450750245976875070942143749575301854631693675310242725969591643614708260656304681002457729030896050935782354270744317037502240513354099104800450362999864259623364180497906389437004533248511482758601569999029309445574759086527602238604635095787245888280437466385687284038694106577816591232652200211078738827559486764010781243310896156301136295160946171993723233802458474991132300710184634201283373400227025855082189337892932835093749688212458524524230324567396087857889253149057146708686378603136619785628761290454924213073565062922288123326979331555786172222395586439421748648674689996759373447151244677510183873309062026689695842280171485646063996469667703290348209667311381893665204161067743803742638004529239867309666205027733747570444201616828480883659235866709660100293781442053630568122255739362772964491464954083837176849081499320424767957605117024405967843095056275200729569029194702701828848291021053354722377479149)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3296971418331385962,8207365767256315146635777593660665145797644665,80391778651755652569445487398027465916623065452947,82219012510342457301492399760980939422482362012153,16414742412249527229902675025352394889367654908,11330128953500117276244415613987396381376713215]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 4096 (Replay.Compact.unpack 512 4096 2532957781277549202163906214148148562087231175273415364115109652749597239174104195413025412836666332152743789675350653439635112467772214662205649930984008682129314185088083676674771485430606771270579058426159461521623960197340810913772198336925861162479147089807726047564650772277825555678633410620817406283677316954036399660252304247954276281875392599044186333833921050286980188577745388279097070690024036226160020429043333078693501767671660713381128798041650676803919107345575430985135690523937687721848409848929144438952706564020024390574616871289322574513184295165374477004596595954177996556014448698867079580943074485755785760263906521135718311035506804692352864653233499160198640850997164951902398319791280601281194710572059738019747850202409737356237305424626406773706264447938544648315291408824689028990388206123931998645924290415739274229120456494157860206104929045330766961066927714130486451529800287465234008770518109510576705972068484379349562773477897706011428585879491233745992168571960296379822361753119785813275637533861310648052999514838193213852816291517414302193702560708067917224136491085535280653676541775161050393512304133620700047201188373321075621801571926930440200786413083325974987419947393595307124081346708221581099484197460963664364635111549257090490944476563644929977488958736452299209592656895098260887616979198309708409318798159161296593080310216665607535919572231741629485545763379786965089856263788595645987447507867405651295394240625346514003449995367395136740671644331972023135166120879567551311481307260629950333205918144352606548750399962794765023210137557170927837277043837681900003708948224317367397603318578821447704125109005528454204946792164103086560399762381441729496113857989647261708853276650030211746699569436007532640039293274896761528220742568993746779776151952579746588442197253935672156384655200866125696186078575068112355036177074260501640660696424214942838101040461827214323217196339425121818506370179040473239016273544335841444464533536242748694130509659838284661078772461646777621744690956511007262093904411548127213265620015266808990464822286117741400253326540291559157433613186527192500094462962188891873299132525354499486517551172697214510319305660944335443708680734205538786289165450945039153050420017389284539525955118518969463762026649301663826738008095228805831666631492320011451643207355350674071803106866413923729838335983413693517370339561358078922916241307265901235109397093382598488188387318207968275590411180726689786374973313798657387167548487073543602351625827028065234796246872814310412645441996775507711137903278684110634436145937055733046792306094742502086513298875288600824240487799374582671060053000798596290307621787178067180463282080196501072914397982669010283867361488290064571329689796)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [42145354366,8053985919,42682159744,248517814948486,196745946488409780946114550988865278619,24016839170949787609591473674392221,186112122918407875151912272375232860833,494832045822627,424454711448229,354083819524775,46182978228905,143573500559837716977829315667215291056,3733752895034952956850416653009,691534197045830550633269326068111596852030,530027155592000,442049044452162,277819036911212559616131060556261233479,26611551488218172762825363558765387,3711144233433338700,696976719776339251570046730875461618570063,20690494342226900923871925837796178,2846488295257903955,696973397598874853089400212353379520746325,4594166460014072662,3496097430124663024038861869913,5983440337760757145009466697241003254381879300495992951650,230707052651386453619932057224175077378551111314275984356370612732850277192559,22068053988433536192622766250529651,22069648630517564850907263749329784,416362674564534099152112811042426816008965977044937729364277334915,3410843030636147839248545019649577489773006981938505500245451421782930,332089291576211,547621491217301,8631377099246757693382975241909457301589274514581363102622,3356870458856902356786300017085349933733323793497178491746154973500331,409774227700306910053043672645675645219774349163252494519209563057,19960248368332926109886086188864436,5689308926312773508612716807281291343186716352425199145983]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 4608 (Replay.Compact.unpack 512 4608 159146270073353396506885243713503189099238368549091582591786569040782512974978907151958026498762239335169837365708933835393402447331632656502428270494174814047807909602547599543635274579579463055660842248758924119025320376022524623373379050765395811025027947352254023260040852296227975944120697975035445559216886953462973940704303005795798115235809696602807383475164065671168497434557437744111415342012396152996233184750649821534865042404722638037339454832253740771858299356260221745189026071389905238812323156159268326885175088465432586722195296874612094087643093950412499666868028744835720605858205229672385948934398524193225587787574858937339862261176728243276563059205280545731412843436597093301482782659216530151115391759436558772179274813225722389911410224395793155149260335585662532702874565115699014709438875280816142612792209213074745102586063775488765020983514417339208026467302143688232581967720845933255174288555959775649146724519291202167723063561687407324442052894226258242525211604769140186400712164675629987942145445138766224421240855245342820149030849406813506278796964255141399481113451950869495623438237543157282834554375483419991031559595704983165472781623834582413677164957739058552617629203339013816764584006129327448244798551157976500617136898180096313206892688983815497628112371669358985011617753106481947202028288973845582301272521885085716525417199225601852110848911393701299749571684345498154277708670010482519668282926060525779931364064689916668478358242608664665139435674690105046324050961082261330439739821924083967357256403958031575445194677364628743326377542017770001470710295759929156447695412739939126613856667555098908563400613785058469551953036167047510849249494408463923442900847959677860798248135419110668352195411646811753484706246869390580483101867539092994946714763369439053989070335336229208909696713260192558681271578643625925426061433787824857486914463846127956583331282837971757096245037545249017768223555000133021938108446934898038740213065337419468813339599483173062286727218214912786014303509120028980937313376550834039418809493182324772664311189289834648828196124434058917343525729303335415678517765292193263220811679906560875193248911461511412388790150779034397420578564525916487885078515944897415867893369559157231248444072446403490844698144375587707704095980192446862036379955406654578767266482047820702027592870781233974378365339967818350778978271032492926419948149219188234934418619881473976806983311530933153077551267603079794354988583181985241669039029605427403733985607799632394989761634991632976262585621895978853368191496867770964323674754760115616956964270458529896827927470974376518679281536262824649240027725413781901407923336850846348003344458622118693333723073363147950419587574841986366549509971771420092192578884205589848594484375662306185979618725529462329937929513865518163314878114344605664)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5709606073129982628095322409561528650982233090,2525676970491594641732683895859,5709671410667501437742597059745673201179694220,696973397598874832531167016045873664890093,101212263662,658859775091606077827515055984384481170749,2505885652983098064109615322434,33826936132,9219876341949735098135758015299426244344953382863722779978,301056769285725328903804243,20771693316164187969708325276652885,280497946928785083053905243,2466253429426037531780907144540,112486552925,2060182503271364172575288857958,25976060337642524677489,210648891046115013601106526633660812446166247791711679175062721911,565215825007993,2535592585819890311392337761661,22717497170307748672655709215921534,309520579323714887789057426,231611678159811966359377556155013884172998104499806550472396291560741378725297,1631257799756639431687116401587404983897981306731612096709889871812028,309520578458955579946210753,2337443590648406746785837782468,20771574405003379704939757575640533,170160738001221944655783420919296857575,6890866287569291404855644702353506995522634536944742405612,1393956765706020105572562944856684180477426,2782995605592892357555792385523,10750097186303968552677643503839735020890854911]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 5120 (Replay.Compact.unpack 512 5120 112013901348034335018905638688981179586081250922030823819252921070328854796550381693846697487129590366649829402423606795061702045108654461166065227719407882221842867834029947805689999116815827058007857719965658343451672598916624101880879656253911823740150581977103169250024814502364063927299426735637194244188315971608480835851203636808794596597520212740023007453313071823858008869789551427989979737543959455779230042060110938657467522177498054796011048829093989318884965618471971251788610326898484656069231946316144805594575098098493433258455961095737512066810422286663418664512578983866995561167322090812227543283412891095443315338688464776931241038580419988126874683159083658900623364223430009295594456242423758132362564395816165103621484929394713026782818509371636147254734192427524700923858645454123955208245313565470017576801491079393021847320757915969374362597469821495445693652273765658435840006634001713149698982354257323015242299693705885617615802005967373622441383347061659990063336927085035392001089437453020572552423989308264121442724242780204709931029791039654331485445905177156512799271615736097311723691680123951643216208560612740746792268571452266142574518569392990075425519246231115978730524175138844910630283038381647684665908815216872851130222959579969195431480093818910216502609272351964086617936618551650557790445603290344461972055596853029513018019307831664407305553666923110054030201200621510822332722270264080782141236547965602228736956074452774206287582238237632158174440753906105839732974470088426012018197146295719981002689982881027440421540913006917361995877409752674627081541707765252140972493852470604563811553093017559008042504799766686273080384840402640284935022198791938986471795680858614926530172219649936563309098222537101165227036572209362403862089025675493216839307374038188688162565569688850084194643809192454812550191769139258141697916257977804718429207726482257551817000013478691864425572466541586587832365960391628117192620289473702250705689966762676529643370042515396064695720510088964848756318481256884230585865100004141141130463844367979034886655602952982280829166577783346956417312304214845178450526549553028270399997854469288661088025987839059283873133053515536551356722570858272566349404811492196758568651416223362587477818228514897515508813919651288170605921663512170871496034232724452509479320589713451013813820348527845310455464682724738773364952488838231621659246334378951097953527913648858550697735208633002753781821485259057393716226585154884323835848240128618454305738245031039744602602188414434332414728162593369924408930663222645780398688871879215732043370125773914770163593310269485502588596295743247118615202093269191475348071775851892213201240057445004789121036307977263152319467104413937419397889758044187029812052772491770002539843528205030286064955403202743544)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [231610794736279575560004929195987567114118864857072868544278600179732036457992,102310511992446736480657062739983679841523791566345,3711414719738320395,110875612684,24307635374996056257324113361500025353539853542632611096303118,46773449806560138849325856491928542467261510981142,114631677463,4228928910749105066810066343448,2783014944863780905727889249817,79734281754,4594432680980686587216632104845011938149930527,2466267943620287406338622363174,642526224725002531736399397078429933508137,696978715159984245052528731719724606953003,2466267943620323435135641327154,46773628239744316123467512196318217719896565093947,99062421052,266110000993854,2505891697612196137255488853567,170161387176980970697643344699918587458,170160738001223157419084313021903214150,2505882024877419557539181762120,28558900489820572637988403662198349,396608582709730004890585216567866577275135531163437383757737498210,2297893585411391383305009239673,6866229611236692791168064146534685417717522059708107855492,419652076765724009683536449005619720584172004023466279081307543205,25622383190268162675611250756175074652325039628032403224899969039070402231,230706169039111397277793650464142854754098428282667704140077340951635497850573,2525689065063191726574500353755,170161873429857172979279606621783955167,3437789812863634008032776104204116787641139046207346758330855385732842,48414648816468934019307442194956708354345828356238202055694115,396613205157804596821313110314379989802477787861505219550511372203,30506001937267399984111795287365549,41524155077668683131835648601739382685477306712347009916343798904880633787,187015272736455954400056107199104270913110456081240604461149499166117156648975951248758729,2047288275152290936934827247807475608197071,2535607094701117628935935268817,83965480053184450752806384983648020897235589116129639949146072,170161711170597269760678802924650305499,230706169092942423724199670893215779376796364737691885833438685236029125040104,3451292825472194614564634896199883347339650576434699866577084946323438,28162374156842275068053586840588103589228368037420359414695471203664271359]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 5632 (Replay.Compact.unpack 512 5632 459303920322648927428597955678718989740288937168531455977367003011921977161397667131891332301585788509566457988130795557043264907027631424859247031594278042938770995961699621765945178581650401654876274368085545505734318509241119383239602932700996953924707774675153404989184773854679423550843491858699546473024935459539170074866696103472119728912994435635067015051930719876457357793426183858311444130263484842592541486414870946259443269422473120714034722941927925778934423824673110470446427095424084718835854313862170143945908475406777654552417189857891615912312399450648237555878274234811341723157540195266021843846216732712671673753123643784717952994027995052985041613273339573691506802651337859965377574694921621114308677321443004520275095674594347060274574354590079555091729808557382307257953904996787074228588951868859747197942152068619187824760578467860875658216210994869448525724534467585556907935597676856413360020069495684691693796496117857982891134952511350059263682859108009826988644929425422867273931522146439086337945420014300955923292742863330058529215710574342092605855790978507597259600386702964542918918980216157278024200014134876244089755457038933557641695562023004728423922677768868414562288976780099377423981683082943213252623227205856695485797715082228785950977492830937853119571108193641559780918276942346750834310488643221478672051021822905766962338255820570389215165679889814083815054443702514896397281386515520044842981630904238957442942856114420544329721985308347546031039920637699895679650874802474144494894638194337852898519531491947227776186118259884821024289211852663258531883781360188363887896716011589746114974148279971801359563518620783442954265734088542764440241278305831698702849411414733284881669302749812370060603364498729058537854207890915123599158279833514784183667970994530555467437595597163493242036378751236564268095539763371336829300856578693989841349866949676835089331752996220935538236550916484096469912014403617411232719279492316630306099591569825461619541759902146915315151429773512731031065547374959787055512713509485245007389023097846742165404608889741358194001712949621753421026985589121175912414498033599559260965836846331172532850116577502044657123123474950262125767880745813352864617369696381925818019193857192807976111267382343490734704273609351084671388417034416279051012869155113547403689899864419126320082358265102012589548323226428729288654095238721306740201515682966111380195996777255053845419495151543322749122431735341135949793927501234129116479161701037065259320334028941972101215261710160455506971120971524334343592971906268206765455963374890377866641472151256622849973419531821249316029290040308006850165573147007215458676794459985676709376430914188741088519127329697729728537384565991948490178654860834150733185058535082696094743179350628661472206797206209865685677269515902840)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [81369497802752,75729922576357125590653829260399562559309298772992826668226570,418006572257481574526310086578239222711541399669791051543600175150,1269191417258784348800216950520747629289896001555666992,20771693319791555615959472239450169,170161711170580342437732587734817806414,1393964741804102081646425949270633112377424,51026192896518562833665490038449637468928929975170444403415166,20771713123204816121111869755005058,48414648529104461887247085561117598099421272262314630018504883,20771713123204816427356644416198837,3819395538349627575,1128501787322922958761870392414427997137779867385075911,230706169039111407122471705629284326083982069101390670926390295605776551778533,7761443424742776749734226881037465291808053498,151738241980695,14630813384368107590342589480695552472942647579,5640233166851968622182340246484681912845956381668823800143,44215465096636121675309546307215384248941092804956,2967249633867168004946155189298749281312896098226384673119,5321186730976437791996051183764285392202871054827836938642,2773168248785530313968424589715,954818102221281684,1875123549346010654659390656169381354078092304563579586335390436311772474124802473,283706483841462,5909991295623726139636985590726281777001589065089949112821,5909991295621585208199590090846922825319609168502347536895]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 6144 (Replay.Compact.unpack 512 6144 375556838305167629118118824943706639080692393682168615839705392298068792522088613945680138679687890985474689265541714512688262305570256600496436823654099493148167528347405232701766312425518244829680554925914751228089762475753021701483023772848857863383917797261867558585216949204996001781964552760094458931802862507354275170490145973580769548214787080577268348266231222472524110011392284483853026813101885467671555877868682421105037784569685044363335834216847752388213844307499453539675119600317460054887081778331446102460561331891924000774435994709436576873801739650393235390328836310609527312267263555573684304077918935202258710767456426079846588100589105964194130902617634873367630263698984996640114689515472789709742902923163640809610782066879395449649535062642188492222947194323770330605782682344121462316861887748856154362592993565866098403536135769184994446787431093741748738116523074775489711042296289933798240484102962137886077552352477413733060591967551211424270181365645958810251102284468370644685048505503408535066047679401001970984724478713329003910631959624303574332252652718260135222043223750300247915774731020189163636951369036534853027226362392581242374262556475958566555246513020549997546969083830536336563797064405810466628955331207420061382002375187660445715010354977580046890339375330497251989654464030547782081598578119923669886894254444866189150544592575049235945232027001717141707178013351472207637170053306792780391212898520544810564787960750962730708474346821475762683796572742527495968326375791854239864205708659699804639684341246322243848820333555177811122435549504222297535085624288540753325567325979510145146455184139563258361681099337376889126858727470094739400271189322372556994641268436010799692144125041502339351769918191107842456933524230790235859941455742055502079761491808227275060173046965333555984627793720271115531250263675252596844766019988333895611945791873734574534390333677494986322945593934714174861005816276078501063751595460422335284232497517273025253438571355562073246430803749480103695309936957657509267582201100369912676752740480975458620435191754094090502383988874736067618375409381421367891840838098033624284649198273131191033894601015283959045416082940910360091309595644922010618702298735542442459250426171175624140644597910968341133245984786863366882688315940547005676475155177010709674495552035981389917264273294544478950976671588808665646240828712107868959908575551383974082481118211774035547177527987364232489043919177565666913484562327638778672983997579199888063069012829968142393232984539388484356075173797209618752125649486631856471018367965623157162894987036547906785645551585477781953860667058356497572694463502695055153772211972362668422690695217045243246112138022155278739592562275940801804827785696124151633542224977661384014179822)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [530027152415262,3654524732520688619256872704543,696973397761173752457038062261225203702304,504458140021037678,45200429329223585691242017776383585684235003816491105355307655,84045978727312460064656136486201601990821587196699,20771713103859641698214885397666594,5885471381948122769111599133987642161342321715201559501605,49820989363339300518791660224105353290199987385439069315275724,1786185273597637387223558483143046390446605303727098764378391569570883294390918132,3451292825472023025965238904117571650394462792686341882032950908034047]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 6656 (Replay.Compact.unpack 512 6656 90650253757939102076588423711206605436349446144710721735590022843491738191296138977618396386080120539881355103342275059697653123120668201105143208343223958435681693797371672645646605139792173198869422885838973370531977291894818577978668110649164887767424196575882775271969599643205324350196736474600855043531586663472921694433567329130980609876162303230567347191576552580816335360046825980880380348374385815424108688622076221966506375229577741112551226009190399372849563079015502406505294083249514110163393080681728206665477703215006234098447501156265751354138376431443226365765289915153732475552469755063174395631081307356609100151190005687323727609135536866809804429114159171319669148343452748248463726246259637978876559303956403419869527152113409153035918467209919044119127420132835820026588204534913356216378086321720869136936831587498500395186141995514745866647113027990596521077845367479987124110596362425366754360805588184780447092350733648937319915495704270920172314955407016202167736293807466312644966871821945880033844373094389393171870706347097370323558123024245938451921159051247609971698808821992816781886564272700118385495331678698167525622798657115320951853373591554791346117023717144517126041492842286964258241705956407970782338946104525855384531468690388313818567513725030638918462186716377136367353801346212177260369328621083875621387577658795015962640899972419659920585641332821901085816911832656590926031037290069207161136232024300216025770480267336079275872503692398589409791216412277490403049631127774755850993133096638797598342265625718029193813223065901038453774219052826213547487147474464089960684887731502245604373039163215503325182497828831625416118901777638433971764845856414328079619862899335545310242848748360097921957693245818635584130407238176784565694036077895710628036497220793534764696396907226052248812956331133762365593115523560572808976189767329292903871766319729310094325254394268123015079267193009265529013968733056361803287348672274348108163099903212012187113342366902898362041848649234595998990036566932518791759164601060572035915729890686467312924314916150776546272843989488124952804303397327179660135069655849001011750636499859082216464163784012631305096625294959998458423113650290076331959654334528629575104002718701248515746699725782606439815630029485610253381653403607599994363560660096470041546853315450099228488728342561977074022134163187383474047472967007417943077151758851271055404281715989657106711270639361968392941154105896345315919853509688910550687969893015651565394334565242374690169317375562820147065555645578167625460151930874622494985541533271049929076882858295745941970273260682519064682131382283955358402926693833034132053004773957054209379314227554805338823781762251997545614748705370514591586394)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [90623360516167082054020681233536509733395451092012,2297896003263066641360377617454,204517216525390,8656184402970682525568360120956793586006021389297649982583,20771693316164187969637927000513816,1916656392803689779385352085369705667501338,29665841636504307637538,28484943632460885302567,742366839076336774980614793003866342987709659641814332,37487801639291704024381,291385216163855566477204812,20771693316164187969637922705284435,2535607087173855147185834827093,168167464004146371193246343096534080885,169496123993419920888795087725759995263,6081663720907762821247782239281421909092397489979350326723,341069399719564229327756251562800626286733505810049096654972795800016161873407]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 7168 (Replay.Compact.unpack 512 7168 1275854331330283744175545161970684069935692871979471483431359454309276812488788506300975943616968886461076968564041277971344802269778262406600840659111960711854023573851900917134671603882230472594779774284606330887547665952230818874469317411262617167719134087730242562572793808414582311459516290463297508883907003978649319625817867215460978805452220549155912048408770397823421064932246966334261121089077336509453240172204344709552012729917998582980019308741100569023369002270126014106594958247469924415873904187766128238067250729835377029795031013771179065152121185179280279162802683924496823889621137238234109041966875020278616797337927815979065533779374775800421751809425659468120511558381807438666533314918904771451670395273549669935039540081470745310060296954435130226408949358931765199319822956711567838780092777321642230413900234664134794628990448908125176174050704959169779944043909460290565762540518818074321646858239527513206507049186920702413356371083636932761020032371185777722850154500684481761918373119598798662819008984820914374637712354712709219274788646436203632588067029353501976525287821038384566824922594206537380279246215814879415129002423393674881627002754745385117878293685120656493738080626774592587753192174044188587061896236082485190702024817869257740610626030146370108299326965161948643483772390530285693678224679951086718128166240223488277842220027706941286508609777673050469823074574393712638882836308675741788003973541307891860996476625514664361465029332923156128104001538004128605863838386491242685878817518168010081125891717141480647145072643921158625443386319574925039622209955730528266315525995382499728468499259084337378524415489114163771301480819359046221039858424919321700458069837688298945721013505729088539254240820142507487964818013544181066283485949257320448855601579985061674643605102239827258736834354128280778506943548971920737862816306299135566397275373240179880200570097035295015308524350160603675287453280936448412429767793355740756260600937698938287081592389787072095988804133399923555054416454749871492786763704635472259262026134288055931780208003724706307106318125556426600870164970245196123198138588278796050852332315408992500639727433184967973308463638830808047605983508620913845189635553587887962748788060230634314892747337776300355672811227348830462427796773556306935630036432364580422782152954819856316315751269210482063597195785510551240258945677524680721310165892172930367184343974806129970391714926133046505961729973945089323367713404735735885837400120631003691620510395505192628269818008520979534303371222056966762572123464028037987335476780372633262631920040214318090805670541736450703669009400586053184535429759827317315916430180420934395414951607925025733472278465243624460663412101078102186956)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1119219911337897554282902888025,11061828478248227825316890984777855741848723053,291386101679639667916971630,20771574463039640790194961722678900,22068054023492532301192630160858777,4558067285122490141,20528264780794038287729981038960416,70909108443574307731584450542716510332198639800935457388502853,20771713123204816499763892011278218,20771713123204816499519801233285005,5909991304755970441517733329619953029796378041351925931958,243022574686172925001244601,169496773040435596270278947564907929535,3087244675161551022757223873259711526782436298822245534359717595586511,199128752133223609488227859646848561051726917655637210085172977622,127330231009112936708633682687170141865254315748559143056487667123695128980176005859909604,4340389584822268922652691991602702588774792747837760479221,2386193903917717258142809563796588855346527312688397660675519103115263]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 7680 (Replay.Compact.unpack 512 7680 136759146757194922365176544117680621324632910778079265314706747374996144200309703929634152327420616444068442001341915243686268693664611839452736773125529552346433631281134737412145168222536392155138818864970529761415384757765244772478448267981195042376304073482636194400379254235565530708825918201120656478354489954123180254614888354757865706347743981232395482438215158050633190630846849812556065057713580572580760584874428144379281487067877668277475549617602530748024583062660748753525805109596813793815852248282619197908990074280665625049990532141614897697666868445526267061282464391772026388721500398898319697571610725834021624100882144276914723563117321328463449556953393518031770937505833426613394420407597104315621170240682417931926203400367457295852764443684505463249753453305321149343913010766157656187800366080258620326688840626766404294752945480230952528964995807261645594664413831408671914248615275622618322753689843311059821526600447784066959935161475486272964245700628966814082155659699995246430997337371452079976271757512961695499424965506977662710143359436888784997080368228140920301355737675925032148040628753850212470103178893943995303023716924236527286591716609272694530089345918891677682070006523454869056979561261632230413915834218616510435993636399870735479690851428231182229570104878095849034401172377626609996750954604130065147825686370439794106963949238558430263003189094834453381060319409328697354319949545486997763307784688674675641486467250865428958975094973342655782784272813984918500207015339228071173381963301222892929557761379140729595031524271048144203630965770251184376937995238901070787330880477817207253815733620837099777607121053621013275816800915251714322679918530471956799156456413670352979248458734507951929506197574738834468839789881804914780426626502693429040696104840355429188449734113496840037328653343005504875295378919293386756396492309414340837277012806985026340158023278763282824185940209223714869796983880889532575181477464404497764659780673117551209469902374908573592469777353459978778398066751582883896878900993849208809787719800956984703672185719449145765141559923222667029081544968361498271422056967378709606694785209930021909153419999642871541238699675786725399863023230185378735055782060208478653235333748507497410947278167023589127381372244135991689318379346669565457799132822817934428689613175974986732284853460134413871482404751494717366321178625620675322977620112515640231681945842975774549969694130204656926679077261717750575009446751693148516344862582888700151216825718641114704769303861181492831237713662606427290746984732473557337614375687706174798671026901653742945352648359393745140766375515082825114675416399421679624074199581900888412253197104600384791482327491272219905412098464188606645657271404055333684681272569102863629)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [35557060002053069390086157356448099130031788793236250949853188,2535602259293005105399926104300,199128149359790570468400140197028254360835990522950658562162172174,20690524052787548372836785590935824,383169562183195297231467130279250724705817604793835796,84046335539235636554626401057693964364605682885094,3451269786600464242208194203811682998961081542473313482588757562761709,2505891697612178023895564263923,396611596895663254877820975068810088294237229094920073733009056251,421297581371980315154243547442698136462728392718910781153333223935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 8192 (Replay.Compact.unpack 512 8192 397165607281882001423676831876752000141237199202206328895450069652087288434878794951328380939891338136485656510033653821876993189577898505338167804338628042119755596794394747565867572768954898410064369606650172299803082208130896462418894494688083406095117724842651724740704905366538448837129417945501443813505208323600541644878150749312373508306037568719002948319468155749278688169409126437659268075236993205435946811337430347473099768131980535306683146495869178169403551763629271863664523286940279306194538176428441532535796503567448603849656261229722980007326049865003125209120156523001686116783286226852570889848602233048152300197760983653476802004740085215934282697370932288119348299422748598172111534173689046803963758168278379078531745557974265252097098577494469264846886932369539251231874023865396317410502969348078846799910334373979292589995086090874312574125221306982499592327291076416363587015091146492667476417648515618069318570141131971385192070328861912668230394255155762809496094308666959612104477151348544177525097145694979430427994494891452347340972627398791853910630498425683807843747226182194118481508427460143537252904710402322827263889619131890002540380000643863123620488151144378678703700533596576008022608494370961777136130635665302997868436699136525180589528425676464336884825592072310966278962163099969316501713615323309470568702645388203971998809299116095354561525947647812020743325709665423337311201535200424217551979764745762813245137843348166658243721634133877624208928953699265716036980702475054832091649052992584547306965411415838371534278060923980167076473656295557677442056630262604557117310591686043586841879103913724205941771634156413714042312358568935593068158962753838893246098075359226794248790174647371185836525939611322848801832618518595853051270433520217738577266068996096462137610563468748930910517836330367684411391706125046801093722186513715173020498544149154583533679878111498427639990715740142920666008887222286052877167346857600034798866764611102121875973422762542893247045393211520413309060330662535689034640727250267088971108413675667645352800517129816175109112123145158952303239133262698784386530539550770170819388770594632803402118955819502226147876979702770450248846960532516414427837451137881371206320452891411087751942077796428970538200259899264835072550366462690286535123292495458751343354129425018140317947421917726334419753669035234998238778180624295561536565802917390961467647264253324013213837391372006417908345238640771508724413354380711159643129585517956535021628969072171678725961407380299450834604873154090680707845548237940140806150135582211018129604762771643822339756600017134104129801255079366795930716817611352393396334500202531695488831661838449278306273733405609969364428203770338487755360052798167960850267638461)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4558067285123277388,9991392708718757914523176507690734389561664224,4536549014053102614832858465371015860599600519965573391165,889011355381442326188224650545478579898070102066864966,84044194667696577614804813628739790121901108765582,84774945486362029073906656045097931631729075037156,6277865080990273764678089862039024357793369923422867694582,691486488902849923686929863499341582809136586759087103]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 8704 (Replay.Compact.unpack 512 8704 110588285046235509474649474583282229143383353192932101741997418402025278082311169553158571732878977782484266564619511455273100126538878351231423638183756313983644449486596451976472828516748073418509957451313202115749669486023576128825639093318889881780081600604549459919791895251526868851278217967986143594720718862526053327050548684761793063578381756190070118951931490424455729609161722744190157091542951430124167983644384746337280684106821732597495158136608898150945341043795083292037044299270051414025346103543805285476182758065347108253750314013841462539258425268213518000076364675569354473066978349858198108994761582465301582016943575230843300364405657719577763404038308315405480919444823920523531550887133732547361038581116121506745382841778039989466571758850025278532915567913651529811570305467320897483077022853522163659061705786793773162445015731709280150481920559333273416622163952203007582038077208696389329333148771189763244822766561391669152012492878915930562486344954363885818727334625385157298364770284711222093005424916479167265998608565464649777713167565519790815876735869199498838996438325772952572998446142622400034133702885063732836170747055528915682747253833205226857227512354547037994545915005699356758763305855136923256586027327819015490410742075470471688669446543788819560989697054577039646818217960222836479625250947000458034716870395828877751241196034840766649424246263468392336065011295649600680489404171705388858140561680574655040908371679269851628875613545188135630060810748054417557591665302012898666845023369432543345935437925692851249945230565440257991254054635960988053071648240868702310965373707887092849251437480537795612856997918206261424353065440893838830107028923373285870929257214518234490750288646924403798036263979333414129939602990792340052720331592790318652445644900623835897558546022161424669423762082296087971776834474125310698589781396417214864893019367129383596920881890583662822909015088318481214510850960628431146840365158349988271674437785637694329823796755082699295164182627106732173851445756420854125029625082912198176483766319698275157531637600038314104672218739853135811512758648269440937454694534668447911881136762597836479703197152734807855291374106146728613602282366314469866884072866897948514422691304643885279108269438559885762851619973731576965346480472308734644573938225030827467026023158893208017208743634553019618854525099281508708752722985647683890749223191507352630691441738235397339959108478009024744308591884933193760505964394862768667543730618507648474880342281280200261825872141112414218257450669147420662397547090137082791544778693832966414113395612379460708225755042086589562504401612224349322786856925562088598998709089631031977960969158094664258849033148272099646657545051634111622101302522271779191698271590419568)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20771693316164187969708290644255792,170161711646017027847850323553932583986,101031145455366388575586342504977671589,1355807913220404655938562935167164157797799,69453488435443411768757546976885107098205179926107183468351831524838016563001822317367577401744434687]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 9216 (Replay.Compact.unpack 512 9216 420603044222202005616537773443283011631487950322349577030175833063199926574382804489820860499139301536544195722014059383122381924428218337823171223639198850786250723776925721654449750238204244284682486990519146058943232643580099242080630410642821104521062852729157617178068258114881562238507807319938498204041259174807782562254997136358549368265501125322559386438371360702783911511365212453471466644076501415152653630370415154423016149421534473209899603094436011796811787096461128633294697887684098483277635734102836311462598961370685364322614889055972744546378948576765595765081389197231747954015369915440150549199913093177968112893977171381657001311126021337486873990579854275321288264404293086078629394558528819504371275745552979258625137505412475032957186578946236539352951297397583466357417347008213045393765804153416685284511328889135479356261506578379483104170890793145847461356545804606095198047185148664122930561005237137560188224938302863332755877913759996107164944799958111421442852554923078793082597493835771487581482565241557733688100032448731247219734074908953909793770701243989591350652122782158907139795389128700592245111995904618273289674458932983648405658331082225255442231786018695400668877206106498022488707331913451420949207235635008978676822184574417623143037916886337730138702007994580149453201690549909849755325788790547443685557655248937881718032311410053943964967281322154867422952639538771994458312563676641290454784809378876815128469403593175616706116643322133147296113180162325529357723719776910496856662221227089637203839910514524585607870638564320519626368161069974975977347153623278208028030934778665977511916883102770524411696148831719375714324398776067360319379101682167386490341024686581376892306397185765508185420997202027538963947915856752615762094201094972706714406314984058550840990465086017366206189098350070193075991617457387820472903337673727521220467785961467214437253507222781896920965785783959377245084633290868060007782716708880179012076670764303041430782089088664806259879172818680771794849589503981059852247640331907060729041286651333469643676215476890432395517512310652418336929811647550977347864945452105633350365357099974149759985962978514642808096006387987377377301848838882419371918011968058369043288462780275190571928034374678432902185449263327762341974859837339083876425162199678853614225073962136002387749484412465510084719902794276220108329568792418234145743270573921951507370525177570726621338210299465111422252204965810589758843642968352874329097303465196588363745216882363595764040021941880673813082730327457182610627121809952499434553437756542086376812439515619167137071607049522728555252566172162468911821883941761732841515492056402983982035307335138580385352909507975314839465791033)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [760345140731168444134178761036996222015052365267478081,50825203047348598191269888261395422044086371943816712948033146,766318296273027748162587790207578448257158240041969339,5909997296551501157171651987138398839577636582670800791354,29045579300823467150407293090342715,8609094962866125149596707118424860887527728973,691534196234405449736598684601777079461716,721435216864142469427173356634825546086763209622300623,6277862081623806335510824184863841859795611356232688084956,85765933639645,11330041769426785877048543372635567784424908781,766340586135419029205156913879586003583616112933480438,760346237080403894297322840779619823936042221405743095,10347963690343678335329800674360779721270917760653973530623]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 9728 (Replay.Compact.unpack 512 9728 39949924791817141372316615835633735162959043480274909457238397063296777676713423059398656654509213284528320708730715056045655474200869519728832234328571089971087011475598292132374847632722181696162830078033784207090040846113807670057889217478395946153513085280468781229802996567674620031383359692127778942458067333618189528146058422062652870231948443844008526491772672394680880355009424907307597512647497413623718763879140920565729164999532620603191361512499122943358812245386894370101323839678200974125909676202075543742783510660338712962663263093462429645512380348452788811915418503802807618314673077803258148055592387366762363121366994691560106792391116692319107207407609160682789304197624060757113923940959799343632023616789228735887403245959787373491595374829723456117645035160416570875255509903141710027678183630885725000674350922137515993236232766396238398243589116114463667894180404617443767091468522650271104475818963345931265864102171574594346848574842863698384756106422976937357954040462896327998254696316675994130319664870973626976023873896660357539024265576927079721283797299100888000044916278521445726731945768750315901489287118543666090559887638279090825549323854172959612858252860782645013111906693834427795986725167623187954817951208329429306323546947285190216453230519119490742575315364671407993056206310679011378597624627823500642329049846155302845707104330655421958597217928471932283042002496524989297948686675258938463323954928845957825933523678713007055408376205315090761677901453118553346968809961481700329860458097747098010552087698877008522154596739855880180606056269508425759206958010260253792629594932606485432417792481320200818264787248482985830954480393469280168488845418844438718044461362414233724358291935818031091470854010313113953447242496156493259790253014898101610970434194115528112163015221963803809867386317097787107495034613795155978025415750615548247704097968200696562067426033218666627521615925567906952174675600578992260562003645646054930453345086693431505893755561922901053673278591780091112638498213265758543439856373114926607409609509090989114405299629897785147743170569529001591801310708452181738228233384185564004943654792092371452795550242061798936666392902267265841668338125132346629409609627400407523761645943149507921388106979093335875805427238535153287344130784238430816043076289025935176507411412354400005428166552248032258390792840143422510426024209157172701202435615976674546674668126116911085885424460512089277292507325982802805361523747929405557185474152781737417858605084495588089833917347307626987310884114102348479619217450469878967757114686457046010423173987912821154346734458133041951793203486145849076249586285416005523387867103312399164400293991803109265558358132589193284288803119675818737520677699852619653641159602833179436651056760527928731193970421029112)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [64311469421859212722633394345052734103674452977753,694495722424843131024082851231606412601466874879027293,2941442254491488703362971740643,168821773240397098093680502579275246060,30550654779924278585839,168157159242504640157228599049135073776,82421953514377566354933043661052848625,46606868033629879832952700294407798053447992818231970577525244,1007304932432605159192166948550193482836479]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 10240 (Replay.Compact.unpack 512 10240 784284060758791619579793581188387396939172924518147363249858312441653234978126086612935265892126573977936537354382953993924038864731702506775433852610873042977647404472614097925057861055959088605029015010608851334113006788742952462453220497943144030679264078510253442630081576011322890634394789237561448088552423349178519292390894628317742827113096236161599198807750860038091750973659517059604378012330282229672930405004642030292444609323208027808336475185530430499762120135696736481343722797799151981615450592554113915787874401078197962736686415523797203484581994715065964800600200341772340299224382209348918615151790140802479353292439712708496493447372573506858011186921017175614404462105936395407257505784212762164758413803898995070798223989135074185946273794947954547481222122470233195852857362111206717944759778610236766642999704975895047323546612572617805515549163276686015652203219707673149366994921764053841538610305766299699072769264492066583652160737230868866441195459660393680134460079569490496047501727610844136305643961576796537697047366851450398537202661603616105345341060527244659055388685749435462903825846308885633332587770554235912678762555550769492918975857183059006689212662603559218235583166252393227452608839620011257187275797220613501997803141820151082186827423235415739767357853919552202680399753776853795463114122612984456249024536923697239751557031332730586190620014252763910882334614249193235143389266976906951276774202246696583542300148724499776565319701748761961454263294456901121815903357074345204857306303734337992330710871594004090755121759528469088159918488659666524188366544289244667298739549122695184414724505865198972349540186170604375896200476370378844345858858949101947969465691769337928846755514245733397446716096370177809892904512210415693148670864478308724012094869575090114863396319159494134877674351719605944623029389707222720028361817778113313405537956269986027432675235191193474904845217412723632009763357342846206427049878362434999217614827126407116264673979936229640763431021571200649858945708651307716592788382957872716099171647357578018850567075818398089213377315609083024044733645913727774776626112446309214467168983762795068703744875602577542423537002210823623157159125649574809966933957493910768999707382430098412343853699500355395169141348671385638043701700116729155035997022525246339986900047335437407111382492500204456421491590036488816239493865182312981306716344391857859196746195459690016303587482051528452395864640759907639059576705969053203979226157683391454413527355663392943139709912808396814039985131249551061879078283056950624693806091041011065333609878882101893291195798546899941888167299612695653134996055654403001771536683080791594066604163758454399117224926365508709961394949791999593550376797303551322307415383212)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [886044510536636737918012348998042620338477361984186941,6277679481606070940391689412870247075898674242781628869263,37192905913692123736720,577746217650658510145535541748874626715779914333956804,3837403373076359884,6277679481606784564240039966797545733243165077334896421599,3451190792738735795051469202249856253035130727832447953326688138701551,22581535248064385264507,1219652430263441025075178180448873055792070,10750178874676686402458647992441572931494226940,1388510253993291412787915414905725705759743]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 10752 (Replay.Compact.unpack 512 10752 4324463409059944758923201095654268357322308995024405507036991536721359200501771093237734803736675117219769638549949876888236977308354057280951510355717429629458727728522743856896499933160480036966063603434722665027817273569464437638598315142352776702175033129821491151206392090484694361884368752269844188312827729537807121997022064744001150593149637561873951007493480767664850585834079927885544835489052249341624019795281670335362577704557069553703408252555919174619454694327771381022604641203690710073839628821551508672116974901386264531896637255296900028258426419736411551799407275551701964380533435302501849582310254507508096131166179929946253651395416395439105135021223737694448151832758174861749527207317583369985676038026763329516911398609305957332029945831809455972801166914287497235782297561575476423482299252062151534660405886360702301460964771728975664372924444481278560539614653590060379091086469605638749336264030761369733207575479441206432356375697529465898160080612303269394600369282525239540332776954921950691438978884127360361369314813413361699353279042639917945118735651382209958181998074103661146201421091162777618411283998957318855171300389976436911369852795362575179421985170631720704840059396977593877366666035327565823446862350586073331334467913781237972451495486502303986704436441492589487741580478202473981932334993469836094192735896110038640852732855660380354493805166590897672169884538968305662454962265959402837100711420614380090108032185019609316023302726953362194645157127956706847167844180754865524015519302265896364243718177686490489442336644430751243398003119136913632530260828244971925482081534171072042472018707651812860535696080179031843787017051191746412756415066567508934467737854708763592372877217198416429958916949497092916224539335184871408626047595905102585319661651534401968088235428497577636564896910209221038455186068784654001598018137154479583499796687551870582279013956419946897197485985665845248861810861489213518442425053070007764205072241337665237313252103375534618866362665810820711120253085995827437807759722920496503079508855619499685292609331474927316789158774542849427920364718073907235432958229006713535143163826201180175622062122364147152633177250300055703412776270228032282921352000118730423399388994820867512769835932225214352331157325600115551559954926038006591808658325164141015273453243292440013001400207720711813253456271651842347528785789554245770850327408112125929404898146816835606769679725177522188482167767652994835819897937244044464775130871009215858497856574822154099120350558040971085009802122109777794217834892340548956608883551873346034813638234958396655240253115969623817797294625887671215787646520773605215144942330329700950057651375140373248336439231460056712715039014243537791811351246474849003929957060060454543694566334312059550698499959152061713553)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [811313590526519443430803914667250027867207,148883353303623360000123396675070078169,107012671436398510003653474276239224027,1007316233304616963919865182593346219289823,26611551472501989623969993743150307,5444043813742180965513461048327610037925608686068095528165,766318296094578219132938960780184470443860069280132331,138256344722261737223884288216784973234,1176096287297402441797698987879503252172214,11418640401422770654529607570520759564593540599,47268120034294666706944768263879465996045607547036091236977825993470520831]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 11264 (Replay.Compact.unpack 512 11264 2751000725984228523832930598085116064611915877527324937727323360384577011600790404118666939626732497838038825105225298330838160679005904222607719750675060364500974297253205581173836889364469533754192122683564803255583575715413556721168387701772891900556385899074561730532725624886537018659411826964875935185071810345452593969081127868390181423720082428608519126722390209379169902851594208975837253557853573146442868365394715764272775100213496148349657607048064228958704298513196363239278673598586798164288240589175914633528203485988974926960267941776013065680699255356448191605519366898692492735561627197476647045357436144903894253457014559449962608802923906839538213301674320263081737167067855347051753263826786799585415499455166283547765645081233837666013280315859938548547796633071185107333555878543573224233213315527260001208881687388680630746766049594427757209884462540500052607574578063746927549426415373709067716252478147351566934378397693674097510136379516437141954274513825739551032110164794255034546654654278832718704501441934862767933080421842100075600576632348572120788326267051445758609817016052365008812492632283349549820644781396320439939313425309331665632926166073046096095586621139675196538099660829724528523542230176953353538212676955003600924917122923196553469453070730639028166783365274233218306715130773864088601760086171720492072556864077701257439051287706009341146589729473385472768882603946530256049038178367367374454669207201671432175706383270419613891243507288310955913953405804169449658790290514771352495092224562359287314593036778451215483325098730600757234956571848412831370955817280925366764222217244040650182211571195787887682865795872407687844784967354124507993866115138685036805426520929055419665471428500327172418217491891372258009859911706723868203014965834108114403231434814923118066104467575188968945306127627141692270379211673202176994327982488302810308582907748134910685020340747458789618460812738245019509142305203265109366549706669401486926559181725928698527955562490826969439388654296089129259966705855547660931706906310129539631399372255735824180999162523872027709069229850667840994561295395048995507432260215849625205899440450805708444271698497345541877784684194676389983759581246901695190881000367418074303892926920777617732194019094279265760832611533119183477800967696467420734521599788708532655896535425488057070819937208774797001438381389284505669157645952438041861789031374551274559753249020791674396439248479499624054753205848092908854680354094896191123110129791576617517890160082074743451100759820450502524372475377045996064359016366443850642583144390776651426135845897620585702604890360929646561930817238867879167984510347983746946352059392882061915423829615532197190224930146547929202674074824852037486058099973964144455559164584690591873)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [9817775712782234897005923671486257]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 306 s19 11776 (Replay.Compact.unpack 306 11776 5543572643825812607694496063679661478873464001895902583071320802663080401190313002819620028765530727374658126366253267058901219509626239640702279653435153360792190177280265233686464034064580479335478396489461135891319841060462567049377026207467021251063739825769393199724020933721482227288033379540326055319458513103384188307012160469277862957723401267549150990345737150579715917749083837145646292807172869279294970810042006531547736045906212609366140166225171316064467870553741086684971419701786807875711089753055145252810403576263963113368820770415951389195068191209040475809173967542012507980518669463874359504816621695395646934231919250977638610066810683628036212213773748148724077246289707628721165268195097909725170081270044310343918304421131171099508833425772099563870349921921944721722952131861345696734821622492885230729858678277507111301592838882134119060225189475827354423957148694114153261375362635166677082363094181928878539220286900602209095570629427012705429063737251823240365469612236442470647316861574520118412514611611677092625814318747030165027956452678306880893469143351725643211442375690618431700736227449605836816508662838166600945191961978141655105120838523604479243639422998414651921006305436621551008296807783923495531563703603899173185991452179848075216763760218309266496010559285389122666004192403103493366981959587018539693170399490459570071732906230838478780260555363094160072515732010674964886688386981018571545476161329188362129068202663162947240404225863589327393081370122099579673536725752368566371186964953767264159813729649942402850972669260144479745810068239953334148736807606489395367331616788581254320434364601195435455233650594897300242831708)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert003355.Roots f) : Sat f 2659754065784465473467369153672249600 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 12081
  rw [show get s20 12081 = 2659754065784465473467369153672249600 by decide +kernel] at h
  exact h
end Packed003355
open Q7.Orbit003355
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed003355.last (assign z) (Cert003355.linkRoots (h.model cut))
  have bit0 : assign z 41 = false := by
    have eq : assign z 41 = true ↔ Seen z 40 0 := cell (x:=40) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 18 = true := by
    have eq : assign z 18 = true ↔ Seen z 17 0 := cell (x:=17) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 21 = true := by
    have eq : assign z 21 = true ↔ Seen z 20 0 := cell (x:=20) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 4 = false := by
    have eq : assign z 4 = true ↔ Seen z 3 0 := cell (x:=3) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 55 = false := by
    have eq : assign z 55 = true ↔ Seen z 54 0 := cell (x:=54) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 30 = true := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (2659754065784465473467369153672249600 : Nat).testBit i → i=8 ∨ i=32 ∨ i=37 ∨ i=45 ∨ i=61 ∨ i=64 ∨ i=110 ∨ i=121 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2659754065784465473467369153672249600 : Nat) < 2^k := lt_of_lt_of_le (show (2659754065784465473467369153672249600 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2659754065784465473467369153672249600 : Nat).testBit i.val → i.val=8 ∨ i.val=32 ∨ i.val=37 ∨ i.val=45 ∨ i.val=61 ∨ i.val=64 ∨ i.val=110 ∨ i.val=121 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
