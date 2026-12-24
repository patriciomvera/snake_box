import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
def a0 : List Nat := [36243146752,81369497765890,151738241943555,362875617183748,433244361361413,362878838409222,433247582586887,433251877554184,85768081213449,156136825391114,332089291671564,332090902284301,367275274373134,437644018550799,437646166034448,437650461001745,42686384147,204516948084757,354084893394966,415658618554391,415657544550424,486026288728089,486034878924826,354085430331419,354085430069276,420056665131037,490425409308702,349685236074527,420056127997984,420056127735841,490433462372386,62016096291,292594584795459331124430884,239721723889701,257313909934118,230924555028519,257314983675944,257312835143721,257312834095146,222119872071723,521231064533036,538823250577453,512433896720430,512433895671855,538824324319280,521229989742641,521229988694066,538822175787059,538822174738484,503629212715061,261711956510774,261711418591287,261711417542712,226518455519289,525629111109690,543221297154107,512434433656892,512434432608317,543222907766846,525628573190207,525628572141632,543220759234625,543220758186050,508027796162627,34095401028,68459333701,283707558234182,283707557972039,283707557447752,274909317466185,274909316941898,274907169458251,565216898877516,565216898615373,565216898091086,565216897042511,556418658109520,556418656536657,556416510101586,556416509053011,556412214085716,283708095170645,279307900389462,565217435813975,565217435551832,565217435027545,565217433978970,560817241557083,560817241032796,560817239984221,560815093549150,560815092500575,560810797533280,547619341633638,244598154812185644884581698225598630001,424454711183479,2060175245436513596336781822072,251486236321479372648614018,494823455361161,530027156637839,14273609491132874547122884159139143957080967320,1574844717022150137736901200032,547619342682278,1990830052530616537968529344680,512426379610286,251486236321463979485825199,336489485732021,442042601998523,2612389076102056127,280502669871799082336651467,442044749482193,17526062080058315060770170739493077,14273609483157263064647430585342012810874226912,494823455623398,9220262503936609980458776229965477622681335968441735088399,2060145022143611440591014332694,58831908880993334036849339147144909903731484527045,28558900518836120726619945607924166,14929438221361849663244353890191818,27585632098643255314123209092532692,3098725050708691413,371673857821146,88324475356,101210950109,3733752899757895970849162529246,251480184924652900204448223,110876396000,305886717558491373078841826,27383695844,266112150571494,113023683047,622638068388923003847951736488625683321055811736701417,112486025706,35974679022,30403369086298055969263,26861305980577678297584,42417916404,353021097659576176104049141,33650104160454225037814,33945143970446964886007,33945288098829180275192,46176504316,382675954239999]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 2048 (Replay.Compact.unpack 512 2048 7277063012185252088002403176719368790325705214933825089671694565196343765705183189770628138144131059474549482009087398918281636868487365064823098124845831954949347195305765466107798260087699052878273652665898483228126065251152895968484488349887556244948849606307840254894806723600277352724086620070262728117628455989982324757069312035837953252112625066581219400206296836414594227308807928507424905437730576530051058523594077450798881014940357758933991333432984877600070937969505339275303363687543525520178955534500545271239365044028460957808578686312656117687809925827897357346465121104066814997223920971839282175558700178024718527943241316943032992255204920670592061606356191797558023614105440776483869065217892313607665314771022079346984482029953112313361219104119296224135762969620567557870399632585572978040427723250534044664779691364949258013621740218805786783462098612695599552310982549288447313348214203332765535868479678577724860891635275364289190476156489217974977789406820426614303548470972412885145327047480544346764836310336470001403852801984836743291070439075543524127723360848486063047634478417559593680480479755499272168709086159298818129537754096887888218916815958280115393652118435063395567357871805902909223530169363115329498191812409036501958473898520015267816063683005730398930772633879651120136900177014360177320272840466433186627745164322299304998151394431168327068047811262005852167779034040247067001835580171379693158370474357349561051563228838054111986989846856451090014719435855565876686073192324230903537578731585962424998086373515033243212531577466285065674594267419578535349182596638051865021215215872648934213312979337433040153658778021517792431043720229559345497217232643714418852303913510651188648391645836152575782207927504755557607742871212963439091269202148059322897274667516352722893665992972834460985126535700044364459400438112383698367703742362014782339492180124615410665325831550506933222390775727553291269699596785368643179671126949860285802829134133748407273440248218555740247735106460269895289671133248459918239708516919268103948547061905547302309624009051116124780941365869827959010412294459752263993098510570168685401012080409481523226182697016220253416853332819384366258780756107333102853592493659512830812033935962846366596097517057789236492664639246868806020000107331986184278252755206559081722793479395798388253301345861468895049942504060615343690065342647412686736171286611764860373433764913192819035397701337653586998419145608274372662509216429731627562582546122135166261424319193358290118445616607924705724268275027985925477465497211898102502824258238292733383412426525878867110706916803145235969265678398060778543908157544390183896477886213698551492673869465541336336542784027156933043022029303995198045820044870830014897031916896150469717651026876169223909412073282130944342750406467645677618434142730143044740452066960743829458944637805506107155748446688171047141422036819078922988173847236897148782001361354819960680901909208595538068108822523352889874041555725981935113595625430819455665086498356817209563044958687748173002036563095700840612124461013226117545121775267011657197688054526337712149570472163631048200721017679420845637041963059421789509543110965321351331050598561668199924764735982935392029171198193157169760804388610863900017709484913508371463751127982409730)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [46713375232,48324250116,48861121032,37192095232775995918857,37192095232775995394570,37192041169787110165003,37487243142351784184332,391706724463775439332182541,33650680691584670009870,33650536567599693695503,33650680691583862573584,33945864629959088376337,33945864616764678277650,33945864629958817810963,54767487511,55304358427,56915233311,57452104227,37192671763905632930340,37192617700916747700773,37487801639291702938150,61747628586,37192960029470453271083,37192960029470452222508,37192905966477272025645,37488089904852227263022,37193104162250715433519,37193104162250714384944,37193050081667495627313,37488252071828651706930,37488252071828650658355,68190865976,3496049064678757844437633862260,9277899550736260171599442862469188237652921032,3733733552221550857218265713355,696978715322154366013312596787349443316428,4169536812676645629491620350670,101210688207,696978715322154366014641302860789053393617,696978715322154366014641302843192572152530,16876876373988710680130697919236820,5100579218686122260270970253930765349147578804326785616607,4209150892753042062380757420904,5100695957591708633754756826413844214647061963949595691892,1610746742,18256228764125702625432329043872641,1822441189426233069149610609546,113558719371,5100695957591708633754756826413844213466470343232184388498,30506011848043777960030392737762198,9244635731802197619849779955233444286808027195868506491802,137392572941560772999981988826583195465872215640995,371676005305253,20771693296817832648659932332133287,522472537993710504,2052652364262844462893944919671055497563058,272037974642330760713571261,20528027033432169659591013220256708,3723877189607999008713250868170,5100695957591708633761403453249831072861855739131889716200,20528027033432169659591013220781035,4053716893752888307,13903891862402138888892866403369409081407398699967392342423059558543193350278297684991]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 2560 (Replay.Compact.unpack 512 2560 16007281327857399566945493491773180733461965510051105655533510603840089165494467598612575028746693235724602013524451011579402474271045726215342397652074273905246107981240073244704750489103278177868353494948040191454236446338231123283002681453704904229160809018080359505288871886711384640323573344858696652622015712169606672890795340378599883965754163028600404110785326179475971931529081184397466614296097915643410859213448155296452606495996319845829119977673563404972610119936818164315320137504728107357101443908182889400446700271755028954949854745954146858058984455108635851513587296198186736439121072232744641392155644800696906254897946205969123869044357695884383767738597621586317757194985861049216548336258946353473659447286731053033026775973825822930341946972432974642028441508388617768663962308884035033883787265467833167498545776884524344389841613251141787586446796534640715993823927584110702853886427458552044930642985541552302076315059825095310552261928102198743061428737960086432532999711164395565665401403111040482806763704469414599260194581388733838132756067016786229219784764275103731148985305141861741446987505133568184519148434177504664188797136577803450916255023219571431928550849181040811507527668213746764988959424649063115830934165382076711601642956398405938188813047992442901527261702825607657839570895635939487777481656639126926960570020883398631672431750426751828453121088756923457632656133130077326144487614224309195816409142904581505648963810441942625522680348622962474551369753325430795444428572343848056272664912714158515628561133120283742107760216755768029716605867451938808334430175539057635910939325816847846367589978955786076685366795814176390255970336079873955493460182561711890342326897039673139921248394895024792133557256201864610396140478306424953519433321412137024650085040978334419207082771500596354759315992339840279246140218155742248461149222987754589132264824828470930958418992228096723781484816852908314760478544932781336617355647795348610113779012045299865553910222020103759662612840610110081217681405623656121330991623632721180898832409804053826973261436524840945694372901336616929660908060602912017012907899113856879214230708363427849410835858999993355384172674678100653944784486573799429364982329022078476221609498636191430458380183852675915652781390265377095811675175864301696598091308196549979373003425255875234526513993473071354041541279749952726642923757547053030862508677567140696626451285498268498791960781823444482903337368760456482355880321369286459847959926599425948605506861362732419696495553145852285858265999754259564190720649205920288157857515871780851769522004523732386181848192049404560075204373963579535144724742399993860234646490865718133169140998872883535625172087976637142520333773997057138533420898865801383417129593208764089743252595849822667397995420104002529559154526072677872882507132268755251932194615203331151608443272414116790403137573613566549565003794809009906715642226279224969152863713153542510222450625596)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [40640933733358956156422164571820507623065169179975156808734372797436922982,2060182496630230028278498069607,1101557174550477248388387668400216582379478990755728491,9024040209673589753528907847388245624603075623135705304174,5100695957591708633754756826413844209481937543936367398145,170161711487531677973191474074746129670,261155133508662255495154952,248517815995658,309521760131561166825327884,1785967368742878111219861060066677291748623,3855307800022584592,20528264791674813800641885865020696,4143709725761113369,2297896004443676261081793400091,309522350517403931633257758,18824215515599947990712300165303585,113022111010,3654524737243631633256155450660,85079760468869098271367417503945067814,170159439808146937126819976262646533417,41785318234125140719874940922176018579236606748331774930062669,3477168151795731802,342301911053637556510963103873972082318910914459745912008468598148,110875086213,421292759969402178123295564730102067469648461382939782949428792768,696978715159895089185427939469211043106244,696978715159984220868256486831407298809286,2804175114009748507801121155222520884412912934508713317853440422972880,28272478532969446171388037893986741757139914299068902481490500305262218751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 3072 (Replay.Compact.unpack 512 3072 827679273118858000836094405070714066658885838484534895119771670495434617152997974169523216952280091811137168004886118925898166782321384728005619743904896676842275334021415097578974300518863521560452895148343002379933320799725445348239370701696215263816911320923848938101226415284518343800330564102214405728180486274951005496252288881407745490692268283247753746475360576636404730609490848922373535151379192495268043561092823010944330959974406588746429189176932783606483468038582319492569166338905285125200774882065490228798536176858192707565098830395545572011660840671085439021633493595599789053039410505901399303883194209773499302620223714636012828362336725722253157342255613362258266856199805096847696464050590373687010140919797339038912965179919742965379586777553165602269287665324976629498666895671537622983009717336171976084422974822492317582395772976366457157830632035947800440917149424724114534040063806450133261711984732750787146491580881903436834113551202137895475260326233917950092786972657159536783626868252968779824118364482285847328139862657926001263297905700166789756918168237440323760293733830759863071232243896878514458846422143305382091615787800032054554605336998540049264317284393494204997029434223354392550476177235421377734712976691829803065355968017161403617512953673859626484372423386978007185169521368782926908662598981126781483607070004003921532472613275116090409739763014150921798236298914942292357337409742775452520928486384298405494606911599773384198229599948777229386263519315384409048580986725988146052366301529141059774453109391883241886161327610570474812067965930635185140020387030657398285817445552500100967355453739269616335345081240333035372917943253435379992443686089764451664817430897765265009618990979063162411562436205590517503317648316795624157764726964408600836635161551154699176485751357158533483840060159593307238030009548220830840000230408057422767571611304283737315805838676110591245424707581193205205478015444920962070147552274592341530088247957924160130840105816230685057427956254193584621187397133158792754068293422653064038276889240988654834861606005136483538315729958650336179848052030130003163340325944496792431541859018923876628810763394069532119672397830740719330368429414918448223903089298941348047173311262240331505486468191667338682580380469080860144663255989898834321747573608929222230950832701211063874023735204927926936519391556128866521004654148652597149550457583640511744522242659426133197224979793429523637341573724205676459435929090911766391744041731942752462419145071336814762810825207781615262684202481996818686138101939073964039254812462395891836893327444960569232840328408268486210000824623228036274418423364793268541425733376368398161505148076829783940560565196746568651224842512019873909077371224856378918862433230024710510425127481599605920390762653114965821)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2505867510682737229642547891725,5517633537833409060272789032341790185756311215605210418796,162181069680222871681508400657044639352,3729299388225425037,5321447161435386179214914773266180231679999243518686269098,86177517239,2535573241236033247210415558381,622629299156020783724483673554976860488124406910717686,5100758824084638422543783357916923500396028043874703511350,3356855661971308291992554341437817990950064141597286440161147189727109,3356855663780069883971945630312412790498913705208339508785168100102048,27499361591104314260213354800542470682783658640859124672964911222636154794,9023956373917509624246177983323799764366928762274067779499,3296971418331385772,125837896804891676002010596678257102325824966193343282376288300910885666824880203515301823,38032170633358699486912360410888111588259404184773350032804755041227481922546317410203584588342704834736139014143]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 3584 (Replay.Compact.unpack 512 3584 242330411852742132346509861207080164460440913114899425688044859837340198274674472035908585626978981598751657057855106419614046497766546310490552582270638781447965483868584083675131957363525565355888493267535017635002346436064329340456946152746635532457790458730125057429828065645339102651482132271796701056211359185960441399593272856467935491771425882789519833019796966834435913987359109133957511438394733794548892263533682697691962346940054347982784280574965153583213471125841253615947487310299588526733533167732680594627303637516048711334609681327789766758980785233618878342277483747364787510602907981431161009413501972779453101233442633530464318066209565156542183243035417938821389473060615761305212989978444659837882074771012642605121246501938080490328403425938659096799179543903229898733501064026267154333964297282952707649458498085575081311137323956693712211573280125998372709761247222855020522369663416304726742026645006168542842720450150502397174855835510423743799919821749875955577402012821152123685696366550797139898840961807407177591158640303693064570614134033717305894304524555696203023829388645087258857256218287982003329980189152007696331702295469046080955806101832228503128605470090753816757291663289891954123268862622603441211912873564439712528426114873418603641607838006290435197392459305719707476072249878352876471370230589763651405340774264781166263312567061909594555676047640525969284488316455667920109160802521849039100423418544165987660512411512659221972466770146951255973176699317964510569890496320375048130617756516142724472273204374776556770467470876455959682198574701419943246953629917559046271024650240052762901148095504860349445839800689385790374532841313264588885823386267538002015862338984239142425668651503754144172932363947953442540019034074024532846388956748790294005004436122595673172924517040722761644128887283615132932988152982219524109311454929822252850314861173746851114154491716954569580219075933224612531313292019037696720736463589394663636135526797434050577834262516024623269465578017423363648251848195894973541605494883060932876490391465382519312697300568247197458281343214483074375562937263256722056908270812887567998232534850664818198952571918222540983835251166196570892986926767978151307909104761683564779470142878111599565477120088681730680806095391451997832551976148225894469846176025229754964749585170331040633779585509714618730322608148096690602640774710544187666625548471612204984986280584309552476589533533342385447970752422463200312873481167823518535165870032421035105412563018945643540355402686851078430159914622883735016545975147694084590762881406265374238221735716600911981917841033465753034795409585501548735107017823241304349963342981953686872067045802631930463519983037050995169155923073115707649454040066732777724362621504736222455186658724290116)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [622643549020062994733895000306746155737011297219514665,5395006955435207849736081480739182887866291653211505824065,5517624558367349299205259588842753221166641501192870695355,51427535061798143639417816449874071795752295812338012536443377,51427535022868124525834555417682518906688665017762937389191670,75530624814767709076708308916449449414137461655172156507558399]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 4096 (Replay.Compact.unpack 512 4096 1163733104753352032304384352142328785262568701934627677587476364884471359865250453256164576740792900092222427600309846124901656215818752936420585217788624552302456114331918607974286785252697046788278218572422293068161865991824777062458547669256163291668910926025533995190766194726156134781288331828044094094845650727966253553045937195796470045715009619464089628605445693887331310473977252849996641812786562118732290055791400370896467974613736005400878381959907152567006954930997195330127224890408727726861011679466818085084836888730971432913961280989868709760943577419151006033190033167917053127794055180884747837071881697364950085356639938140347605199836269309038396414888395167827574660543340790169107776375467694971066348889979064289009233993216874710524472748723889164175438416716606082352823655824466112114326150239701317959824165363052593335245700398540008342842952531856922038009820779444419591019226127204028498386580675795511579284969592978707937145979393514816726415328475848725890941715718347141016291017396097346742406515809267415455112080896241272570156717248708580249239724055289488675939427890177683326531770300116341441502544936054750691589231778300491886705332480803834991227439981906530522544908262580944194405784416372600442979074363267302014580761961255439512824429276416101195387779673730300049391498120428197623036347403517755410772041429070593630777803687691352358922699280254156269919052699691847084983845828035709644896301909597600410086949958203307109993309319846796378497555087726532233939259479905600774548389511607303716869793712157138416960172159273544753345523144768565847487246806016642491872997321165698290291245376568163670189013967498861128926579811756857535117449570917909079749258755325001197250204747247478311792408853203485887039279595299841989619210689256719660887185447782743015635281838481114854604706453977023309174809996336586944860838243179334810454492317323445405118469562637206040339701718034932446286922291869600788337129813520463755605524978910064413721509754507524287746867751130947344999875015068845124100894367390081430603612767915652064835586621336379277039346136066299061519832817894726801671994172291727232410376253636993918952895245373530767451324203298554196657036985222690316809776367235400192732169964019774890985369991460277873745019898537051694561157969555509151034559400332418278325323258758084338417513382440946935268214792057830959054391674636859057830176659822320802562814520083121490871783779991416745780358323741317767521169712295622250338048605925595173034182086298419114530567973420904292451779707398766248680155824255130057357542081286368758711074583075514250031160847635521707291624841244823209434284324680712668677141558248986205238821616474040921233508691063449709983316959323945388866538173)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8053985875,99063206503,248517814948476,196745946488409780946114550988865278609,24016839170949787609591473674392211,3248596463598037279505538880148,186112122918407875151912272375232860824,494832045822618,424454711448220,354083819524766,249909873706064255676317527140141372067,143573500559837716977829315667215291045,3733752895034952956850416653010,76004553119631443325742635929347590016464427684699,4125668937897808732,30587131546662030872233775379518314,342302112509410294174446038725302432932347091006463712672828625819,376862328160008918586861092561393532467458259515517762171996214179,2786609017872807177726495960740176035086172617449070470090871351542512175475332025,342303518948045844007628875871472255135591529030099277827910407120,233961734519123015394007113329697362903,18743085894108236694206679940862945,128622448200094823819594614316656045168719559660527,28558900526093217473228474466440177,3169340499331282296841853473778,88065822452794196688349137068057501641682056385530,530027155592188,2139420334092718058665539474431]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 4608 (Replay.Compact.unpack 512 4608 125130792658669593528249825770809842806907879357243261600547892653890112160604112671057230138779646851849993790387997460504084237489650424746121842838930102150173412691132372065866300334093572486105320472604328822343689374821839842782743780740826642079923040267774624011282304455743077826638625412470731253976394063710729979510837812507370127654099958817393957062858276894014996885544041056166406599666510409712418869111661634428440098212061432572006114849954627776831531259439804480755674339222736576683798549607290205208118093541475587440626854122269176330222513773034154450630739796508125036965149174189243493582526408288634385083072437387588622922478712607357861844851766403580462272625718906788916523545651903579883695366765402983506652139334165701659007351248168768731620655692101380102775645722203092854066739374626182081906616496835879383763141744400140241339652192135035441543060521289321519497333569461127069221161241319312160536959370314627793122671562655754139770619153920393780053558620599139510296837476167124902882128568040708175499737152947065105153965011993443718097606406661246327148803479620923423183601459729667111395459229182657635859858678226624339152252244159040952515845818849264199343777081686069603424860963050758736842140709033426668091254245437190324065114281672454985319608222468936389905855133870017293140524909061589594278648356108280220641856693422167765685272889445753361870150226557890923266863352142067423481609125547820548692721288470593014100157068080303819549168171030518218341675702114751550010913137304351206478480004845652056492974078200688278779425152830062340530798650295007245501385657218996223177347889052751351036869592605778452949754485532521751409754542349929943173383746006828571139237928421268513035238611536271563284860904555271322025389332846253304376163206176597276517137055700566466603820934943688540479994640371710303967814290034648194420311755886201524154725642112472713392804986884867230953649640034035240455766853796610124499938347354929207532885569234840314225824305811174103784519633044773282979211625127466314930873559459914974121232756655907285923423759206112461385348619701512405831010494590864326812270010944028902884015925824606946054164295455000867625967190622923899411961339470863329080548576091991838161325323962867507981010140504357150491165085257013414657208852787826593441068293686269925319976765399268346381289095232122682355264123043984630020682774567320234550593790335335984353903784594754432702475831038823544475477983957169977955695132278638281049148764267527401025250684736827842873906977484699440923925780850927997280357830174823930265132599379113427934776774489290392164770576287593492622268165701212032670742511103398501914911766707286684215362284214901038501357289387286368378411301794498282256971316961328156307217064406150458896300986379532461320538511388248)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3837508939080209462,1263281688152916522071292648338833783166015,342298898240978970661944478834759585287508937428035242115662615696,442049044452505,3179184781248341435960600040758,160190716231297646677014505163199124806,277819036911212559616131060556261233995,41784533452734932971703667767682369266324122242536933226190227,34075705998490118185152702600713621,26611551488218172762825363558765977,696976719776339251570046730875461618570652,20690494342226900923871925837796767,309520579431856255230449056,4594166460014073249,3496097430124663024038861870500,547621491217840,579259388122024001359496007786782386874336133334335566125858035126,2525676970491594641732683896285,694488046507975516398374820796121846507194040596043255,26123201962253715543547,26947221889943088269322613399334300595372415021378792043782914243027801599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 5120 (Replay.Compact.unpack 512 5120 305871666650221730569408509416572415097021742846325864760587584108359110385236705208922145111137394105937895343769966139721655849923700400280325360739748606544927956303575008141367395825492829104831069593367621958066675218850628582955302843456151699110160467079525105492823992079041777940547742992534045921858248897805634968219576367749185227969369511958165001865407542571139924372105359099813024838579305525386282099720306890292805074931673428410196614863780726993507007248760360726225380554270275245657251822752268810346527363714434734890968030246408547482033748677463663254834067003520815318414274729656561971023237665776633838733845849287040434545998614668879402821306634686292916017891021918763495815635598624211987729303647504491282215819164160069446291439339478255297940664338887149000435467947960966427753345509432082756531839424405312916745056637966247639059561499545407936448279950076773175120555102355197443611524373274010751326619667810723862302802188427471572687264763412794295194418904799629447778316271651421585818038243007406008069716554305412145035588852461767874128391561634653536411769951533088175188939696248505786894892883781897083340210722903479140021480682020978282323433050591513518048298586111761622919353597949373567601775191823652410064312937743539979802497364027502408730595388236438719310588760351554535411330006433704228060558049062883374495477773760647529053772338208809921827376009372460339986515041842969588722376298814526848125735288794968367952988091122523556389600652396373586362942574750583512311636784815031956977807279283011128928356988120202963056260226946277304366905600178328394712497135141257376058410449413875875967902970057441544685019663573195176196958238643224713576449799446051646492301499898244363447213594055496386743765709417784489232914121201089553127450967992914641977180078646868602208241578970806078089835639039989693141455720609802995742199784711431910705863656079354902141057420670607711475548959524980214024647116998199217508088821551742659632288326288937258021904944109371043576092038564631191479740515562985653406169231524291588577306629676542115270332757956278790721387413084512158974989414266841909042188257981549479551105601318902841161179288404192406081907436463498280907340748825893531638352714986627623057886332741833357496430699339667730074040446242244953398975459055723960208355643814753831056879495224650522405039810026784353248115883362762795855094696108747742285157294433856289524786318465243083954028369303090281076465205411393109275932152586980070036211134888074942301710652611245189124988559972798756016886980953413320841535659737704447002282712266910016641946139955306841067517355636950846968035734187775273053399929374414484611250075318019480877443194015854555306089744575323657422980510671152971497680800044158440786416786414726164267945820)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [101212263973,76004553119627454748824118637997679952875856598586,696973397598874832533676277728827463964240,2804073079668861137687679074079713483285463661855345089794483249485398,33826936412,283706482792030,618751497497732948929199945424401862635608204300402946739232052836,5100719910508488722256167801684192959866595025574332470886,114632463975,342294077108015275596640381294222923797636115594913186366888351336,2109692845236825192478326036073,280497946928785083053905523,112486553204,16876708014143367868413307343115901,696978715322154366016855110338806276167295,22970966668648716706894604481568664011062160578522759684696111555849492101,565215825008303,22717497170307748672655709215921848,565213677000410,4486124051033102043,2535592582277683103676412499679,2297839181240535270196684297960,5100719913066116587585247908540641417120090309972214421233,1393956765706010202053134664040148512577416,170160738001220739567336997366859569048,1393956765706020105572562944856684180477856,3356895158902650657169350885024095069434323317317180723976522017544150,3179184781248305380775302010839,1719489027877525110534825545060982889679445164965579665317372748638986496200939500,2804150419387857414626118606873073878710489465651419052127602222569459,18824344269817363903662836186650615,6081636801878048738522044487340244016002144309705857734655]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 5632 (Replay.Compact.unpack 512 5632 10298039404238208311940131302237228519773296131171620740322487557941194600440185698954698648087928126688680056309195767392522113136358488843949654522354555902552284833261086814010777240557610997352434510603167802372013723287904779368526707862620108695545590012781816316362564166707107779215440057212715558915372581313009565786928757417234080406786068420986024242798580108791783891390336354602502198591653174909184006670486436330970417377419084416844228727503743127077171408656749689602737949028168712576284863280190148755478980455579985600884050243788196606376977397407678559684511906505298387632949863542969727485509832421848445656418701976207881306130301030887473598107881855994641528977589523807391137602844533322448152561172179572363825752437676468232304509545478765827607364140110074323560826799724569065516094397631056505141350744586527958846256170375457057804412655499130396308609201829691650633915159695694469788438076911919466884276269469983210640249867700608044001395968367286847365401966493625869398157951308385483113580072542774415213796340281553276723374097091485256183336616164079948397630991685072124228422307315857540281143037727176931201636503991191503601960087339522813288583914175190612071285074136587771675756829002661762739534946882311172406404377399653841373195874049371127051746500866412340778501446345935616893962937702061247522013229100002453406965593114125936407586379373618344869583829494278447674459173582858068591435011224715556391162134175142674625422740051381347170295629865733746097675177257215551423436708496375101373400572985787359913863235590004704621734787065638194708759374728388925961872703971886060558670281963492431183421342459819315511634078950418820241981501920204235704518198266553842618037071458924427652879129216394210548487193526755524820660585050465398465018992705767891964505414213268963996903712008353722813991194371251358852004984136504228264001571279455796633835076158469421753253436935133214285053490939917015800176547104224815468493537814598596055772788968279626231424785500087704145703962986400955589397957171759653337968139606925529218750201538664345343525099148229013118569460102187842484082477136105685550455225521313935630385312571056073281502715812201897022471773196090761278661427068802893941920775622777533632252755269599451556690935276858338536074896673336603714926735308018629651022124348848149531598359874023081173213722179381121033737482672317599418236470019757262891110450677696592687807100067333535182104356369502679671025894885750103396907058773816705955734503322947392158979184891160796763529371196113222461112686372109174837980739434427508855802213539917955139798925240779618343582199779049459144284159028511986006396647788778168150093848123394168124367217018406335671588219765367288963282161473021607352564866596981372554984080990169354643159925651360958369913883582330589655697594546405218842778945518621625326449468658606411581)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6866202652378338073554697941259100847685648808368471808025,622629299156031672760225143567673358423405642289256477,3711414719738320978,110875613398,2804073079668861128705654315979435719170111698356324311283634536618296,14630813384367945331065760267332160894932359482,5100719907584414984589614583027674672620963268039599724922,2337449635720280714297320282491,2783014944863780905727889250686,2804150419387857414623195291529551380160448472596572812103709274315144,30587131546662030872233775379519905,3127732321222755597454684419600109257892681397238740173143548730022332,4149729763782893259393950816724,658861772178824909495249656088495900596696,4594432680980686587216632104845011938149931484,115392955321331372906027622067383289110835478876850829481593885200030136084726117556296191]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 6144 (Replay.Compact.unpack 512 6144 527946006129700938887229206031219764848744599855366909375855700593871365271056995901334715855426770507764367032042326247120314327847514013386771587015771925034065012699236404338129475554320474028871598379865870202626759633358827250668407638737222886175985210574140161091950646578499440279119127523788854658504581742595019121136081570577832751235332109520173381549101761241501841255648635426179308953321658342326229527883731411909800479756672689880376433602191000654262693655117746921977336429986885791875194171099076103608535394638057731521956986987919593212496080287422016318512319112119724460350260051811430000832842218355793231485504250933595344152134642754148316993382064605799494494098501007815208444730639938845965602417041117374705297302048900875709785409340722711485595739067546253553773608894345494860728473974766051494427958636292619985167027178147229009104511507807526440942936580152139985796432777751776985120976591421457090313543128220354461509183941241195279209388184220556775424345275696735037078849341374514277953316634199236654550968191821332235817603015629267130687127486411074422903398791440675307074826483716846345226336408959058312149245507602783429279974498063361120691755100069374763570018665831524263285704942286901367919509293332286279316615671545575476799307472631204948308062341031095095264967481537088847078644722583705296502983900730854261395698640684212983546435111592708563416123892925451666892211559463012002013548319637679000838372506124970599158293180646089177406394991505322171028156992740925157310697471942708816583460942810814857896670804451733966646535363426586374134435729190958578828073700498137281000209919179430102344875329642420620312338320212110445456309268040500570932249016986495112238136841615372466918304363100488539217226470374053553495760032918699688866235812905017438094047262906985398251520689093200856627447495587646129616030896303954485560281026650138266613815267289065627057209468271169010763017544785010264505831214640051673859683819146593597973275728171415319003766256582928680820444859695665251818279499161150575093965227787318017053801941548414497693459938607945044882866830736446281281127922034836202591591089391765649514834978882296864701464635082610289388564464636927342396609311838128168443422603731727931491783963500970719330902120816825522685320805806835629905687432759877740975095320488085846302374221353961005319347568986855340782596909766923258094017979371811243836354591502178410066326348190564602261666584336441232418301025073358371050130831262498169849255917406691490228061492314229365896115414920763720738059565694849492471318502974647281328332329742396168714392663795175160910443609144826454655726540751158383977581729683027784576849907014520123058503824673816298773967438322725657069752441009502547300287452396954577789675869968472451417923534)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2466267943620287406338622364176,696978715159984245052528731719724606954012,94768241256,170161711646017027847273827610815404654,1617090935659045480391118368057187962722932,2466267943620323435135641328258,16772076944666261461349228197623120795511298709,46773628239744316123467512196318217719896565095068,380174944793026492055551351446913478213729985719704323,99062422344,24015403004543193513252691892214663,266110000995267,622646472023337652551154687231944818414918031752043510,3169340499331282292443806964727,2505882024877419557539181763577,28558900489820572637988403662199806,2297893584083225809997921524735]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 6656 (Replay.Compact.unpack 512 6656 65501272018698934941438510275818773776522346374370483170653518030005405056974008770657727503761190380966207707666913926566764526549556972458617037454342669632079979178317333720712172962824803556252351057307682245861979845150539517846392630657292319021903893488063828872531693605019962418075907241657302399486737303945161722369631683211563124310049050559183761861746911924180502170241099143752970893092662450522296334705251447123483088699899728092971655003406782874355759162198228278438352996536188890143793190415903361640042691810535282866268085685611865119533835084397985203230718714239444093743588163539141935448156876056027327454069217155861439147926209018573598383018257849153556972263968477625168678185422895224482025566548137843849598647369586736300068013689671111583412167853185988040513560869828899418304131891023111590696393995465949374927895296448961506827963898973062790590126607703356110394184507364910025005770883461633034977407241296271815640662494641354365485072712147820582982320976466384665907575950869093048383209021257158904685125030309972413902371502225996317140748759146738216318504435022852719629786346024259671235567152569178198516577232741497386310995431506622542090973671609399299309563034292960074397366211914350898877812591166225366254640528894350421543816311098315256124655463034013837853331570321499699576718328680890484648327475673134098042784032358879759681688688729045451497121739762025817691361934240044324796598447727562229780718834478713768360143301472901760769403562927383274573592113564678795238364397946231258668173073748719102597545070940530979002361110217906733783274888295097888610310533962008491174974133713428926432580919897130215496699492080050333387473243391739866777264524971192371640294115208016966802640141649821068470560115291984602913281516620242963092678257567617343339509450942552665825444588651113461601987388408850280330075734327363871762929427353281284601130310622332911515580658398734918201425136865732075391513773630173333536742622408942235907093335288628284228160989232518923418634784724952104430478212178161398478914233843327217819309608355307253937958898446163619945437615458969778619881877070162046825364603866587234596609928622937669539381052327282242789881912084325001715472307465493461918610157299251395042918931545118334666047651912884941073137686427106642276890448035202293142675959984532553685894696704573096625195574881871490161986456358654967348304368096960843333097812729930350506215748463836643284436613990802840550691402186264869652679978378677000375764871668488658678225122724459439100990444724740357114754534174015879636357894096471594977808207185557647073399660098603644492737379560185432687875441055370571383931547467019787441272275259394808261256049439686493385227993675049759802007106531885960579947427429811810313948813109524730852783257220073594254653766377472)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2297893585411391383305009241088,460784869345135054127976779739460910331518526118599037813709347851,37192617650332770901004,230706169012130065480155400948387448991285786516800356176284124553454232542251,14086054124516857065306748140526933690071429299827920868798618634273578268898573425725,2525689065063191726574500355162,1889944936547248112473932194394740232188139185490497411964111975134546578727246944,3249052083033131074228424242188423442161867160579822245587806121630834,218040415400309852795160372707465653184111517878063290928650184522088162008258,30506001937267399984111795287366852,2047288275152290936934827247807475608198346,2535607094701117628935935270092,5634971147511591732359906399856695671306687229788038608296679131323603,170161711170597269760678802924650306774,126832057758702066194394829062052587017218503950375627708877308104768302515741117892533474,15482428925622810396858057851448050625734293050394603472183643130619010230575742328049,5082292240835003616569232590572793242497125769125956872434055121214716,3424309839933289154320600742128477751459119284559827460357261418044671,28051946205438075773199730404938316249648975055585863621398976513821646154,20771713123204816499763884225502545,26616234649385213395940079811609594890504287255776809822887099109617180025,75732472969242750143975232402032908985943941406401972603723147,2387025272962791672112422886798,15482428922006738101430585036923676265271953302160822261703740945147149144731832032681,2804073079668861137687679029570795177609126411860816442565852110527932,25401352052701558626982191655903573728271921607159419215453226309089762767,1536039523675841784283180032432901851832114663072707372123318466621403119986497970725894495743]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 7168 (Replay.Compact.unpack 512 7168 3224277301167851274658685938376343109363622980339487431937673073090839762317604714079209986889946998790129894994408642965685116127386439769243721778494290092882844147788297567689424906668737281868564306902446149335703467260945391090391892400341612691850439286632009805724839119288964502257415409540837222050356355814491770781141153664720755248526549715953235002911120426511155150235961201530492061936076701516895004023002930954397217070863510037911720129685202160816753861396708565052792595862667641479943584819314922068730852752981170802325015541401686211665442292604516352094277592858522171374307551203796834437987269524439539087743115558449434827070580937843573515004410860972162330775071717303862992603532552840645439490731024591566571495844385539082248732451954038068902045734972645389250414622550911629799056518587788750879982214560953771294027709394614098685820707426935164236900906246956446396068419383536117371665881902269141496403895640486695066594129809497974185041201428223922497420746988164827798253819741877603571156282296767568040429006424834247404834678271312192022784011500993786087789488891096895431117419471596743522374021660036841215602055625061772825097100172632253005978388043062974577122842965825892326486974487203529096013519228108535535874073304474781668409400463089902893328044996212848169929727571295380065476371655518885184423356271308425759224926617330967900147232984923044910934848586819419409077112277367241203238502241522974608701217272981996389870282081356086588835224757066292232105695285306588127720383622621483323371823941019551281247661305086012442103373861492911938709433732469597742694828549122441292726305580992626535048943849055879364882367313930680347946225238845508980900586501519340141359517757588020601143730531993715019576301818174887332273457818270706901156521099203040140607251349893812571592169364507742761147342231588966595213390798584129013547031659206417577713388122991749290565058918260345333754111758163687071261796204278951273317481285082058578187986501057746673717013620448634303754333171068425381027747131714813736233143697411852166539495544549620266779008415483011828742413288306254129861441454963427368285226816325643973012107670306522277414229991979027741142998527330204618659924199813957689349199873376709863921522467331253253996902709744000898060623668526175113004495689783838423111749177966762389493708009658658220857042999848521856467240709862025766494209814102033641631483238115802486494855192116710233993741977082510862468582786915794663437983053342156891609471125063482611305786266910173393120665593176703085961024050650835063088456965862528882359295284350157518755342557888432142683312230069553463885796995626739582446514694717107704729217138230918505783180288981676633061348269629136110441917172188590481006659944)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3909566503320165901,2773168248785530313968424590896,954818102221282865,283706483842623,530027152416395,3654524732520688619256872705676,696973397761173752457038062261225203703437,251486236015199413615337132,2535609509748491433627986894509,486034878963432,20771713103859641824353062654844653,251486236015199413615337198,49820719578248384168787692884112722180735715281284225843863439,580906702029583107993651967616685420760564886329918173454920851398,15421772402122514286774773708684006862110588570798588589458753223033947097056118317055]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 7680 (Replay.Compact.unpack 512 7680 5215045459907017225598939838410376448053771850324851331932668343551044861825928056438696754545056855617310244061216696411816386399532283307206155326146182660458948750831106160364953062498092009532704554294805232485856321452558646148274771136206438125696146073249907311452419793639172385654181849581581564754182581137091640378716899636689116791758873052925308643554297277410843437846198951619368441226178006646335563645484256135709734844079883957790846623338300273909458923220643749542668668072975127992975715583083792656661780480018308863292762891241306799838166409755281117250778897880316658976452775898471954485308308968023029657943891832153444609963584985968939584908899373831630567988403378358141700509890363867150702538507432339905803569590897432988215479548378130899627348319487833104766435297132956357075714555013025730265208620113791966552063007860895404268713495459735387398307228944115025162317095567476661742153777548734983608038907988282736687208853006128819756627760135334989273325336395823616961948015386106276852802725258111802949261620270834551414397513676893290158814995619322513622945507449435323653967705421357221410038900157787411483471173062958159246648796149387884541757664515983166284654685205476005122916216992494114358121216475760695680580476907517307181781679568146848006625027654084866249142885538969659742125756578869506735602573143981407365296321380398088462451256122230143810389808041165358676140052636240765622966028389121504290080570460249115926804891624199369066288058130318351011996349866753434154692036742411334053684419682956111304686120878238307703190553486961580607338180333326173522565422939682469241953695456871315394808930622867326811644474615914467826008704281402958251426591384944021376766111810846290353331816388021206405809637461089645360606251092410189606330572996548552524874814655094238571816932115672714045882549965269118171539669398633657948699887992060772573985459038481129676250142971484283586193155690947549145226180041189008497856047954497837836436208926909736115081514024414375973307988177408183042187813074383530819836150235552713928869865995719306372983716424932495695977959061633176786937375076468756898776615473063376948714136091659642225996023459608449698984073664420607191423156661353337754024278128421131027079882319292598219794420909095585943841520772790051371569419826129185363815059603262588973278238735046791675814414635426334154875817059104783916233903179219321070838756101719499553846515436668365779336704446478768315067734252654297211631069986942859225759712208344033464335303142944517493024608761362933283752060397476513610819463092562080889417281424704115008002500008859420755345944323299544962748649982086731000244450664769730735612171473627508174186264028814398897800291186233944296909857584775960628542404217243512857397072782137827087031256790717582996603695984112263574710989312017199913)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2047282956942233585055480364671470707417101,170161711646017027847850532467586408465,1916656392803689779385352085369705667502099,16876876382451191417433102142185519,37487801639291704025208,170161711646017027847850532463291179148,20690415105598511667272545531633837,380156752974449216979964626361551007931046874149380773208062697745,1393966071437874882986829213509771582251374,2804125736819497596533659405501032679672574823099699378050046401716595,3134800020773249397,6081564935455002978075225480500791592304670884836826947965,3249052081225154063098927000028160208492009744522118076605893095727566,169496773040435596270278947564907930068,2804125736819497617488670015404994560581339393766105321616132509278710,394962879075179901973231734124274237937769443714275114823434117631]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 8192 (Replay.Compact.unpack 512 8192 17140943916217725915961362327990594993434892520630626044703043869044645095921650378361215764337248233667966555183301252708408840024744416950943264508949941146651670106393662944716310089923172279126857533377687644335437267538294648995872828546088041627194843697569149324169736454202838565550832062317464490902323060403137820603427243844632519215047856935904988286851672210790859458894798802296865422200975448753602954356095220541952677159701198980995582504281942575927439182708151176326671495750738162715144720807558520266377977516438197690062929961999020628299615763537162897951277414918273470797646686856437645017898479964370788338349366254659917220216955304871983952089787068197682308668132530665548301862537657051798126753873995777472004972050965943671220526488424826037553056463923203584974273982069112870102538362871499760568996334636382275860986294760771830276048790721426971267882612014617540038197749618219426091845164782803850510088621739223824251085420094802036187447499272128562654770929073844959926461416010022119301853067313855922910799380231558614313161263710784284857341159740963772571923890535616790506654798822177486895971885601983946701678741464752705978268614680788846082566080443714833358863577503213625385628554820291022501106671108160103246237502375834487363356465145411440885895376781995646954755354009474672945320996490886757657791065139806556999155944215090584483078459440113226414809585897260060820426670464851316876487246399490427956982456834744172704735943536032748505745262166226957782724538336325674923659470165786422117353574623059884299723363605850094507660704859913375797165835715111586354446356821958630937017511128158238229379860284858946498473033507317624949785819785159681626801575760711155604379023433393363499286580298286315103388387486558541914177073021224141031694971456757445596900674228567880482343836448446159391781759702278167184851561757029768248538103846067384930846667283152538361879345149963332491475690209773592889761911071738603280195571081462437417837708133202144898166721566716303269490564997931990343658743397821697991171430809945256489149390986953864483637135765411110604335623396936804284689864914464525584910203024365184927227161340882739635121035198434913973358637830838458073279024110873434297748050541672429469375376708766892167137498106220862003230678423155127123610841031704066679361067138292786404906889285126079554607851574340286520915206836111223130524356459455399870180612002876297169365884220413015059657847592598653376704097821831644346668655613279797037623568250945336099377168776546363469045516460588912232922910348522433388470739594865853320970404186767118055448043714621645432523671647822244392938861707999012065021741219637132629810209161902875028361332655097172723420445244661121211794539277755981818434174470787243188029)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2535592585820268684139981971975,5493086647762501656465620222075072865795075061918323712781,2804138900855956166181996645183704435324290338570696792284217846539052,3644646608061449813139232662318,59662675472333699834103113128757294655837451368999815729128245,5100672008329529990672235986435396820464701675444185080816,6228684507378128308477626795107221273932069840566452757493,170161873984522018690178731681258677239,5909925434878023425939090613459956963739372103152263504889,5100651056242057214848000618409634999831331887995248976891,342302111920893086692138262351526420327672159436966024058113369085,18912240737610913513989266421650081368714257407]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 8704 (Replay.Compact.unpack 512 8704 1829756895226656530683099642697186388129604755339408769205858876005752063031166292603988761147278013718383195606100211044402693666741312931796336871503219796566741403679493812966585606385356660378431970215493558605509785040219369020135180783301247578814715838750210085663000107953638201007688612880257452826875412118202590864374978947395139259602557156511685901158563922819240705814352268030242613856901503734670386624363947840044906011685123979616271405432431215135351717093604870115502592546759233695950661774619666904481029806586444493461095307081887162923470727390631585336983009013943920838300134164735331746623367111393206993430157042315334491843069862073943973259658971487543042503929777555979096611221949198100718415957840303746021098210687813603109955984543786280487289786423813197680703676158710208077145519517571646825247348174393174908894099330634521205665606821832777501421369416201634798096809199004209436166374729542591701913569612308244912591565012348038667853263296191301767899886220849017709392082336049357604056056265206582749673202184816032772727731482246430057831698368016466856621273345323659241550708023641222377128924881549346974590924554376697412149573289681789336890875234226923374966027417707117976333497758431569978794447978050055928438783723664119772109339501255639625620448665168803112555384804184918527776120452331935105763029654325720162378622454856880975288354086174357245024094579808421347127385854249614175211338829517092969648309288523594713438382675250814750349310462952224720149812228031304281509127727377057100771724495937191583990607023383443907515499914037694308840644564368625138178693352456949456790614246250205972744414394851196499996437728449666929983235338873860079279058756440081990103008055556297936419688957533831062459106267225013051649157293240520337111289993252379650188732075450302739356201075484066373266237477161973146564133496547377867258765879809486149196205608229671722873147455415580017393142698041805942873369223566846545561032316695189235131505917812172203380976208978304459282909713026680263587942295692481162542460458907375386781243981123070312533489356010177833857137340768209283730037988428923528611344684794704885092581232324707455616190170897357442247504739304796440612605303095252856258143831576737269159656798472622051620681847669680447690052661531450426109162828065561839586502093211925141790093417649851479991887290429547895895041024871847850366751991273940706751939084545943216177106325547305184778532311110128829929437362541889286906142638653571938917456162106109502092572806989569912757372152400095812746454542208784338304111843230174004434207511892284908967576841747171015745360239917583345577687982433982565523711694498673473282636666086258174442559913304977233700710001483780766789407704364689958599863352564711781175832856338548793051838514245755521554630534661572408)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [76004865357295452090084552048781452097744319816887,342302112509386347104163110498681106583018307356280326816341959898,1808419164093064835955428140476551012471982737565845924487964781296924867871122668,46606868009659057471925502433713067475190719264642016068510973,3333000191993914668,27303937715768569570605,28272802091831004077582394390348391802116413211845549045715565973793416506,51025800511799357604335495785687551759605764287195597775316336,418004763863568803479922963364704243839471123959153061938526954906,27941450867317986987764331387223926551788727081670099968305044689663567277,342294077108033237451763303336268431490823475659608224026706847153,51428246172661855366733905253035882527964161809103037093127607,381803462735243733696515144694370234069933145956202822103923434955,421290951796288491176038659004400725665669239008902313866363676109,1043088754071366489044604985909150485419875459951743240650230225969292345995067518815754790381,114894296448183325980349707544004851160461769920114451210272304223524391661620122196649469,28272963866320748447683858488415545840723141276276341152363189195323483647]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 9216 (Replay.Compact.unpack 512 9216 630568421762253008207083737774710913838505023517169368239557910754943909238676190456406954455642928337647944685269765976406653326175402398513823656308433306820773953462139536477823183686265670596531481533429234709614435595777480265901463809759598052387631507826976366804260332554205651987676321781359419515959251819280752387444473175700002055569747470676318422513428782945075212031820626601208710456505575207322501100339211307120964309720604444054391305816339243686744469710310390629667181091689106462968534773335492362810299315310706014424409326420919414449490791823608764448175665787039675783969233535303797961444641097451785773857123164094603447739206845965593119658785424031813176512145671665840382234815215527773140523272704488456436922152801673362445550292709608318399135349757010597452060759803422407830207681561196054764010653081751396239227332689730913691618714399082601509670435423008873775117078634952312528447727652874364085661929231843176576313617227027405621132822339155544269699960712680179379902085406392545952897192875652480847353720420308566885363364054766888783710084806779910062255429184623523666643159641375911042111514608905904651270819893271993335223710555820486842526781523752381087594091103555519722451155618695126231089435858169323517924688405724395833680982130717730159240389370607128267535957062458152879571816058563773225708092236153099075152639367296903240883430173504896089489019728907104705998138422356032568297455513673565748213134206195533919174078426132285388637409636756382634293222436012617934285717812599837394775461518001698888456386593328902068486832421655665586952926176550367061341884321614459659783896927576147394028148735415154975565380438460678959468577534183946049117767883881854276062276599228173918192080753830649722568261066140412000697507976090121947749348510882781360963193121360354232094681626522862509536037248426697290582573338527097692622773222536087241887003511368776796119731252408686284151319148030835133833722705697072372293778752259158492056837973025028470999031794367153166627405973249391906596201403566938072117838174690800784293184657162721774762482943681378164987607199283076949480571056504630972987222043594529010290072429720517573452210057526413656899043532697775378934926726560859608730448608488326171953025755415789621561382092268753772466279265977172797938889515848545114911740221072828658470905729809535392510954234941525227272521882452306228758200673541729484261789863593207678921222024789884054046860682014243020896855079581074986054917811925488565897971519243476266842614298452384499661251261113590644276355858093321536262818107411620896017690829082208317589524714748330556201751060931496214395846843022428894615476018554272942126248621901257797977349737673148181970693340743047314744006281276600359578817592032182571250586654806712726330540)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3990481879157993441508609191787932892034795801549574732674401671849604,3451291176753270902054718460811161892232747781935401543165931967227555,691534196234405449736598684601777079461597,4125739315231925994,658865095167912538518579325735103904360181,46606500210751174903981062564200526380420213986592457096439615,76005935793064981559995345763258539219096606877617,46606818984790547901360045159976559095369682017871362475173813,963764743529682966957019370261335247955914,6228756371974296766338565137026677386168503826575618484182,6228756366126862969322247504330879769333922252815505565666,229801543247548854887774377457200700546457265254089132475978566456842622609394,28052107983223450945969280226270488883235070245286661634418998584948303871]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 9728 (Replay.Compact.unpack 512 9728 28943778347492613439470557320445702485290735203978094420134006274291467958385306813113196794822397663752357363403641651389052256378108557911390904899889860184236193388926034622737885521409765366889489484852476124119346856037358615248133755661688141364138683470766127761497000252121237519637816056767282865934117547115074038568418619835843685418783774646688178881907784120557916770835066611431040938294922398719508043303624059938589516874304615248596083411901046230333017863163506745644041514685551144653568796804664849149063807357770411932654750804414926053323482695677021897114524111870101634475479530004024906306597585249673642887608856191157669102864964843659502682421138383922764610678780055331565004754994866492356565945566091252835875034103228105818887294795910320725894803348720815560277640402103184543024875863933075824567520607734507822319823984421179189576503854016949131782487991084599061529481824058778596719983589830018395257056942147523533496649720585802222289315885829042944559809450171887207426970704812346761276071616935301524116102455145175239641175749254587597904899132938695322030024185720647955845299889912388938497035360297730599375106856717608295159717543654757977630099399228778841772184205530456404832565789228712028386459709393410198490546141751266204796365101267626146091700066886136741472130622405721546641512374771438172298871574403131901679706835985296157645836958830295932225715302289959970888554991288214087543249787628711699782183701294758774619103184496245392572819556615984967069879589740388601453398854189359328227894425308195169782345538543716856829321387776041710413123228425708267545220702880414761127455872624716276749760349284689169900610970426134870217233057633193399644523318101380338465609186584373797816821764769087350022349868604526141178510117887635116137172849244213382428584717012256949935649631642353506166868062712901639121187814051294741994081943046895151956711672526770207668538643195473985423838285739870663083273813464755085224423643929334244729017600081677663956652103411022726503279715839549820614215912838255268924990539360370429828635208517391310236405526890486528255919299294366385425044082335902096411872227967103521675974323312309115618727598521308954924623673387360294818962458857472890118297968039884814290981767007072972450164051443427653678837893465683660746382933254850006415251647333321847386248554263530050634195095612986002639291206679354456565074692647332693965675033816980329710489876821587400900766489212681790886052455104772276591181455544095868266550745415159594862031489707046749380377061738078012214864452217931029869953461597310329118322893047568126872967218821480060033206782404656011945411134472345928080215106282659552565421626316829130873587649975152926311870166529767314876979585722702355609387614794721330635453480018489469032383678698502108583617291015513758631213017313)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [92814631870063071079218779625465243440276213868637,92449256460730345349667858417286172685362230732894,76004553119629449483719214144672435969659536418911,538824324360306,3169350170737839209475057133685,111950080118,1110766726364027120120917384402037696899195,5068812277144160030861954987161381474559692426931613952422066461616257,487111134089145698077050439055256049844035740567740498071423035529,4159633288820119315592426563723,3855294611787327629,262368338954887573084809359,76005935793064981559995345763258539219096606877842,3451215477115097168152437938788355939403827857326784773311772240390300,76004553119627454749022191462577918067666204240040,3990481879158361360166458859796381477958489311434415871914090831292585,5909925434878023425939091343696051516211443200573221120172,421299187721435526549852962075254654564310179356431872598017845425,421299187721579211161394457912677018992244417992532810822605613245,11106778429754096325513468771355174793241700545,28272909892114513643580491383343307847412672853532739330595903446301550832,421290951379320982301355714040057728205013951053294305226732611839,696978715159895107317986941996957943736578,22970966668648716706894604480587289651568514818859074412799673712567920905,22970966668648716706885622822542790423748033068536732288413440063721187597,4159633284097176301593143814414,34156845574283226997111639619905811,123348791400418170787242594392991665137395787650828887614617266791458201406466829364504903,342303719815229535901984309616085757002576357434350641247944976721,28272909892117929171661041557885425863631176312013362157123485711158487409,3837403373076359538,28272909892114714510836023757127750592674215498858054605970126295405963674,2804152072928012266331072285998164171284671774863267033081775401478561,41784901296563898540701050208630128839776543027216962789058981,1137466271385460095022588703759600275653742842164947369,696981374021673534230876504007943766419885,2804138905676892955477669576630870544451814543270243562106389101029827,342302112509386347103895458000155773225196555425058795211939129805,3451215477115097216042923590847384759215994081582503962256969098865112,1897325773524272508257920429450254526509083156121898393492281563539415832283326954,7672153329667906858422389032936124085341006320,2804073079668861137687679074172281586986306112022120210273181337135606,22970966668647310439937464417590052017938161596689109760944736711311895033,154869991174968000814113036926194035199]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 10240 (Replay.Compact.unpack 512 10240 6957482181831511924113476647106659343161181208023362724338647946545731755638592152731248872939950423677879891849234057247375597451196978305372077841148897081367705359997734170684689273780070137971589213283917688157838921656831119353080169024362146116600655848409860263729674833380327275696530858937205047062166811011738713981417270830931150052139020746969857114156832983345752590166637867241475592661173499033623675817273717043105037215039751344614133854033356648608857658795915596894074637958061450522967217662766660924209226116411564942107774615516924966448637038480379598561932823785381936378022970244166451067994987050474454388351464242789386968915840748013517292477231598694159512445880722498248715846423293157865699389096337345082382584202836578143156072314220598001405223584756558720937137218884951324110828095423433509651208842049807258285741849348161428811554530676881430982141847084935167898325876544725808778184255579486392390966114164807556280599600671018131478684212999151326036340144790749658437723698216431465679313392971433188590853438252345782671051637167278495335625937294062979058055896355552799013772474543962673702395500809405243154978493809147970236486977331078452785692661504054405559535725885066263485143583603219812287251316475459051249736818841143413266744701286830427370120957822924994853446549310273305424626504336308124356076031763614283453572683171313879812964604801677597339052609821628168817819686468059814907568877476553609466811413623739119937268177676126279645507473513005151330270741262893619955259921284007291588032558486670337373109164711204195436032275776646689956469988148671551628248413006443492943300678905341429229383025643805526184172879757333892166411555602432244546874851335953872775292712580287915173057188080339269968434969606827443734615397319690975839266299903635386296066053067806277481007921413834580393064161830243388163450704700745149966266845874555184164486993934818554735516964764443078113056101342502150916763903128395685093705835659034031668464606015686595985799440223323556357257410520933129277187204831650225147382009004797258622385827569647666576237923005857513902251312472083317474985453936003910415488735101913368972301086330382880068038180897670759693701662944601955843643993833326890279921724150119903467052679811954011975580862132486017570127131708979159554132857948968570212972442934063405613643512269668535944384448350302100341035787600928048035655642969140916707772245919854593649581799009817514304435130016920007351093923122212190158884556637630846605732205044690201178490059628990883692375809015054964365382243228801490015536480932679051738916460457908851469787062144495396612533322828948350731182226648265910578071797639489975016728402826682081424578956070721478591044524531444451924627397283956503192180241652595281404052977128477137020988047021071850341225167812745132066470923850194284589313400902552004833)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [409772419698751897891271179356676755005513581432730275154917337792,2139382857245240488719628380867,22581535248064385264325,670542803681946002986525846591483805850392920261405645,301058098586432275580726223,5909973348382549383832772662607510755891328972712931765202,50021856576964213789083250188232995285087039780293014842518490,230917038975964,48414109258303566933945969444975331526236935301692649961171954,22971505928469143549842717509133649435787504610081039342171955847730834428,1388515570905036859495774230280357128383487]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 10752 (Replay.Compact.unpack 512 10752 3194622816211448297220153140196343075363800097593211170479960225433124495486172578185933249076839838551072031397110752585285146557448141677933170119297319584353260000474225533890532587490475855097639533796524378863157284578596128682543238284987490831136352465113889624358456996363812076065608298980171381722721375038488898566390134921951932690591527323960394822674061027225319352760558686776925480876844798903992395345998685186382946619625555392567168251152202432059156122442583294500832952122425599322608023693373942128452392083054003931393212243590497237501345919843927010309679729568451203114117319219258582088291942564283872615750207178622029229610906925813684608984549471120949666440189534312160907849687114029178599332004524828009794988450228127986587610092503989716551153948023586174366135244674926081711748662513422768806281238303310477483519072578296251140680926621604434991165569170940407054333287184283503452263385669756308582304955704445488327325237997200715801029035591583328214296481013669444426821145019725190396094356642294591738917283243304004394964043968469178983302046686295134369483021449605021854769007747658301123136722856001300636104705583902415317290758609197658942199416387889024525407015340671740024554954674771799313579794065103859550414917164593897794140014215255198491032675706348984931926893958891788629032202917438083688637811859038874592513486367854150909294629579144730154397950342381045921485410460735889635280554340931538973645617633894652562080730146049477645733162702696789116006806561222831260034349269402443736003404316967797890708989040175116109565829442435002893536382722491404352653359904174439554228242537700039145717726570906037320369063553416217347960544477009363498148769821571343717218729946357448887652535815651572490629942721873375235745475116602214868998833705559793414688078914095311728712323390959875657892283960054223257651998037527795004876479080901461008926920076749017774706493005500260005576453189868703700196681167439175909878596199639149336546636306959186711792369913023081108761151674889127200105737304143012690725680869993626631122908590123239242234706206504868644381397066971997853322578258919153923600290651893279456215336745960675343590884009812435465372355892761338977621341200315116685817800168070984189486436013102217167283654845455633212862792503306094153525897786026008600561999227845385556843594156981804530823641712109084185917508111854923179670852750225119077275045439053295015781363519076235644891229488369430681606714718804737215817290574877922794484669752451081735687054735443522574361230657395345341431607634763439532270404944453106903023111802472134801166586342517276484497707838042645014421115171559058627845974311825882774476623071908140781790769024035077036810027627096626112458607018323570645723374083033487393825620144)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [622630760880736345345352182411642977024048756477406249,81853369590081299192691143380093120792856719797544,76005266770709025641301099691710359768251427466538,6106084884572244132121014128972321121069215754537786420530,50021047350464369722347177995289716664036390336365805361704245,50021856553013490019703313111011835186240716907849445227638088,50021047206779758180851340572925476912401680071876782185524577,409772419894911327122104953224549628764665449313308537996332772799,409777241076959768786934063543105518087967106255236768054760451541,409772419894911327122104953224549060659123722338940783872381824497,2572469596387034833295211060823381081131554997221874314448332855043603060107139853163981509384933605991491471539460910591]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 11264 (Replay.Compact.unpack 512 11264 372109276740958225048464388974144101200740043732266408323719707363186570672823253496443636678227046044374346013526278344160798536261902426967737920185630165051124381238042558602402987580382191961219286505396077112215242363976445775171905242469958865914764978956400240377056109908512624536090732999900148388828956636754993163096848532683345711359504549307169871442081284489622330652111566070255657583740106934938164925411229094485464067735291654633465202272990018836023906636212061122539761598815069829891518352371145769910780609611298770069501622815893753037178295219982452760486816394149607357425515944068458314372822256138098861815267684435658688207986269916852257769964796755979775932265220958968521602222352021701976258858368273123945209982665193224151633674772884431140021431369766308332595473593677545752549351502139733365300762610647279808939283367530173476130813293900562400262184992519418718152216667242235078505102657479439686601528179803329190325086011655217821026135806571610668661063252629995052577704207388897897720124289990213061062302050162079741555863742814982437433969240014237318872488947412272016301735751181175800457565881456463627398076976814837410988208283669513183997003220729758830370164911858320466380059324554167946046978569113968805713588031849554705614255580188839906246654075961860350791553938088581490709590409948628168551141132435934561311117745179223741145987788345132911014964783995111888262320373811969991602744275121713964751453021471541997015434425835792577671640723078289494207030366343508238829015081363022616132843978942222820115635338778375880321824049892044335910479472273951482365350206310336667481460147382011844770878877702500348772992222227692407853682250194739294833414492748830183148014775259748844969410759813787460844300248597825187205337034662164058020035854504216114726937573304651510209654163049343150145963763784558986227896355262647046036566206609070275597962096033818415295895407781963535044555085503461771006099533629520343788422958570382436099532415047922768194023122264745817741958294992441194803373406338927256333140385723769614100992129350128509448935171639477502507435219360987045669016093702011565044928629410497154082789266111999695666020586058020583980246758786294486464395668782480093546163993551635093158229910641446984659365918337539769231529590828928734000571770591264273508404025585554940699259969285920505576921792396828813947633363005162325881381475468781636259472666551646166944743725498593750636749580240473569344504181716395177991623555778215650570127363327527869998627666516789670025817394373565130771577955968536939945729662898083552568768229003462230411376815955882251088781176146750107192770783772874710674359527587803036062059170307609787261202156880806520565185917228888375100575476)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [90987754823399442431464173584569889665706298191597,3654553756924187225492438265692,75531409527334343712060761991960956877142356071125426402242450,26611551472501989623969993743150998,6277724379301076236159260471038449903667347146688937865173,76005935793064981559995345763258539219096606879704,5100698946727709273874823829956595918724735783051433619436,14571780640361530677094743634685877395589993566894672647187671584203216362629058801663]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 11776 (Replay.Compact.unpack 512 11776 17139921127913661781729082667059771795376192991909267765692625658521792320496122034283064461156642399345649150070024240782982491185330086024609617576870857695692597190018783825741161833197459005824625281002905092043005501197406952990255759836491951821107631545427098388150834831731311967885287452928839100174776891703062732715803602676645614403297598872016091971400362833971589537517919356906980067986029258845698367802550119578309541871727227241684701852180269361617431054336041535977783939770122379027687156237723313495045148950896138867472257381071511107062205245770801083803481454035181392754481781095525850334060306446508872023497543510679741288202637554638989665630570304282805780974305287078385922933574566253433474766445830539226087795753403415179336513115510557403261879857194111837873277277918969147201050994006513293721440410794968015412420321968288715444454703492960714418383844544336219169865756272545177352601088418815706650252223234558285978693053683774927870645065160732307997238188972928476238873445618025859136597211064613057042799958470578034442172270354532706788459153864583097200064291421656036216438946345725270255372980320508715047434985512334716727266789182688552720185881658702684720611479943826560940684559146489067316186943734138172437431853772640199497753585653957739525681303094040363359493047313924327744391692476340962895860808485378312970255353976962529385648732130859074766020697719598322513057569714311753115966280217463054234631101857230118801373721221369614766369580957601581183416584011576579374537226880837632361507677744304169437358541623873607239646353944110159602403734956118454391823856623786330433019328595158296061422735251957563128668970464555755321388935360780373210691547165071133987348274950160260217212374438370333109018977804796525344310629343580384291355608746920626306142432937123204221518002467478387222001714819554151216524926973011272923943097336680470842635086224580992837619538319313964107937624188674325088060852726199145683410633159724394835377994734655121152081249091839505771686783845772882263345856677370889338462161570894465920871604140158085034105108876100154582647996363844405630679164449862857281181044815789996273359216323586180236194487729466282294945706351564758105024542450535435887765991670172947468031896041337610903166161137339485967755464734080184065579642126597835892615628833944373966025198202232406459522687928358023931368602563460775702108198705335918302063391250153589154243615554170936138781671141049928095015375624554147294206856851464373571839252861454222114734673861614040098959721032563314833294633713949122022594020783161585262441602501475894219915592639676419237091204398061509877018477005748690715486390330538535370961282651672089200177736990229215602304205937210945518862154373221151234565716494166637719408)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2060182496630230028278498078896,76005578981141805070025081191766176845312511193362,76004553119638089465691816097846310715551358660884,76004553119627455317206983112436353475913095328039,4053716893753291058,622651224401369675438980979438737740804485198343582020,76005935793064981559995345763258539219096606880077,12628511409566083240714481001846767519343899493780511531204419365617161596688566333851,76004553119632772553708676434354695487310237282795,76006694018401731601182157977679809263387810214382,81487994180748573463140222171914050037942736663026,76004553119627454749022193880724903360487510782451,76004553119627454911558791039402944996968069607924,76004553119627454749249996608618166394394094350837,1541568143426941603659779247267869263713855648117616225005263115607123511046582783]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 12288 (Replay.Compact.unpack 512 12288 944317238703140136913067671134909927452147106112128179307669673794323052475960419634521885002238268428774400018093178322190119656738120706810880338083729727113228930865384647796686891664834112644462021897757323340882659037021136726838898915857336842212388784599083346346404728258411863070124532658751043769503109535490228604570848592029635197621136907729418582192251080511540359300161507985588836965638509483998316755636152088102104016049166677456340163057354603701459470579687988258218570408112015937054479596475004361339347441811306844683239550511525830695576985754079593156129101458040995784717547315367188836027485055479765455546202612163983544487890544585401955955846047869055527693206824761921611167117426883038731975966393209270969990012437787243319478101328890496883601111954280705382543235168347265060759184753296963028289885277207990028972409915238158303436431956911522474054171772527578877526622577302562754542613943199705719708577837034225045496770459162444050289766335022826313976406799182595512062441844223514890015563320116365285860991668486982734950152902644282067100138007919572029932758119370690116135731881724831460768220806248515663157794759954682964090088223660480631703250010763259451188652964899918761316483464187277917987462944548484137996385544652481586051214963664892441901785856459660212397475931243654717071414613536762225726239162961385948884487909657918669158038538368342961800880624932379741588713793887714792452431498800427913961000256901924690734530508955895259160415825583807903815388299982700769952346283346767925208867297287989202553754009928127590476583660586221979703915895626386781576042404146606735087048047008578260552288934559862030208086121445465763026355703561456269503175183077215925123284990009328321231339232632834879012212551225993693917765980594749950769427946175627706448719706479816541417208396912416565173765850658835070263604710466038238364910776701306515050992975350087859259935300610655032704166343961002538603075317340528845016052231817079672083559274243183224445800718041291428372598543077444308735481039686693957215361453352000024721036982382785596256321844420953163738924352363601510107826459767985597249183580357607949984706270831029666496235350707932755363089311224671676911489850586162551771210369190466288586575217906770004209927280481466839364517458510051726894791336112634967373751898353704400532043874843398980115432798539115781550528598561597130573727002814380170292032549710394648632048870336866873498209171295034877943861196830971011101557313981822266653171606364675621649125227321060872953709062151166626496573115964364166330118775439999077305785778879174122504718378455206147027733742566364560674187402856769962574307606716877224669299364818468423295940903097102347565795439945817574180631244329027077693995980511524815773235410755534926224452696050749451412180)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [9277899550735773284792747981271692124497392292]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 165 s21 12800 (Replay.Compact.unpack 165 12800 24428631220503646116411894858416450871667520078783138491070251273242476606258452587974129819818788813292798703821171600093141167447559037205425333724974493901909803542273766687642313097418875986810824385640258202163852533175323451568169198112940113829498128195939695484534763923498919270966080488373256381097482719135482789286962553743982827635665509784737755207768372546764500016580824409871449782226887882495688134150499967445963681485205611359792715331244085362773351568313903719615891243441282472400726023489940139945993710590763103764264845275203407965485506142305722780441736404756305808806708606189328041549104583130140973458565656844819148389366659492255046372817040354840642603792179770974496097103053726962928151855142769396127618803099325248957783698909751592656666987797512602580292943319703351010703379219084240927776058232650455785507110654082694205993653311729075298302151427973955250071377937875468146492120364875533685129986694111416609532938301)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert003355.Roots f) : Sat f 411376139330301510584737585271061102264402547103545137553211648 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 12964
  rw [show get s22 12964 = 411376139330301510584737585271061102264402547103545137553211648 by decide +kernel] at h
  exact h
end Packed003355
open Q7.Orbit003355
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit6 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 70 = false := by
    have eq : assign z 70 = true ↔ Seen z 5 1 := cell (x:=5) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 104 = false := by
    have eq : assign z 104 = true ↔ Seen z 39 1 := cell (x:=39) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 72 = true := by
    have eq : assign z 72 = true ↔ Seen z 7 1 := cell (x:=7) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (411376139330301510584737585271061102264402547103545137553211648 : Nat).testBit i → i=8 ∨ i=32 ∨ i=37 ∨ i=60 ∨ i=62 ∨ i=82 ∨ i=110 ∨ i=121 ∨ i=140 ∨ i=145 ∨ i=208 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (411376139330301510584737585271061102264402547103545137553211648 : Nat) < 2^k := lt_of_lt_of_le (show (411376139330301510584737585271061102264402547103545137553211648 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (411376139330301510584737585271061102264402547103545137553211648 : Nat).testBit i.val → i.val=8 ∨ i.val=32 ∨ i.val=37 ∨ i.val=60 ∨ i.val=62 ∨ i.val=82 ∨ i.val=110 ∨ i.val=121 ∨ i.val=140 ∨ i.val=145 ∨ i.val=208 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
