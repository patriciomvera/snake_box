import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738254851) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9329238147))) (.fork (leaf 58638879653990817760051331) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 83022322917507) (leaf 91818415939715))))))
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [2, 4] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩⟩⟩
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411541508227)) (.fork (leaf 7305658333200028598407) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 40134926016521) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))))
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩, ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 7, 35] (by decide)), ⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 7, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [7, 19, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkLLLLL m, linkLLLLR m⟩
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 14844413698051)) (.fork (leaf 23640506720259) (.fork (leaf 41232692764675) (leaf 23641312026627)))) (.fork (.fork (leaf 78624544874627) (.fork (leaf 94017707663491) (leaf 111609893707907))) (.fork (leaf 111610027925635) (.fork (leaf 94018647187587) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559947)) (.fork (leaf 24740152582155) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 95117487743115) (leaf 112709673787531))) (.fork (leaf 112711552835723) (.fork (leaf 95117487743109) (leaf 112709673787525))))))
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [6, 0, 20] (by decide)), ⟨(m.upC 4 0 [6, 0, 36] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [5, 6, 0] (by decide)), ⟨(m.upC 4 1 [5, 0, 20] (by decide)), (m.upC 4 1 [5, 0, 36] (by decide))⟩⟩, ⟨(m.upC 4 1 [6, 0, 36] (by decide)), ⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [4, 7, 13] (by decide))⟩, ⟨(m.upC 5 0 [4, 7, 21] (by decide)), ⟨(m.upC 5 0 [7, 1, 13] (by decide)), (m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)), ⟨(m.upC 5 1 [4, 7, 21] (by decide)), (m.upC 5 1 [4, 7, 37] (by decide))⟩⟩, ⟨(m.upC 5 1 [4, 21, 37] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩⟩
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 6346382602072256233604) (.fork (leaf 25839664226315) (leaf 43431850270731)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43433863553039))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365067))))) (.fork (.fork (.fork (leaf 96216999387275) (.fork (leaf 113809185431691) (leaf 87420906365063))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 96217938911371) (.fork (leaf 113810124955787) (leaf 96217938911367))) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))))))
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), ⟨(m.upC 6 0 [7, 4, 22] (by decide)), (m.upC 6 0 [7, 4, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [7, 2, 22] (by decide)), ⟨(m.upC 6 0 [7, 2, 38] (by decide)), (m.upC 6 0 [7, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 4, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 4, 22] (by decide)), ⟨(m.upC 6 1 [7, 4, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [4, 14, 22] (by decide)), ⟨(m.upC 6 1 [4, 14, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩⟩, ⟨(m.upC 6 1 [2, 14, 38] (by decide)), ⟨(m.upC 6 1 [2, 22, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩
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
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 114908697059465))) (.fork (leaf 97316510998665) (.fork (leaf 114910844559497) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (leaf 1220629) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 7822230220957683957892) (.fork (leaf 87421443301511) (leaf 100615985504407))))))
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.sepC 7 (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 23] (by decide)), ⟨(m.upC 7 1 [6, 3, 23] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 3, 23] (by decide)), ⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 101715094462613) (.fork (leaf 101715094462601) (leaf 119309428007063)))) (.fork (.fork (leaf 119309428007049) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))) (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 85232590957989897410068490) (leaf 102815008776331))) (.fork (leaf 8043618171440365453450) (.fork (leaf 1286173) (leaf 51131384569869)))) (.fork (.fork (leaf 85835946946058649289785356) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 35736342732817))))))
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 27] (by decide)), ⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 12 (by decide)), ⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [14, 4, 28] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), ⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkLLRLL m, linkLLRLR m⟩
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 53330676293649) (.fork (leaf 1351717) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 125905692565637) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 30239321546759))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 127005875364007))) (.fork (leaf 127005875298439) (.fork (leaf 8486322024707362447522) (leaf 8486322024707295297670))))))
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [7, 31, 47] (by decide)), ⟨(m.sepC 17 (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 57728185999397)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 101716705222821) (leaf 6789194545579406164104))) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))))) (.fork (.fork (.fork (leaf 1400875) (.fork (leaf 25841543503883) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 102816082665643) (leaf 96218878664843)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 102815948431499) (leaf 129204227498123))) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 33538124898317))))))
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨⟨⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [17, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), ⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 20 (by decide)), ⟨(m.upC 20 0 [21, 22, 4] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)), ⟨(m.upC 20 1 [21, 28, 4] (by decide)), (m.upC 20 1 [21, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩⟩⟩⟩⟩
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
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 97318390243469) (leaf 8707709976289488486564)))) (.fork (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403519221927) (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806)))) (.fork (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416622121))))))
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [23, 17, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [23, 18, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 21, 7] (by decide)), ⟨(m.upC 23 0 [22, 21, 55] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩⟩
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 62125695688721)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (leaf 62126769446929) (.fork (leaf 97318524526761) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 97318524493969) (leaf 132503030849705))) (.fork (leaf 132504104607919) (.fork (leaf 132503030849681) (leaf 97318390276241))))))
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)), (m.upC 23 0 [22, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [22, 31, 7] (by decide)), ⟨(m.upC 23 0 [22, 31, 55] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩⟩, ⟨(m.upC 23 0 [21, 31, 7] (by decide)), ⟨(m.upC 23 0 [21, 31, 55] (by decide)), (m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)), ⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩⟩, ⟨(m.upC 23 0 [31, 7, 55] (by decide)), ⟨(m.upC 23 1 [22, 21, 19] (by decide)), (m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)), ⟨(m.upC 23 1 [22, 19, 7] (by decide)), (m.upC 23 1 [22, 19, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkLRLLL m, linkLRLLR m⟩
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 132504104607913)))) (.fork (.fork (leaf 132503030800529) (.fork (leaf 132504104607889) (leaf 7084346957107568115856))) (.fork (leaf 8855301943827497320616) (.fork (leaf 8855301943827497320592) (leaf 50))))) (.fork (.fork (.fork (leaf 178) (.fork (leaf 757653760568577280690654298130) (leaf 12282405043))) (.fork (leaf 12550840499) (.fork (leaf 73146875095234585264668818) (leaf 33538930286643)))) (.fork (.fork (leaf 31339638579237) (.fork (leaf 31339638579221) (leaf 29140480991253))) (.fork (leaf 101716973740197) (.fork (leaf 134702591025331) (leaf 134702322573477))))))
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩, ⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), ⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.pinC 24 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 24 1 (by decide)), ⟨(m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide)), (m.upC 24 1 [25, 26] (by decide))⟩⟩, ⟨(m.upC 24 1 [25, 28] (by decide)), ⟨(m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide)), (m.upC 25 0 [24, 27, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [24, 27, 17] (by decide)), ⟨(m.upC 25 0 [24, 27, 9] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 27, 17] (by decide)), ⟨(m.upC 25 1 [24, 27, 57] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩⟩⟩⟩⟩
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638441930803)) (.fork (leaf 31339772796967) (.fork (leaf 65424767508531) (leaf 65424633258023)))) (.fork (.fork (leaf 101717107957927) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (leaf 135801968418967) (.fork (leaf 9076653869361651826838) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 94300641405253634983526424))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 101716973658265))))))
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨⟨⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [27, 24, 30] (by decide))⟩, ⟨(m.upC 26 0 [27, 24, 18] (by decide)), ⟨(m.upC 26 0 [27, 24, 58] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [27, 24, 18] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)), ⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩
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
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 136901614182553)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624193450035) (leaf 32439015923739))) (.fork (leaf 105015911276699) (.fork (leaf 138001528610995) (leaf 138001260109995))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 9224227824150619963546)) (.fork (leaf 35738222026781) (.fork (leaf 35738221977629) (leaf 35738221912093)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 69823350956091))) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079))))))
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)), (m.upC 27 1 [25, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [30, 24, 60] (by decide)), (m.upC 28 0 [24, 20, 12] (by decide))⟩⟩, ⟨(m.upC 28 1 [30, 24, 12] (by decide)), ⟨(m.upC 28 1 [30, 24, 60] (by decide)), (m.upC 28 1 [24, 20, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 28, 22] (by decide)), (m.upC 30 0 [31, 28, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 1581121))) (.fork (leaf 35738356260921) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (leaf 7121298999747529801888) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))))))
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 28, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [28, 22, 14] (by decide)), (m.upC 30 1 [28, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [28, 14, 62] (by decide)), ⟨(m.upC 30 1 [26, 22, 14] (by decide)), (m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)), ⟨(m.upC 30 1 [22, 14, 62] (by decide)), (m.sepC 31 (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 29, 27] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩⟩
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkLRRLL m, linkLRRLR m⟩
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602263833815416992)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125907840311429) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))))) (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))) (.fork (leaf 127007486173319) (.fork (leaf 127008023044231) (leaf 8486466157489704943750))))))
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), ⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)), ⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [37, 41, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 50, 2] (by decide)), ⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩, ⟨(m.upC 34 1 [38, 50, 2] (by decide)), ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 48933166964745)) (.fork (leaf 57730333745161) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502109321) (leaf 8560262142083443769540))) (.fork (leaf 7969930299079227113608) (.fork (leaf 8560226109437932765320) (leaf 8560262142083443769480))))) (.fork (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 1663051) (leaf 99740291233316286277107722))) (.fork (leaf 129206509478091) (.fork (leaf 113813212455051) (leaf 8634058124478159274122)))) (.fork (.fork (leaf 1679437) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (leaf 112713566560397) (.fork (leaf 121509793849485) (leaf 121510062301325))))))
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨⟨⟨⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.sepC 36 (by decide)), (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))⟩⟩, ⟨(m.upC 36 1 [37, 38, 52] (by decide)), ⟨(m.upC 36 1 [37, 38, 4] (by decide)), (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 1 [36, 39, 5] (by decide)), (m.upC 37 1 [36, 33, 45] (by decide))⟩⟩, ⟨(m.upC 37 1 [36, 33, 5] (by decide)), ⟨(m.upC 37 1 [36, 45, 5] (by decide)), (m.upC 37 1 [39, 45, 5] (by decide))⟩⟩⟩⟩⟩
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
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 8707854109071898132676)) (.fork (leaf 8707800064226900869260) (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212)))) (.fork (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 100949364644900102929465414))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 131406606491847)) (.fork (leaf 8191291231262545068174) (.fork (leaf 8781587041621250719886) (leaf 8781650092566125297806)))) (.fork (.fork (leaf 8781650092566125265038) (.fork (leaf 1712209) (leaf 44535523155985))) (.fork (leaf 62127843434569) (.fork (leaf 62128917192783) (leaf 53331750412305))))))
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨⟨⟨⟨(m.upC 37 1 [33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [36, 46, 54] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 7] (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 35, 55] (by decide)), ⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩⟩⟩⟩⟩
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361))) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 123709085573265))) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))))))
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨⟨⟨⟨(m.upC 39 0 [38, 55, 7] (by decide)), (m.upC 39 0 [37, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 55] (by decide)), ⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)), ⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [35, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 0 [47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 37, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 37, 55] (by decide)), ⟨(m.upC 39 1 [38, 37, 7] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [37, 35, 47] (by decide)), ⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 35, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)), ⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩⟩
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRLLLL m, linkRLLLR m⟩
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82) (leaf 210)) (.fork (leaf 836881924263577371784019197970) (.fork (leaf 14430150867) (leaf 73148055830988085085618322)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51133264076883) (leaf 48933972369477))) (.fork (leaf 119311307530389) (.fork (leaf 134704470319301) (leaf 134704470319253))))) (.fork (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 48934106587207) (leaf 65426915254355))) (.fork (leaf 65426781003847) (.fork (leaf 122610110882003) (leaf 119311441748167)))) (.fork (.fork (leaf 135804250415315) (.fork (leaf 119311441748119) (leaf 122609976631495))) (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 9076798002144061472918))))))
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨⟨⟨⟨(m.pinC 40 0 (by decide)), (m.pinC 40 1 (by decide))⟩, ⟨(m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide)), ⟨(m.upC 40 1 [41, 42] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 43, 45] (by decide)), (m.upC 41 0 [40, 43, 33] (by decide))⟩⟩, ⟨(m.upC 41 1 [40, 43, 9] (by decide)), ⟨(m.upC 41 1 [40, 33, 57] (by decide)), (m.upC 41 1 [40, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 42 0 [43, 40, 34] (by decide)), (m.upC 42 0 [43, 40, 58] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 34, 58] (by decide)), ⟨(m.upC 42 1 [43, 40, 46] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 40, 58] (by decide)), ⟨(m.upC 42 1 [43, 40, 10] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), ⟨(m.upC 42 1 [40, 34, 58] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348809)) (.fork (leaf 53332287332425) (.fork (leaf 103972048106303450790821912) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 67626206978131))) (.fork (leaf 51133398278171) (.fork (leaf 67626341195859) (leaf 67626072694859))))))
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨⟨⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 47, 35] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), ⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.upC 44 0 [45, 40, 60] (by decide))⟩⟩, ⟨(m.upC 44 0 [45, 40, 12] (by decide)), ⟨(m.upC 44 0 [46, 40, 60] (by decide)), (m.upC 44 0 [40, 36, 60] (by decide))⟩⟩⟩⟩⟩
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
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555816989)) (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 53332690001999))))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))))))
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨⟨⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [44, 47, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 13] (by decide)), ⟨(m.upC 45 0 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 37, 61] (by decide)), (m.upC 45 1 [41, 37, 61] (by decide))⟩⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [47, 42, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 38] (by decide)), ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩⟩, ⟨(m.upC 46 1 [42, 38, 14] (by decide)), ⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 46 1 [38, 62, 14] (by decide))⟩⟩⟩⟩⟩
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 1843297)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 123710025212113) (leaf 8302034753247350751392)))) (.fork (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (leaf 9445746396616225063072) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 73148646198864834995962018) (leaf 57731139264549))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 55531981545509)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 9003074085041038983332) (.fork (leaf 135805726941411) (leaf 131407143526599))))))
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), (m.sepC 47 (by decide))⟩, ⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 33] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRLRLL m, linkRLRLR m⟩
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 9076870068535266164902) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (leaf 67627280851043) (.fork (leaf 59930565173323) (leaf 59930565173291))))) (.fork (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 131407411962059))) (.fork (leaf 138004481728683) (.fork (leaf 62129722712109) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 110016824868412175078228012) (leaf 1957999))) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))))))
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨⟨⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 51 0 [50, 55, 35] (by decide)), (m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)), ⟨(m.upC 51 0 [49, 55, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [53, 48, 36] (by decide)), (m.upC 52 0 [53, 48, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [54, 48, 36] (by decide))⟩⟩, ⟨(m.upC 52 1 [48, 60, 20] (by decide)), ⟨(m.upC 53 0 [52, 55, 21] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)), ⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨(m.upC 54 0 [55, 52, 62] (by decide)), ⟨(m.upC 54 0 [55, 52, 22] (by decide)), (m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438094895)))) (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 131407411798191)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 9372022478413690945710) (leaf 1974385))))))
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)), (m.upC 54 0 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 62, 22] (by decide)), ⟨(m.upC 54 0 [55, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)), ⟨(m.upC 54 1 [55, 52, 38] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [52, 62, 38] (by decide)), ⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [52, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [50, 62, 38] (by decide)), ⟨(m.upC 54 1 [50, 62, 22] (by decide)), (m.upC 54 1 [50, 38, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [62, 38, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩⟩⟩⟩⟩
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
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507191877809) (leaf 9445818464107210014928)))) (.fork (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))) (.fork (leaf 9445818463007429755056) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641074869) (.fork (leaf 2023543) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 9372058511608756486326))))))
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), ⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 50, 42] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775554745) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (leaf 69827243630683) (.fork (leaf 114248065300118170422165562) (leaf 140204713140459))))) (.fork (.fork (.fork (leaf 140204713140411) (.fork (leaf 9372076526007534436538) (leaf 139105067245789))) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))) (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (leaf 2089087) (.fork (leaf 69826438225983) (leaf 115457138711704186634747998))))))
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨⟨⟨⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 52, 44] (by decide)), ⟨(m.lowC 60 0 [61, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 62, 28] (by decide)), ⟨(m.lowC 60 1 [62, 56, 52, 44, 28] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), ⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), ⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [54, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRRLLL m, linkRRLLR m⟩
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 9445881521099734106334)))) (.fork (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (leaf 9445881518900173848766) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926084087873) (leaf 3162371))) (.fork (leaf 3227907) (.fork (leaf 3260675) (leaf 3285391)))) (.fork (.fork (leaf 3293443) (.fork (leaf 3318163) (leaf 3326211))) (.fork (leaf 3350935) (.fork (leaf 3482023) (leaf 3547567))))))
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), ⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.bitC 0 0 (by decide))⟩⟩, ⟨(m.bitC 0 2 (by decide)), ⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 0 5 (by decide))⟩⟩, ⟨(m.conC 5 (by decide)), ⟨(m.conC 9 (by decide)), (m.conC 11 (by decide))⟩⟩⟩⟩⟩
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178761) (leaf 3244303)) (.fork (leaf 3293455) (.fork (leaf 3326223) (leaf 3375377)))) (.fork (.fork (leaf 3408145) (.fork (leaf 3440913) (leaf 3457297))) (.fork (leaf 3490065) (.fork (leaf 3522833) (leaf 3277083))))) (.fork (.fork (.fork (leaf 3293467) (.fork (leaf 3391773) (leaf 3260709))) (.fork (leaf 3260711) (.fork (leaf 3424553) (leaf 3522857)))) (.fork (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3391789))) (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3457327))))))
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨⟨⟨⟨(m.bitC 3 0 (by decide)), (m.bitC 6 2 (by decide))⟩, ⟨(m.bitC 6 4 (by decide)), ⟨(m.bitC 6 5 (by decide)), (m.bitC 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 (by decide)), ⟨(m.bitC 7 2 (by decide)), (m.bitC 7 3 (by decide))⟩⟩, ⟨(m.bitC 7 4 (by decide)), ⟨(m.bitC 7 5 (by decide)), (m.bitC 12 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 4 (by decide)), ⟨(m.bitC 13 1 (by decide)), (m.bitC 17 3 (by decide))⟩⟩, ⟨(m.bitC 18 3 (by decide)), ⟨(m.bitC 19 2 (by decide)), (m.bitC 19 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 4 (by decide)), ⟨(m.bitC 20 5 (by decide)), (m.bitC 21 1 (by decide))⟩⟩, ⟨(m.bitC 21 5 (by decide)), ⟨(m.bitC 22 0 (by decide)), (m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩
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
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506479) (leaf 3522863)) (.fork (leaf 3162419) (.fork (leaf 3195187) (leaf 3277107)))) (.fork (.fork (leaf 3309875) (.fork (leaf 3326259) (leaf 3178809))) (.fork (leaf 3277113) (.fork (leaf 3350935) (leaf 3375425))))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3424585))) (.fork (leaf 3457353) (.fork (leaf 3539273) (leaf 3293515))))))
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨⟨⟨⟨(m.bitC 22 4 (by decide)), (m.bitC 22 5 (by decide))⟩, ⟨(m.bitC 24 0 (by decide)), ⟨(m.bitC 24 1 (by decide)), (m.bitC 24 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 4 (by decide)), ⟨(m.bitC 24 5 (by decide)), (m.bitC 27 0 (by decide))⟩⟩, ⟨(m.bitC 27 3 (by decide)), ⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩, ⟨(m.bitC 31 3 (by decide)), ⟨(m.bitC 31 4 (by decide)), (m.bitC 31 5 (by decide))⟩⟩⟩, ⟨⟨(m.conC 11 (by decide)), ⟨(m.bitC 33 0 (by decide)), (m.bitC 35 2 (by decide))⟩⟩, ⟨(m.bitC 35 3 (by decide)), ⟨(m.bitC 35 5 (by decide)), (m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359055) (leaf 3408207)) (.fork (leaf 3457359) (.fork (leaf 3490127) (leaf 3539279)))) (.fork (.fork (leaf 3195219) (.fork (leaf 3277139) (leaf 3293523))) (.fork (leaf 3342675) (.fork (leaf 3211609) (leaf 3318163))))) (.fork (.fork (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3473761))) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297)))) (.fork (.fork (leaf 3162467) (.fork (leaf 3228003) (leaf 3260771))) (.fork (leaf 3309923) (.fork (leaf 3342691) (leaf 3244397))))))
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨⟨⟨⟨(m.bitC 38 0 (by decide)), (m.bitC 38 1 (by decide))⟩, ⟨(m.bitC 38 3 (by decide)), ⟨(m.bitC 38 4 (by decide)), (m.bitC 38 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 (by decide)), ⟨(m.bitC 40 3 (by decide)), (m.bitC 40 4 (by decide))⟩⟩, ⟨(m.bitC 40 5 (by decide)), ⟨(m.bitC 43 1 (by decide)), (m.conC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 0 (by decide)), ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 3 (by decide))⟩⟩, ⟨(m.bitC 47 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 (by decide)), ⟨(m.bitC 48 2 (by decide)), (m.bitC 48 3 (by decide))⟩⟩, ⟨(m.bitC 48 4 (by decide)), ⟨(m.bitC 48 5 (by decide)), (m.bitC 53 2 (by decide))⟩⟩⟩⟩⟩
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRRRLL m, linkRRRLR m⟩
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3506545) (leaf 3539313))) (.fork (leaf 3211639) (.fork (leaf 3252619) (leaf 3309943))))) (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3187075) (leaf 3219847))) (.fork (leaf 3277179) (.fork (leaf 3309947) (leaf 3416479)))) (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327))))))
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 55 0 (by decide))⟩, ⟨(m.bitC 55 1 (by decide)), ⟨(m.bitC 55 2 (by decide)), (m.bitC 55 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), ⟨(m.bitC 55 4 (by decide)), (m.bitC 55 5 (by decide))⟩⟩, ⟨(m.bitC 58 1 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 58 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 8 (by decide)), ⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩⟩, ⟨(m.bitC 60 3 (by decide)), ⟨(m.bitC 60 4 (by decide)), (m.conC 7 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩⟩, ⟨(m.bitC 62 3 (by decide)), ⟨(m.bitC 62 4 (by decide)), (m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1179664) (leaf 19)) (.fork (leaf 147) (.fork (leaf 1245208) (leaf 1294366)))) (.fork (.fork (leaf 35) (.fork (leaf 163) (leaf 1376296))) (.fork (leaf 1409068) (.fork (leaf 1425454) (leaf 1572928))))) (.fork (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 1638472))) (.fork (leaf 1671244) (.fork (leaf 1687630) (leaf 1835104)))) (.fork (.fork (leaf 1966192) (.fork (leaf 115) (leaf 243))) (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))))))
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨⟨⟨⟨(m.filledC 7 (by decide)), (m.forcedC 8 0 (by decide))⟩, ⟨(m.forcedC 8 1 (by decide)), ⟨(m.filledC 11 (by decide)), (m.filledC 14 (by decide))⟩⟩⟩, ⟨⟨(m.forcedC 16 0 (by decide)), ⟨(m.forcedC 16 1 (by decide)), (m.filledC 19 (by decide))⟩⟩, ⟨(m.filledC 21 (by decide)), ⟨(m.filledC 22 (by decide)), (m.filledC 31 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.forcedC 32 0 (by decide)), ⟨(m.forcedC 32 1 (by decide)), (m.filledC 35 (by decide))⟩⟩, ⟨(m.filledC 37 (by decide)), ⟨(m.filledC 38 (by decide)), (m.filledC 47 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 55 (by decide)), ⟨(m.forcedC 56 0 (by decide)), (m.forcedC 56 1 (by decide))⟩⟩, ⟨(m.filledC 59 (by decide)), ⟨(m.filledC 61 (by decide)), (m.filledC 62 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128, 2953023489, 36243148803, 37316890628, 37316956165, 46181904453639, 81366276542472, 327691245096969, 433244361363466, 362876690927627, 433247582588940, 433251877556237, 32987764985870, 85765933731855, 156134677909520, 332089291673617, 367273663762450, 437642407940115, 437646166036500, 59377654796309, 94562026885142, 164930771062807, 94565248110616, 314498179502105, 376070830657562, 446439574835227, 376074588753949, 446447627898910, 49129623584, 50203365409, 134155721150499, 125358553862180, 125358553337893, 116558165348390, 406867894505511, 538810364104744, 538809289838633, 138553767727146, 125359090798635, 261699070038060, 261698532642861, 406868431441966, 543210021294127, 543207873286192, 543207872761905, 270496773804082, 129753915691059, 420063644323892, 552006114447413, 552005040181302, 552005039657015, 57720606778, 204533056311357, 195735889023038, 477245228093503, 538817880821824, 538817879248961, 195736425959490, 261707661021251, 261707123626052, 490440443531333, 477245766602822, 477245765029960, 490439906136137, 490439904563274, 543216464269387, 270504827916364, 204533591281741, 270505364787278, 270504290521167, 230924555030614, 239720649101399, 239720648052824, 222119872073817, 538822175789146, 538822174740571, 503629212717148, 543222907768925, 525628573192286, 525628572143711, 543220758188128, 270509123407969, 239722259910754, 239722258862179, 270508585488484, 270508584439909, 525629647065190, 552017925083239, 452155967554119818597306472, 37488234020042450866281, 456992261200455085206605930, 37488306086433655689323, 4161693304923361391, 25962603507745050016945417319616628, 4053719109960241276, 4485994296852648065, 20771693325835594526642945222512776, 111946928265, 4341995670427078794, 3477187980321656975, 303501183946901, 31288920883830735376534, 340930363831959589640016023, 32174472685761461555352, 353021097659567380011028633, 33650104160454225039515, 355439244482743809408700572, 33945288098829449793693, 33945288098829180276894, 360275538129065881878466719, 360275538129070279924977824, 34535655966782997729441, 5512533501747531940, 409067186688167, 33650536567599693697193, 33650680682787769553066, 33945864629958817812651, 398961164933265145106600108, 34536232497912635265197, 6089064631386116271, 479444521849009, 6377330196205408434, 514633189429427, 960753913278561616095757865143, 7295853388183507129, 7278050121679507642, 18986633266889553294897129575420096, 4594197247685005506, 22068380843292189857609920607948996, 2535607095438987400687659126981, 20771713137713992532636097872105673, 2535607095439167551272239501515, 222465965343991384744136908, 19311171630006165043035786636890325, 170161874024157864153910905540753985753, 18256377395521368080590660205318370, 2297877871589778082501834739939, 2756521867099771108, 15416216054267489128743716671951081, 309521907741522755330183402, 99064254700, 110876397805, 116242288878, 99063206128, 3654553748068777187027413111025, 115170382066, 94768238835, 4594197216543314165, 114097164534, 110873776376, 116243075322, 114094018813, 309521760131563365580148993, 2703815797897605135904885707010, 4341995668552257797, 7223795794145579271, 4594201648686043401, 2436553755900015480045579735306, 696962762638935159074661713173158262214923, 4341995668553306381, 7097695004579205392, 3297002176468226322, 473916632307183143742017811, 696973395326858697871029024285763966341400, 99062616350, 3044752243523096865, 2466236504464184582818021249315, 2756521867371385124, 268412230975930273119015205, 4233764126655451430, 3496097430124663032834954891561, 110874825002, 7368016548224176428, 1049896478506511800877004755248, 1785982645046865806446095994108585336607029, 1188492563824190901886307275064, 30992789678530975436453546179891513, 4486128445322891578, 4341929691677397307, 22068054025914073577486797781569853, 113022112062, 1743231160946945009770731671871, 2060182496630230028278498070848, 114096050497, 2535607095438915307899584287043, 2337514924208424269368581820740, 2505891694512800786721293340998, 309521907741557939702272327, 1733320387077744297390018793801, 29856974723799453842299890167157066, 114095853899, 1012797310219742176976690935001835054076242, 4305949273708499283, 7367910982221435221, 4305958069798900054, 2864608259770290519, 2476109802223759482598520623448, 165507709710553130562362028559650001244, 309521317301597208548675933, 19148773691803441130778553508630881, 2535609512110035015813586784610, 7205886961638838627, 2535592586410168171126624588132, 22068054018656829184883491256865125, 2535607095438987380887859663206, 1355841817540776608745359685517108094177640, 3621230588012564842, 37340191666703249609067, 2535534550886916610467797373292, 285334240503034159461437808, 309521907597407567254327667, 261155133526670056931201396, 3044769835709141366, 3188933411691041143, 696951461847953952723757231786984982450552, 36159726036811086172537, 7224006926151061882, 287750321146750349220450683, 116241502588, 4485994296852124030, 309513052259431098070602111, 3441145982179807617, 6953579816503349634, 285338963446048150155301251, 309521907705489559727772036, 4414031268329296261, 30992789678531565732257304057188742, 696951461847953957559460510245501681275271, 696951461847934145683128665702586596462984, 2060145019929713888383021814153, 3621195377330098570, 268405146561409287078220171, 7205957338973999500, 229719520333741153487622541, 193450860229511532757586318, 3477187980321132943, 2060180081139792085641148502418, 2535573241531217159194674205076, 33208120994192310047125, 115167760790, 99061633431, 261151591571659518334734744, 2198841459521164076894220915097, 116242485658, 4486009690284396956, 20771693296819308550322025367867807, 2535609513880904410509552325025, 4053719109958668707, 2535607095438915314496654971300, 1383056430390602602891193585965182824681893, 4305942676640338343, 3188794843963330986, 3188794843964117421, 3188794843964314032, 20771346653048008763627949691703732, 309519841453954130643521973, 309520136673969680592409014, 287759176700890805498810807, 309520136673969689182343608, 2337443589319682461010925982139, 309517775130387494726537660, 268414002115584923433701821, 309517479982482315373711806, 4017683683385217472, 4017421994785968578, 4017487970315473349, 4017487965483635144, 4017683678553379274, 4017696907860120011, 4017683691438281165, 4017683683386790351, 4017683691439854033, 3981454775251505620, 3981641704307823061, 3981650495837442519, 32617771131817820164569, 3981650495838097883, 3981615316028756444, 3981628510168289757, 3927616095328932319, 3765255599487980002, 3765255604858655205, 3765255599489815016, 3765220415115891179, 3765176433577038318, 2540322680331571696, 2540335874471105010, 2540335874472022516, 3765220415654728183, 3765180832697291258, 251482546378110312668205563, 251482546053851139497529852, 251482546378114711788458493, 232139881090491962905629183]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 549971719597798875109508730549815512289498233815773096891052481865464560662607844344363832014422365024367152078001360377075590921028907378418904688421034224995589365299870946791966687718781899264560081899173112167451431967250435298167540226734761225009537977579630531832751119420024130810483461378144006696407199062136127897842719880508307548019527910517209711323326772247338506032369749064524162384789797535692595565557592195845233092064408415772333254321645314478873748334156713291104943734258626120206237815640858466446435207368819086729315311343807395364046455170328333130745136763722317978510449038657577530550575269916371209196906104733324546324660645388673808364202160248463675784209775903846672422464399436322262596292587118046008130637557816642057145488885219223068530332936807962200115314829877580022641899406370363912001424508648408873358389571042612506638599033060593239215124781564568068539373871514568593939407036876279472570963402050415503016846970619053840010609453501545091452067657034970734904036063266641073337369185773793646787609138309625565524326500141292743587780851763981685232422866943930730419340120387416556442274075330246381200359370501942392962698936445756093690265637800241834226551868127708711012504027090530715959045432003679394084466952131415260294550864180891760530037718054070129373798204767707885586748254166072772058034889056729582290973454241431865810998439894492055172968562362468509710839121964319054863558081704282159098823983278095371654526140760486094258369130206664750798533179560956306456481677863607179644988002627354621931422639498362844647870063440577791383957885435418878928502489964875854899936300381629459282900899869872733710051429236209065817607046126667163680135555728827297666416686951287148183551919085219399660237638939296247561487663841854255880658931020269376082343135393836181811059559551984711845118991869697188014219005825675979587693275253515336969483011412549587448962811242293862534849012684072869242683255071671259881150188653655257032062207195390487447330414537003138083524864266527675017726647202499278851924182705121470830268880213503632554804519827741801585561940519679824187094389194515625681326329413857853991575469015827419418130368645299279691816190405964068980631267696186832043373574800118759224334496071674045597942390686253629567500420437780102910899062120854017493926212018493462409942761196306923467204169161372695913518193528714582236203796137333863145985973027947316390649709222625425188302252629191838174589971797953725185982281381047338458423423785213364294496599024956009052040996032920270277601565898817105960918268146812153601667072979759758930365303474402144075762770208563337564540837453413453590703233422404755123747487296893234968689901017418699442329028564336799946319922699837699741207426568736584581516948605005247291602875651716655721281813613981387749682855713845399810169655440784182966065544141494123155333012948438687312743647013015968147548391340801658906120804657970484387041262548175116676803623024700429861461068276738404240121478293486132346473820572358376294167117539423069921599659813865891063714065531734691304753767544185710247251399050053048814476141516553536602066949162245018574574481235202440410699310289158959390991370400860261699653834067003673265289134759386294334641707522436685973060407940895307112492886367888290502833577676661236056421189163993273415587957291814143079297669103426385307960949166626090038121021755185067605209510469945742895229948923821533137746165024482551211369115752869797358206345882404994344989393404894275352742299409744129786455169103506227859629046071854926571151286082842564989242603429043901056913777453462177517337652648585077004794662571461728626181759376633401431927345904464115012159733263923037496472016911006189791827996839639990428418502829221501804388281984426757008452156107129307811125704729400775719008192683213647879339706650475811091128544603348923489275705973381354036212200761598922620181943972721160641538655671364440091862589150657033371796798051953273892010510616470777801117276992415678343219315501454666534713094931158922306061212712337253302549881085734372178395138)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [213989463225483389888401922, 213996547099471266647151111, 3188649703059755530, 2540322671741637132, 2540322680332489230, 3188689285478355473, 3188794843964248596, 3188649703060541975, 3188645303939502618, 2540197327416070685, 3188911412866322974, 3873427740104069664, 3909597298772939298, 33650680676173249548837, 31288920868433005810214, 287757110233195782534009383, 251482546378114710714716712, 251480184870609704674923049, 268409573888073368427500074, 268409573888082164520522283, 212794558642941571084325420, 172896759824452483052769839, 170478908149119656061866546, 165642614574912356529771061, 3657228582597825079, 34536232491298115260984, 19311171630005722086938034652516922, 3765455728054506043, 3657356142858080828, 3981628525200675389, 213996547099471266647937602, 3765398552374153795, 2468130936211640900, 3188858635233530437, 2468265072335000135, 2468130931916411466, 3765323785583465035, 2468130936211378766, 2468269483267199568, 285332469507516692287590993, 252682173903670529877119574, 309513052259448694551614039, 309513052259448690256646744, 309512757039468324679848537, 2535586540748286579636283642459, 285334240503047353600971356, 309521907561374371651916381, 309521022117658833593438814, 285334240394947768404546143, 285334240503047360043422304, 170161468049110926119229697732172517988, 280502669871783687829590629, 280502669871783671723463270, 280502669871779273676952167, 280501489100014571170828904, 309521317193497621741441641, 20771485330145967835733683886363243, 309521317409705596817248876, 309521317409705588227314285, 297431763849446150641554030, 229723652944902799149240943, 261155133526670053709976176, 261155133526670053709976177, 261155133526665655663465074, 309521317409670403855225459, 309521022045592442388615796, 280497946928765282983088757, 3837500125805417078, 3837500110504465016, 4125765703509086841, 4125730486656176763, 4125730501957128828, 287757110233186986440987261, 3441161349840704127, 3441152553747681921, 3440890865148433028, 3441027209422115463, 3441161366483702409, 3441027204590277260, 3441152553748206222, 3441161366484816528, 3369068566599307922, 33945288083403802186388, 4161728521776140949, 4161728521776337558, 33945288083427156267671, 4305830515712660120, 3008701431572337306, 309521907705524752689795739, 309521907705524744099861148, 302267467199971058545201821, 34535655960177066611358, 3369068591563805343, 3080767821703418529, 4233759720018940578, 4233759695054443171, 20771623987893733871128480461558438, 32174472683557871325863, 37045277948697001300648, 288967807336393311377658539, 18986633266889552087789476283421357, 287755044089764339914314414, 33650410317244331758256, 4305942654892839602, 33945864614548204917427, 36454910071947090956980, 33650104145052201030325, 3765220415652762296, 3765255604856689339, 3765255600026817213, 3765220414042149568, 3765220415117726403, 3765180832699126470, 4305900887143355079, 3188863034353783496, 2540335865881170634, 3909388385120424653, 3909592900725641935, 3909388385118851794, 3909557720916955859, 3927616088885695189, 3909597292329702103, 3909597292328129241, 3909597298770580187, 3909597285885678301, 3909531332636316382, 309517775202445088764465887, 309517775202462680950510304, 285338963446048150155301601, 285338963446061359327220450, 285338963446061344294834915, 3188794838595408614, 3188794839131493097, 3188794837520880364, 3188794839132279535, 3188794839132410609, 3188794838594622196, 3188649701986013943, 3188863033280041720, 4305718350762676987, 2576230518723449598, 2576230523018875649, 4305687555310293764, 4305718350763725573, 3873533321407828742, 3585162192466744072, 4305931680447140617, 4305887698908287754, 4233830072389604108, 3873533306106811150, 3909592900724069136, 3909592887839167250, 4413996060066452244, 2576160149979271959, 2576364672027398937, 2576355875934376731, 2576355867344442141, 2576364663437464351, 2576355875934901025, 2576364672026940195, 2576355875933917989, 2576364663437005607, 3369033407191257896, 2468269470381511466, 2468269474676740908, 2468269483266675502, 4161763697559540527, 3873427768289792816, 285338963337961759098409777, 285337192450530682981454642, 3332927624226018101, 2468060563172234039, 3351084974279496505, 3351084959247110971, 280497946928769681029600060, 2972668235969991486, 3260968980865880896, 222468326815498380091069249, 280496766157000580476965698, 2535598630449366704487552258884, 261158675986180504375530309, 3333052995663565638, 4125660109321016136, 4125660133211902793, 3909388378676400972, 3332927624225493839, 3909531336394412880, 3332995816763429713, 3333061779677778771, 3332995813542204244, 3332927617783042903, 3333061779676468057, 3333061758201631579, 3441152570390680413, 4522025277055701855, 4305718341635871586, 4450029255668798307, 4161798899111498596, 4161763682258522982, 4305931679373398887, 3296966987800646505, 2720471051125134187, 3837464945726591852, 3837394572687446893, 4413996075367273326, 4413925691322274672, 4449958886924620658, 229721881805248148834554739, 4522152845905892212, 4414031244438541174, 4450095242204156791, 4450064440040887161, 4450064463931642746, 4522157248784307067, 4522130830171968381, 4305958048057791359, 4305958044298580865, 4305958044297532290, 4305958048056677252, 4305958035170726789, 2535586540748286579636283642759, 4305949248204510089, 4305949251964769163, 4305949251963655052, 18094098308011614520394128717550477, 15416216048218874669189134348194703, 309519841453954130643522448, 309521022045590243365360529, 309519841453954130643522450, 2297877871588534939454990979988, 309519841453954130643522453, 2576349265979249559, 32617771131817819509657, 1012797309814014722886495802526472260752285, 2129479333536161973813113525151, 1743213024107757189641030603682, 2060125674164814610383950582693, 2535586541189314916798713566121, 1584732506689155260997972792238, 154208135832402282897925299711596827570, 2060145019929479448283585188788, 2535581702683176220599855616951, 2535586532924921295438964265915, 1285060425791654276190630001054000297022399, 2486288266937504705, 2486288271232472003, 19148773691793552450962736565064645, 2535586539419544530183729714119, 2179031999269008311103748051914, 2535569614162417430107802309581, 32617771131810303316943, 2486288271232734161, 3351084959246586835, 2060145019929407491846227629014, 2535528506110190488734386820056, 2486288279822668762, 309519841453954130643522523, 2476109802223759482593148343260, 3441145951846077405, 4305942654895002591, 309519841453954130643522528, 4305942651135792098, 2198841459521073872927258317796, 3351084974278972390, 4305942651134743528, 36159726030205155054569, 3351084974280283115, 20771346662726499518796429993120750, 2535585330788908728584646366193, 3927616088884122611, 309521907561374371651916788, 2535581703125898203714287309814, 1187047138631998389944036878533286798758906, 4305942642007938044, 3927616095328146430, 36455072201533676295167]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 34351039498660535303179523632971072484012663615416312233271968010281881191179880356199336191148052893865986915011548511218854907829274841294912027243411290559387478892366558925419712552529673913347065868430674119760591383455611897796266770408683169799082369195548794385718244860084004226695103339278707389121140817411004110181921425352668928081965689813015590211757666043834784196070666352947337968103285817410121287327194444278998839788943525070697881547617570990434005421174942797897625086083862743652087983776342639063160269831111494960912871238233263627733209432628808123058332201733793583826896489997439443022844904472293309888833817689140665580155020801746986011312687175320214719847249573508567928300879654777653825149834455622982761101662504730492805208171572934841773044787475202508393653184226372708690095712132789724506885598267367085664471187875054086383552179101573325512194542991191098790218102715140727693345082215210351894183770808003669175553596508874643405583521079821405538697074599645417169968460129488746955773243381272932571611825443306333579336877407088483506226502080222884094638020489532958469512348467665169134745439506611427600936543861096650120995775660611935165852793600697601745811426529969006317594250069873026508418381884831732359615705886399413336613116190196388442898581678891617622037241980340331644824831918118677176204521162678434149810370642618558202955264989707449071916543955183709233229548814296322362227608342001687579236280674399221081345468164436516122527699643349950907030421374919299355196489179272116107718912530689384232565467600222205068809484863949419463221369253297524257713625882677025850427980692408267652153001737157050788291209755937665084283579255530572428965247041418219286109180947762324670132500353742761464496428503530401994177698041746931624947677762194666150344736940601585880477163515603380414330947924045467836203952988140871810556246598976776141604657605059382228097433654820026224567441716123735102973670525244150883987042139706510987811024626940706348329285568958965508574201230017458370291873812522194206906660787236912232106092214293570788039876428592540455056183610196607274616551926143975872873024579241706990061150456449793244499367406035209568040003692574304949507631052184348226274582849336869150137052114109745977934039750114953513856844549435726595163189276837467730175602001086785244058977134607275358127494940594073348419841402793649241572751280361731930612889696084552852033664827003201461545281521646526228807066310581086036726441684673619613216812969209243000670013681252979704262801205022468530256311529623298585413958117849679924838889380596435191770757337872610593305330817911844467183223406101169693217295256983610718186346528983351639589593772118820068998192840067550952693569947591703352462624331802489042427352815884020303382776589214155570094221081747129790325535173327153934518837154492924251503758417827756936756188031281037014989717183303252087279093848328409536877945347217906468232123089851343148084409844794584027987231188877219982821068011109322736346722665716529113166904281506594383895583725468766393863463350914182573676934471003123821806006196388654637830438003069491464808608314117062061043648950795051883856868694554126412252126217331188259157859089972245275732343361336408982490040844895063730802717836665994713311239047999243615435202353680603165502438019325569454019726679397946141346408152386045692059945179453578151074190104529716983820808860028157489298052514900161151963223586725229437560252445138499765815416852167917201307975162299691717605103754938468191220480060382712935088040579045806220306901279227244994125621837034401561013638684223490289220707856894461601551235313736438889986012461339719616332313031827411521744437319554298804619895786671121941860824433237143739636613809146742382974466566712277043701380503574353712663284135316683163947529928816)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [7079786172072465415, 170160981429756110749117638991228572684, 6575488579809711121, 20771633898670112838065504458249273, 2535586541191152526205646279738, 30992789678531565443993942556644411, 22068054025910384210657657361929276, 295012731402361804009870397, 269623075545055585314542654, 111947453503, 34536412626486311720000, 25962752096817538850997489246409794, 2357289321182340631077122413635, 2535581703125844035173357720647, 696973397761134109360380379437451138307145, 2297868198706238467936451564618, 2337458098200297247216780973163, 4413890509095212198, 5709682289067471820298855831950676913814017273, 114095002874, 28272734691961724019327830716991400088890833976987894511666557520129332513, 113021064482, 22068053984805873055843173353657635, 3441145956677915941, 2535567194835038727734614037798, 261155133526670052904670504, 143573824850580178980275969469224588585, 28639554696389014273202082770326827, 7007623012031796525, 2297877872622849782814410544431, 18824354183020596863168875810002226, 7277944555676767539, 32912919032591608124724, 116242421045, 8600633058901080447704293016147257, 170161224897897101002603199379424417082, 1862084288002503377356753671483, 20810413596819610670397, 2297839181239922582728557204802, 2060145019929479483467957278021, 20771346653048008763575168301536583, 21105489440016006321480, 18986633266889552087657533812774217, 2535528504486444453568359175500, 2208752234864699038134047905103, 18824235325049277457843757078811984, 123631997280780198857489844831465182545, 2060145019927750066026674918740, 7350072527049856342, 7350107715717436759, 115169793368, 7079856549407626585, 7151738200107652442, 107652289883, 108725245277, 108727211358, 7296029331521410399, 109799904608, 109798987105, 18824235244051099969711012697085282, 2297874244812192959687752422755, 2109701312734860569394761438565, 3927616082441672040, 2540324879355745642, 154208135832402283636083288637008778607, 10661041265323429516012471510356575942741333375, 20771346662726499518734852510061953, 20771346653048008691517574265312642, 29856974723799896564089489206973828, 59179190848616466257286, 19148753892006478568255786764735881, 84415957688147131882945251789401888141, 3496097430124663024038861870478, 2576349278864151952, 1188566314940663853926347117970, 4305942654893888916, 2540324879354828182, 20810359357906985981336, 1295940150608279440370975086301271760311706, 158195819156138953943857201824783930780, 2337507670653398358862497846686, 60211920257775645398432, 59621912717379268744610, 2535581703125898208112870692261, 696973397761134109364069890414766325110183, 2535569613720560404210083698088, 288962345226617062210934185, 18824334327615850665597566669034922, 11419342827982116885567875595078718539209938348, 1393944136092621952717381729553486008685998, 3882325047432937501074916119984, 2060145019928326526778978342321, 27098388731364037204309176607937970, 28558900526089675536221342215968179, 2535586541190215636732239943092, 20771346653048008691517573726934457, 158861569632506294769000117536192468410, 2357306247029258980010930607547, 990422157095772144947314169277, 268409131166215599398262207, 32912919032586776286657, 22286153118314570454466, 33797984283043448624579, 479444517688774, 26611601009448440242394507501639111, 3441145973320914377, 19148456740456982623156858487313867, 2535528504486444576722788816332, 2535586541190215636732778780109, 5665042687046370114207266384095218100638848484, 1393953442635921665866418268230869335676395, 1393953442635485850526003613662275431568876, 3451261559076623255294776857649195848827052942637033938837986416530929, 170160332352907759782993816945448719858, 54843038568542868147006640070889493087711574844810186559067647]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 617890933179924039082162597433424061386105872060038441934563403424801414441488351093833442580365196535062080614555320087039966821864872081454578310444396460173901007197896117704612628114205302705896186958153447354165535741573130224038893747614462746299407296061657187018907345449824826467963585471083828407378057949517826936389666308593938230088092317362228529333901655623547518637260348452079352404682961496813980900282136358473920293947000177411479703417029031967603273400507368563013441957329055218681178203649655704299348140325222721215670816176700423867064312850941632403625640941411498860382526997825429159755364038464730353117701901576326456758760561481894130933844512109687861198423680778379174368060310747772109264831288719424155938129226812680908638202971413090316663824786292045600559208603931252624759917464065815339781828167018656068981976016294838194879066261356648981231801294596745843693021116547042107665373086260911178485783125578587901642066750982248534697712751216163965306450084657258844779915316268306832331045849074699970076152315232371615161353454943216441433084813072639904301425886280819690628384333204878208942248213488087831274777441270018201387953128435493248333375564494551029658958306286136017075730614947342341146615920850250343077332481093109153336974305673206867434699193118860210462126338606813923009667157442923679195381484043845800128843103930839162970874953147068908137461219738358769060097990925998551657034433709612170137665890316366873444611199421333011566413366682103987543059226267415061833726727291976208514582106479918618803187471397309222203162460617927337684813664174566698759362002118469508881421389315993315404799092942303668067341002252830488346226724899092427898799281067595094915729031104183645638992835018102777306193461345840254678005979788897973764198868937359766067827293381983551316012799916046855897993745324203968599813867573097277346726667867421024051936175645161998249032834995031411035905598260577061157345133877396553942032185658849195996102784713035374310454650172772088034547409564153934808647539526102219888713012887843978358808732292646861800951118313157804505528749625041146216386899101516436383482514329337845394367747335472955339325806280436841659184873873465782035734280546259216984184776162408501609987339350102767548813493104182840994949962290881554546026528318564913542523500419685062530613266587219018153025878311484522120970668399817790925553089367393356256237367495311209867408673829716569665754469941519598775668432846755936850356218104624241123023059498172465899110606753270806184466571501098446698499353035842111030908215578047598262886073968001350505953055608552165775298033047008695304428306887149357570284735880411291618276144710049560451945908473783938919536912130253450917652599400499303205853362163982060654547736648773616721292691291100099289895540091150991334590803369012509682216920752757729312405756965423721425900263535826938641245648827762315723144738887684017211463647481099866180370336342638924172216539503153741820535500603261909647755995497728484634676349229233800567465636141852363869643629980786234549864198214208998687088868047851691743147695904077316683632887714608554467660956368071421020534222600688924396487517406943672953301075748419185152510359867138965653365706741611395375656003263513337459277649638628396239581358868928493545014708621097979557)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2446436722407438007721030719041, 149444252099362591203050127884392834138881806046803, 271853087890112113547679543514526389845, 696951461847894521930022254785377018844774, 488424774187363531564389997, 268530017900649823865420025863825528433, 2337458099824385485577154598530, 2129508353953830554940956677778, 280501489099779258500552347, 18012938888921466829241764239283870, 14273173909758304645664393396825519311105955487, 4288379048182855850182652728992, 158195819156070044876919148013293409953, 2357289321182052295139264501410, 22068054025910384174628860342933161, 271849193192041206393003192482909427373, 20771346653048008259128027960514227, 696951461847953957559460510245502218278580, 3179155757435102593695609001658, 51427804813941700593800907367024410794129852165595069508490940, 5709518951538156823136003305291464479378511549, 484790026870272112745191102, 18012938888921466829241764239283904, 102821762753, 5709518937579396707465619949501777752474654403, 156867890106181238792275133022448522951, 32912919032599661188821, 2535586541190792128280534652630, 1393950782800369696911936348274390180042505, 1393953442635901810468461553390973855471411, 11419277493767668164403594924326520708347664196, 11419342829312643054588120322440989127346165573, 25962742157029449979516414812231528, 28272734691961724019279933289206563740278274164921551238824810571977234380, 298640836990745804093003728, 32175031259649205344209, 11419266602065681286875827008958929860893087710, 28272734691961724019279933289340389994859069811182947071986484043735144432, 2535588959633159482665827833841, 11419348272500961295105861137940509999474939891, 93547301059219570100544319397415408938556310624255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 50655200948959001707643405714257860659452679814869053798135162008629084956527026976509153959919129251165579774213415270075822230168589664632292174838938001046079278728273578485465881232081172393858347974246047519944408178134704057628161612860380817847482183818207693561632537643679820587898325378113343402883805174926933951150450377701445394717748962441264407263263559631694185741799956168521007813201246812384785127808041036333250641566612881634030783165471630050704923351532113090273167671747892860341395700599671392043008863060173487567996918159763304946147506377492605153665070261015551449620757832817352786113532059302717613616053600181391930499163187017945486473879020646860286070772736418180693884105109754022062086766313901471293890734782041696863803797780707633824064049681722621477601252355839300752411641412895815440411981870681818066574316320168130922710996669965768892220613887436745623687719708838404250574326179685245546656976792664001274746856123044775969034206251063821836847870052577299761139797936406864488972563324715300995045966020752907315165803845999295896316051525786017329261666301639567153006338308445187056423903408349876140695153317079529822068487946515244587311396200072406939796909636624304144166487453139324328326375527962109193147457693255589620767834061288513141453518731974149602066329307789956476478652422646019668147662424165870087545471682693659371241201390424924881657509866291938749933889695572869989015055815664818145212074536458668164725247979620553349933847122453326061508103022527006183811582034926651721572959761854659223530666771969922384574616218641867941952823829633419194897079921917894215284299898744708141919051579296727862541462839276572600080901262397669335476717035189520679902057601187916114751397360503041343373685360982198878023310772142806888474146114003213557901583994136688747780598758841352225311522911252760349323543133579778526770376404608007519425943247756341040900621028194369651420831501095796204914086475859668897509210172364885723880883055437050075526638361579345395309246364727028648709332320728910023984437386069711942154781217706339994696161767859326064420223436849732496657284806461538172651279273637709739316220409546005385502146196215934024864883166197359456206989665092587433539462365698122443342557124148026724486794443543520835944783962614909050239266699555311196575008596742462644321979282407424749835346056577447049413830482036627614387516013776380317647059996176911115040933391918272188850547226358665984858403128649123868471925406357610303463429428919219293776644338951821914359395810799494029260399156948178986645863757573571964821661643619271111890863569668858031776676553271883490653013448325587294657411338109417866060036869849541497413052707244979910753235171173483016754263090788492217976887964676507640385226039593883072252871918807409731865228821836857290634552441676980992204306648297137484324690291742357062246146904033442824546944799982420896294910218497631532114361146456572323592172238823775701871336736732511690212484728353)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [147557289680736317425699014933683640331, 59178001702577609250919, 489625730148730629444016232, 2535586539419994905539629553774, 696951461847953943051907953038572177004660, 19311013166427876726458026185136256, 2317687328741673569109370345605, 22068054018656829292969882313529479, 19313142324626225475651465726444049011457530071, 16876549522757570884368575517694202, 2297868198410802226814945597692, 2535581702978324130177254955261, 36454982160312421849370, 2576349278864611611, 2535561150205940601794465634588, 1257825669390317094057816496414, 6277808204826867748256075580403336012476132183582542928160, 2297877871588516804109127653666, 59769738840760411363620, 15416493386688573078287762955639077, 4881923987912923430, 2535530924108971237057254660391, 29856974740725743968868964479965481, 20771049489404236891729530452711722, 20771386279226789854671894391822635, 28558890605644399778574334577088812, 21105363297453856463150, 51427804813941700593713771154663980061400499246659488375904560, 2159189894479047164416242751796, 2540324870764894517, 1584732519970919111247843039542, 318456518137311499138839488702431072838897332085968138934674475071364517337401, 170158871781769291776208994183976589628, 696973397761134109362446703070060436986174, 1188531254173361584019180624191, 2297839182273679039108884994368, 1188566314940591734751604906305, 25962752021863695186918724189722947, 280502669871783670918158661, 4288379048182891878979671693638, 2535562359131760216436525439303, 696973397761134129918908723650136883861832, 2535567196015630361646165072201, 51427804813941700593713771154663940432811836356588625881241931, 10004514055949799299137960918000802345339674890606236408146, 2221597245772698906875434082189906979756372, 25962752021863400039028940415703381, 2337458098938941770038559119702, 59621047916287302211928, 22068380834827200525276064625662297, 2727366895959867585059109780099211766338082528343039446593208498888260384740383067, 713101823203118649439032580445, 3179184780067605682460779092318, 156867727757770297386263191064871704929, 488422708890709986844645730, 493258412223213898096351587, 696973397598874832531167016045873128020324, 3927616095326574949, 20771485314429932180743505152055655, 5386538278183901544, 266532281208894289346236036504189475179, 696973397761134109362889677149202493217133, 2129479333535945748254441609583, 3179184780067605673664686070128, 51427804813941700593713771154663940432810950912873087822764402, 696973397761173744000165855818933655837043, 2475403309779467543817419316708332795622417401725161550563455814019672929368217987, 2337443589319682526982161439111, 11419310160875866130154635687208856202947336585, 1039990534141997083506195437963, 20771485312007653286780215605598604, 29856974723800339286002233817471374, 1743213024402977139218671212943, 303467684174587936279107985, 2297880270254479333990458726810, 11419266602074200869546236809406403449040148891, 2159160878783384650640748452265, 421297179735698638137930297836390168245479206537010543551796746715, 1119225957147749426121754843612, 16414045439515244972048792929627920944017086950, 11419266602073308394006074564492538774018595303, 59621912706385495497195, 10616363542370607878874230260003513320841583087, 144898833471218912359822339523094256116, 170158871306356787243720690432433723893, 28272734691961724019279932924277234653714839853411495715517349655376042494, 11419266602073308403909594878775580973211589119]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9328567753221798882703464332669686445960388438096990435708866643111776154850979246086250871299601918384577105727944807137256648977525122130146484650560189627118496164092721174033587284004534937197544586457168567281855786481507036908764900621035535583133224192739009913284570103004777246852423380139496270977585840921659451973296468965001903095116087037636817532818988584829782792062753831037083449315721769011327740164801643911922214581568662358843062075133905924049424954523980526060283533218928627424925957425379848367436851509284431417137577043608313542122257079257557599858034099411499926831858617741485287277856177708236667568846413907362047543926813276426752851767294814737411498994699731523552103361969167826093176490102300575918818025960967286509850951845875961631433400176856002156922839380239595925442838702695299000341809685969736786496628168881074985514360891464684206328177174275520052705872388077711384957755155061927813692432346712854961414942516151859058293283092997935010287025533530015295907599688568184372633324208765796438738271780809953169129767713264232363250300493404554680167068678484294312450867154828976768132619722097792755245239669193972001896170459497417293714971798020579470222382391044965227040240892256148075071044088721194096088354483175588020750013430622489141224616854843407348977563321078350078497492611523907081014618423014486188034496285742182766997528584870493364435228589579499145521532949806226808436102214419899471026909796278628237439430580696912123040335223326531477162469911838477758054802323494805709314150488767526642252271590635775241700413611448374684980287979607264775437148562130675932800174115810522035101680091649288665624104684292906572667624694109602545924408726657568724311751057896985112370568022712148538623420282984638948598329684588073906049146536143646453623867061472477973127805590222896042486009982675535599028523255351900475182557869357147678259994955576099470565595050956495847393004442226518747380149705122776870737058796738654727873319776244135039415937116992687041341283411785378391317042337748274838097163380089655582073662740524985498012787754443851173894993713737028025920737348883039637849520994534526094844918719817772603881157934918910573246680951334717410242201522442350118196035069893805470157684313013105643993321443437269161220230962068859965357239139174083951068238851550271172015538165450555127141594289929177320931467644144662986747965198572815178441012173145376745746168914708407753602640682471129249018366094903091652682257078919719158292585455096506990563443850235077484760290276801044737193823707114179524803545137634417551007617755721863943990458866905153512997585639185900194649144350723469782740988224197052356019248426015015602906407551231584971046351101865348322028064368467446118762936484129762497943941701421454894164824728739244791272098627364096904618080565713855392146101941089911307372741248876932473967923265596467945819947269957871371450408073286352287274176961407219273568100044253563940488968688857472355952703622775074043678250356764684674784686827150451540047497625438274333386405774758750045154777046728590698449176877690511249197363975768460700199449496118571708670539950803094582305365110252936458616195445)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [93546632004187865839335417195038545637768010930688, 11419266602073308146409604226679181389970807302, 51427804813941700593713771154663940429184616175886969327852107, 20771445705180540323270039915928150, 14273173905106006680224228322780475583086991972, 25713951437849057766963524205339680983355081693315832788490855, 154203429441672214679439652140647717492, 421296577035810411263703213299008622776836113083100826463719922402, 6827690158942460643, 143574068199857159484751479942702439185, 29856974723800339267987835307989844, 51427804813941700593713779130356701105515930895388433216707418, 421296577035810411263703213299008622737207523535541661399440169829, 51427804813941700593849908027861025909891755584045863865424775, 2060125662947536783350943980490, 696967412583903371714232239647479789001675, 1043079802253014773865475283071968741092027715314269354204349606858594537438872664969237240831]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 32910515199319208562389580475175082189043005742088005601022537479679616423887129230483736320362742727045845531403326702987982663677599836183826166815488127248857734165413351395997144652928088890782918664855883556435711847383667031806856108062260727672653704701396785704358123308510948514222925831079521711263724980086392024284729372428528166680608778699696186376362593700064761078007599826040305064540943850444170690240081294255521200177593341156764782270284271734683454589467338748131060940531895882426266385984464952958907267599326413287964651592279964822512677002587961149927977564894040979712994505156191705714703697108152681653591429749333408836467185036903171224342315285665312451879284576231573817368089436490654233970380246967951980199695608745302421663602567268752840042470521283251194459284785852991875800187450016136642474302286722435453373704470254386409884711181942676314351523533858404076814412491604735753148503063031867362631174657802407201548448765301037264239457154215095807547172006503573095029667183276705940741434940803962848477096366857987148840788669825651803616181228469502794524476567074373450593968162362295474092384828852937082316574717256729823792899592709896886455198595770188899249765849971073580645395326997701388753782255099943495665773597436589446680124380471604913490523641501437266649174059207040678495726313613712286085064165988016800313073307864057203801798646406005977429346648259216168590917959580890363658692662016755190590172056827820446448763535516144675985100343624300420073251973291283774315230694068188878175643398077012963276348008293977534561227184273506557815441697796371795065740346366368495156368780750930045128833892015329841156028181924702140478318264018522318068602223253610002075067199202882063363541532951229464412876354169624384044263004830111292402120197023585034512965426673539538507570695172328174316500223834479611531394805568976393735728030477545017173311163327087802051238488213097142627826828255322788773775976712374921544627789327927586545070057848266109709456451978186773695747615874760992869479002376312178842804306990481300290505321690775090241737365577555480568269825161695122380318131734335059914866884496244593471861594638736510898040383716109210209091068519247791242922596815627159264411244222247422749976074183379979468521440599910271440892430425057969384932739871760889886666583765743823525286521200265365553061992071628937912511215235587127787327898557638365726938299922673897399533847817907836284691295961110050474184046822751055975897988363389958230440474628257465247675299680438945566169925836698745191028658242369360515787178124200067953123245226069445118463377541014179383232812926906973664316811824735058384072979536880295243989912411579659087773532684294088374986009003002329931500188114860771294712608994480754868396339121406049644432934398768820051568174443916409744398362464583195306658395203778064223388775201636313978373016084301636)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421296577035810418572460437689943299209236285352430027698864659464, 51427804813941700593713771154664138517720066764467521163107367, 6277808204826867748256075580403313035653607164202277411884, 51427804813941700593713771154664138522563002085339456355441709, 51427804813941700593713771154664138517725527775334675463805998, 2535564769898696755903724461104, 251486382688251731331980337, 20771346595013665959522229243354162, 126945771375725736804621363, 246086462363988876999107623070539450240297151293696755496157236197612916677684, 246086462363988876999107623070539450240293163609729207789167090860830461500469, 318456518137311499138839488702065697429575240504961482715008880056484586331190, 3644650234838350142494383316027, 18824235325050015615832682490764348, 3031219814338352720284393211210485215417435415759101101063218503769793931801828413, 2337458092001164351764633492542, 369126158530632056445242236332465952262869230581222359056338866575179814542399, 85077082745111564870997555998710242371, 85077082745104311316079868223661808708, 15543100271418910559562875717839777414295189594063595698092910221617757308132814232645, 15543100271418910559562875717839777414295189615841667181032971883273732183765979765830, 2003667656190825802252049918165271257717832, 2297829508062208075816005016650, 2015940299685796880376689648193859176546996468841055782283986699793185695995403340, 43794358579412009349349023222991846597246653871988325189688398, 1393953439065623301539838668838425278028884, 456992261200419896807988309, 30992789678529794610632452932050007, 2535567196311643032720763526232, 1119225957147443014200386002009, 101747891290, 60212208516744200100956, 59768765887296219421791, 266534715395139038791432686183777442912, 19797929651032077652298384639761505, 2337482280554747352785014365282, 59621912706385494449251, 2416724952245188772319488810084, 1818688300370109772279662160124057900751975, 17688360972177268600057402129063016, 1285060425629375262436123669375944691227761, 20771485312007652241940702932769907, 18823423154174188574672089817291900, 18823918384599829795783226015620222, 154207972919339569916723961275236228231, 158213261923366617904213225703501481361621985303700, 2139382853850210652909822811286, 170161549297591588630423411935105784983, 25962752021863400075057739045575833, 1393921535321787573983422891570078608530588, 59179443065590373293214, 93546631764587201218268028649001897096929316740255, 10527215006749675564496711734773736205806476451, 18824265053752961605999608635595942, 2198832996153541711333948333225, 93546632004184540334842781789227558886564625653030, 93546632004184540334842781789227594981332342283727, 421296577035810411263703213299006999976069709930172628330013564397, 1897351107350941230415390077755434800039163241216004763818229008637815595027144186, 788477647820488142649891462115943332524232412166151483807203372957830833434377538954301483711749006564863]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2135047783498953263871931711709761972204370800318726548373067438096809259535312053379820347332568955759324519754985314443384486892271562203328658948329037295134242577318737790057094145135767340691212457299368602616547624880898391508650242924067333607810696477996254920167873860434013444697700887284277395042984794846025662137509779825393474859521715847054350300868593245712395514128075134554429499776404627850248722278476784208311768590113891027027430954576438774180083848291016402584314289859085729825354555504315693999328453233652806525258850716788982574915503466589711388005494910363004949623099346963098937632006920295368996187987266985433136648018618015490259531394835431118614597727556631658716622066678057470863224654013540765309529328952218700603738464726684209330826208032287560353647938273048023904783687871285059058584468290505196444184907188068275367132596967729807050446138974331437959599925782207735950290573637861499196224547684949996418937972586908390719099201875246597473097203659214707466266643245947252325844600706961005146571047873433509539870243799678230917739023116595769559496002152915366610012475334196290452671917884450924017228302212916591318745952799342368786922693002845498246567091809687856237021205552379286451874647232854075371166068282280305371906941772712865257680133516895276153399414701417433121633889948549101438373613151164816445283077551511980987771758004651154709345499624601274289833774851045303827738635689876241969101461963479919923183275031942899741252151674414931934027487873423173875238576786998272707720202395676059140466231970669139566822126370986225422400128473112210000477165687207279771224499560288972191358265911787527882899752543733205399436716152679963319165858337442407282544934516077751295519933684582330669367652149589760102749462621137690766757352719817101803424536053459149897431663100137580187140390245952404779266915023690646263228711966678752519686186723442896699613837691227923915591068982570582309226619339984309358317334558485678517452856860878874237888485743804541787729489173625522433688602153194338396307467257123438042714612369617311208742245289777741258209380900721215089791856572366616664094707893588634944558455673722955882993881580215967822359094207828841736982640348266462730393095309244989958251603867358674778411050714585178492630384865547506132791210433256984143065430157986203429007009071431117385198313840474930305495828265036989224547069149234964709319799501896739819489960383847720355234815300134526640092818338299757568604042118720247920553261725305756267310655680431013670986996627245897872295059686250460042088550364033619262373530912703297541983833292732908612163516955011698231637700834070253082397246004640182286634696229181864689053749404478353168857293579281321436217987170228800532191253139925177024488935428814473571131821572942551852103638217442165492701425074112996900112074998899598800616898062913617821639725412121448240728826193373578268776452022784546470523814147381424236495551141081530621288899235832314101009042617669100405969278898767153813602884034074330880429894860940352778603348495668)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51427804813941700593713771154663940426766322012960525919198738, 2179035620732868011873547525652, 170161549297591588629378572422432431638, 1228168307530111890356369235479, 2535569614457565388069080407807, 3451276369422187200805426062691949723392274204096296203209303202406158, 51427804813941700593713771154663940426766322373248496108838679, 696982702600493519017820012839601997618969, 46773717399171625735992278549304749898944933273371, 1285060423194693734070072814740188070420260, 1104521099067983236546137101994110035172086524619825011, 28272734691961724019279927077646073885812230028327059776432919115284914106, 15543100271418910559562875516972521881920825272037522692124936655058418661912238890987, 28272734691961724019279927077646073885812230028327059481285013935932088307, 1043079802253014755769868925997411996286168619282570504783198801568491382989522949909732696063]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11602395340959986077400271859340719769000153121381548357644031726352540699719919034452355475947679853427163109482040173358804119810701689792016497048596986292750605492674527030734922085587731048330191773504809057988000206285354003048596289157465820116791129917738797247105579766964814340680887947304838223119266922841647351898997312645091607786363352227742024615016578395262598857553650543566662806773864888904937497114514609258518052311512904495837640057969872961743009242421806045377430340555393536577631379654403880308655145517235346684983430962779521679265104471782150222455539404358160581905367186329023190257703399825331701313102478881974135986172926384201109960538417391500160534304623894417835547741648107979188580004773736349456375403812445073143710673408158275387544489079643556928189076230615293414357178469500603506897354540892794856326270922559556670982434342926705396935835589975394817224303181939134159091425703188635898637360613189173680035141653704757206823265301646074928340326242854879244039128748866370264735195094727985680415753956944067800183894327430145322118499799191526182519213760117130951750953956356325539720452664347854625245035203438249106973218225595327699604285570515029191633129613181911530423869483798408516252849021619184293031290667242875110026870960620310874227368222025432207668678347453020813652648119541113000851910861750591179167609907500711359245987203176716533950600388470281514406623839443094495169526165941046677873678410987907568029473802943265911881189056709134070667522860508197659938716646758136248335618354059474602841764255886781415298967096687454199390259267897098187525031315619630024465049584099494639760274318046103106830248957025666319807764272665419776581187149275941327961625172432048202991066188359611612767191138519355114458136673482118871313141172747395196645257249349306502386309159883949649577023272677912206058401194644681468148652283678376633225645978940465944659929429376311468771457965674949959506356318723115776991206421540014095127005854072577461830264365702414143133191058361389303134700564418399261918220518871925501209728958910581216753009649415743452455679533126536433525388456646329628345751307699707842999732238630933700875334493630145086703130026723689214527961868457172385041600017681056594813398303560831542866247444572454331672133939443238478496827629568528300769965132407024536555810582536845398928979846574694991780751481782938441299768707090652682926945161596582500926638096613035289516408319816214708550656665250397141012733231283481928899413928373039677300306980256859728475009240096258614563997015572141558364451816654484383860217515614888793308922624280111279480621966983476936665118746643511011686568126150972400841005107824138637551213231456622566571102929788972384814828184691830090673022742777876127742382867035720413364689)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6277808204826867748256075580403313040376748268408196046929, 1897351107350941230415390102284344381766993806161347595212276143176389479281467701, 6277808204826867748256075580403316669663018349515747631543, 6277808204826867748256075580403313040376261879648440033721, 127329077423463715303939076235038899208803452895048327423858776132242845969312678188360141, 421296577035810418937835847024663195341713172689931054623285092840, 231610242596553740201760136761833948087234724275936516793601218795784754471422, 9724257500544557222062884615625634324922769919]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11694719287336528917559018874626628928450837141037054244173987979210395209657766287847925926617843813634081105252777726644863472620892525538228242777003999451871329993801164745643567854403818289222771916846739563658114206605626896261587492584083202345202002640963795079100604313164039183515438812761945077547511116421724913828794245099999127005968124608469437953279623456562781699734949119242299298118499380422296842554051526798679244086908767378989588763759953275420093470370107368916815873942125754903279103613092119503600536055820460896768463412675608321609268655095037927317319515654055910396854211658396279636471833948140228886240652602908956984563509726605542403482427776191307755512786200893329555329571508800410655340451315185532833750832082119849810444998646173222842187881552362218065748466098264728941570835842358893289322631966348866894729901976624867012312111018543279466277473463350604337780827809451378837664150367646020743016781003876118243233285639255179133170174663131708999885387313117299250887782861501526554659390484060110490912023453157175249333820376575547143683557462112364971966939099901723687414623110851785061774024348162104034381561945052356445774637991597532747446430368594161679089236038204587438128610669614010219504737508747445076194823975384974633006069467311321300966599651320611395503789816755104736358773496540870465101337608692859021697017618642447260113289126021653377234475383354012053326524189365372756215359551723087839104332477869463017845937652927114331157000602874519929775814071720663614477102767792718080640524022420881804197815822837771280325593276221063174148595584407621026052929305176313510414889796391610091216415863161443417339939849337764213246833354900271575093893113806788041574284766453053926867256062165955880809089955673202618803530693735053136482752675653302615941591513508656749083515301105923927447623572667196675629778568764169366428966392440103816037317658233132118875527175228823128099029823785679548393449662519120115844674378953523241693589845709775612814323312047006121152986129722256997551160636796592669942805360600862824097896155992015216194332421297719805667786485429970240450248164845443183316202834248552377213212693289829396597736782217305561792036000995409376661712549055082193801950868176921659099065500467907122014777598804147118601387894412905108682391126722694004582829510149703825097290747870378528957687272447330620270252442791635398681942865891613036690032437828884004159685448452747309218170921322849749703792905680478931859930974870569751994567539623997447606295452210077903858780734740947227560107422372256665268267474724841265348115175616645720977731767120000358617129810220724103027879081734429784729065344687550689035796565309446941009922823039488567949617451461276447161623854824315620288284687569066380009316760626569601049822380)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93546632004184540335179501479913488530927208112727]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 88 s9 8704 (Replay.Compact.unpack 88 8704 23843188042260242824820817382699709109056025127994239695654526807764368293552268872485565712093392982193453407160945558838551351639952608758111104934714061861373953288637220278047637936538454143375172172802707160918204847351435409476982704896985021895559064545688187980595522553915173870055804858410214862659339497783756535705778247023660961290560829233387107931968821370108223366716293915946316697428147629416826303738921538228351617986131446967441149916361443170111062922712077632)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert000356.Roots f) : Sat f 115792206567425340030221919006252407858530594696861082391507546213002699079680 := by
  have h := (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))) 8791
  rw [show get s10 8791 = 115792206567425340030221919006252407858530594696861082391507546213002699079680 by decide +kernel] at h
  exact h
end Public000356
open Q7.Orbit000356
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit9 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 12 = false := by
    have eq : assign z 12 = true ↔ Seen z 11 0 := cell (x:=11) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792206567425340030221919006252407858530594696861082391507546213002699079680 : Nat).testBit i → i=24 ∨ i=29 ∨ i=30 ∨ i=93 ∨ i=120 ∨ i=124 ∨ i=160 ∨ i=188 ∨ i=218 ∨ i=232 ∨ i=236 ∨ i=256 := by
    intro k hk
    have bound : k < 258 := by
      by_contra! e
      have lt : (115792206567425340030221919006252407858530594696861082391507546213002699079680 : Nat) < 2^k := lt_of_lt_of_le (show (115792206567425340030221919006252407858530594696861082391507546213002699079680 : Nat)<2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 258, (115792206567425340030221919006252407858530594696861082391507546213002699079680 : Nat).testBit i.val → i.val=24 ∨ i.val=29 ∨ i.val=30 ∨ i.val=93 ∨ i.val=120 ∨ i.val=124 ∨ i.val=160 ∨ i.val=188 ∨ i.val=218 ∨ i.val=232 ∨ i.val=236 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit11,bit10,bit7,bit8,bit5,bit9,bit4,bit3,bit2,bit0,bit1,bit6] at ok
