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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738254851) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9329238147) (leaf 58638879653990817760051331)) (.fork (leaf 7147429601283) (leaf 20341569134595))) (.fork (.fork (leaf 11545744547843) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 79187223900077411688054791))))))
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 4] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 4] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩⟩⟩
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 7305658333200028598407) (leaf 1122313)) (.fork (leaf 13745036271623) (leaf 40133315338247))) (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 110512261111941))) (.fork (.fork (leaf 110512261177481) (leaf 6198790635083801870468)) (.fork (leaf 7379382255801213173892) (leaf 1138699))))))
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 6] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [2, 7, 11] (by decide)), (m.upC 3 0 [2, 7, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [7, 11, 19] (by decide)), (m.upC 3 0 [7, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩⟩⟩
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkLLLLL m, linkLLLLR m⟩
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8247209713667) (.fork (leaf 23640372502531) (leaf 41232558546947))) (.fork (.fork (leaf 23640506720259) (leaf 41232692764675)) (.fork (leaf 23641312026627) (leaf 80396297311661228071944203)))) (.fork (.fork (.fork (leaf 78624544874627) (leaf 85221614641283)) (.fork (leaf 94017707663491) (leaf 111609893707907))) (.fork (.fork (leaf 85221748859011) (leaf 94017841881219)) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 15944059559947) (leaf 24740152582155))) (.fork (.fork (leaf 42332338626571) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 95117487743115)) (.fork (leaf 112709673787531) (leaf 112711552835723))))))
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨⟨⟨⟨(m.upC 4 0 [5, 6, 0] (by decide)), ⟨(m.upC 4 0 [5, 0, 20] (by decide)), (m.upC 4 0 [5, 0, 36] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [6, 0, 20] (by decide)), (m.upC 4 0 [6, 0, 36] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [5, 6, 0] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 20] (by decide)), (m.upC 4 1 [5, 0, 36] (by decide))⟩⟩, ⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 20] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)), (m.sepC 5 (by decide))⟩, ⟨(m.upC 5 0 [4, 7, 13] (by decide)), (m.upC 5 0 [4, 7, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [4, 7, 37] (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 21, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.upC 5 1 [4, 7, 21] (by decide))⟩, ⟨(m.upC 5 1 [4, 7, 37] (by decide)), (m.upC 5 1 [4, 21, 37] (by decide))⟩⟩⟩⟩⟩
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794)))) (.fork (.fork (.fork (leaf 7527046286980976582788) (leaf 1171471)) (.fork (leaf 25839664226315) (leaf 43431850270731))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43433863553039) (leaf 43433863536651))))) (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (leaf 87420906365067))) (.fork (.fork (leaf 113809185431691) (leaf 87420906365063)) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911371) (leaf 113810124955787))) (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198828687) (leaf 1187857))))))
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 1, 37] (by decide)), (m.upC 5 1 [7, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [7, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [7, 4, 22] (by decide)), (m.upC 6 0 [7, 4, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 2, 22] (by decide)), (m.upC 6 0 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 0 [7, 22, 38] (by decide)), (m.upC 6 0 [4, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 4, 14] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 4, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [4, 14, 22] (by decide)), (m.upC 6 1 [4, 14, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.sepC 7 (by decide))⟩⟩⟩⟩⟩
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
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9346855575561) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (.fork (leaf 97316511015053) (leaf 97316511015049)) (.fork (leaf 97316510998665) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1220629)) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 7822122132367603810436) (leaf 1237015)))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615985488007)) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (.fork (leaf 7896026202252887867526) (leaf 1253401)) (.fork (leaf 31337759285257) (leaf 48932092846101))))))
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨⟨⟨⟨(m.upC 7 0 [6, 5, 3] (by decide)), ⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 1 [5, 3, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 27, 43] (by decide))⟩⟩⟩⟩⟩
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 1269787)))) (.fork (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776331)) (.fork (leaf 8043618171440365453450) (leaf 1286173))) (.fork (.fork (leaf 33537050976269) (leaf 51129237020685)) (.fork (leaf 51131384569877) (leaf 51131384569869))))) (.fork (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 87421577519247)) (.fork (leaf 122606218076303) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))))))
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨⟨⟨⟨(m.upC 11 0 [3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [14, 4, 28] (by decide))⟩, ⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [9, 5, 29] (by decide)), (m.upC 13 0 [9, 5, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 29, 45] (by decide)), (m.upC 13 0 [5, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [13, 11, 7] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)), (m.upC 15 0 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 31, 47] (by decide)), (m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkLLRLL m, linkLLRLR m⟩
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 125906229469349) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 6641602578041397330052))))) (.fork (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56627600613383)))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628003266567)) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 127005875314855))))))
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)), ⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.upC 18 0 [22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005875298439) (leaf 8486322024707362447522))) (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670)) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 101716705222821) (leaf 101716168319113))))) (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 25841543503883)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 90068884532266470469812234)) (.fork (leaf 102816082665643) (leaf 96218878664843))) (.fork (.fork (leaf 129204361732267) (leaf 129205167038635)) (.fork (leaf 8633913991695816810658) (leaf 8633913991695749628042))))))
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)), ⟨(m.upC 18 1 [26, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 28] (by decide)), (m.upC 20 0 [21, 22, 4] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 4] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)), (m.upC 20 1 [21, 28, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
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
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 59927477723149))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 97318390292621)))) (.fork (.fork (.fork (leaf 95119232770189) (leaf 97318390243469)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585063)) (.fork (leaf 61026049777679) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510351) (leaf 97318524477583)))) (.fork (.fork (.fork (leaf 131403519221927) (leaf 131403519221903)) (.fork (leaf 131403384971431) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))))
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨⟨⟨⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 29, 5] (by decide)), (m.upC 21 0 [29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 22 (by decide)), (m.upC 22 0 [18, 30, 54] (by decide))⟩, ⟨(m.upC 22 0 [18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [23, 20, 6] (by decide)), (m.upC 22 1 [23, 18, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)), (m.upC 22 1 [23, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416622121) (leaf 26941189333009)))) (.fork (.fork (.fork (leaf 62125695688745) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 62125695688721))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 35737416572945) (leaf 62126769446953))) (.fork (.fork (leaf 62125695639569) (leaf 62126769446929)) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783081) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 132503030849681))))))
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨⟨⟨⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 19] (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)), (m.upC 23 0 [22, 21, 55] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)), (m.upC 23 0 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 0 [22, 31, 55] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 7] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 55] (by decide)), (m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)), (m.upC 23 0 [21, 7, 55] (by decide))⟩, ⟨(m.upC 23 0 [19, 31, 7] (by decide)), (m.upC 23 0 [19, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)), (m.upC 23 0 [31, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 21, 19] (by decide)), (m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)), (m.upC 23 1 [22, 21, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkLRLLL m, linkLRLLR m⟩
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 106114751733905)))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 7084346957107568115856))) (.fork (.fork (leaf 8855234388183685070992) (leaf 8855301943827497287824)) (.fork (leaf 8855301943827363070096) (leaf 50))))) (.fork (.fork (.fork (.fork (leaf 178) (leaf 3691421747)) (.fork (leaf 3959873587) (leaf 757653760568577280690654298130))) (.fork (.fork (leaf 12282405043) (leaf 12550840499)) (.fork (leaf 12550856883) (leaf 73146875095234585264668818)))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538930286643)) (.fork (leaf 31339638579237) (leaf 33538661834789))) (.fork (.fork (leaf 33538661834773) (leaf 29140480991253)) (.fork (leaf 101716973740197) (leaf 134702591025331))))))
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨⟨⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), (m.pinC 24 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pinC 24 1 (by decide)), (m.upC 24 0 [25, 26] (by decide))⟩, ⟨(m.upC 24 0 [26, 28] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 26] (by decide)), (m.upC 24 1 [25, 28] (by decide))⟩, ⟨(m.upC 24 1 [26, 28] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 27, 29] (by decide))⟩, ⟨(m.upC 25 0 [24, 27, 17] (by decide)), (m.upC 25 0 [24, 29, 17] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 29, 9] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 27, 57] (by decide))⟩⟩⟩⟩⟩
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134702322573477) (.fork (leaf 9002857885867424645268) (leaf 34638441930803))) (.fork (.fork (leaf 31339772796967) (leaf 65424767508531)) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258023)) (.fork (leaf 105015777091763) (leaf 101717107957927))) (.fork (.fork (leaf 101717107957911) (leaf 135802102669491)) (.fork (leaf 135801968418983) (leaf 135801968418967))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 1515577)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305)))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 136901614297257))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))))))
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨⟨⟨⟨(m.upC 25 1 [24, 17, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.upC 26 0 [27, 24, 30] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [27, 24, 18] (by decide)), (m.upC 26 0 [27, 24, 58] (by decide))⟩, ⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 30] (by decide)), (m.upC 26 1 [27, 24, 18] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 24, 10] (by decide)), (m.upC 26 1 [27, 24, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 18, 58] (by decide)), (m.upC 26 1 [24, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 19, 59] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩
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
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084382990303170461848) (.fork (leaf 1531963) (leaf 34638710399027))) (.fork (.fork (leaf 33539064487979) (leaf 67624059232307)) (.fork (leaf 34638576115755) (leaf 34638576115739)))) (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924949035)) (.fork (leaf 105015911276699) (leaf 138001528610995))) (.fork (.fork (leaf 102816351084699) (leaf 138001260109995)) (.fork (leaf 138001260109979) (leaf 9224227824150619963546))))) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 33539064438813) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 33538661785629) (leaf 1564735)))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823216705583)) (.fork (leaf 69823216672815) (leaf 106115691405487))))))
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 24] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [29, 24, 20] (by decide)), (m.upC 28 0 [29, 24, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 24, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)), (m.upC 28 0 [24, 20, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 24, 12] (by decide)), (m.upC 28 1 [30, 24, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)), (m.upC 28 1 [24, 20, 60] (by decide))⟩, ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)), (m.upC 29 0 [28, 31, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 21, 13] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [25, 21, 13] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)), (m.upC 30 0 [31, 28, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [28, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691405471) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))))) (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 35738356260921)) (.fork (leaf 70922862583869) (leaf 70922862583865))) (.fork (.fork (leaf 70922862567481) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 9445602264933595545776)) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))) (.fork (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)) (.fork (leaf 1613893) (leaf 46734412161093))))))
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)), ⟨(m.upC 30 1 [31, 28, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)), (m.upC 30 1 [26, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 63] (by decide)), (m.upC 31 0 [30, 27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [29, 27, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkLRRLL m, linkLRRLR m⟩
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 97926681115943860034904130))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 8412670170696942895236)) (.fork (leaf 8412670172895966150788) (leaf 1630279))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 98531217821732469624815622))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 127008023044231) (leaf 8486466157489704943750))))))
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [37, 41, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 50, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 99135754527527676485877828))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 119311039013001)) (.fork (leaf 8560262142083443769540) (leaf 8560226109437932765320))) (.fork (.fork (leaf 8560262142083443769480) (leaf 8560262142083443753096)) (.fork (leaf 1663051) (leaf 50033081294923))))) (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 43435877294091)) (.fork (leaf 50033081278475) (leaf 99740291233316286277107722))) (.fork (.fork (leaf 129206509478091) (leaf 113813212455051)) (.fork (leaf 8043708269824413548682) (leaf 8634058123378647646346)))) (.fork (.fork (.fork (leaf 8634058124478159274122) (leaf 1679437)) (.fork (leaf 51132458688581) (leaf 59929625468941))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 114912724082885)) (.fork (leaf 121509793849541) (leaf 112713566560397))))))
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨⟨⟨⟨⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 43, 51] (by decide))⟩, ⟨(m.upC 35 0 [34, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.upC 35 1 [39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.sepC 36 (by decide)), (m.upC 36 0 [37, 38, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 36 0 [37, 38, 52] (by decide)), (m.upC 36 0 [37, 38, 4] (by decide))⟩, ⟨(m.upC 36 0 [38, 44, 4] (by decide)), (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 38, 52] (by decide)), (m.upC 36 1 [37, 38, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 38, 32, 44, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.upC 37 0 [45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 1 [36, 33, 45] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩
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
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121509793849485) (.fork (leaf 121510062301325) (leaf 121509793800333))) (.fork (.fork (leaf 8707854109071898132676) (leaf 8117504253868195217548)) (.fork (leaf 8707800064226900869260) (leaf 8707854109071898132620)))) (.fork (.fork (.fork (leaf 8707854107422429315212) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 61029271330887))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (.fork (leaf 131405666967695) (leaf 131405532717255)) (.fork (leaf 131406606491851) (leaf 131405532717199))) (.fork (.fork (leaf 131406606491847) (leaf 131405532684431)) (.fork (leaf 8781650092566125297862) (leaf 8191291231262545068174)))) (.fork (.fork (.fork (leaf 8781587041621250719886) (leaf 8781650092566125297806)) (.fork (leaf 8781650092566125265038) (leaf 1712209))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 62127843434573) (leaf 44535523155985))))))
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)), ⟨(m.upC 37 1 [39, 45, 5] (by decide)), (m.upC 37 1 [33, 45, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [34, 46, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 38 1 [39, 54, 6] (by decide)), (m.upC 38 1 [36, 34, 54] (by decide))⟩, ⟨(m.upC 38 1 [36, 46, 54] (by decide)), (m.upC 38 1 [36, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 0 [38, 37, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 55] (by decide)), (m.upC 39 0 [38, 37, 7] (by decide))⟩⟩⟩⟩⟩
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (leaf 53331750395977)))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62127843385361))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (leaf 132506252353743)))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))))))
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨⟨⟨⟨(m.upC 39 0 [38, 35, 47] (by decide)), ⟨(m.upC 39 0 [38, 35, 55] (by decide)), (m.upC 39 0 [38, 35, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [38, 55, 7] (by decide)), (m.upC 39 0 [37, 35, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)), (m.upC 39 0 [37, 35, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 55] (by decide)), (m.upC 39 0 [37, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 35] (by decide))⟩, ⟨(m.upC 39 1 [38, 37, 47] (by decide)), (m.upC 39 1 [38, 37, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 37, 7] (by decide)), (m.upC 39 1 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 1 [38, 35, 55] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRLLLL m, linkRLLLR m⟩
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 82)))) (.fork (.fork (.fork (leaf 210) (leaf 5839167571)) (.fork (leaf 6107619411) (leaf 836881924263577371784019197970))) (.fork (.fork (leaf 14430150867) (leaf 73148055830988085085618322)) (.fork (leaf 1744981) (leaf 48933972369477))))) (.fork (.fork (.fork (.fork (leaf 51132995625029) (leaf 51132995624981)) (.fork (leaf 46734814781461) (leaf 121510599237843))) (.fork (.fork (leaf 119311307530437) (leaf 121510330785989)) (.fork (leaf 134705007206611) (leaf 121510330785941)))) (.fork (.fork (.fork (leaf 134704470319301) (leaf 117112149942421)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721043) (leaf 48934106587207)) (.fork (leaf 65426915254355) (leaf 52232641470535))))))
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.pinC 40 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 40 1 (by decide)), (m.upC 40 0 [41, 42] (by decide))⟩, ⟨(m.upC 40 0 [42, 44] (by decide)), (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 42] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 43, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 1 [40, 43, 45] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)), (m.upC 41 1 [40, 45, 33] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [40, 33, 57] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 40, 46] (by decide)), (m.upC 42 0 [43, 40, 34] (by decide))⟩, ⟨(m.upC 42 0 [43, 40, 58] (by decide)), (m.upC 42 0 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232641470487) (.fork (leaf 65426781003847) (leaf 47834326425623))) (.fork (.fork (leaf 122610110882003) (leaf 119311441748167)) (.fork (leaf 135804250415315) (leaf 119311441748119)))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 135804653068499)) (.fork (leaf 122609976631447) (leaf 118211661586583))) (.fork (.fork (leaf 135804116164759) (leaf 9076798002144061472918)) (.fork (leaf 1777753) (leaf 53332287348809))))) (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 48934106505241)) (.fork (leaf 53332287332425) (leaf 53332287332377))) (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 103972048137830297584173128) (leaf 123709622509769)))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 8265118743802991411352) (leaf 52233044189267))))))
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨⟨⟨⟨(m.upC 42 0 [40, 46, 10] (by decide)), ⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 40, 46] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩, ⟨(m.upC 42 1 [43, 40, 58] (by decide)), (m.upC 42 1 [43, 40, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [40, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 47, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.upC 44 0 [45, 46, 40] (by decide))⟩⟩⟩⟩⟩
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
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51133398278219) (.fork (leaf 67626206978131) (leaf 51133398278171))) (.fork (.fork (leaf 52232909905947) (leaf 1810525)) (.fork (leaf 53332555817037) (leaf 53332555816989)))) (.fork (.fork (.fork (leaf 51133398229021) (leaf 53332555767885)) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (.fork (leaf 51132995575837) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 1826911)) (.fork (leaf 53332690034767) (leaf 69825498701915))) (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (leaf 69825364451407)))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 105785658228184424664186910)) (.fork (leaf 105785658223678075989245982) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 123710025097375))))))
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨⟨⟨⟨(m.upC 44 0 [45, 40, 36] (by decide)), ⟨(m.upC 44 0 [45, 40, 60] (by decide)), (m.upC 44 0 [45, 40, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 40, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 37] (by decide)), (m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [44, 37, 13] (by decide)), (m.upC 45 0 [47, 41, 37] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 13] (by decide)), (m.upC 45 0 [47, 37, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 1 [47, 41, 37] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [47, 44, 38] (by decide)), (m.upC 46 0 [47, 44, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 42, 38] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩, ⟨(m.upC 46 0 [47, 38, 62] (by decide)), (m.upC 46 0 [44, 38, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩⟩
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (.fork (leaf 140202699579551) (leaf 140202699514015)) (.fork (leaf 9371954918371161194702) (leaf 1843297)))) (.fork (.fork (.fork (leaf 70925010329693) (leaf 106390194929471083827036192)) (.fork (leaf 123710025212113) (leaf 123709890961617))) (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))))) (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 7181492323) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (.fork (leaf 15772475619) (leaf 73148646198864834995962018)) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (.fork (leaf 57731139264581) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 55531981545509))))))
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 46 1 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), (m.sepC 47 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [46, 45, 63] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 52] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRLRLL m, linkRLRLR m⟩
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (.fork (leaf 125909316706469) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 56631493189671)) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 9076870068535266164902) (leaf 62129454243913))) (.fork (.fork (leaf 62129454243881) (leaf 57731273269289)) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 62129453998121)) (.fork (leaf 108807751488355205487820840) (leaf 108807751456828358694338600))) (.fork (.fork (leaf 1925227) (leaf 61030211084387)) (.fork (leaf 67627280851043) (leaf 59930565173323))))))
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.upC 51 0 [50, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 35] (by decide)), (m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 48] (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59930565173291) (.fork (leaf 61030076801067) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 131407411962027)))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 9224444023324234301610)) (.fork (leaf 62129722712141) (leaf 62129722712109))) (.fork (.fork (leaf 59930564993069) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 62129722466349))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 110016824868412175078228012)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 61030076637231) (leaf 69826438094895)) (.fork (leaf 140203907735787) (leaf 132507192090831))))))
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨⟨⟨⟨(m.upC 52 0 [53, 48, 20] (by decide)), ⟨(m.upC 52 0 [54, 48, 20] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 36] (by decide)), (m.upC 52 1 [54, 48, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))⟩, ⟨(m.upC 53 0 [52, 55, 37] (by decide)), (m.upC 53 0 [52, 55, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 37, 21] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 52, 38] (by decide)), (m.upC 54 0 [55, 52, 22] (by decide))⟩, ⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)), (m.upC 54 0 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 62, 22] (by decide)), (m.upC 54 0 [55, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [52, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 52, 62] (by decide)), (m.upC 54 1 [55, 52, 38] (by decide))⟩⟩⟩⟩⟩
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
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 131407411798191) (leaf 140203773452495))) (.fork (.fork (leaf 140203773452463) (leaf 131407143362735)) (.fork (leaf 140203773255855) (leaf 9372026984762366017742))))) (.fork (.fork (.fork (.fork (leaf 9372026984762366017710) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 70926084202605) (leaf 70926084202601)))) (.fork (.fork (.fork (leaf 70926084186217) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507191877809)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))))
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [52, 62, 38] (by decide)), (m.upC 54 1 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [52, 38, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)), (m.upC 54 1 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 63] (by decide)), (m.upC 55 0 [54, 51, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [53, 51, 63] (by decide)), (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464107209818288) (leaf 9445818463007429755056))) (.fork (.fork (leaf 2007157) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 2023543) (leaf 113038991888536552793096246))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 9372058511608756486326) (leaf 136905775554745))) (.fork (.fork (leaf 136905775325369) (leaf 136905641107641)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 114248065300118170422165562)) (.fork (leaf 140204713140459) (leaf 140204713140411))))))
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.sepC 57 (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩, ⟨(m.sepC 58 (by decide)), (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [59, 42, 26] (by decide))⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.sepC 60 (by decide)), (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62, 52] (by decide)), (m.upC 60 1 [61, 62, 28] (by decide))⟩⟩⟩⟩⟩
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRRLLL m, linkRRLLR m⟩
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067163835) (.fork (leaf 9372076526007534436538) (leaf 139105067245789))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))) (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 70927023726655))) (.fork (.fork (leaf 70927023595583) (leaf 69826438225983)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))) (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926084087873) (leaf 116061638510497148659695712))))))
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 52, 28] (by decide)), ⟨(m.lowC 60 1 [62, 56, 52, 44, 28] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 54, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [63, 46, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 55, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)), (m.upC 63 0 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩⟩⟩
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116061638510497148659695680) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3260675) (leaf 3285391)))) (.fork (.fork (.fork (leaf 3293443) (leaf 3318163)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3391749) (leaf 3424517)) (.fork (leaf 3482023) (leaf 3547567))))) (.fork (.fork (.fork (.fork (leaf 3358983) (leaf 3383707)) (.fork (leaf 3391755) (leaf 3244303))) (.fork (.fork (leaf 3293455) (leaf 3326223)) (.fork (leaf 3375377) (leaf 3408145)))) (.fork (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (leaf 3522833))) (.fork (.fork (leaf 3211543) (leaf 3277079)) (.fork (leaf 3293463) (leaf 3326231))))))
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨⟨⟨⟨(m.lowC 63 0 [62, 61, 59, 55, 31] (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩, ⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 0 5 (by decide)), (m.conC 5 (by decide))⟩⟩, ⟨⟨(m.bitC 1 1 (by decide)), (m.bitC 1 2 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.conC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 2 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 4 1 (by decide)), (m.bitC 6 2 (by decide))⟩⟩, ⟨⟨(m.bitC 6 4 (by decide)), (m.bitC 6 5 (by decide))⟩, ⟨(m.bitC 7 0 (by decide)), (m.bitC 7 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 2 (by decide)), (m.bitC 7 3 (by decide))⟩, ⟨(m.bitC 7 4 (by decide)), (m.bitC 7 5 (by decide))⟩⟩, ⟨⟨(m.bitC 10 1 (by decide)), (m.bitC 10 3 (by decide))⟩, ⟨(m.bitC 10 4 (by decide)), (m.bitC 10 5 (by decide))⟩⟩⟩⟩⟩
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
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375385) (.fork (leaf 3424537) (leaf 3473689))) (.fork (.fork (leaf 3522841) (leaf 3244315)) (.fork (leaf 3391773) (leaf 3178789)))) (.fork (.fork (.fork (leaf 3309861) (leaf 3326245)) (.fork (leaf 3211559) (leaf 3260711))) (.fork (.fork (leaf 3326247) (leaf 3424553)) (.fork (leaf 3522857) (leaf 3244331))))) (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3522863))) (.fork (.fork (leaf 3195187) (leaf 3227955)) (.fork (leaf 3277107) (leaf 3309875)))) (.fork (.fork (.fork (leaf 3326259) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))))))
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨⟨⟨⟨(m.bitC 11 0 (by decide)), ⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩⟩, ⟨⟨(m.bitC 11 5 (by decide)), (m.bitC 12 2 (by decide))⟩, ⟨(m.bitC 13 1 (by decide)), (m.bitC 17 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 17 4 (by decide)), (m.bitC 17 5 (by decide))⟩, ⟨(m.bitC 18 1 (by decide)), (m.bitC 18 3 (by decide))⟩⟩, ⟨⟨(m.bitC 18 5 (by decide)), (m.bitC 19 2 (by decide))⟩, ⟨(m.bitC 19 5 (by decide)), (m.bitC 20 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 1 (by decide)), (m.bitC 21 5 (by decide))⟩, ⟨(m.bitC 22 0 (by decide)), (m.bitC 22 5 (by decide))⟩⟩, ⟨⟨(m.bitC 24 1 (by decide)), (m.bitC 24 2 (by decide))⟩, ⟨(m.bitC 24 3 (by decide)), (m.bitC 24 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 24 5 (by decide)), (m.conC 5 (by decide))⟩, ⟨(m.bitC 31 0 (by decide)), (m.bitC 31 1 (by decide))⟩⟩, ⟨⟨(m.bitC 31 2 (by decide)), (m.bitC 31 3 (by decide))⟩, ⟨(m.bitC 31 4 (by decide)), (m.bitC 31 5 (by decide))⟩⟩⟩⟩⟩
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3260741))) (.fork (.fork (leaf 3293509) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3260743)))) (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3424585) (leaf 3457353))) (.fork (.fork (leaf 3539273) (leaf 3244363)) (.fork (leaf 3391821) (leaf 3359055))))) (.fork (.fork (.fork (.fork (leaf 3457359) (leaf 3539279)) (.fork (leaf 3162451) (leaf 3195219))) (.fork (.fork (leaf 3227987) (leaf 3277139)) (.fork (leaf 3293523) (leaf 3342675)))) (.fork (.fork (.fork (leaf 3277145) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3473761) (leaf 3490145))))))
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨⟨⟨⟨(m.conC 11 (by decide)), ⟨(m.bitC 33 0 (by decide)), (m.bitC 33 3 (by decide))⟩⟩, ⟨⟨(m.bitC 33 4 (by decide)), (m.bitC 34 0 (by decide))⟩, ⟨(m.bitC 34 1 (by decide)), (m.bitC 34 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩, ⟨(m.bitC 35 2 (by decide)), (m.bitC 35 3 (by decide))⟩⟩, ⟨⟨(m.bitC 35 5 (by decide)), (m.bitC 36 2 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), (m.bitC 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 38 3 (by decide)), (m.bitC 38 5 (by decide))⟩, ⟨(m.bitC 40 0 (by decide)), (m.bitC 40 1 (by decide))⟩⟩, ⟨⟨(m.bitC 40 2 (by decide)), (m.bitC 40 3 (by decide))⟩, ⟨(m.bitC 40 4 (by decide)), (m.bitC 40 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 43 3 (by decide)), (m.bitC 46 1 (by decide))⟩, ⟨(m.bitC 46 2 (by decide)), (m.conC 4 (by decide))⟩⟩, ⟨⟨(m.bitC 47 0 (by decide)), (m.bitC 47 1 (by decide))⟩, ⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRRRLL m, linkRRRLR m⟩
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3162467))) (.fork (.fork (leaf 3195235) (leaf 3228003)) (.fork (leaf 3260771) (leaf 3309923)))) (.fork (.fork (.fork (leaf 3342691) (leaf 3539301)) (.fork (leaf 3178857) (leaf 3211625))) (.fork (.fork (leaf 3244397) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))))) (.fork (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3539313) (leaf 3162487)) (.fork (leaf 3211639) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3277175) (leaf 3309943)) (.fork (leaf 3342711) (leaf 3449251))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3277179) (leaf 3342715))))))
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)), ⟨(m.bitC 47 5 (by decide)), (m.bitC 48 0 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩, ⟨(m.bitC 48 3 (by decide)), (m.bitC 48 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 48 5 (by decide)), (m.bitC 49 5 (by decide))⟩, ⟨(m.bitC 51 0 (by decide)), (m.bitC 51 1 (by decide))⟩⟩, ⟨⟨(m.bitC 53 2 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 55 2 (by decide)), (m.bitC 55 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.bitC 55 4 (by decide))⟩⟩, ⟨⟨(m.bitC 55 5 (by decide)), (m.bitC 58 0 (by decide))⟩, ⟨(m.bitC 58 1 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 58 3 (by decide)), (m.bitC 58 4 (by decide))⟩, ⟨(m.bitC 58 5 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 60 3 (by decide)), (m.bitC 60 5 (by decide))⟩⟩⟩⟩⟩
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3473791))) (.fork (.fork (leaf 3539327) (leaf 3178881)) (.fork (leaf 3211649) (leaf 3244417)))) (.fork (.fork (.fork (leaf 3277185) (leaf 3309953)) (.fork (leaf 1179664) (leaf 19))) (.fork (.fork (leaf 147) (leaf 1294366)) (.fork (leaf 35) (leaf 163))))) (.fork (.fork (.fork (.fork (leaf 1376296) (leaf 1409068)) (.fork (leaf 1425454) (leaf 1572928))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1638472) (leaf 1671244)))) (.fork (.fork (.fork (leaf 1687630) (leaf 1835104)) (.fork (leaf 1966192) (leaf 115))) (.fork (.fork (leaf 243) (leaf 2031736)) (.fork (leaf 2064508) (leaf 2080894))))))
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 62 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), (m.bitC 62 3 (by decide))⟩⟩, ⟨⟨(m.bitC 62 5 (by decide)), (m.bitC 63 0 (by decide))⟩, ⟨(m.bitC 63 1 (by decide)), (m.bitC 63 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 63 3 (by decide)), (m.bitC 63 4 (by decide))⟩, ⟨(m.filledC 7 (by decide)), (m.forcedC 8 0 (by decide))⟩⟩, ⟨⟨(m.forcedC 8 1 (by decide)), (m.filledC 14 (by decide))⟩, ⟨(m.forcedC 16 0 (by decide)), (m.forcedC 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.filledC 19 (by decide)), (m.filledC 21 (by decide))⟩, ⟨(m.filledC 22 (by decide)), (m.filledC 31 (by decide))⟩⟩, ⟨⟨(m.forcedC 32 0 (by decide)), (m.forcedC 32 1 (by decide))⟩, ⟨(m.filledC 35 (by decide)), (m.filledC 37 (by decide))⟩⟩⟩, ⟨⟨⟨(m.filledC 38 (by decide)), (m.filledC 47 (by decide))⟩, ⟨(m.filledC 55 (by decide)), (m.forcedC 56 0 (by decide))⟩⟩, ⟨⟨(m.forcedC 56 1 (by decide)), (m.filledC 59 (by decide))⟩, ⟨(m.filledC 61 (by decide)), (m.filledC 62 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128, 2953023489, 36243148803, 37316890628, 37316956165, 28589718409223, 81366276542472, 46182978195465, 151736094461962, 81369497767947, 310099059052556, 327691245096973, 362875617185806, 433244361363471, 362876690927632, 433245435105297, 433247582588946, 433251877556243, 32987764985876, 156133067296789, 50581561643030, 85765933731863, 156134677909528, 85768081215513, 314497105629210, 332089291673627, 367273663762460, 437642407940125, 367275274375198, 367277421858847, 437646166036512, 32988838858785, 94561490014242, 164930234191907, 94562026885156, 164930771062821, 94565248110630, 314498179502119, 340886458568744, 376070830657577, 446439574835242, 340886995439659, 376071367528492, 446443332931630, 446447627898927, 14765690928, 15839498289, 49129623603, 50203365428, 50203430965, 134155721150519, 125358553862200, 134154646884409, 134154646360122, 116558165348411, 406867894505532, 538810364104765, 538809289838654, 138553767727167, 125359090798656, 261699070038081, 138553230331970, 138553229807683, 120956748795972, 261698532642885, 406868431441991, 406868430917704, 543208410681417, 543207873286218, 138554841600076, 134156257693773, 270496236933198, 138554304204879, 138554303680592, 129753915691089, 270495699538002, 420063644323923, 552006114447444, 411263256334421, 552005040181334, 552005039657047, 23356674136, 24430481497, 57720606812, 195735889023071, 204531982045280, 204531980472417, 186935499460706, 486042396954723, 477245229666404, 486041322688613, 486041321115751, 538817880821864, 468444840104041, 208931102888042, 195736425959531, 261707661021292, 208930565492845, 208930563919982, 261707123626095, 191334082908272, 490440443531377, 477245766602866, 477245765030004, 490439906136181, 543218612277366, 490439904563319, 472843423551608, 543216462696569, 208932176760954, 204533592854651, 270504827916412, 204533591281789, 208931637792894, 28725973119, 62016098435, 63089840260, 63089905797, 239721723891849, 239720649101451, 239720648052876, 222119872073869, 538822175789198, 538822174740623, 503629212717200, 261711956512913, 230925093015698, 230925091967123, 244119231500437, 261711418593430, 226518455521431, 543222907768984, 525628573192345, 525628572143770, 543220758188187, 244120844341404, 270509123408029, 239722259910814, 239722258862239, 244120305373344, 270508585488545, 270508584439970, 552019000922275, 525629647065252, 525629646016677, 552017925083302, 452155967554119818597306535, 37488234020042450866344, 456992261200455085206605993, 37488306086433655689386, 1786018534202890658132389954352623206404270, 19311171634843639299034763181101234, 2337507665930563637962456961207, 4161693304923361465, 2337443590943608688558549078204, 25962603507745050016945417319616702, 4053719109960241346, 4485994296852648135, 20771693325835594526642945222512846, 111946928335, 4341995670427078864, 3477187980321657045, 309521907741557948292206806, 4647736807289655513, 303501183946972, 31288488529470414786781, 336094070185633119123738846, 31584104809011551080671, 340930363831959589640016096, 32174472685761461555425, 353021097659576176104050914, 26566410312165588340963, 33650104151658132017380, 33650104160454225039589, 355439244482730615269167334, 355439244482743809408700647, 33945288098829449793768, 33945288085635040743657, 33945288098829180276970, 360275538129065881878466795, 34535655966783267246316, 34535655966782997729517, 5512533501747532016, 409067186688243, 391706724463775440139620596, 391706724463766643239162101, 391706724463775439332184310, 33650680682787769553143, 33650680691583862575352, 394124871286929878497300729, 394124871286943072636834042, 33945864629958817812731, 398961164933265145106600188, 32174833079297652363517, 34536232497912635265278, 6089064631386116352, 479444521849090, 6377330196205408515, 514633189429508, 7295853388183507208, 7278050121679507721, 309520136673916904034275594, 111948501259, 4594096082678911244, 4017690311599034637, 18986633266889553294897129575420179, 4594197247685005589, 170160738040838447601423226419181555992, 2525698735436568861288082116890, 22068380843292189857609920607949083, 108816016638470804534858013, 891420800186055687281920119071, 1393966072005891313585665680595960831709474, 2535607095438987400687659127075, 20771713137713992532636097872105767, 4486080067619557672, 2535609513881102597475895054634, 2535609513881102568887787426094, 2535609513438002375765515538736, 2466257062254388763790718275890, 2535609513438434760918873084216, 37340263730895431340345, 19311171630006165043035786636890428, 4594091681683837245, 170161874024157864153910905540753985856, 170161874024156654637885552544884166985, 227304030166014491901694282, 20771693325834561274770037698171215, 2535602251470702789456286421332, 28337567996603548832086, 309522645683343296409866584, 2297877871589778082501834740057, 2080054402641839279612608376801642921267548, 309521907741522755330183517, 99064254815, 2612389085765177696, 110876397921, 116242288994, 113020539235, 86176993636, 99063206246, 3654553748068777187027413111143, 115170382184, 94768238953, 147561671156635295549850405296306426220, 25962752021863400093069937994633581, 4594197216543314287, 114097164656, 82418962802, 110873776500, 4090308651047897078225923150198, 7007798955369697657, 116243075450, 2703815797897569098311773720956, 696951461847934145683128665702587133333885, 114094018942, 94766666111, 309521760131563365580149122, 298636409267707789789958532, 270832296512713954319896965, 2703815797897605135904885707142, 104969769351, 4341995668552257929, 7223795794145579402, 4341929675571073419, 114632462732, 3496097423040248503044232188301, 4594201648686043534, 22717170354137377494408116401017239, 2436553755900015480045579735448, 106579988889, 696962762638935159074661713173158262215066, 4341995668553306524, 2535592586410186189923180581277, 4594096082683302303, 2703739635128211518904737993122, 435604634599296103630390143554670028919203, 2535609512110035015813855416740, 7097695004579205541, 20771713123205406849302978133266857, 27099824919545168257478287314850220, 3297002176468226478, 473916632307183143742017967, 110335922608, 170161873984474865122256730441585824180, 4341964877123031477, 696973395326858697871029024285763966341562, 2535586541190791994123202630077, 81344893374, 598950139931196099836867516921279926243776, 3044752243523097026, 23466870864039798510019, 29856974740725743986883362989511108, 268412230975930273119015365, 170161711725256070842299627263693197766, 104433029575, 4233764126655451592, 3496097430124663032834954891721, 2535607095586795555842531430858, 110874825163, 2535592586410618522293267632588, 309521759915366393673683406, 7368016548224176592, 1049896478506511800877004755412, 1785982645046865806446095994108585336607193, 30992789678530975436453546179891674, 4486128445322891739, 4341929691677397468, 22068054025910383940408691954782685, 22068054025914073577486797781570014, 2357267557271555189308433830371, 20771663615272139929595682694828518, 113022112231, 1743231160946945009770731672040, 114096050665, 2337514924208424269368581820906, 95303078380, 309521907741557939702272493, 29856974723799453842299890167157230, 36454621705223176131055, 287752387290181791840145904, 114095854065, 36749841810949992124914, 1355839157948910667897976439766868977521141, 107654255094, 128161191223882248307216889, 28189976018622125937146, 104968983035, 4305949273708499452, 1786017203676642385544270626092024005267967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 15655329515927943372474255012615089156941613143209420398237745544399951335741797930218975059227858312519572428385755253631272998982544028124173488478347648125289230518064110396325159683773168308571668587686549063569908524699379670484524627523466531119565191219905607006884864047243616780031088535290955237272483344994142679849050600405203236056074536953751225392075048077822475381098765107858857330387392998603632665250999170569386324874188850877848462238927507763222131620766369816544059739199025601005132897519934559413812707430857999747604921484780526596041943124942972915991682894301863971379369863482564583784300501705202131853190609163153465809581013868432206501764036367176808704044877428953586117290715127795854161265728016226867116099066517841202109819699720401051447181969373446543830119103846787728664511285528695875732561403577066105616293833868164527083716986518591498114814840412986807863442488584595299206650630495211541641478391120238195477028110064687633582137242927669106731033751198287086457746241478752716673783296987779381441444095786064475318727613592248311735909549749418032458391293181839613847080729835272512314500184981629990582531277274826872039627208758182026845923606680788773313368028265623362184891663769359911092038773715443958280172324560166119748687539236328820649576249822217101615712831769435770440788637324559627196797979994883264806923549798026624701829873137635208786336337407839438695067264671503523616041574710922956882126771280734889169981083385839545846919710656308335999495252658912405232088118415130775362816363379142857150695228385936191355927572245594811740657399901815943140162123897131356443209120558952626045078657544936621518153821454177379368278652959554809522266455692241483284145618811491701815845623242971333331283186304174481463021131362765802907001680623704834447599164866794091413654515622771088676703656179853729924346060562131271288234783487328030402270188127791807198959860559392601688733951147656778157097279841481972670559418199067303238727303124998141340298124192995728952417870866438594712170131761068666467236758478205299678474645269033092832011268524691180764372451339489984511434369588696576329428712774851601315578635625034765833904055223437453799293604233325467876817900381588613512927487902550364785590577490449835091775611145316449427838161632501099841260398950480899221088609257128643275717267452086605892745648110151099045333741192643612010146574822962578181991555015387130135671377166125058973627728408154095083093963481120252659844770214227808282855698596393186348934779471863851721182982204880958467279956504559485916464682334297416506474454100993426800026118154749120796199591882031984273473050680238355931288057167266215172147295782482059388135993574598863212324427063105563901141616854871072096534182461030250012945413912532758255321982890092819473831156322402179073573696220845877547322323783164553110849779926354450166821374094175115576943746102296860283535798080411512773189919408294752545045171217896953263573404952406123651192792842286331098695228121120922034108941517518499123491075461935571099751380005886100503370469662523207251518877171551754752502990158853647509503531112107257651743092892478240937666773842279207092152402677084609122787327752433128299311135875283814082216705537374734272885784942330360595739694848493549952803717201853066235349329834904226531513919757039663257823594708356648741718520109452903613213688921799889205192803641816538794757248372360622567641795563402856844896954453549089434964994805260278151898721664212148745235835108569874205263929361945000599690287477999457926557861549417877885105893105580168825724871150646819242145159974664514229416276395250686935018924071207261028714244945050331095902876025009579373509075402867887641393502709838630093089215585031194851129643496526854670630181617613402557248712283937995962549903015679008300531114727150499350736526342200975098011695911553557437519178726454081351106214569961161901627842471479818546333833771714471800314076037610527772175317273757815682060233368056214217912721042710347783288960586621576795255154734919157525856417097581022558872352203777361680813060979313888333512527335106968503948997019075732307970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [7367910982221435393, 2864608259770290690, 2476109802223759482598520623619, 1733320387077744279796490441220, 165507709710553130562362028559650001416, 20528264722758957902355609271538186, 309521317301597208548676107, 479170748154477227142257975611439544766992, 19148773691803441130778553508631060, 26611640604183784937482479762412053, 2535609512110035015813586784790, 7205886961638838807, 2535592586410168171126624588315, 170161873905298692911435617877407273503, 22068054018656829184883491256865312, 2535607095438987380887859663393, 1355841817540776608745359685517108094177827, 37340191666703249609252, 2060145021258005593267347264039, 2535534550886916610467797373480, 297430878405763601687351849, 7097906136584688171, 2535534550886718419098844238383, 6935776549999350321, 24502408681281679704094071817966131, 24502408681281089408283712038572597, 3248479195432207288451746501175, 285334240503034159461438008, 2703815797897605127108792685114, 309521907597407567254327867, 29856826164950110498593756398719548, 2535609513438236602528556880445, 128161191223952625642377792, 1010279977331705073165633163842, 1010229197724338242540376625734, 3188933411691041351, 598959445987807127482523191491029490733642, 696951461847953952723757231786984982450763, 8276213571882738414347464508412493, 40195755687480050210148149633364835029783379448405, 851772872695809532164621668953, 109799772762, 36159726036811086172763, 691506945113063590510663771263918785434206, 128161191223776682304475744, 891420808303145517065596768868, 7224006926151062117, 3308021213146746178520289317478, 287752387182086604690231911, 2535592586410618537685625901672, 3621265772384653930, 696951462983798605926077764982827076817516, 116241502829, 309513052259431098070602350, 3441145982179807856, 287752387290172995747123825, 285338963446048150155301490, 309521907705489559727772275, 1247959630499493302522751160954, 4414031268329296507, 30992789678531565732257304057188988, 20771574467875787367040189879063165, 170156437575715085177603366914865533568, 891386953952941700962467517058, 29517529023205389668995, 4288321017234252665027930886788, 696951461847953957559460510245501681275525, 696951461847934145683128665702586596463238, 268409573888082166668006023, 268405146561409287078220424, 33650194223650679427721, 7205957338973999754, 104433685131, 116241765004, 1881894954818178465303507702413, 246643891332371825853502094, 2535586538386526736710594630287, 229719520333741153487622800, 1633427147808094404879152092446149558276758, 18824334337289323978514790136091289, 3080776642226950811, 15416433932924067207234250722185886, 108816016638576370537599647, 2060180081139792085641148502690, 15416433941386695608565637900079780, 2535573241531217159194674205350, 33208120994192310047399, 115167761064, 99061633705, 2198841459521164076894220915370, 2327595686087580934484217238187, 116242485932, 2198832996892816784291371782829, 1049894052832678383850199585455, 4486009690284397233, 598959445987807122646819913032512791909042, 200723731917083700275662426207553098419, 20771693296819308550322025367868086, 2535609513880904410509552325304, 22068054018656828968695315980227258, 766340952447857187843473130016413831606549920041177790, 180790667199982399157017414188612850374, 766340952447868084189968527341842176609651079060427471, 2535607095438915314496654971600, 4305942676640338642, 3188794843963331285, 3188794843964117720, 3188689286015226587, 3188689286016013020, 3188794843964314335, 20771346653048008763627949691704035, 309519841453954130643522276, 309520136673969680592409317, 287759176700890805498811110, 309520136673969689182343911, 2337443589319682461010925982442, 309517775130387494726537963, 309517775202462693835412204, 268414002115584923433702125, 309517479982482315373712110, 4017683683385217776, 4017421994785968882, 4017487970315473653, 4017487965483635448, 4017683678553379578, 269622632751087438440927996, 4017696907860120317, 4017683691438281471, 4017683683386790657, 4017683691439854339, 3981454775251505926, 3981641704307823367, 3981650495837442825, 3981659314748134154, 32617771131817820164876, 3981650495838098190, 3981615316028756751, 3981628510168290064, 3927616095328932626, 3765255599487980309, 3765255604858655512, 3765255599489815323, 3765220415115891486, 3765176433577038625, 2540322680331572003, 2540335874471105317, 2540335874472022823, 3765220415654728490, 3765180832697291565, 2535528504486444576722788487984, 251482546378110312668205873, 251482546053851139497530162, 251482546378114711788458803, 213996547099471265573409592, 213989463225483389888402237, 32174778890933301056319, 3188649703059755842, 2540322671741637444, 2540322680332489542, 3188689286016144201, 3188689285478355788, 3188794843964248911, 3188649703060542290, 3188645303939502933, 2540197327416071000, 3188911412866323289, 3188924607005856602, 3873498141329134427, 3873427768289989468, 3909597298772939614, 3909597298772153184, 33650680676173249549153, 31288362384668167541603, 33650680676173249680228, 287757110233195782534009701, 251482546378114710714717030, 251480184870609704674923367, 268409573888073368427500392, 268409573779986977370608489, 268409573888082164520522602, 170478908149119656061866861, 3765455743086891886, 3657228582597825392, 34536232491298115261297, 19311171630005722086938034652517235, 3657356142858081140, 3981628525200675701, 213996546775207694356222842, 165642614574912352234804093, 165642614574841983490626432, 2468269474676478850, 2468265076629967748, 3188858635233530757, 2468265085220688775, 2468265085219902344, 3333026599868306313, 2468130936211379084, 2468269483267199886, 252679812396165522761749395, 252682173579406957584356248, 309513052259448694551614361, 309513052259448690256647066, 309512757039468324679848859, 2535586540748286579636283642781, 285334240503047353600971678, 309521907561374371651916703, 309521022117658833593439136, 285334240394947768404546465, 285334240503047360043422626, 170161468049110926119229697732172518310, 280502669871783687829590951, 2297856100298168977932056794027, 280502669871783671723463596, 280502669871779273676952493, 280501489100014571170829230, 309521317193497621741441967, 20771485330145967835733683886363569, 309521317409705596817249202, 309521317409705588227314611, 297431763849446150641554356, 309521317409670403855225781, 309521022045592442388616118, 280497946928765282983089079, 4125765703508956088, 3549128996864398266, 3837500125805417403, 3837500110504465341, 4125765703509087166, 4125730486656177088, 4125730501957129153, 287757110233186986440987586, 3441161349840704452, 3441152553747682246, 3440890865148433353, 3441027209422640075, 3441027209422115790, 3441161366483702736, 3441027204590277587, 3441152553748206549, 3441161349841228759, 3441161366484816857, 3441161366484227035, 2535598628972870446310038639582, 3369068566599308256, 223678138330812397652841443, 3441145973321438181, 31584104806807960851430, 33945288083403802186728, 4161728521776141289, 4161728521776337898, 33945288083427156268011, 4305830515712660460, 3188915811449770989, 33945288083427156071406, 3008701431572337648, 3008767426697630705, 3333031005431010290, 4305817321573127155, 309521907705524752689796084, 309521907705524744099861493, 302267467199971058545202166, 34535655960177066611703, 3080767821703418873, 3188924607542793210, 4233759695054443515, 4233794912980964348, 34535655960152638919678, 2535607094996247442746131813375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 31251996941266169769947609048547552158117127214132528225052609832042601031959549884155285803707863987675344057851268544514377867683562550421841522441735942392160534407027126892076074104273163395438868219814997696290581324811342008324930939684810649048743689385350347342111452874996601723254956365221480066669062798692751825419154461341320030524224642876382763306034952380051488451840142278165286777154692883438188279004181625232439616658440009178366873787389926360544768307035122320579037351719620028115433391648289214542407534015577914713868054891150585856137019793720412487820829368733868638557144152817885803259709498363646887276418421317954079796908606399646979933593451892948951557666670054468789717012464862544013794986926967030516980655081142361764607464789570289241311336709945345987751305225595705063327363356675979456483795025441144286494594546029912495650713633810537265063581529846738645884004146574445932912497518600033007213716508725741124121996615345764912045464316335059995700803055682147528292735009601872223567082118657118997461364341995416332616661664260121174817519639879291031494637034282914849754751479678024116321593152643344933431746618698339801343841288584308869897612900705544807022265550359298198079596096316348833492486822071339469792513067940246490642847614953440351757697350606232218253392872819558027275005153960571522166794486949002825619325534585378631057537314580071744952622984780469917587226608536779626200445121147775495957936514424278678505040788709655998527222872442544214486658694448691573148342000770820314970128415378599711455593912643196192333229528065402336361780807931842563526023339975330740686685339057235822145426483473108832909734320751932041902079591639859429597515930429801598260424783666096285251759593217087636512448220560611442789834926021095218175419794661897531694161050653362078707436653273347053174813761461205203020021894357626530931637705645717348121423067394117283321108564354648758094109087505207759526018151400724257574664692530013514706484730700915720629477555212180286968752263345720344508998811572422022728114171282610930738945188489548241994805311893752145613964141143636423547867417920004341135451154748857949453337094123235101396494050775552141523700379815781443389933414304742002161609195733202780313638442549872398097145976694680245261766854735237202140038566723906781903481041878714337888241959059455932999469154073328221694328201868573282130475955217827789882952467844199699958089691056204622349974296753942744525126412813266456460234561739695974237194245111369826062018885755243390243561984682975264104865125281495874448192771831251054957989401078393454822862799188534183639453986404699006632138437631994470380815153460989560691328987577777036918004915223296954581398644777570664016785763268577293457704435001145742423910970452322900490832811178653529107508758403810277274774217044597730498999263432930667712068015674946164783071708318966608385023441220649745714113335391592440086916488347865805615124185204350056491062169057587343192982129530960821906283804548607294991498114609256794213904235697115841085057115356023789329625996625735200715705580029274341540349182946873721992154060544262142423207876490159412336685992092451837863846185771552559307702074274476980103880187018445390984213851055490101195944812315929810130864133855854168877679434623215656707516319796401885179844140468239307232697491510476491472194115932473268543614936991063871861619461651281123243146119679891459066283723625333599338914110085233316864158780706455634761790198785072602681286908681111877436065400956291782602332334386491423612735195368898278704497423464122604357104229462301525243334149833132475032863074662173938147264228596158634749465511530520833252040081545413671447649389293060997465181322874712342317216477318123290127545108167469888497629791803947882338756184255329460000844919735662)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535598630891385873171360453633, 20771623987893733871128480461558788, 32174472683557871326213, 2535603459952683477664968152073, 2535603463643185279893458916364, 37045277948697001301005, 288967805480879478575436817, 288967807336393311377658900, 19311171634843639299014938144969750, 18986633266889552087789476283421720, 287752387290181798282597401, 287755044089764339914314778, 4305942654892839964, 288967807336393320504464415, 288967215185069119869785123, 288967807336362525052081190, 33945864614548204917799, 36454910071947090957352, 288967807336393320505513003, 170478907158327738040357935, 213996547099466867526898740, 170478908149190024806044727, 170478021714612199981880379, 33650104145052201030716, 26566284132178969531454, 3765255600024851521, 3765255598414238787, 3765220415652762694, 3765255604856689737, 3765255604858721356, 3765255600026817614, 3765255600026686545, 3765255604858524755, 3765220414042149974, 3765220415117726809, 3765180832699126876, 3765220415654597727, 4305900887143355488, 3188863034353783905, 2540335865881171043, 3080825021809431652, 262368487501494530526188647, 3909388385120425066, 3909592900725642348, 3909557720916956269, 3909584109196022894, 3927616088885695600, 3909597292329702514, 309517775202445088764466291, 309517775202462680950510708, 2198842669479839115695202505846, 285338963446048150155302007, 265994379336696616186156152, 285338963446061359327220857, 285338963446061344294835322, 3188794838595409021, 3188689284404614272, 3188794839131493507, 3188794837520880774, 3188794839132279945, 3188794839132411019, 3188689285479142542, 3188794838594622609, 3188649701986014356, 3188863033280042133, 4305718350762677400, 2576230518723450011, 2576230523018876062, 4305687555310294177, 4305718350763725986, 2576230523018417317, 3873533321407829158, 3585162192466744488, 4305887683875902633, 4305931680447141034, 4305887698908288171, 4233830072389604525, 3873533306106811567, 4017487970317046962, 4413996060066452660, 2576160149979272375, 2576364672027399353, 2576355875934377147, 2576355867344442557, 2576364663437464767, 2576364659142038721, 4305900878015435970, 2576364672026940612, 2576355875933918406, 4017551754606351559, 4305830509270209736, 3369033407191258313, 2468269483266413771, 4161763697559540940, 3873533321407632589, 285338963337961759098410190, 285337192450530682981455055, 3332927624226018514, 3351084974279496916, 3351084959247111382, 280497946928769681029600471, 2972668235969991897, 3260968980865881307, 222468326815498380091069660, 280496766157000580476966109, 280497946928769688545793246, 3333052995663566047, 4125695326173926625, 4125660109321016547, 4125660133211903204, 3333066177724290278, 3333061779677779176, 3333061779676992746, 4450033669553001707, 4414004872534037740, 3441152570390680814, 4522025277055702256, 4305718341635871987, 4450029255668798708, 4161798899111498997, 4161763682258523383, 4161798899111302392, 4305931679373399289, 4305878887782880506, 4413996075367273723, 4413925691322275069, 3296967015986566398, 4449958886924621056, 4450029270969619713, 229721881805248148834555138, 2792563859868554499, 4522152845905892612, 4414031244438541574, 4450095242204157191, 4450064440040887561, 4450064455341708554, 4522157235899405579, 4450064463931643148, 4522157248784307469, 4522130830171968783, 4522139652303295760, 4522130846546531601, 4305958048057791763, 4305958044298581269, 4305958044297532694, 4305958048056677656, 2535586540748286579636283643162, 4305949251964769564, 4305949239077704990, 4305949251963655455, 170160332353003264921788521560532096289, 27599661940941261673764, 309521907309095825363113253, 147561671156635295549760060590779798824, 309519841453954130643522857, 309521022045590243365360938, 309519841453954130643522859, 27099666324174928581141856231298349, 298636409267707788443718958, 3441145973322028336, 2297877871588534939454990980402, 170156437575663095465843060926214346037, 20771524945422867798456845350769975, 170160007725519347586162273686552089914, 309519841453954130643522875, 2576349265979249981, 32617771131817819510079, 309519250959996385597592896, 2535603466742202376426998207810, 1584732519970919102451750016326, 2535586541190215636731166201161, 2535586541189314916798713566541, 36454621703019585901902, 154208135832402282897925299711596827986, 2535586532924921295438964266326, 20771663574154642537202271495591255, 2060145019929479470275428357466, 1285060425791654276190630001054000297022814, 2486288271232472416, 19148773691793552450962736565065058, 2535586539419544530183729714532, 170160332352904133005210667697480111463, 15254194488521300767853446987781483, 2357267557270960434848109696366, 2535569614162417430107802310001, 32617771131810303317363, 2327595686087418666326952383861, 2060145019929407491846227629432, 309513052187373504032675193, 2535528506110190488734386820475, 18824334337289323978501562706433405, 2535528504486444453571043726720, 2535603467037386189449571800451, 20771524945420801474918799690175880, 2535586541190792097475954218379, 170156437575704187136352524491123627404, 309519841453954130643522957, 2535528504486444453571043726736, 1881894954818052311711613326737, 2476109802223759482593148343698, 3441145951846077843, 15416433941386695518467224320644501, 15416433932923329121258907739395479, 4305942654895003033, 20515247543096229533084, 170478908239262017353455007, 4305942651135792545, 2198841459521073872927258318243, 2535528504486444453571043726758, 309519841453954130643522983, 2486288279823193513, 309517775130387494726538666, 309521022045592442388616619, 4305942651134743981, 33650194217044748309934, 36159726030205155055023, 2198832995563516174118632691121, 3351084974280283571, 20771346662726499518796429993121206, 2535585330788908728584646366649, 766334740129120217891696368192084253906257646485509567, 180789368165125083825226284768489248192, 766339490009430654288167390717387502376646871828665797, 309521907561374371651917254, 2535581703125898203714287310280, 4305942642007938506, 2535528504486444453572654667213, 2535586541191152596570631247310, 3927616095328146896, 36455072201533676295633, 2297893584083225809989060007384, 7079786172072465882, 10304315859991553287773079585625568, 170160981429756110749117638991228573153, 170160332352970625696915539905173951971, 154204727951759022481838877713252226535, 1328619228349479589079710843453022659679724, 2535588959632150676354663716333, 6575488579809711600, 2535586534697124004118555170290, 18823898578758828737257857109857784, 156867727440816549902879792589289297404, 20771524945420801042544649502496255]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 863165180177572846028976094207950590068955756695901144658052618055773990576151538263970065037980248406821588955644112119329647914156698735429659293266482003365102029077712055625095701649847675217361852542789570247376501000037488966493666515050410221723245559621118020748555595914369490079391117196841965807433613981666658151712476943976281203607608264276328789817612811081570667681326672559916136044134621934594858098298638120888927465514736183826486777368700088532808556656771378048595268814998593132908951255047384499312740573523833502234329346303484554091816978378938673456163647262984827034682855131650896486830169106942204455070503471264137451352321191324262301354076402234767983363065028637277028435787917383122125636029095534968096965908234330382131262612526635343858682933169781092447373565998308409775385028864417492751792538878417396133727633586663082896128695522738485435974933416543651119374514376072790833712719441190139564179167158091236067610132516797694520660495878469866837675434395406689879538894132830600741344808221539159166901393636777517823579916277024947188931862315407360914296197096287043467802388260450477309526281867399816459863271153763845928958361632591173642857392826233541327480570443865463675576261458109929238214472179927470258544237255413193522223760450049258279443644004221313392017391792321006828609019244323579107335363890154002216119746482911774497814415070075316013467873977622181775053713167509141864180402917502479467444607618275164706807450605310141599477662867925402526107672725210344338720621669108535827708503925026034853428797908668283099209029028603535853893920951973934127586024117436929785308479551248235560154784353046161199730468442918888293177687870716319063232273861778160893680225398102412680968124059026253591735761548253420763394589823550533054689098425104480896517928978376311314415891944757863644786742521963752342284471734502977781278080300867504932904802999959562258098284141719240984165717198844366009141276119426175034063523932542259079082810682530410999829755770672844535319406673822938681624386864721800775997070115640114166654028473350775467149952662865735262351516997937448435898489090552813469882551932226256593859865877100784307983347373772371409767030325081289597979373772916260035479383175645783929425173758361262304492365613101357897384272583107993116773062804523711730728468432427103931600524471355730379468536327198050616237868074707803159345086854371894951157436929948876244991014051745637826864410482451437909809597785642799186301341012724395666218431899858378988770137601150759622602031304690487557655575540091281746263075449283005628968966304442988433186951177814130146376642313949730249900840511342021819101486420706206798477394826392191983486321066034562959731093900679606314195919461643810363882102379575171349291292503672770865568466152144946359233427344510385892655774366832265830391380752812291537398727967166895701845387370440196419911800762470085353038498694275808058123510084186242375611529627049991731058692680406071766957554441375937149932340426239833752545423860819851236828920329680596719415775400940177954884239756938147576541735926797783555361766973121538337582263520122507937277978131836949653094645277432656343974282810450435619485208451901379467146036158083690185267451175398211150180761650238445852641523657124643313003894165654510904898300089910725900735402879995142725297009484583872359110343470266816435683504054289107194698625917581119718185446809204997250046314496365568486507075010998029398749206562279959886197140981994638208701055384369149953567120400666970021828573927850806630048597003275185836697328843239321129008629301571718965946080734409352130800482452788983097810708259347379991593502234578919626900721117629777577981)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [93546632004164601346978727268570690495514233574979, 280497504206911912000362055, 20771633898669669827913587602888264, 2535586541191152526205646280265, 696962762638935159077171010884909080254026, 30992789678531565443993942556644941, 19310597162952133178106622731884113, 22068054025910384210657657361929813, 8141598107500562930114584183905156128486064097678068029015, 1393953442635604759268369006583124854052454, 2703767439536114468502194361962, 8600732080805891688436966824744556, 111947454061, 34536412626486311720558, 275665047969673348611708527, 696973397760896416411537729026142847669877, 25962752096817538850997489246410359, 2357289321182340631077122414200, 2357289320592044820718416762489, 2297841599092084427477249955450, 2535581703125844035173357721214, 696973397761134109360380379437451138307712, 2357267556681097170188370384517, 4413890509095081620, 2337458098200297247216780973734, 2337458098200405333608374867624, 1881881655748592833078574388958, 2337514919485481325738042201825, 4521990095902316259, 2297829508358148759673900373732, 3441145956678440678, 5709682289067471820298855831950676913814017849, 14898182845067905609940721431034654736486176571, 28272734691961724019327830716991400088890833976987894511666557520397768547, 113021065060, 280496765616333303934326630, 4521990071474624360, 296215014700615699290658665, 22068053984805873055843173353658219, 18824334375979673149183695580829549, 1393960088775841178995008425916647581980529, 3441145956677916530, 28639554696389014273202082770327412, 5962963841819744118, 2297877872327701882032567359351, 1263276372620374940490525363030946720192378, 24015403003334267585545079154284411, 5709518951538156823177107816446278963386652540, 22068054023492532535399601993422717, 2297877872622849782814410545022, 18824354183020596863168875810002817, 7277944555676768130, 2297868198411090562763542763396, 2535528505224602658023285987205, 32912919032591608125318, 24015403061363887644788582022125447, 116242421640, 22067707356757841579233588782962570, 170160332352887205681922275724937697168, 2357289320591918653958152722322, 20810413596819610670999, 22068053984805873055860766882011037, 107653273502, 1049896478506547820878467635105, 2297868198706238496524829202338, 1056670809394777008848722898525227223313122555890964399, 154208946851455223595194407841904727989, 24015403004543931401038843735185334, 24339961175909654831057333939214263, 21105489440016006322104, 21105561497601454315449, 4449888520324814778, 3549164168618481595, 285330698061379751861819324, 1862080656501741213910792673213, 227302258719877551475922878, 2535586541190792097476491089855, 2535586541190792097476491220928, 2535528502123531785898845738945, 2535586541190215636732778649538, 2535528502124540636197452912579, 251480184870398572672587716, 251480183104978719965976517, 309512756606876439245232070, 2426642974946274108458885453767, 2337514919485571191021866588104, 2535586541189314813445425108937, 18824235325049277457843757078812618, 2297896001934864753349690136523, 2179036835857532221208899622860, 158861569860352551224172192801498601423, 199392962378917774033081601862299686866, 691518244281343083802676734935060527978451, 93547301026541827916036058428621766310904546465748, 1393953442635604759260695088973257202997205, 7350072527049856989, 7350107715717437408, 4278461027105210126285281564641, 4090238520214475998272321460194, 4129850183324784999436325656547, 4129857437765254493539609712612, 4169464264581917168233097631717, 104432113638, 7007834144037279719, 7079680606069725160, 7079856549407627241, 7079891738075207658, 7151738200107653099, 7151914143445555180, 7151949332113135597, 107652290542, 107653339119, 108725508080, 108725245937, 108727015410, 108727080947, 7296029331521411060, 109799249909, 109799708662, 109798987767, 2297814997556838663640997959672, 2991016680151975009524141037561, 2535528497107026355901398816762, 7140190646851837074968698211768315, 18824235244051099969711012697085948, 2297874244812192959687752423421, 2297893587625306828938919811070, 3819485735885772799]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 48312446813406325301305946093584336500739258892628773121584177329910476828361684426375464779177390633401952251196303801847218181444460586615244790083208905713215271409822391801776951698687515691081145761406232677458596690388647662045340176757358993005345838769270607442086262310886273814383481419686162726604674641757869028296986101739245813233982733468138933474028451550018094015042986391256494146414846294680271626384553886255520965427522381520913249453698326328240787952280738862632012147021963779097460608037348393922460131874864895474460179554408982824277728756493099175171055114630507199374453625365974430612982223216107137050835080936543916594399281992668208054944999515483554146013518130735043129616755002030749752764888157788686017558219071029084202463015270214930025964730634404426224449774256207709690457501052476798657274285654758879720019971515675205872427082832324187264149114117835218083402122117980320074113082036225685736419312812812486456211307887436753673029646281722211765186165587773932840780918234726913403030523128481221372384453036696708237885887846321986481774123046114150760835453913445872851102108360373206194654387420143440363482623456196878843753610819423050034730578208166789438604829136250369436477796195202995074948134638959944620648484924594680966986744407191000330020997745529144244129491320552012020971376814394185434320238914260554880716932130333820365519285449153411884834188953362125698730479818183192479560717559159388351773174128686441153214116986611820830475770276072760536544430361478505758601967578949736600987558741390259459698041389304899907372701808889736059027498265850594860423221604957422404045241413934888413184702915285175102751787481629770815640752454231173093454527450567425707645290620896590586257568757836678561432160829673868671991463301906389749950399888958038645615861312632112304952774150267944358054130735280136704288638773896292777724825754705056584923320403941072916590278206910736966826062392560830128919118760851771407510871380994208645140061971567102002418837534608242200617096685296912756393895709581949436501272833084919272658110132734260490437587645692667979219178490815839408112078726502853627128186912515316330642489996004887907770148882039407433546017603049453081154245705955448173214934985116610459271189502759498498099455464616220350953546793198024696077824193744137647605404963321534018460529820553054914281394906783412600432841554236457480630726587792735106121635524754187943038418697048576796053875536110427051847553272831279291633227450890534358626159676501622169583052247937306991172226168421161148397363623492200185041407340893826679649760412343208067587602275018761296698676485703328005240047717185876363446937213235293710784987049057833985412846466961108684524394853737075378015958509668389358380845516280840476639227178624160503060512877557416725223567112742490284368632614030985081774999230949847177405534053067873912763173432134500896992747562657179600727067962265229118423933568663570615247907970591829422984261238450822798800806366062394382743157445439496212915594329391121370886371499214261193268864264541872427246057111361292757411097728416996090420589715442972086779151915371404209338888429648546899650780061059707594413988673258591726875004167417388734701979390455582564425829527724503308475504014832900372335022411893527818244518154033638048985181628213487379778541134548593588745474679284492125904038821257290742885275549225453168788270935995187071229538322857265870021959480268785)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2540324879355746306, 2337496788549017624362499708932, 1295952119826757639775134222442467535755271, 2337496789288112518142131181576, 2297880289441291199971204536341, 1301395309280882401827870509148371052271641, 154208379320358784378758921167451723802, 2060145019929479553840996423710, 10661041265323429516012471510356575942741334048, 20367673724659588143137, 20771346662726499518734852510062627, 20771346653048008691517574265313316, 29856974723800044624501207652079653, 29856974723799896564089489206974502, 59179190848616466257960, 2535603467037836549418752874538, 19148753892006478568255786764736557, 3496097430124663024038861871157, 2576349278864152631, 1188566314940663853926347118652, 4305942654893889598, 2540324879354828864, 116985045767778514696300767818556545094, 20810359357906985982024, 60211920257775645399116, 59621912717379268745294, 170160332214329803777690319698201548880, 218004507406300869633558533587140614228, 155535091881359046060206884837035284567, 154208135911641336370215142155966748762, 2535581703125898208112870692955, 696973397761134109364069890414766325110877, 18824334327615850665597566669035614, 25962752021863695096846731642181727, 22717170354137377332271932745357410, 1393944136092621952717381729553486008686692, 489629273292854214299392102, 28558900526089675536221342215968871, 20771346653048008691517573726935149, 158861569632506294769000117536192469102, 2060145019928326619139565688947, 2357306247029258980010930608244, 8600751951926230260637157810215029, 1257864359739487811379358472312, 2357267556680538523698763602042, 4209121874843481996410963105915, 35274300245488495466621, 32912919032586776287358, 33797984283043448625279, 2183451058640322461825890462909415326881921, 528181379336935108051846486467508614109318, 26611601009448440242394507501639816, 3441145973320915083, 19148456740456982623156858487314573, 15416433957105092572871624823806094, 18823819338514878939410851131824271, 1049881969330641089073049311377, 5665042687046370114207266384095218100638849193, 1393939482090201201817880369328378042325171, 4001175750142882057173043288249, 22717170329956647330690504105138422, 981787843579449434513815507922544117587622495214901546, 271853087890112113547679543514526390614, 696951461847894521930022254785377018845528, 488424774187363531564390745, 268530017900649823865420025863825529181, 489619236894823281020049760, 25962752096817538778957488199833953, 2357255462403224703492628093282, 2337458099824385485577154599267, 2535530924109259467433406896494, 1301396638833515588692045220786159075203448, 2129508353953830554940956678521, 10661041265324159732287903834375362292975868287, 158861894359133021157828324988996032898, 18824235331102761263380620692953475, 280501489099779258500553093, 1236260130768426148278836916496093746585183385119299979, 18012938888921466829241764239284622, 696951461847934136010689091135018992277904, 14273173909758304645664393396825519311105956241, 170478759566420127509649810, 287752387290181789961099668, 484790912313998645114575253, 1247958420835731862951499340183, 2357289321182052295139264502168, 2357289320591756484780558850457, 22068054025910384174628860342933915, 20771346653048008259128027960514977, 18824354134656184083781184285579686, 9902717911299193722984372183793799207047829929, 696951461847953957559460510245502218279338, 3179155757435102593695609002416, 2535596213187284563300106770865, 51427804813941700593800907367024410794129852165595069508524467, 24339961226686310160317237124536756, 5709518951538156823136003305291464479378512309, 22717170354138705659981423488735670, 18012938888921466829241764239284664, 5709518937579396707465619949501777752474655162, 156867890106181238792275133022448523708, 32912919032599661189565, 2535586541190792128280534653374, 2535586539419544530183729715647, 37044989579769496377792, 1393953442635901810468461553390973855472069, 3451261559077358889072257481592598112826898132057506177564647027939799, 1393953442635089719385133852608760056650226, 1897351107350941230415390421034435953953666023088434200384439723882793796264040953, 4502808061303306785067569656069960358281930200768189824699956797577727]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1191250310657724813862116182434689165007066506090666409252517945690974078728065749522260383998350036037806496183103364426379288581190490656115367495711214998282634654992612344680133870352639958402924257282795221274673087228243242775514537336468464928182364467279284832071472433313012933805835808452673773740130761908915716341584105722217524206008530332172758578740639218269464084689280462303138132660936876783673900888764317834104174597267271261077238003879691786337708824217833838467856225488723122602840580521376927865482790939997101415090563637034080296360434368000700883616310545186543827960730534457917478665488676210250350942805165345073202813391189486737994700180912516306138631966904003712327999845771840714833127745591108965355973259004830988446740192814643307159349587926247481903508046326718555647105644828339267442380343585464524459913922076147480498083169373023475663941529037805310140930405967711520678262067780747473058228532622786401534979757215843087730434435517528733091321730955130016662219659322784472886773304540710258849729675977241829027907041147347986528902575628385084618183088833333042664618008795016203924054522068677866269624557343009144177576925861588039688720462187186029010056458071358980708223196210520828804779236524450986364259324969738254482762627226406063650186412798152180032953632523331881720518690439281276907440540534786689647487857250549803215244818060941976409301774580805958114869798910318003896770256275328588741161923984248326281583319831696092478612017220743065836477871192373696671842095021097282519193292854093126469975853806878794127641449193625837407374893870421453538145666274229472774950779451999730962420266286046790502329931160867461867124621332355032128009414877370732237220901529311658353173750342132109892222712328365137378730337209137582634152956708928774852651710144882231169842943698245452711524417504084286408953394392151325365946683730587669916381912965546906778707644056749619023669301797713950055208593445431208972716972404490838440863481258606140964529702999226251706175137046480058415684045128257611474912787178048116633103467742891965529776565862108704428213840563803893475487595985491976181965528654579036431571562217655666144746034538750885606420872744807080693870003607562761806982462534716158978166390133148813176127141405382092644222334460082384906779109996967367845127740274024816934096100584183567855554411907552575859966683214837877439461567219598323858992909214348910853681449610787167557158744386528863500613381112858514334131099364932410142866452046177902632756191075260645456179160313856562108353201817835287029419848729559598139554302637498876224184302991312583152874727528158770354728028652514807376073693751127018212188280317671821533106684199280634632409391042413092384800584866281188421185039031917076134981255281752384707705180694486337979248270882196441547416244382366088946970888354072916297135139931250573413429822894799108322100386959739401839794038323826750688513463626368628675086297019561340632522249824524774453847694699082589751941494472840797611672821476964728137831492906947018981106569400899387945067866736239714571648368262192746119164472146292990607697529318232815308205375326846794647049252462964217743934825311439801194952697809190606947578354204882415582650553677925511862017634605789105850)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535598631334558231641151445509, 11419277493767668164403594924326520708347664909, 11419266594097940171633617773957554054882073103, 25962742157029449979516414812232264, 298640836990745804093004514, 2535596212597529378434355829491, 11419315606723127258917357216493996398981094140, 11419266602073470405617523782664554026754317064, 11419277493768641739905460756022164191687678732, 22717794294053573809845484995255070, 155538499742166251331737570870233930573, 156867890106178820350231822296383101774, 1393944136904017372066591376933367990066025, 59178001702577609251691, 489625730148730629444017004, 2426632099630475114981438200687, 51427804813941700593713782453426690590782435679925464183118705, 14273870887148861508750378451793574978709887859, 2535588957566818073172934138740, 26611551471292030678585439728966518, 36159545993970054863735, 154207973573052918134592383642197564280, 696951461847953943051907953038572177005437, 10616439774926368269729400073811279219729374088, 2183448400508849461369787646694949885582218, 35130401237668093882621646827690891, 2297877872622849648672379509645, 3496068412215102958069067553678, 2317687328741673569109370346387, 87335250045530199209172126773575656106630930766741, 2486288279822408598, 22068054018656829292969882313530264, 51427804813941700593713771154664128614204770824477902770051999, 488415624530225585842461602, 231610242596550443165941171601005224608711151222985844661433817298855824759779, 231610242596550443165941171601005224608711151222985854332840374215889222409211, 19313044292067450965416742641233548677948578815]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20790231636203283122017704513987645949827094263701591599061826028314162057753631988946709277864801377174944215687428738701906952600502641996162852096891548605467033108290581826529191141650924450228774939159350542186292532092755410252139558192231386774392102441123528507722172661440495156216343001942309825183367756853530187794642087184961832025028790635843049429170768955302569725997693264839932187403499441645111001921650776595074065266761643199789808236895205221308987576642175807339349746965378023507234916966418985922773299242886611841488344983678981447304060310389441497742169550317298126486131081698192535264834546421819210877061082837412184641464514269348417782547678228472332135723782462712589215915470853722684686871198944067001933363862716455909429543000592316184845079740860457209051308341345252652430450671326511086992256946396188510907208930323418426357905699674213296085104594390409125794212124618638998825698626230437690357937075151401691633012466732786450641110891580467317576832934274045014671154879119380866385343493134390762064093200707251301257395671007061314418665733959009802078486851616982348471356815406273509465636257171734301257421908452038179714707382568788996456627821120961561528483081258864536668026121511864993468601760808769589102499744011000989207636923435124645015718805767540096924677726371956428199826336313396894146729539165073891469315568634140256117918607610843078512445641777840325480246897983240997325052212978348958944490893575174794746161529462519479235658556220072038090719341999669745538342896498962687411829489979244467098964985110527555895258830195364856908643395980927550175601387058041814492242915213614520768001714653381823820124443544618585196381583671947729605923492879830391359940626658060937856948951244649836649250514345694119375783005091918538423087772605437703739894294152621189383519135546900763793413747213232404909899788766153684346778616542128557854024035735586573691918539315852210637180836506588126209755224361622660403768181254559434451109728167206723421756163828312770753089690031663699277262393812791233849254137781827940908879742617829023310075120490312685054785453346393089693189536918806969078615829398061134133731940316104995730368937848112647035636916539213332197349153447648083208677664124363328292870043588685096112837592595137953087806468558147652016295272297316336087024417165057018320179055496447468157944254249688024600998652030414650830111405591087674057072618999073163765208157192423660005323567377592400833156676333879735280481726328282958706310878530001506472451497744745246205051709567666620126793790233283297275282333367865318423170450500747339465448034453017930251874214865744994872835432174966396563180103938901480116631467386844988088459722062740988020291722426527887069046529259826326052924597411506629986590998243870777590117770293931032860727474144778986208916427639422855918120062195483971950348839825001829597869771764)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [19313142324626225475651465726444049011457530919, 489621598078064715842657330, 309521907597392174091541574, 2535598631334684310440485264462, 24502240267034084713908012895902811, 36454982160312421850285, 2535598631334558090887020092618, 2576349278864612555, 1257825669390317094057816497357, 12489930944306560906876874857156535250350972110, 2535567196311643032727208336591, 20771366472184979003472568864677073, 1393942807676021631877726361218699288845524, 24015403015423525781686972854836437, 6277808204826867748256075580403336012476132183582542961879, 2297883917399611906962999221464, 2576349270274677977, 59769738840760411364571, 14631063832190080271420538506056689290722876636, 2337507665930563703933154630879, 4881923987912924384, 2535598630449078342168929901795, 2535581702683176220599857192239, 981857264907189977982666716187461576152843330653527394, 103976180712942802710535524, 170161468059014446728660645110719978949, 4450046858860928462, 29856974740725743968868964479966678, 29856974723800044516414816594992599, 691528878835604817145553622839170391645674, 51427804813941700593713771154664138517723018531751891208805875, 22717219889877116118679628244327924, 20771386279226789854671894391823861, 5665004575420869330818056812885946399660973559, 28558890605644399778574334577090040, 2535528505666423584740743585274, 29856974723800339286011030179061243, 60211884228978627747325, 891420808302442918135768161790, 2535603466742941052527793937919]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1455235227759530911093983157025149871390645475724002653290554810689063839243592520169414795363785217441019453991314314317643283462279490537470605444252525421052848906428823093138212457328069443309199358217938404388257680153424594368459288555312805190976177642951229521688747444953656226040615742604202659568117622229386578886064659446092580813382986535918083127516012852443191416851614695370923476004318078744465292364129229919653110341745607749305569906796579464539412123007777259679514031572521309234981707318406306750091233019941455311943954585167067265986564196880690569414486628253162134983591241178974210363283748521275509129671600909383421558754525080422658036719801749197618537602840714103413184847709707198718742456517740895595520383053091056758124616964603196927633758455544215619129717797659501073601404138606839218862876219067364268352447343899456336232283677312727869580280411068783436170250114433334070241901026461103412437985576147917624357696525560044237053210594298839874437987218620406704747888936964454363258711120947930325920251125749857343378326830498346454746940972666244142925263576235744328162857264853712169634529884089895569735516007135247743690783785547523274305039455227109179383018259161907027158683523250967463717691668513866615233686855729518299762269594308714949986341077793098496860105884183908388629697394314459204322375474257653821288461892328023786397041490338761637427980616500028297561491406623069056697035243695347040563555727748412041556907903711379104950490506043589737070239793652906575471401013971644489274866455858323033060694597811980462924644643446333018326682535483099995570641014671802339200316835051994887458785563524608373655496647128330818250451112614900057692038019852376860200998844957691115315683336005730001169969592619056246497964007740630488233644675252743976622391500401852154771764662287412633914645152498005766580491287246664370858088704202489026638108036531460411690757107861157174173551332471145913812648344864651345947819748890013251418843371141484011432762109696386401562518899993989416965988732633056361413841031485911779077652931494233910686268022319437412791165455534378087621933925537703915311346657335410851752611940612748858621540908512765041545797749237758812472317124241110821403703399200920122498527882632273808890396610853190718541739056076260684147790445869270030578769974630488048476678135757034507306039843045449103324637329866560207220084224118660927962123284646345211107168430852618371078409943399922612888740911391302079503004558145016035089467601626966446920624218496655656396237881145855840655162888750698899782790627173254470775102305841955252319275430012156646973274347103457162855471068085757813347849874921600481437308017002614844361539673084695054945731555190728057870570196123441054103354372802965665940508666893110325174994678353040274539191478856905378330134151048630726086211172225516540836724071669543667340941374442190923533618546494506770039292283808905292597189673358660819898685102892631116198052477)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51427804813941700593713771154663980061400499246659488375938561, 2540324870764895746, 318456518137311499138839488702431072838897332085968138934674475071364517371397, 172895135267945310522449414, 2535586541189062640457621184008, 170161062559392101304937067706565795337, 2476164204180808097871294766602, 2337458098200855832109577018891, 2535586541191152385451512765965, 2297839182273679039108884995598, 489626320444547584414064143, 1188566314940591734751604907536, 280502669871783670918159890, 59621047916287302737427, 25962752021863399948941552289357332, 231610242596550443166358109162247403749924785819230682372365092401001041534510, 28272734691963733427600757825913155639908502640647911584589387647454846511, 285338962094704360897912373, 696973397761134129918908723650136883863094, 1049894059179133052320036920887, 2535567196015630361646165073464, 24340010744287881575528233089506873, 29856826163741184678979127223950907, 51427804813941700593713771154663940432811836356588626149678653, 285337192342321134005788222, 20771524928510894200903976582782529, 2535598630449366774856296439362, 10004514055949799299137960918000802345339674890606236409417, 2221597245772698906875434082189906979757643, 25962752021863400039028940415704652, 2535603467037386314801953381965, 2337458098938941770038559120976, 59621047916287302213202, 22068380834827200525276064625663571, 2727366895959867585059109780099211766338082528343039446593208498888260385008819799, 110348280359612207789782266474846666705557243698781, 3179184780067605682460779093598, 2337458096429535850959532727903, 2337458098938293044984031747680, 2337507665929914912907929591393, 20771663577794999051622780998000226, 1393963411845870250530539759157935456132710, 20365975797028741469210911040282215, 156867727757770297386263191064871706217, 2337458099823736760522090225258, 2773052184675291287109280996972, 1188550599347946925081322856046, 488422708890709986844647028, 8844170577728779311229943918239350, 24339961168656099877320970662714999, 1188557853050492613047138655865, 25962128096455789640779783964761723, 26936040305926591007009837739810429, 279808740817894106616179071333708242559, 19269237804969523661033859833411436622300618374, 14809458907400877568325343530398266568638340744, 2703815804982019656899515391626, 696973397598874832531167016045873128021643, 229721881805248140513058444, 20810359428275730161294, 696973397761134109362889677149202493218448, 3179184780067605673664686071441, 51427804813941700593713771154663940432810950912873088091201171, 4209150892753042062380757425812, 2535598631333927586947778158229, 696973397761173744000165855818933655838358, 2535598631334053687744861839060, 2475403309779467543817419316708332795622417401725161550563455814019672929636654818, 51428000985348669434430238228030692657941594187798902200901357, 15543100271418910559562874914272654614808203597058006779522318152431770610879181922041, 483579921197730470684303098, 1119225957147443119766388743931, 25962128094038233149460105430834941, 27098359020803094355197977560555263, 170160332352907759782993816945448722178, 20771485312007653286780215605600003, 1393960088775930351781610060207182916296453, 489628240203124091527143174, 127329077423463715303939077880543456577906192842342208960716396869203088345964440414101257, 29856974723800339286002233817472779, 69429535443914703761133684873986220675630479384336, 2535598628087372808522733199121, 2060103913500061472294699540242, 488422708890709986308824851, 24015492193046716192168374759071542, 3654505389707286519625258639172, 1285060425628464044264797557506172512640846, 2297817418804300102725804760911, 51427804813945721061413613476497978505129763279905121358356304, 266540070129599432856967707581415432017, 268412230975796130821381971, 15543100271418910559562877525914820370114047613928685207351193507670538960385008476020, 5709606074459210792295700264141921351738630010, 13202618345552396110735438135869941095512416149, 5314480684145975195, 28272775138466556146112526337947281079844922630445556213691556261440003997, 3451266496394843243625924999902933508267281099283740859478051452886943, 12982089119407242268412695426899876, 28272775138466556146112526337947210298451956434882905368787516707591167944, 28272775138466556146112526337947210298452199972353373525604897396967874509, 173311607310415842881384436977534192486743395854317636786143378065899402918034202906566216693815663301871033889929554284048293887]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 318354702444930646734916365608662680006156127009037754776697410198365004931425438416309271596035421123229601273674227433546583858886010457732564814755066076686530506962619316721732113741420138181639654833620877792140760279183427880633278389085938759158300324796371002826806497030167145323489870792367797698776738189249372970408177172729560924032662293027718565593199104274533608883686831000765024816400004521308218178365474886389991940351929996431105782230796845104876289456166774619319457295661301557343937372626998944117703063090231622576343245524909653625898187516749559850970357539453545416381579638912814287346128733399794579082182482593852270299825936858768461094654328995751827151412497217335706648755116325072647690243398880133100298428442771588996556630534437748986820682903592403733656871936426873368812274325216579203593794092395970717973660515509357759979441827487302069567829342193021982575014262273049811451728734178070381257426790148830231441902480200299720012134619217303618122997426530216268265751744607727501122896019497372443748205239541395473138935088704070881134697123118978115205335482881158741654232860188432592061502552254217675049931987485130335557341127984482656925036830331725096673865824797705445305518559032804924067877352961338353110564002677183458336769480172459550928390499875970321692611600922435135312986999612865930522610227416291388037589368845533985767654392006484631095305784452963187857233040709260261099563165828510029517261349644238376942046450957968136133342808686125818466619641413201169889798335623693320796921137021660904143090605011695985694029473626822092453282719838474323591822501897794662808919430237600141416774361251424516916129158182821873888022077620764218046009028849911893612997185238417230975693655946155214733133432304108659266562143677633144538705211531553306727434275410221089745561641973062205604590007096152771133095644326141076783656164264853858141843719683032774889712294619288196366893392240061354916276746317445445109316242991616151816630075822805272621605515749896182370535782386329100069386762076561045911489009616837328208363600085650836088017571320771669629673886855154904890753943745665642284436439035766260480305937564817359964494134768307697037502764128605352961078320181264584785276743043223858155945117755975666530249371979960740155214187280513222346490901131837954632161497066306616331101937352926637492092104948934403096546619077811716303171411118662504601587949313483967152262928571749549664820507433212818395549260151680815274791612378253043517205332918223528093185722632572029948167580057324555316287940595298338431257477468561078036444892926751442893878370448434603415686430336102327339393012840560538781010961385701499819287166538622042408213839102931985133303337856735852813152431368921306958906648663082709418224721980369637462319854093114743230410352733287484096000003263188188280041839764875186108199133551783409995181487488148236347486815094574100028086308359293726326267073750736253263280127037309959166449865573458150175856567985158593905177866943196706715214413007742266991690804775675731190009008621676339227828589023880949504505798236463678475279512859864649844885565064553528614703399405391794025537269071173996412135084793832740040089349818023825473943008094)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5709606074458642845187325923248589111238107168, 2060103912908684798025424969844, 269197228046971553938557159845347205249, 16414045439515244972048792929627920944017088743, 51427804813941701708903501508166686956482610775117452484059368, 59621912706385495498988, 2060125673573473894545635156231, 20771346595013665959526639637897518, 22717140643576434483145335166476592, 421296577035825388002980799464412553034798603399213791779387908434, 2535588956533349904343361855873, 51427804813941700593828129956540384771788799186667019145355650, 51427804813941700593713771154663940429184616175886969596289518, 921131369246373007612849037808, 24339961168656099877331965778993649, 2535598628972924623646525104626, 2416726160727836142840430338547, 20771445705180540323270039915930102, 2416744297419774078210144903671, 170160981429753692897478405334027215353, 20771346653048008763627949693280762, 143877817174753163081916924, 696973397761173723444146809326795358216701, 30343673333377839419892039874716158, 3451261559077358889072256723345478637787841438383845538140494057972223]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 44766136860483436229230577878907408961321893850219641802189272531112467089275231601403033185488405863438669111567831303969392268631966841284615037361924681473234659602160593933051478114239085367752660091472167580166244719939335398856845572984624310415229849387020233062027124442557121779891836919321189592462418728869143070280956431066189253615331158157037800307525535627965299678113094762709744925573299463858901452307893856979960417472461413384426111070922789502889898100172727224291831681538455782893749033767363339686184579284541764233833235461485448132474383413220163353625661707235349307198984970939716432543907766467321617031771786205021402992354687693407582405271217663568686881111285048316815811232844960348212376109976083053684176712321859204487831295351565251197810767210170986600550863663856933920817000599493763496532526089073072300039432462313255109216495481755309704543404835139475720729572121737228788669378880869108667975233322778006953441151225507117168590907256276340762164553781495603427361869952926202534164096827424387671936930369915268701559659986718289231208787520559818782958199487207251005508586682170060706402493364412077145971090173897146244191930396361398093600012990152981600658691580367907355493055139383022632631197538804048321504825643310563875341239758410083448458027870454813891579269420890971056618749527451573847348839589487100443456440438033679949695132593070752796584134332454578892873947461485404462506215270156387465952066154102289052662120580999943245878009983763487251935916217531811805739975354308111970528109745474907188807958980787597331670507930222888985491803670538331093650979094253495346344966074898120659549646613022708176425625371192283989060362395391542892129648854807813727403554025415384398291063921070562635204154684460528672283317267099121949060820470047711866372128834855547152322776699094780554824459620898458477323071568401267518515047722900385357677473097756688854655670307318733190876176817420954839007253692744815668603717532075026792234464004418997820074522087219417319752664136685696511624291961918532228559972268590909796057063927256044052063143615040772544285481297803364719889807769166112245758931835762665353984345949762515437274028812786041248555598867352677005729759166224593699031637793245182684147622784301819767217870385097224134871471745981746503307809217549528722015049379535845907906964680136624124462326526392543198800692175990089574959183628574591371297712045265865703940021217163569700706048615733907334566818306775114682933065657903387693056183088730238246785376917030075327526348595702169668334362621021549647989401036204683030710734248565322355922785116534627773775516988825061266505543340814259034223431063139317234403087254737633733899481774438172467017470681043369598242733993552869359294024611000636979785299362465373083905004156452994496770665817793735101910414225527577380890940216750136298165157458470294187434241)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29856974723799896564153261149889025, 1393962747556430537910696046304720529924611, 1344954107619481164864635131683772508185094, 26936109663210230929838783651521035, 696967412583903371714232239647479789003276, 26611521761940013613044678600696334, 51427804813941700593713771154664138522563002085339456355475983, 51427804813941700593713771154664138517725527775334675463840272, 37045277948688679805457, 212794557453841707422982674, 2535564769898696755903724462611, 251485792392441372626330132, 251486382688251731331981845, 20771346595013665959522229243355670, 20771524945423310250098635933229591, 2535596213187284563300106773016, 3666974043309522822485977755047968778614597970389736359064411138564633, 246086462363988876999107623070539450240297151293696755496157236199811939934746, 2337458092001164351764633494043, 246086462363988876999107623070539450240293163609729207789167090863029484757532, 318456518137311499138839488702065697429575240504961482715008880056484586365469, 2990996126346934166977589486110, 332930529291976023566785861828517061320566714885624932445312141637381412921887, 2693894144876241131035811062305, 332930529291976023566785861828517061320566715372402755679397512284924097110562, 246086462363988876999107623070539450240297151293716562536785802284210325955107, 3169205089604276505301820121636, 2297823463728636350956746056230, 84415146342236915712669146973064438311, 170159034140126049812431518831681151528, 2337458092001164351764633494057, 369126158530632056445242236332465952262869230581222359056338866575179814576682, 34156340431871839186545296793575979, 19914372085613408773804861234589262652261529307192032752355463990973605666955171439148, 15543100271418910559562875717839777406986298548845981448470199306695754542214331769389, 15543100271418910559562875516972521874612514106100719905824873991420380319365227356718, 15543100271418910559562874914272645631688211260469074980740027873851549329166935794223, 1897351107350941230415390102275363453893455753681389807212688802625475345071776304, 15543100271418910559562874914272645631688211260466416524748458042105741715046375105073, 154208135911641336370215142140934365746, 15543100271418910559562875717839777414295189594060935537863882924286632268043284521523, 85077082745109147462242305299882320436, 85077082745111564870997555998710243893, 20771366472171992063259530157302326, 85077082745104311316079868223661810231, 15543100271418910559562875717839777414295189594063595698092910221617757308132814266936, 696973397761064800437905996474909903856185, 1897351107350941230415390004183673658721972326481296290889947305877724507077911098, 15543100271418910559562875717839777414295189615841667181032971883273732183765979800123, 696962760934984949641799184121331427189308, 2003667656190825802252049918165271257719357, 35272462746054202729023, 20809314522793436029505, 51427804813941700593713771154663980061400498472038152370954819, 51427804813941700593713771154663940432811837131209962154664517, 25962752021863400039013544836506182, 12489930945638222811647866222346810388031677000, 12489930943643326132671102526129054540544287306, 2535588959633159482657773855307, 20771633898670112837995135714075212, 20771544731919726676854928321749581, 4169488446050004713982757446222, 15543100271418910559562875717839777406986700043939951456898119868860281898152298291797, 421296577035810411263703213299008541607565482004079372912732971607, 212686864563104973119707074282973340248, 25962752060549764262560811954512473, 2535581705044936054729453871706, 24502240267034675009718372675297884, 2535569614458574141604223001181, 229721881805127176785470046, 18012938925194554404259429281079905, 28272734691961724019330823872344653778731604315659589560446622440389911138, 2535603464676202919431473963621, 15543100271418910559562875717839777414295189534157944570450265416229939198935142179431, 851804308456918786179294437993, 20771039542361560931608870163260014, 15543100271418910559562875516972521881920825272047493037779497430625767190082307367538, 2703794041512820998641948238452, 456992261200419896807989877, 59767973253762607424119, 287752387290172994941821561, 421296577035810412361078479034935449427238967530818054391136559738, 19148753873870229262128183764198013, 2535528504486444576722788819582, 24015403000916416018380011912569471, 2535567194835038727734615614080, 15543100271418910559562875717839777414295189555949976679626366552026481157487591203457, 18956918471200479021700222156656656530574615170, 142907425762926676245476477252198212229, 266540070129599432856499326616119583371, 886015276311197562079833691580986302118098817606525636, 60212208516744200102598, 170160007646282733217133738487533806280, 2297893584083135650010886316745, 59769198393410351571659, 1049896478506746018849323000524, 69999900590544460834953345433641750757285794283413354869480463636754823338727898348519791562227720911, 59768765887296219423440, 246086462363988876999107623070539450240297152672920413167100105855587821298386, 1393950782881538978427332567438820027343576, 170160007695810004128458049514639729373, 59621912706385494450910, 3654495717120137964279579288287, 2416724952245188772319488811744, 1818688300370109772279662160124057900753635, 2535586540747709978145417241316, 2535603464676653448723030614826, 51427804813941700593713771154663980061401679676150619201905525, 1285060425629375262436123669375944691229583, 1393953442635921680373232883626044729598904, 46773092961972511886986859822555545472450679546810, 25962752096817538760927692232369083, 2297877871589615669215475803068, 20771614065016438365984082518549439, 51427804813941700593713771154663980061401679928352198334653376, 29856974723799011120437723091215297, 2003779312559574779817875038258533947941828, 126291670325893988119509943915623228357, 20771485312007652241940702932771782, 11419244813367189715846681892244395234781864909, 4522060473504867278, 11419266602073470702800505349271141346920637391, 2297835554462481915968337748951, 2183432450340609445712305338034396812846040, 2535603465562097023521988748249, 156867971245684482625929117592502805467, 413071063216052742243862670511277433668363511553197658234069754846, 6277853106542474532018895573975537980896864784502731088875, 2535603466742940982159049761772, 19392321039183883569389671940367342, 268530017900649823865420025861409383409, 19148872751182296015841627699684338, 156867727836962198620291811660679881715, 59179190859610240558069, 22068054025910383940426286556750838, 16876272146808663562314183925572600, 269190737200471374646961355993326691325, 154207973572971910659368706627154224127]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 28839869437583862292127246003976506016729287046827871164317741142021887377371595977910569327015149866463745364235136389369497168873149861038645788513614086114464929048827797666742305743522446426885352611498058205524681280422910973317002072409496895694593936374511164824816394928370487006752747175195155552287843788878976837859743594965434269324573846236044913901788904023239396196172885387434343998326292877605308593896021106012710336243033408885653406167107967598990371391375064314874524237572826915936474863531096687632239423480527953173056881136747666706444312850873287800960872264974033080505590615133289889282528036831742259030122860552959500478514993140086662572807714698697985337499035978032605394799088986587657363949012353021648226263585006881215237002959881848046500885038875948036367163670058275344043047631707749878401405582627393533352671080674451050421485907113046012074741820506137029168854710393412948187249450811312034821162664325610429721829440357740609601496725686452259725507548011924898811585775096785399220859188602770095665314376162455919959545351219431113187446415859216571174081148055583806912281707509036256087452522324175695732577718023997924187424685963560228738892184219040405881186379867110628377847413405933501895388141676233408243962188827456081193254934455541147176070763778774167377829610344991984652297680884482066900702046782299054947676922303307777898882872503675382916413742322389697755937427991922630650854624830842463952091088668769058488064540019102226803246285135900372492980380546313790970384051540778591918806544543047633619881203964704022303997737298901370778416171065918870705765258941327879648241361645319243896295227994035608838429604384672069608906503132998821478920549101496472732414338612102122430473209759093635993510496059918673624272710043781062670049489493411630141685930423955546862054173934680011980814750735957855787968508881653795799463694698893232819057740008784683352215439837695911578860970024815343557584131988675426055562577495918313959922444781876739186810882371477030152806945990917075007166050192538961334727919354862669711409600420401124188637810413347200071955884408409472478243689366974768306279301517557738403647754345121052296806709271154318337234231945074210832480981204350071561749260212501848249955722317486670473449054329010954292123454485538604212952275982340691575888805592461188452372863063424617290815203821119897283875116513371446430036963856982075582577847038824923078976178425592066109413907195775313865590085867738925162788790112740924237708494364918565929330175428939474545760448385639891019161965888321389814053887823758348158963433881421569840619891398125284645328492863755539165567662799302235626952588173172304357125077463033009607072112639555941099047648349862234929176828923274571914996404179236990863792973906660431994618640560319330715855249562086067711557967180571326842737060149172783242142015200943571545598646418128845133018448633106730003994987920267146196956574203717914205565795581126276414108044090763063718443510701142445510930380827955281823324560426585299887803376038565720108549599948660282552236099898677624331454511696717133880535761781642336567691843935274416561731487387765669503862124591563540982645688042975407005144657667465398765250457496971079039841444842851167826739318836581966963267280308752819003906285972860629229763348412318258118636206148202870977312667638432324)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [154205863885540280115320597547844117508, 24502269994521022055307546924098565, 29856974723800339700348799141028870, 60358917672639419687950, 2297839181239922639904772989969, 59768837944891062559762, 244588337076025290608459886472533025811, 268530017900649823865203846482225832981, 18823918384599829795783226015622178, 19148456699344945394951671276643429, 51427804813941700593713771154663980061401679063658869782226255, 6277808204826867748256075580403336013066734238715909809488, 127329077423463715303939077881146156445163804900389804818202616956693793592589891697780050, 122040293452816909703165505518028043859733988582818, 14898672778560131795894836629756160619506247075, 51427804813941700593713771154663980061401679550049829635532238, 51428074545134630997095439428687995872782998489331900380653009, 421296577035810411263703224190703388145905679084259369641578898928, 6277838136380846463400639568638752957277622425718138316275, 127329077423463715303939077880543456577904000411404018461441606306241725801681482361873914, 5446435839650822076600602406051510270788758687810883365188778003965439]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 11808820568755041039426120443483799414520022124907331791041168932687974107674829965856681172142573237347267055764176579467392584604121093469923520818621205272592921337148508479763019630628080913409347101532379010638469077250359874088552033128935917954243326411681580652391558701694463712715470887486096286381100708533825149618223785319066121124877236124868671606337112795917022648677066992970097053811554668995075954426394331238116740095114733713655587195667914963478297886394104019160324757092109968504092357527918519669939432168347944135261285609697277649141568183547882905017523614366613370311786745684156840258966473031674492174883239374274622135163584113105763105864860270477162475971462923825511710335791461000119388630483824210508250621005509924485847546763874267794585597591357900528156206814401974319278064113391290033715379271210807869223600526293309136610556663134009967353522542460439488669798986765094961648748791363675078790479775074273088124226681039746430789308641169805123723315545173995054591355802008187359986723240240787862574273509827245151272964770131010105179673039287396993337863701721754815359429757059548024149523562766847718346476699516414232550984608680643277773118265176570613297705496196600907240760125293046598146524544550062423449658883522034687903477900911522142958645966908204710385201063221245739674853996262347459987847184897846062512175794819848150666948849615821347711229994454130861981565189091867492374748279901388737121421300835080892332352684528778649851011236292790770971507929737573628738267412970669280173253792221186245339607367026059832261693153136289164972018882113507285045470031455106693106390052760930852403222301109997393412284459632502389068147490321858040037137238335524978208713124205481039867134034350820500367362479160149456840077521958978555977394939347034006754764660158293113404005545874306843299332909172938687961314756164560157264850496537869074636175650059404169833252363040568760559473685487592296558234608665419092212927489326057942488873112706999023872756562584814188588571022147869485088301377377891742119445250381717749565257893737088357115098904029859201458167545181948407842155142463045749104248561488271932180260410169402034751772008838736821663934012501501658296677718054292202179384757176351136459182836738528441513923555824383078121627113263580447445989054719578771396615318803174507960821538087947268258499084148899328890734544973657708532181711720242900258044911123127088338457170933545291599195930484171089025551574145449110509003168651913814481901781556205104878369410845595046840082708677243080408852317679964119041686145958639388725953180160765608665406350724801800952764025257233426117910154790578691681300662983656991058992311704183229514667950213882344753572651659323817123079805643918866229585229341188019952125972162557700171752488903222460825263124641904053039143892866635350166660)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6277808204826867748256075580403317878589072151325545637778, 20771049489404237756460241326188435, 246086462363988876999107623070539450343752298029810682628490106900337182123925, 158213261923366617904213225703501481361621985306527, 4169475150374980369451329955744, 22717219886248567772404664603256737, 109647090805171987211678928923668715359360335204906582405171200228730484551350461214476305010679490468, 8544909740056696879266765800005099821006922886275289261276160087752671232445421793271366260369394, 24588919107531569350704816447883355021369330076480832728126524512605416702451466676215, 108811293695599756796864505, 156867727846865718932683342016377268223]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8530756522581525961959323748775209190826067162615483934861237946767942760601911760674909818956348702528792171429165962549329809839440244945072973544312977320958440080912884428235309647981574073357079852826565343749689140128427027012350434025086588521135494527829112267821441230500408513098610638306242346587552153152973701620287337316826806166906356228677497308061543083944086176024307818109353849394866491986829369591607555897217445453941665711326187964591323733467410709758729717168206477558776237767940129993481472034075756583653500612775810887052816564308282916358060168629799899552417518856687268364121819418151633127767390609083768444056566856932163450160730721940350403390697171480722163954936043233431313714389362911675495902784516149958850777422361891257526037784369813437750225692896616581360293170370268217401379698623681045077915516151308670391511074250820834658404836226627564625324778115708375317916081964164288269995143991475015158519457265635522372403290121186145477999708097201036907236678596087360227962608581023524118918463161150596434659337986516818607915115514620989030098630417339263230084428185029053244521919519141997341115261845945126453149160458406120935443557891087825729624342384486166816668710168726708372871712815395805337309819124695976662533840246573563520536085063382735398590169554380892519202087867551332946428325494571460472865125982954201588012224343774048906666454165754153950222223795739661014251760124146071662305102285907080946828209874771869319343816557887505747819432593686662710016399895958184466607245252508498533980351112703519032158629220419839074201332714503219935207853843248915516131758567060499481662168426966848294871217873125411236429663557825891465817147025105010105318570224900227944766821669687754945407788890668267735997741545926040647192210539303204066418358414535810115077856026053838460563407871133748438082521339667902046720381227109771174947574817257009185544342832353309384699798253813199011964924408411826869167992590896014004533357021936620901828898246990208673839944596885780310501753372347496546591613211133402635471197177130151772577268581499505025008621675252347971718568377020468193601146103924890908982907884658785071960597875139176649637672295215816689935855287699554825277468013644892899817743272568832636231733177805462840864581610250827763292069004046688929219957236110540149778251250268611157045831654981807005575040479097642273875268768748636166722094945231756384190912207645797496401090983116875049848403489816207878808408727179242269040331635747902969362312066946994092862088496159933312058285732357449344136959145793254715568344182297445285745163951470922248102473824065919353925820971175880187741357730941548870214592102294962668525154961447351985886278823711325421899993022980242322577851616637313062355864476)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51427804813941701887309463096249373189395405813513558074107905, 2178003884341876457071997795710076939675672, 170159196399425862488823578933936269337, 20365738087149918550626082799659035, 1393941473741565880508923519037128894621754, 24015403004543193513252696455620668, 3451261559077358889072256946374713348173112005830314106165955748735041, 421296577035810411263703240524257000509413086648631703005194659906, 30039851362791610961805129769442185011222592829179259437560480663903709252, 59179443065590373296198, 18824265053752961605999608635598921, 24015403003334267693638067280947274, 170161062420692043644926994890146719876, 421296577035810411263703213299006999976069713324571698476541061259, 51427804813941700593713772484216722180941289031068577977641223, 51427804813941700593713772484216722180941584719405712614926763, 2616206490292044037452481634490871374798943338411726460467552630904850029443066306, 2179035620732868011873547528644, 3451261559077358889072256901773222949489064956356166525864336526191077, 216637380970664130895770392918473600851338998635909273684471637120227971573333506250488749368549348568205348539812153126260320767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12311943838140656593671968600269194124388480741588067303332442476400043574870259036939861319374475711705713925993446064796942401222367222035131635798662384113820706045794894748934875970876506006276134845001261057435571737130520022378151203889258859865229724436535249172267395377203761564517094327576195024415407633285563782234567994271826765405899066636236478614891865728884327775250980094558406934050734222107531743038124233560591890878941181077040892822543996205986913125452006663159123952784246397640582014145291395909652406206616515270112725657262276109381583603900414160858524602225999735738434219864615758138808929361269725950744378599537658926742475469576964972720981150327082900210929922391547541694511410475359857788395911100468486056495248791296563853058253411280884715744435987909422094178326498972294066131091681952144751190855377803215873435920097004063427115761572354395678813017862682919903456909300530011635590370265092157669013473474295394061174049497671878250901882473767334594397309658330746940868205785693803638750643350550242748244606677176252714449062510823581782008604536147833904897916352632647500702638738040239547797573806437924645815575420639879273942177270321309556341409285727452249233057418686610363070282681063599352858787968755530778818335030514313913030212172683806367966564980854900710317144139530686090996994519329062137979830302600374861209461153398947597180126074603597429182779733013443872420216810718840277914039964487477869394258691657554902436965579872180116661077333097510949866393520501086390804976630759617269135975217661317791566573141573534190975401269447511140873485956893752132307424491110002303507311403256553534058228421926685790533894193242871977130940808425526930370478744378679698819859031258331385216174210272813130000854003864367342627813683133937267162033484811099928002420338615956563232186210681511981298880188628190194157940618700866896330665238692387996416360903400219656738398567898669547233567478890174515834319099453340056900849512935954247567011492181262872848567344621173876653441014590697742205345745858042675354614718101574562449815725251467752838337247580234605701608496021263684406918592764344296872716992074911601569107560441416482577659737343885877117818745876193042320648024390786306039869262358890708985743644036104404990522129087971344432125680907623224598673437007354031939876929427662252305121193986220976458815976844545896133946437706938778221357773181900901158662925533474854082995667313136505467876480496276739629973782046987646064860016407321847827474681338943660003689381073087846238714043977803458115685114488143079441813819381351321873616830542420145232273115397562708930191818661686339902372230512045206225872076023918634634594461820855649586339137246714396131242054281359258469005896448435387214238977922652492889228843558558003944975080269743412761877211826467043689230745443783082)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51427804813941700593713771154663940426766322012960525919234589, 3704061686202935194200644987424, 15543100271418910559562875717913349175435926943821773489398405449274611543516394596899, 127329077423463715303939077880543456577899980389789870140734468588740190032690208903309872, 60212208527737974401680, 5709606054517626452954636425123983906679565019, 93546631764563274789389551709251403071057757514569, 8544909740056696879266766241811245577001711693242898340415634873013198599178476746542157838986065, 3680243367349778032978709354135704111072579265864837006839352513538910, 3451276369422187200805426062691949723392274204096296203209303202409338, 1393953441662128334917346246349868758444973, 51427804813941700593713771154663940426766322373248496108874699, 156864157657444936756098746479203527630, 271853087890112113547679543512110246865, 696982702600493519017820012839601997622227, 2297839179764705474389642324948, 1112348972156052866817875284949401622090546914055392567966774575494869835516245771713812147167, 15543100271418910559562875516972521881920825272042176125964735746364257898665087347681, 1104521099067983236546137101994110035172086524619828196, 156867727440812914121608343705951153126, 1897351107350941230415390004183667812536924474507716802073432283169302064352635900, 154924883239364777856185330657920971742169965439999]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1427698717603726450253414135048482936619282399728296937353446631742947106468494376968308737103678537355474414823605198929057947209390124667311358081380360519867100923012121709692055267514099411281605448113801297285926561813942032398778012876140238153353554172282789704394555513333403581026390145958416472602398084848584370525160149055829118384589762690471370138562428104170593282188424951063225162112406137454236739861833899053570450867381464209080123781665310887894489568730761444870484209698875008902633093565686160518625829020192748185525346364389112378366987440938691291193653618616236764815203335313540124382732188766604221823813981112642618629333677626277979007065315004213952539525081478257338858260863603475242685668657675607777877535300361231662820312020313491313990961669833828438046622177862162024267339750104398596293266084559696896299524741462584480119153339716476030868033016986363183053318036996505984954774376784457251408025399589031667099861722681442712415193224591996252753270964254012485908002042986961828986627719054221699915328229108973969795119463934211132797103993203879418225126439796742673178610086786916024770418877449670219290173085758268451040570223586687570726278264354007678174757284623960714373048010271898717700958921942653835059153592571702559403867305478598277193625546913900260009067797275294204554647196956921013409173244099978968391005737127546262560955153721074774174265679652428740180024817647693888776925880476647277415879214273937297354820735050637117206929587723949974267889197973228432338299475754583737203801532257503774458139108725601044605948830390226459068203132523092253739615586396899316038917434495506231221489972023605060014246041271555301308438492900963460075631572431252791636050613026928201367879030951732684373377320718266380112399884930652605298728102072448268565127641982562823970118253332803687636362286619639762118342388963963742069932064437454542501019688310763948046163337213978745772008639116995903739299670991646680072548154142739631137354005946430519001546967714711476388515290713737899913341182740407385515747344112873879105534002945050256940729622480494070951381788792914742705775823054562942098517632780565010852195725200013916490829758557040367875697795012789149912317059315599587643372806492984862612699901659729449626858912262071850549351036370525675995599786087544148489344093522551248037456544739674366321657899280021256340884523420043476315464999193573599327665300297535048050159657870076492347271811321310937248637740224509773023362692976508034707211161485367098595397004510569106986809726796041215643002257710233445142198030758366665136933005199644673917152825460967776048545410520310948495098302023957494259779250117506189923010752994740284271494717973056126773104448587264961617223923267471680656251004691942262973056371334122082950918490737276557480314022785621662134723676596)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [383170292934024854375744192723772197138398216743857268, 12283147805460111088886851181827048166405638462492414901949098034282525518333238225957195646119111, 2535494646297624477092943965440, 170160332234140480628520324090238545153, 127329077423463715303939076235038899256695400628613062966950253762272105259679553604594954, 6277808204826867748256075580403313040376748268408196083084, 14273173909762199323939141288564241091968118175, 51427804813941700593713771154663940429184616464119545845296630, 10616439774923771368526193856293613460075261431, 159160436019879000304889745075357022828412349802584713706805123212357923187434337902046719]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 614595464512366686005265330453105189364199404524545283716161281539866264215975927372386609983399237731314909595554677316062023023100249485337528380960937397571272945637578975190882288498012482179784854690535605162337716317134158028649776360471823546561079101546749376468797001947176103266840978593810421700438694686077401367569267270804465338227682048623922554894954067758771640071826615220649019579766260866986245097591841512275960387125318851528680114800751330219915461749065629363348056373055144117779750845553331976401930059949811279303657160925714050325191031305066224786528404919329931837621971865210566409542931420160964210257211841773272512506512850252127238310884262415892807361166220473595082798304539531757399099388710120905503936581193350479397864564264454807123442903344973814964688724845590867313301650353717191273573234696061105507122253480515363045280443885438756808724578200897902652777237635798549251092976908770837599607152868858989624538258376021013109310894023803194781158670418138924406688301831773217798589210061911320021844968674044470979950882067555369739273544817049262514773250172288500980226780363746437253833491978607320241299713231529181859541148419692786805903598840671490865164827876976729787008204262366191724177651748144781672903588200524980801453634347680740861029302669147678671388566754954861565297981014543803332715190018461303760850098094641879816852266202727061085466315734904054791551772660836684017044335453763512556635149832931680005114891464023430934972857893878261722548631454906524538941541102024062114180563315336273957865879116713707863415270658981288818336297429783988455579210522427698614528775132765245778941965126482957644465000517903394754984652117673260104918105441230414765757404101290908444020478525136651737600864262935000290266841701139590900309933776264043838653886049221045711991787034876157739240316509913675360961707915954863177459320488397750765022021251576934703760090968668581264737740933650320214359857772696003604968052636678085004041891625546789507581793812419327058975880553070993578859966820038977367726556987281369202268314809430862970571818465068679530260156397342912421915652728321092796847121895660861544657832465979824111158692819567284225628082014766638309266294231409048987835853736823335979319410743697197747646143383977089519571754933530168296994570342136897126671941007921614940553105746723879896814392754963077816871242808678245542294743149803815271502430648722775867936897033118233635552769128889660441515704931387634500923629254107570956346703943282929884947871659138216537315050334722574556213691337280653733856101444723816155813335851712118919380676483638235962996001532517802431445224985621098834919385733837885294766769603260588899288654645710218526832253423003576606141163542359815943743226503915928145416147040962692278291169767962184088)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2535567196016495052774620212873, 2297856097936553338147858558869, 31731750880767913176983, 766334009378279754425790476123451298874020220589879201, 27098418441924980053435779555831715, 15543100271418910559562875717839777414294921925219549968148981271721758788762074492837, 494469403285436677437927334, 57997734437800861675432, 9048236843565141844602056592488149192725130253525074718633, 2416744297419774078172290887594, 170160332352979090537502972072613064645, 18823720296050358060243661689401291, 3666974043309522822485977755047968778614597990943688919825149004918736, 1897351107350941230415390102275363453001224479968701059692676022997006902714838995, 15543100271418910559604022974283850417956109692715457461674181344489519491991583895545, 6277808204826867726488637921429553675442150514988593754111]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 483037759779101098307753124409375532954492720411303072849354631196459358743481205218164905715552725833780374885224235165422218233788904886508862493297895349380986382742150712956714900348363028631577767536935858076827348589762633661985857107635119739335148049570233273322228391255658871556698686979282029645182708655368480924442380963331507934239856901507016931530164517950904074766508556485582348412759483844285141732656597569476057789807599413336164999304083201332422860968761476503000333006064636954795833793567218931640241724784980810235397319509018110811559122566886033429840225329648013020420481443620608361169826268350790811871585371797009829282269700399168740036214726100012515536853115363655506813743734695147667043627552800967696516859976589365985640523113008559946746589280363087997322708540215504626075397895074762033868568638643692674768391922338880363089161622112791578522302837563949014109863401443314532477655923126032399753753480319230410185016386482843054591379187733248235360489145445633583613787520464427572209310435973813602336856944115260987701052728561381589481474870679429304781392104730236002115641849849340166856764922964493852677786003287309790973008388677873108310163016907129893459294752320640782198072826065082493485302296157126516365588676046453512739121199345792482793020384256291059076055146624908733124197272525194111624139652759808103827807123736131943956224332227875397216846095244511318515565643490368246236976710351002152089178680952290667647618967650855689551978970929726204349252925738630933651760843303964037994402163378473709363212974955715763105181783855582202401180264933710526509314174447660916470599161973813396667016125792148687317337645711810675266675448264393715702672346801018071278092766657218354418959518196490268666097128886320700514521939108422383390127667286099666352912044700341882492572039366473703764979103501802216820294935952364783648409351191801018520067308439974851454579114927985526664042507349482438785785393025797523077770108701640147395089645947076848804906701855322376007800225222334668394409638125447867805819198404621833084262740611576462324841803068190725943527571744624581568876683781103155506258040170881591129523996668152643672531970243960886194861374219237008626479152179929817945240365792111827119819859019575626645445515620715559791171222382215902694846489157942901041644788467225399769685449802232929044823925987860867096708822729803542617481739812834988625362508530340569690481005042131085166427764029320242136915363442983964840570613194917690671401323980765769108468284774126327086931369067676543628771737112385244858729246249325314621087028395291106800701188471895546744728857212675774505560648378702275392378282882205906336548904300976020098350706729941688410909308938169616004101983960722513913789196616583757136893148905785047754326131835485630436575951946628002652310417060130200355304)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1897351107350941230420412568307377494359991342278020021894350895585314589897175072, 1881862310573034611117862629445, 11419244821343368600690941681681759989612359752, 3451261559077358889072257436991107714223990610011317516750837697261641, 93547122653257980719447107420822983207607667208320, 77656746716158879549849063052508949298004230740000254655197469144589320959838219990718377615767941290, 231610242596550443165941210512024816906669780863863229088766433534777569620163, 24345966906811018361189922409984496662316554146736769024113086590089736464771578376405, 13618567536171497961296046204937328544867707428857138192948263841000263690317725742947546899427608, 15543100271418910559562874914272654611885021807528968269002423061941165739185051054416, 10005331192842270153232442913999868509985644615357358682452, 1043079802253014755769868925997411996286156639353158627083262141852388578367796168352873197917, 15543100271418910559562874914272654616269660632888542777444497030619751466494235029900, 89685824625843545596151858077843390895455622488646823374938233667062973332271135164630965836644233619, 231610242596550443165941210512024816819555499467437304986907821224393316020657, 12282968536347485988527144679400922070961837160190106585811683471540405057815436334754146300604860, 38482852321233861970233603248766305250135224493295160767629851672627830681208228226241231047802346428506304983543, 93546632004184540334842781789227919277895082848762, 81962030895174043164051625901101346120031258538984010674352639]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1007907805451094788336436007854720846577516944716751150042476247510188595806751950971489330622860445556583577041503653517656177795403187114904776963882990211020778960706642985223666296957021577397065902369363009863685206007961019001394726460402752382686106971853240663701828373232640566556220136078012349123851445097157696612819499995308660855018868573696861533350817011781917948198722768367683712491942202145987736307827520700113742054729336451298313425477588800632146599054003226975326041907976642983219786995773309740397678080747581822236154844456674264155931975124089022918994105384352121398130291746651338927805507300832836922375602067710280611802258339427032330255021186416084550368415172494309482699001549146719487349567154851608368994067226730256867793643949392658788038056411295229939652472511443983875332932194611935520448904639870061044690706176767733051008247482863386806979596988922978412690965278005750998948393841578963106808115160054584702570430345347824029862089624935102458843757753504485195396056646801435470331048406758052046302554641089052794360982487365349459060721805345764873641267781126907390359348968328046470461838070093205323924280914360130750728804187489745589291242907650160989765128125848962942870142599189115354277816919582955122778884593428469633021263672547674516263375163031739102780135361731475211290542101216065943848107935346889314030264775671947904791138527900313853482255488854407664577699246319268026698276240035353685204489076671299336309367421201795074668506369841511999939554293469150110977941728895084847676856913963571090670747577618999933683704703433646585227756951621002474586095166620437276103353346130281685419148650129093084429934198816437727148335051281140282239264493337327055681179220330479303182868315218517699465919757776168311292038753143949538618819718209870164116859184566418629285461774039449063049896016969328636576727308300658769271693935364746627369661614461335913282350366383668574032187611765989443619163310028604063311086478463212054488557598007451770869571034709676854642213708971676548048208118744644775157990306272184200044117568668246773351229856803716836230090285189154380497325790732908524484952175080110837928588998939914293239774666062014155270898845400741503784861127761535492105646645257723125928901006933649930753022392231751911742703904890095427070317769447571040731041160085874555061030997622033628307286225308303644651511008472505341338886039782336824057143067952522375351019235957646446731512626221017546697912475417643890905460438583362747009957199201652854438941886251019613000746138444143161576376876623959905229484726355198869151306567010601114541736155807527952903591845588118520389919318389204937357126606258395708035749648066445937537736593369836076974702693205080389232990812330874258424281747231381164369747178409320405810200548)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [15543100271418910559562874914272654611885021807528968350132061476547847434974056198696, 3451261559077358889072257436991107714223990632980908089428792016679483, 421296577035810411263703300413953578396483227875523296083248198208, 127329077423463715303939076235038899247714472799556717502321029292894223594761480464249410, 27098557110553816461373318460027459, 15543100271418910559562875516972521880824520627192707821503384242420830078206407356998, 3451261559077358889072257481592598112826898093366566675111535666836050, 51427804813941700593713771154664138537070111272196660110602836, 51427804813941700593713771154664138537072178172224044035519061, 51427804813941700593713771154664098920571002500798604989215318, 51427804813941700593713771154664138537071292728508505977041495, 51427804813941700593713771154664098913317447583110829940978264, 766334009378279754425790476123451889476075353956725337, 51427804813941700593713771154664138517725527883421066520736347, 6277808204826867748256075580403313035801181116792222167644, 51427804813941700593713771154664079096603346965205097972019805, 766334009378279754425790476123451299144236198232109662, 51427804813941700593713771154663940444901095363385050920694367, 51427804813941700593713771154663940437646654893895346757087841, 766334009378279754425790476123451299036149807175217762, 51427804813941700593713771154663940389283275708761884965909091, 6277808204826867748256075580403313033587553804750325985892, 1043079802253014755769868872070934634764280830076268227550626410004508416793758249571817108069, 28272734691961724019279927077646101113055261021273129262156978917252837990, 3451261559077358951938751258809704683603210229328803795663222322279015, 421296577035810411263703305867777018964719986757739696880607605353, 28272734691963733427600759287860862338572853304913113531145996694700470890, 5823769776681574006059338962009539233154804732141480587801350825095787, 302173255588313909157399818934122655682958023167555415077935073963582490620525, 766334009378279754425790476123451299036149807175217774, 51427804813941700593713782453426690567805760728858673862455919, 51427804813941700593713782454319156237095772039000441875903088, 766334009378279754425790476123451299036149807175217778, 332930529291976023566785861828517061320566715129013848898205886538942037930611, 296745501405314712496919929011840409969668220392297329360691315613973541565044, 766334009378279754425790476123451889476075353956725365, 766334009378279754425790476123451889476075353956725366, 3666974043309522822485977755058860475002757908881286817476200073048695, 2727366895959867585059109780099212862642754605715094220570145270840142619332096632, 46493614653540315031049587745021388913054230333389659189775775897978319482, 421296577035810411263703305867111755890073486762093411460408980092, 3023895964694092470923852346408687166925906406304092033131970819456079216180507289, 19392321088756927326595239915041434, 2535588959633159482657773859524, 664835268962581182731201263524324268151562361156268725888491500230, 59178578163329912681164, 158861568919450412960816208450547888848, 1897351107350941230415390004183668908663206925175502883944516419766412159739900629, 170160332352887205682426766852723618518, 20771524945420801474905606087652055, 10527214986814500991542271543240902627499651851, 11419168552891800208341377098742555713299067768, 3451261559077358889072256901789559163747930168263328381022559015416746, 231610242596550443165941174594160577867844180960829861923873405232465609896912, 28272734691961724019279928539326242404209641310124423282393278097803064281, 15543100271418910559562875717839777414294565113291722559407236943634481492541850399743]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 238702734678653015352451261382461842301952911108488492944076704991738257792130578882936552880169742276593230750478863157503783553589336901283305316717443605439918082933926638266386247059890748861486490983190834625566622104491523564487527728007198140483393073509606824184411842197090647061146283551743373456864222341157637515430371170637856091928369880962074061842233471156924508004473419169759741148693718655907521533843613610970468400824515831916393853736098584286456355320315579854000573785174041109053543969930771701944996287378926050626210587538400927795424233406743073288634217103290452918572211624750695123721203656974556511995662048139554314979351518611066433377894087189201917371700181558162963258377697405660097505184742518332526125722602852515112525249660692836570227046080989747622360828232334657908992675977455623852464414260695055450976558775599869375387740315224774725396634031353829990300528938413225670240493578442781003887408215129863205380026854836120153751233303568060001112165499583156163865547218413363198776367776566717108551421824916779185093004339050906704305969240618476955853330167295679948102227071687265897032602008892095315574488486656808665447353849150021254050333556723088790500992596344443739668469034387487328396312627457713210056885159827261129796361130098036935405343551673611370138372481428378211083125239506770321130727345260796381850620647540714092742263303437980868445599563944860065862724390424104552868991531929223002434398723266164498056384453482969317178118716516789682787866244496253102117067340566279726089419780731931375272629729255390848179520696544471908907297216004230686341312297247664856755690513883222492503623441299626279557644828309291912202769225538402312826006276011118970448679230365391016334997302632775921218731181688988459764377721446293336557162478626256129874082257891810690418816370431437144277123805679902660287572003965067552071226542158572670838888433198879758208995316610960366107049548271577153185552939164467551876946473637010760711166636005858587712451826089673554496538851144375053306388574442300965678647163826514230657880098512935829519121457385058739814057392219460795186542937414275212944944140761771225520474697509577244094996802111503468304960495896845162813230853809456102157201161510962033218181505234839612273773179640073338497325711715445354179415723608447861599607331803789713239827164593456473751346750152028558861066166900693682971428240793862893823177541365233604263392708176945823222606178432607828735333614926033914982064737743145316930488395954543390386612065979599387322818659571123013118551234464078310751119402676501684167499832038652285339488272418805943204646037725762972099522664618881681001298257489306898054025075080831967738019297794732598091351261484619847931321363958068538056258184805924639429774033419319294020346680560522867172543124723366778827929437643054077823080167746680612034433425199675780558560806137848111726623228924672287778494044620470625520410441626893463837680403481339925665848456924288930021179651982649130795910285647551513901901422636396555321671618261983281112674237004)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [25962752021863695096846729762878484, 2535586541189314916798713705493, 3451278014926744507044960611349260749772292085312399480452558808200343, 6277808204826867748256075580403313039785677836713485448356, 231610242596550443165941174594160577758933217997017649913134417517252587041960, 9880080908610033866749001024558759079529283857673090224831681062264858753032233867386702560244917, 6277808204826867748256075580403313038605086215996074145046, 1393953442635882061456272472998722667951390, 2535586541189314916812136592672, 12283147825354254742991400866467684640261498142336076512481915703753094042764552589289398187865388, 1222368809021769220026055965753953671704817120401818583765215065437640076615626327390893421883, 3451261559077358889072256857171732554050579785704547439708917436134863, 421296577035810411263703213299007243533309740096686656247835440629, 25560134964452099030514586101651104281864308173717701473915253345582852764579397907967]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9785489105668327420166466094188243543818922283838485899456105513795627846290472223819681028656106000423809122039032253831386311853737662391036334512946988296843584333361196308714383115022754192407620608280206316350866924783389533133055361141158315948445061831238930880591055466120118353740761479301124959010505162489593612075292238869008097533416312036399310810630381880823495934794136732160200088128345911373449891826071838109796239647155804567279623510543234240752961131759662897254584735505822683596147662437744682804153843982861974694192744404898717528619417926631370811493202275606206873177172073983269979797704884685361719515285988562109915186784859006411081854417524721719566781954423568758466856692595046046428166759021380611694930057404930878369717129098386996657246901915932493038454466339859188817373480985666174704846838361337981995736687119647763894407212715185489460104419211809210992900610301344646761979876752917985589335197341204235113899200696026890714682806230584043400256493682062546109851358003208272756524963948494081112996809923731260904844724498996913227610267814678840977780454681275456786144366856432420912036947858778922262661115038978607827940836280405766131724925195794011027693952878320917461510050191877301202114710058312870741679887667619657920195209603563045020652539243895960413395635917224772448989317071340940801614239112510068700783791591475557089613375875238425131412014259971048595525160232537335713822386132066821846434498399752219024417661999360687001512935154687289333764602158344014185007983139599078565619774396870795864663662524976645289149341458465702518763093600183011244588999671709710143365914740256110019989272012782960212058948113190802849034886569248136060665586511504588189657060578270283530756503398976091770294337765683373436678150830094700697885352937402157927071824738465139474088291857382290148908208251639349235475297649698138596989029392036844961023847361031889585707408175673582388966159907485214221974401525424318864877478515289626265698824550450696021061028726247885166787690789869304378068995143121553668045590879418092414307826284537114357569272786895516984224787963418433589971063475483814628286654215146253264248938419399344667260919062633070067200759457827393010172483722725122745628856008948156875729457845073139848115438781615426600864152951694004504375714211003310158189039685835265063659663671363265341435857100445108652077560696114717922701318109519927357067225521463610754970580742326229281688179617550421818306406439125056147402193331601164495857931414389794636432589643749238273269886674206576951142689390959395840513969974401833265144847670102939703512958130109980340527384879578986786463445548721896568749695465138115672436258091580552270416274049665069542703005941281839936429287596029236315711699330491891213104144032527804378750151426760)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6277808204826867748256075580403313038605338419775304152959, 36223816089515956115346671021953175047119357148573420454283437522173572993, 51427804813941700593806351884895145786571395401578967580063631, 51427804813941700593806351884895145786571395365550170561099665, 28272761658493222276463686113354288265511328754534591238457851442660947860, 51427804813941701530497539919759402923615430569555695946741653, 51427804813941701530497539919759402904272174355561491423082390, 51427804813941701530497539919759402904272174463647882479974295, 51427804813941700593713779794970698997977999598110659756996504, 51427804813941700593806351884895145786571395293492576523171737, 51427804813941700593806351884895145786568739034403556385666970, 51427804813941700593806351884895145786568443814440782994913179, 51427804813941700593713771154664128614204770608305120656275356, 421296577035810411263703316749501357381179737045564670609088886685, 3451261559077358889074450760078886877757118078384733614040970307614622, 6277808204826867748256075580403336012475916010800429184929, 421296577035810414918706344362686003531664362351161579869152524194, 29856974740725743986883367552923556, 60360034580741781862313, 1257855895930584951063626528700, 28272734691961724019279928539460068669423287535342253578400498361027049448, 421296577035810411263703213299007243533312158538801842050082584561, 231610242596550443165941174595256882539926870171173975056788592046003851147262, 28272734691962729091323095956544812674755134944405893632131382294879188991]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 30908378077942158687166977419748771693061560785290452055751790736900605259260222432763671489985455421171198284720472540281010839734644641905430948160634835988974540615815438703572700437472073409525711820062506119698454644957818709213352752967975611688685963213952554582264908758278520387554981963390762940051367514514195781550817541110431611634861112035116865533663073578289747589455991275554377116412645277205323767402562176648857527022408132182870151102756440082289095420024233692891479472188594637302519754347015945183145667397523818706806381191162729117108212721234928807713851853278276643533832239036539330368162944907096976782349503478531404013174655215820111306558169675888618077015651471964189662736260070797529609068712042435134954822590673018450561471795696405320372705347589532002181944810085745415349167518817058362848444186319832504191362105632335476829569155850498714698870641104985316542297387364869803285472988471882726219909119098907240040511697728083233805319841303510524862665583229814315769264216219106955810124964943427635828613348813539853607743544122734042772592839361845391979880967421104011468903858568174953004684956358865730385109365527602461372670857332346930957479653523702376788914717531026864107005458847090112711736750193927509330293903607496243023982961713611799112974277891049640370214691746830122219394500562499257261534202794758795469910978958117360930618454858429229823949517647535413374977055253696177180597544237778046733404845235701463076593557872647711317361609241293992796515244107688327733661875010661057018224251188350025322168209689441568445364224230520685306243587451342883502533927841568939019425652219434967170649738080304175730732486548488948081881350015921783745273498376539521798099127748070052477659184595621479005966145311352989623144541550686147586069245690689868657158850850459900213532506106618460637309344429989530355529751131436704218920172339397930460812029646014097850276831217133119510264416848571079906799422095426185117202993546858137237237332597485815805940009052561221557744225404065457384871130242105224552782079117546784784605542692416421331165666021119159058578317280333309947604960918255440737271462822427638493926022300566758230335840492347383504296652367927461042582338378636080663328319145098625350621754261224877817701612538789602224768454254651536157584941986524757764764713954289288734671752050782647284296962640522592382165718848793154460188828670801489535906834457089013027005074179834722551715536526802999445771811975125675270210436984455332010326385048145945591387233988511652317268224809761972827807797315924396853706335719051908940650633329099485259525586300743594303862827360434099814460913139182910815261903976903796027966927489822798302102950665506733628389402195980010742792827712355429689919595007028388463391474528855287852235063508623680956253373279930559507213953447263739055242911785784224847075974295711647089)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93546632004184540335179501479913488530927208151457]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 418 s20 14336 (Replay.Compact.unpack 418 14336 70367091707429983140207461543520911847195330114040582493830814070628895755289990483670193214574968685961616406659234195456708647307343516016810940502828412255336092047365227388598373185448751767184072910545866518128592478180282748163469069007482361599922198542917570097785367053865708633951602527563051274263478727137108418799410150384800648585707169193313729921619770413071231479689124751187019454818248635429732053355319511633534479154316730054735854106675133492943984756210380312888914478754087521902350494188058714061106426489136848466514681814885430350451245358950951774012436903682298478247051508275767845464015743088385636070833160938214371941520362517286325488245289206451842318287629657219161157976638661193319871661694200625220724771839492963376308230108194225527791408685199688413516037326144469415177051834569289080980657920591710928187185401070432054245315914476032354145708742144465906239282759898734754916228787716845312589389394010477500211704008679233092938689676772488610360740718341501073678485597900281789180518911692464391223531030707057286924422037264078256253132280762230155320951364283973602175597162169811096350713788352719581294061367095246953825868943708739342118985928044059459194286894860189806763500235698881210848024362272822013799256988388050125201067220360614986803359603295327635211697946059256905375028924673398288313573613907016536119884799590401595554880886277035342532999488160432797878488881061873907593732730841444837264462502851811203068612753658865767130199236316025281290614794131491864158492412710989411679931934987376035052692143138283780787660020385402504904901424422416082428385935371699527363859622682845765266227958971895315850632483902119520790543904882144304657314395549036227955359524970364475997111357317714907166635733320742108969474282881594809358594735897562556961301888810528277495054853403780369001751115304692306998409526885023060156177070512806808155775879728102746940163531487262732850165143970714375307849515282601852510673084224250030833750497238897910369343870793489214963051153604091250641433204865817173369381416050034281542122331303966091143739232585704009576529714049826517530428789611299630757693064537256930987068118910056806778298760612301453448610558835481629411010237867899255778357880598822608730062177679880962558400367674718072108285064170884472933)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert000356.Roots f) : Sat f 115792206567425340030221919006252407858530594696861082391507546213002715856896 := by
  have h := (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 14753
  rw [show get s21 14753 = 115792206567425340030221919006252407858530594696861082391507546213002715856896 by decide +kernel] at h
  exact h
end Public000356
open Q7.Orbit000356
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have bit11 : assign z 12 = true := by
    have eq : assign z 12 = true ↔ Seen z 11 0 := cell (x:=11) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792206567425340030221919006252407858530594696861082391507546213002715856896 : Nat).testBit i → i=25 ∨ i=29 ∨ i=30 ∨ i=93 ∨ i=120 ∨ i=124 ∨ i=160 ∨ i=188 ∨ i=218 ∨ i=232 ∨ i=236 ∨ i=256 := by
    intro k hk
    have bound : k < 258 := by
      by_contra! e
      have lt : (115792206567425340030221919006252407858530594696861082391507546213002715856896 : Nat) < 2^k := lt_of_lt_of_le (show (115792206567425340030221919006252407858530594696861082391507546213002715856896 : Nat)<2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 258, (115792206567425340030221919006252407858530594696861082391507546213002715856896 : Nat).testBit i.val → i.val=25 ∨ i.val=29 ∨ i.val=30 ∨ i.val=93 ∨ i.val=120 ∨ i.val=124 ∨ i.val=160 ∨ i.val=188 ∨ i.val=218 ∨ i.val=232 ∨ i.val=236 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit11,bit10,bit7,bit8,bit5,bit9,bit4,bit3,bit2,bit0,bit1,bit6] at ok
