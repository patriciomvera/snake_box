import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9329238147) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))))
def RootsLLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLL
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 7305658333200028598407) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))))
def RootsLLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRL
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 6198790635083801870468) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)))) (.fork (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558)) (.fork (leaf 7379454317793767399556) (.fork (leaf 1138699) (leaf 8247209713667))))))
def RootsLLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLL
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 23640372502531)) (.fork (leaf 41232558546947) (.fork (leaf 14844413698051) (leaf 23640506720259)))) (.fork (.fork (leaf 41232692764675) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 80396297311661228071944203))))) (.fork (.fork (.fork (leaf 78624544874627) (leaf 85221614641283)) (.fork (leaf 94017707663491) (.fork (leaf 111609893707907) (leaf 85221748859011)))) (.fork (.fork (leaf 94017841881219) (.fork (leaf 111610027925635) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 7453250302387237781643))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559947)) (.fork (leaf 24740152582155) (.fork (leaf 42332338626571) (leaf 24740957888523)))) (.fork (.fork (leaf 42333143932939) (leaf 42334217674763)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))))))
def RootsLLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRL
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 81000834017453136398098436)) (.fork (leaf 86321394720907) (.fork (leaf 95117487743115) (leaf 112709673787531)))) (.fork (.fork (leaf 95118293049483) (leaf 112710479093899)) (.fork (leaf 112711552835723) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 6346382602072256233604) (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 7527046286980976582788) (.fork (leaf 1171471) (leaf 17043571204107)))) (.fork (.fork (leaf 25839664226315) (leaf 43431850270731)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750411) (leaf 43432789794827)))) (.fork (.fork (leaf 43433863536651) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))))))
def RootsLLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLL
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365067)))) (.fork (.fork (leaf 96216999387275) (leaf 113809185431691)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 96217938911371) (leaf 113810124955787)))) (.fork (.fork (leaf 113811198697611) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6420178585566483398790) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574581174410) (leaf 7600842271574581174406)))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 26939175854093))))) (.fork (.fork (.fork (leaf 44531361898509) (leaf 18143082831881)) (.fork (leaf 26939175854089) (.fork (leaf 44531361898505) (leaf 44532435656719)))) (.fork (.fork (leaf 18143082815497) (leaf 26939175837705)) (.fork (leaf 44531361882121) (.fork (leaf 26940249612301) (leaf 44533509398541))))))
def RootsLLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRL
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26940249612297) (leaf 44532435656713)) (.fork (leaf 44533509398537) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 97316511015053)) (.fork (leaf 114908697059469) (.fork (leaf 88520417992841) (leaf 97316511015049)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 97317584773263) (leaf 114909770817679))) (.fork (leaf 114910844559503) (.fork (leaf 88520417976457) (leaf 97316510998665))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 97317584773261)) (.fork (leaf 114909770817677) (.fork (leaf 114910844559501) (leaf 97317584773257)))) (.fork (.fork (leaf 114909770817673) (leaf 114910844559497)) (.fork (leaf 114910844690577) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))
def RootsLLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLL
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)) (.fork (leaf 7822230218758660702340) (.fork (leaf 7822230220957683957892) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622)) (.fork (leaf 7896026205551489900690) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 31337759301653))) (.fork (leaf 48929945346069) (.fork (leaf 31338296188951) (leaf 31337759301641))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 48932092846103)) (.fork (leaf 18143619751945) (.fork (leaf 31338296188949) (leaf 48930482233365)))) (.fork (.fork (leaf 31337759285257) (leaf 48929945329673)) (.fork (leaf 48932092846101) (.fork (leaf 31338296188937) (leaf 48930482233353))))) (.fork (.fork (.fork (leaf 48932092911641) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 84122774184073))))))
def RootsLLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLL
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715094462613) (leaf 119307280507029)) (.fork (leaf 88520954929289) (.fork (leaf 101715631349911) (leaf 119307817394327)))) (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 119309428007063) (.fork (leaf 88520954912905) (leaf 101715631349909))))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 101715094446217)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 101715631349897)))) (.fork (.fork (leaf 119307817394313) (leaf 119309428072601)) (.fork (leaf 119309428007049) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (leaf 17044376608779) (leaf 32437673631771)) (.fork (leaf 50029859676187) (.fork (leaf 32437539397643) (leaf 50029725442059))))) (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615371)) (.fork (leaf 50029859659787) (.fork (leaf 50031738740763) (leaf 50031738707979)))) (.fork (.fork (leaf 85231410240267290920763402) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957989897477251090) (.fork (leaf 85232590957988797898440714) (leaf 85232590957989897410068490))))))
def RootsLLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRL
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 87421711769739) (leaf 102815008792731)) (.fork (leaf 120407194837147) (.fork (leaf 102814874558603) (leaf 120407060603019)))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776331)) (.fork (leaf 120407194820747) (.fork (leaf 120409073901723) (leaf 120409073868939))))) (.fork (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618172539944263826) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)))) (.fork (.fork (leaf 1286173) (.fork (leaf 33537319477275) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 18143888187405) (.fork (leaf 33537319477269) (leaf 33537319477261)))) (.fork (.fork (leaf 51129505521677) (leaf 51131384602653)) (.fork (leaf 33537050976269) (.fork (leaf 51129237020685) (leaf 51131384569877))))) (.fork (.fork (.fork (leaf 51131384569869) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 103914654638235))))))
def RootsLLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLL
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 88521223348365) (.fork (leaf 103914654638229) (leaf 121506840682645))))) (.fork (.fork (.fork (leaf 103914654638221) (leaf 121506840682637)) (.fork (leaf 121508719763613) (.fork (leaf 103914386137229) (leaf 121506572181645)))) (.fork (.fork (leaf 121508719730837) (.fork (leaf 121508719730829) (leaf 6936696433977169445004))) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 18144022454287) (leaf 34636831121435)))) (.fork (.fork (leaf 52229017165851) (leaf 34636831121431)) (.fork (leaf 34636831121423) (.fork (leaf 52229017165839) (leaf 52231030448159))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 34636696838159)) (.fork (leaf 52228882882575) (.fork (leaf 52231030431767) (leaf 52231030431759))))))
def RootsLLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRL
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 86441664369572064459407374) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 122606352326811))))) (.fork (.fork (.fork (leaf 88521357582479) (leaf 105014166282391)) (.fork (leaf 122606352326807) (.fork (leaf 105014166282383) (leaf 122606352326799)))) (.fork (.fork (leaf 122608365609119) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 105014031999119)) (.fork (leaf 122606218043535) (.fork (leaf 122608365592727) (leaf 122608365592719)))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 35736342749213)))) (.fork (.fork (leaf 53328528793629) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201))))))
def RootsLLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLL
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 87046201075363972919820312) (leaf 88521357631641)))) (.fork (.fork (leaf 88521357631633) (.fork (leaf 106113677910173) (leaf 123705863954589))) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 123705863954585))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 88521223381137) (leaf 106113677893785)))) (.fork (.fork (leaf 123705863938201) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 7084274890716363292816) (leaf 8264866511433774596240)))) (.fork (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)) (.fork (leaf 8265006124671624741008) (.fork (leaf 8265006124671490523280) (leaf 1351717))))))
def RootsLLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRL
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 6641602578041397330052)))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (.fork (leaf 8412526040113556504708) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))))))
def RootsLLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLL
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 6715398561535624495238) (.fork (leaf 8486322024707362447522) (leaf 8486285992611741450374))) (.fork (leaf 8486322021408760414342) (.fork (leaf 8486322024707295297670) (leaf 1384489))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26940786663461) (leaf 31338833174565)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 26940786663433)))) (.fork (.fork (leaf 31338833174537) (leaf 57728185999399)) (.fork (leaf 57727112241161) (.fork (leaf 31339370061861) (leaf 26940786647049))))) (.fork (.fork (.fork (leaf 57727649128485) (leaf 31338833158153)) (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 31339370061833)))) (.fork (.fork (leaf 57728186064937) (leaf 57727649128457)) (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 101716705222823) (leaf 97318121824393))))) (.fork (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 101716705222821)))) (.fork (.fork (leaf 97318121808009) (.fork (leaf 128104984289445) (leaf 101716168319113))) (.fork (leaf 128105521160357) (.fork (leaf 128104447385737) (leaf 101716705222793))))))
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
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128105521225897) (leaf 128104984289417)) (.fork (leaf 128105521160329) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 25841543503883)) (.fork (leaf 58827026571307) (.fork (leaf 32438613270539) (leaf 58827831877675)))) (.fork (.fork (leaf 58826892337163) (leaf 32438747488267)) (.fork (leaf 58827831894059) (.fork (leaf 58827026554891) (leaf 90067113590792198824411146))))))
def RootsLRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLL
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90068884532267570048622626) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643)))) (.fork (.fork (leaf 96218878664843) (leaf 129204361732267)) (.fork (leaf 102815948431499) (.fork (leaf 129205167038635) (leaf 129204227498123))))) (.fork (.fork (.fork (leaf 102816082649227) (leaf 129205167055019)) (.fork (leaf 129204361715851) (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810658)))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 33538393350187))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26941055131661) (leaf 33538124898341)) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124898317)))) (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 26941055082509) (.fork (leaf 59926672416805) (leaf 33538393350157))))) (.fork (.fork (.fork (leaf 59927477755949) (leaf 59926672416781)) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))))
def RootsLRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRL
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 103915728511147) (leaf 97318390292621)))) (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 103915460059277))))) (.fork (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (.fork (leaf 97318390243469) (leaf 130304007577765)))) (.fork (.fork (leaf 103915728511117) (.fork (leaf 130304812916909) (leaf 130304007577741))) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 26941189349391) (leaf 61026184060971))))) (.fork (.fork (.fork (leaf 34637904994343) (leaf 61026184060967)) (.fork (leaf 34637904994319) (.fork (leaf 61027123601455) (leaf 61026184060943)))) (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 61026049810471) (.fork (leaf 34637770743823) (leaf 61027123585067))))))
def RootsLRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLL
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 34637770711055)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 91277957943849737030778894) (leaf 97318524510375)) (.fork (leaf 105015240155307) (.fork (leaf 97318524510351) (leaf 131403519221931)))) (.fork (.fork (leaf 105015240155303) (.fork (leaf 97318524477583) (leaf 131403519221927))) (.fork (leaf 105015240155279) (.fork (leaf 131404458762415) (leaf 131403519221903))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131404458746027)))) (.fork (.fork (leaf 131403384971407) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))))
def RootsLRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRL
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416622121)) (.fork (leaf 26941189333009) (.fork (leaf 62125695688745) (leaf 35737416622097)))) (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 35737416572945) (leaf 62126769446953)))) (.fork (.fork (leaf 62125695639569) (.fork (leaf 62126769446929) (leaf 91880723694654925561987088))) (.fork (leaf 91882494649641645491191848) (.fork (leaf 91882494582086001678942224) (leaf 91882494649641645491191824))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91882494649641645491159056) (leaf 91882494649641645356941328)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 106114751783081)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 106114751733905) (leaf 132504104607913))))))
def RootsLRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLL
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030800529) (leaf 132504104607889)) (.fork (leaf 7084346957107568115856) (.fork (leaf 8855301943827497320616) (leaf 8855234388183685070992)))) (.fork (.fork (leaf 8855301943827497320592) (leaf 8855301943827497287824)) (.fork (leaf 8855301943827363070096) (.fork (leaf 50) (leaf 178))))) (.fork (.fork (.fork (leaf 3691421747) (leaf 3959857203)) (.fork (leaf 3959873587) (.fork (leaf 757653760568577280690654298130) (leaf 12282405043)))) (.fork (.fork (leaf 12550840499) (.fork (leaf 12550856883) (leaf 73146875095234585264668818))) (.fork (leaf 1482805) (.fork (leaf 33538930286643) (leaf 31339638579237))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31339638579221) (leaf 64325255864371)) (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 64325524299827)))) (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 64324987412501) (.fork (leaf 93091568025198314593222676) (leaf 103916265447603))))) (.fork (.fork (.fork (leaf 101716973740197) (leaf 101716973740181)) (.fork (leaf 134702591025331) (.fork (leaf 103915996995749) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460787) (leaf 99517816152213)) (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 9002857885867424645268))))))
def RootsLRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRL
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638441930803)) (.fork (leaf 31339772796967) (.fork (leaf 31339772796951) (leaf 65424767508531)))) (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258023))))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 93696104730989123407757334)) (.fork (leaf 105015777091763) (.fork (leaf 101717107957927) (leaf 101717107957911)))) (.fork (.fork (leaf 135802102669491) (.fork (leaf 105015642841255) (leaf 105015642841239))) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418983))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135801968418967) (leaf 9076653869361651826838)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432))))))
def RootsLRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLL
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94300641436780481776877608) (leaf 94300641436780481776877592)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (leaf 101717107875993)) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 136901614182553) (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150449853405433594008) (leaf 9150418326558640242840)) (.fork (leaf 9150449853405433495704) (.fork (leaf 9150449853405299277976) (leaf 1531963)))) (.fork (.fork (leaf 34638710399027) (leaf 33539064487979)) (.fork (leaf 33539064487963) (.fork (leaf 67624059232307) (leaf 34638576115755))))) (.fork (.fork (.fork (leaf 34638576115739) (leaf 67624193450035)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949035) (leaf 67623924949019)))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 105016045559987)) (.fork (leaf 103916399648939) (.fork (leaf 103916399648923) (leaf 138001394393267))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911276715) (leaf 105015911276699)) (.fork (leaf 138001528610995) (.fork (leaf 102816351084699) (leaf 138001260109995)))) (.fork (.fork (leaf 138001260109979) (leaf 9224227824150619963546)) (.fork (leaf 1548349) (.fork (leaf 35738222026797) (leaf 35738222026781))))) (.fork (.fork (.fork (leaf 68723839311931) (leaf 33539064438813)) (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 33538661785629))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687724)))) (.fork (.fork (leaf 95509714830349899919687708) (leaf 95509714830349899919622172)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557187757) (leaf 106115557187741))))) (.fork (.fork (.fork (leaf 139101174472891) (leaf 103916399599773)) (.fork (leaf 139100906021037) (.fork (leaf 139100906021021) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))
def RootsLRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLL
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (.fork (leaf 139100905906333) (leaf 7084401006900703232156)))) (.fork (.fork (leaf 9298023808194401697964) (leaf 9298023808194401697948)) (.fork (leaf 9298023808194401632412) (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 34638307647519) (leaf 69823216672815)))) (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 96111964126363120197550110) (.fork (leaf 96114251527134608856891438) (leaf 96114251527134608856891422))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691405487)) (.fork (leaf 106115691405471) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))))
def RootsLRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRL
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574))))) (.fork (.fork (.fork (leaf 9371810785588751483038) (leaf 9371810785588483047582)) (.fork (leaf 9371806279240076607646) (.fork (leaf 1581121) (leaf 35738356260921)))) (.fork (.fork (leaf 35738356260913) (.fork (leaf 35738356260897) (leaf 70922862583869))) (.fork (leaf 35738356228145) (.fork (leaf 35738356228129) (leaf 70922862583865))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356162593) (leaf 70922862583857)) (.fork (leaf 35738222010417) (.fork (leaf 35738222010401) (leaf 70922862567481)))) (.fork (.fork (leaf 35738221944865) (leaf 70922862567473)) (.fork (leaf 70922862567457) (.fork (leaf 35737953509409) (leaf 70922862534705))))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 106115691421881)) (.fork (leaf 106115691421873) (.fork (leaf 106115691421857) (leaf 141300197744829))))))
def RootsLRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLL
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691389105) (leaf 106115691389089)) (.fork (leaf 141300197744825) (.fork (leaf 106115691323553) (leaf 141300197744817)))) (.fork (.fork (leaf 141300197744801) (leaf 106115557171377)) (.fork (leaf 106115557171361) (.fork (leaf 141300197728441) (leaf 106115557105825))))) (.fork (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 106115288670369) (.fork (leaf 141300197695665) (leaf 141300197695649)))) (.fork (.fork (leaf 141300197630113) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (leaf 9445602264933595545760) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261))))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))
def RootsLRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRL
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))) (.fork (.fork (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 56630151012359) (leaf 56630687883271)) (.fork (leaf 98531217821735768226848834) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (leaf 127008023044231)) (.fork (leaf 8486466157489772093634) (.fork (leaf 7896134315035445444742) (leaf 8486430125394151096454))))))
def RootsLRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLL
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8486466154191170060422) (leaf 8486466157489704943750)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57729259987013)))) (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 44535120437257) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 57729259970569) (.fork (leaf 57730333810761) (leaf 48933703852041))) (.fork (leaf 57729796874249) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (leaf 119311039013061) (leaf 128107132035269)) (.fork (leaf 114912455598217) (.fork (leaf 128107668906181) (leaf 119310502109321))))))
def RootsLRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRL
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595131529) (leaf 128107668971721)) (.fork (leaf 119311039013001) (.fork (leaf 128107132035209) (leaf 128107668906121)))) (.fork (.fork (leaf 8560262142083443769540) (leaf 7969930299079227113608)) (.fork (leaf 8560226109437932765320) (.fork (leaf 8560262138234951729288) (leaf 8560262142083443769480))))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 1663051)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 43435877294091)))) (.fork (.fork (leaf 58829979623499) (.fork (leaf 50032947060747) (leaf 58829040082955))) (.fork (leaf 58829979639883) (.fork (leaf 50033081278475) (leaf 58829174300683))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 58829979607051) (leaf 99740291233317385855918146)) (.fork (leaf 99739700883462732043010058) (.fork (leaf 99740291179273090748661770) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 113813212455051) (leaf 129207314784459))))) (.fork (.fork (.fork (leaf 120410282221707) (leaf 129206375243915)) (.fork (leaf 129207314800843) (.fork (leaf 120410416439435) (leaf 129206509461643)))) (.fork (.fork (leaf 129207314768011) (leaf 8634058124478226456770)) (.fork (leaf 8043708269824413548682) (.fork (leaf 8634004080183119200394) (leaf 8634058123378647646346))))))
def RootsLRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLL
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8634058124478159274122) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 51132727140427) (leaf 59928820162635)))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717)))) (.fork (.fork (leaf 59929625501773) (.fork (leaf 51132727140365) (leaf 59928820162573))) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59928551661581))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595))))) (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 121510062301381) (.fork (leaf 130306155323589) (leaf 114912724033677))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130306960662733) (leaf 121510062301325)) (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 8707854109071898132676) (.fork (leaf 8117504253868195217548) (leaf 8707800064226900869260))))) (.fork (.fork (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 52232238784587)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 61028331806791) (leaf 44535523106831))) (.fork (leaf 61029271347279) (.fork (leaf 52232238784527) (leaf 61028331806735))))))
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
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (leaf 61029271330887)) (.fork (leaf 52232104501263) (.fork (leaf 61028197523471) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (leaf 114912858300615)) (.fork (leaf 122609573945547) (.fork (leaf 131405666967755) (leaf 114912858300559))))))
def RootsRLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLL
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609573945543) (leaf 131405666967751)) (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 122609573945487)))) (.fork (.fork (leaf 131405666967695) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532717199)) (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 131405532684431)))) (.fork (.fork (leaf 131406606491791) (leaf 8781650092566125297862)) (.fork (leaf 8191291231262545068174) (.fork (leaf 8781587041621250719886) (leaf 8781650092566125297806))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781650092566125265038) (leaf 8781650092016033906830)) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 53331750412365)))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777))))))
def RootsRLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRL
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298487312)) (.fork (leaf 101553901350691461298454544) (.fork (leaf 101553901350691461164236816) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))))) (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)) (.fork (leaf 8855446076609906933904) (.fork (leaf 8855446076609772716176) (leaf 82)))) (.fork (.fork (leaf 210) (leaf 5839167571)) (.fork (leaf 6107603027) (.fork (leaf 6107619411) (leaf 836881924263577371784019197970))))))
def RootsRLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLL
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14430150867) (leaf 14698586323)) (.fork (leaf 14698602707) (.fork (leaf 73148055830988085085618322) (leaf 1744981)))) (.fork (.fork (leaf 51133264076883) (leaf 48933972369477)) (.fork (leaf 64327403610195) (.fork (leaf 48933972369429) (leaf 51132995625029))))) (.fork (.fork (.fork (leaf 64327672045651) (leaf 51132995624981)) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237843) (leaf 119311307530437))) (.fork (leaf 134704738771155) (.fork (leaf 119311307530389) (leaf 121510330785989))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134704470319253)))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721043) (.fork (leaf 48934106587207) (leaf 65426915254355))))) (.fork (.fork (.fork (leaf 48934106587159) (leaf 52232775720983)) (.fork (leaf 52232641470535) (.fork (leaf 65427317907539) (leaf 52232641470487)))) (.fork (.fork (leaf 65426781003847) (leaf 47834326425623)) (.fork (leaf 65426781003799) (.fork (leaf 103367511432038939215052822) (leaf 122610110882003))))))
def RootsRLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRL
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311441748167) (leaf 135804250415315)) (.fork (leaf 119311441748119) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (leaf 135804116164807)) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 9076798002144061472918))))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))))
def RootsRLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLL
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920))))) (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (.fork (leaf 52233044189267) (leaf 51133398278219)))) (.fork (.fork (leaf 67626206978131) (leaf 51133398278171)) (.fork (leaf 52232909905995) (.fork (leaf 67626341195859) (leaf 52232909905947))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67626072694859) (leaf 50033349713947)) (.fork (leaf 67626072694811) (.fork (leaf 104576584825608357357895706) (leaf 122610379350227)))) (.fork (.fork (leaf 121510733439179) (leaf 138003542139091)) (.fork (leaf 121510733439131) (.fork (leaf 122610245066955) (leaf 138003676356819))))) (.fork (.fork (.fork (leaf 122610245066907) (leaf 138003407855819)) (.fork (leaf 120410684874907) (.fork (leaf 138003407855771) (leaf 9224371956933029609626)))) (.fork (.fork (leaf 1810525) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 68725718605901))))))
def RootsRLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRL
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51133398229021) (leaf 68725718605853)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (leaf 123709890977949) (.fork (leaf 139103053766861) (leaf 121510733389981))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 8265136760400524181660) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)))) (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (.fork (leaf 53332690034767) (leaf 69825498701915))))))
def RootsRLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLL
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690034719) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 69825364451407) (.fork (leaf 52232909873183) (leaf 69825364451359))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 105785658223678075989245982))) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025195679))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612367)) (.fork (leaf 122610245034143) (.fork (leaf 140202699612319) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (leaf 9371954918371161194654) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (.fork (leaf 9371950412022486253726) (leaf 1843297))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 70925010329693) (.fork (leaf 53332690051105) (leaf 53332690018385)))) (.fork (.fork (leaf 70925010329689) (leaf 53332690018337)) (.fork (leaf 70925010329681) (.fork (leaf 53332555800657) (leaf 70925010313305))))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 70925010313297)) (.fork (leaf 70925010280481) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212121) (leaf 123710025212113))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345490653) (leaf 123710025212065)) (.fork (leaf 123710025179345) (.fork (leaf 141302345490649) (leaf 123710025179297)))) (.fork (.fork (leaf 141302345490641) (leaf 123710025113761)) (.fork (leaf 141302345490593) (.fork (leaf 123709890961617) (leaf 141302345474265))))) (.fork (.fork (.fork (leaf 123709890961569) (leaf 141302345474257)) (.fork (leaf 123709890896033) (.fork (leaf 141302345474209) (leaf 141302345441489)))) (.fork (.fork (leaf 123709622460577) (leaf 141302345441441)) (.fork (leaf 141302345375905) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))))))
def RootsRLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLL
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7181492323) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15772475619) (.fork (leaf 73148646198864834995962018) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))))
def RootsRLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRL
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 9076870068535266164902) (leaf 1908841))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 66527500509225) (leaf 108807751488355205487820872)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751456828358694338600))))))
def RootsRLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLL
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))) (.fork (leaf 8855486620552901755048) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084387) (.fork (leaf 67627280851043) (leaf 59930565173323)))) (.fork (.fork (leaf 59930565173291) (leaf 67627415068771)) (.fork (leaf 61030076801099) (.fork (leaf 61030076801067) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 58830516477995)) (.fork (leaf 109412288176133265261412394) (.fork (leaf 131407546245347) (leaf 138004616012003)))) (.fork (.fork (leaf 130307900334283) (leaf 130307900334251)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 131407411962027))))))
def RootsRLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRL
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234301610) (leaf 1941613)))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712141)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478797) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956)) (.fork (leaf 110016382146554406048989228) (.fork (leaf 110016824868412175078228012) (leaf 139104396091627)))) (.fork (.fork (leaf 132507057873101) (leaf 132507057873069)) (.fork (leaf 139104127639757) (.fork (leaf 139104127639725) (leaf 130307900154029))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))))))
def RootsRLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLL
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 69826438324303) (leaf 69826438324271))) (.fork (leaf 61030076637231) (.fork (leaf 69826438291535) (leaf 69826438291503))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 131407411798191) (.fork (leaf 140203773452495) (leaf 140203773452463))))))
def RootsRLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRL
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 9372026984762366017742) (.fork (leaf 9372026984762366017710) (leaf 8855513644349823500462)))) (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 62129856946225) (.fork (leaf 70926084202601) (leaf 62129856913489)))) (.fork (.fork (leaf 62129856913457) (.fork (leaf 70926084202577) (leaf 62129856716849))) (.fork (leaf 70926084186217) (.fork (leaf 62129722695761) (leaf 62129722695729))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 62129722499121)) (.fork (leaf 70926084153425) (.fork (leaf 70926084153393) (leaf 62129454063665)))) (.fork (.fork (leaf 70926083956785) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192107217)))) (.fork (.fork (leaf 132507192107185) (leaf 141303419363561)) (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 141303419363537))))))
def RootsRLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLL
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419363505) (leaf 132507191877809)) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 132507057856689)))) (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 141303419314353))))) (.fork (.fork (.fork (leaf 132506789224625) (leaf 141303419117745)) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 9298276040563618513108) (leaf 9298276040563618513076)))) (.fork (.fork (leaf 9298276040563618382004) (leaf 9150688575524852891828)) (.fork (leaf 9298262528114529304756) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))))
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
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 9372063017957968363734) (leaf 9372063017957968363702)))) (.fork (.fork (leaf 9372063017957968232630) (leaf 9150697582724241866934)) (.fork (leaf 9372058511608756486326) (.fork (leaf 2039929) (leaf 66528440393833))))))
def RootsRRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLL
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440393817) (leaf 66528440393785)) (.fork (leaf 70926621139049) (.fork (leaf 70926621139033) (leaf 66528440295513)))) (.fork (.fork (leaf 66528440295481) (leaf 66528440164409)) (.fork (leaf 70926621122649) (.fork (leaf 70926621122617) (leaf 66528306077785))))) (.fork (.fork (.fork (leaf 66528306077753) (leaf 66528305946681)) (.fork (leaf 70926621024345) (.fork (leaf 70926621024313) (leaf 70926620893241)))) (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300021) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775554745) (leaf 141303956300009)) (.fork (leaf 141303956299993) (.fork (leaf 141303956299961) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 136905775456441) (leaf 136905775325369)) (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 141303956283577)))) (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136905641107641) (.fork (leaf 141303956185305) (leaf 141303956185273))))))
def RootsRRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRL
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956054201) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 68727731871803)))) (.fork (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 69827243499579))) (.fork (leaf 67627146502203) (.fork (leaf 114248139091603013227069530) (leaf 114248139091603013227069498))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114248139091603013226938426) (leaf 114248065300118170422165562)) (.fork (leaf 114248139087094465260372026) (.fork (leaf 140204713140459) (leaf 140204713140443)))) (.fork (.fork (leaf 140204713140411) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067032763) (leaf 140204578791643))))) (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578660539)) (.fork (leaf 138004481663163) (.fork (leaf 9372081034555501134042) (leaf 9372081034555501134010)))) (.fork (.fork (leaf 9372081034555501002938) (leaf 9298289549712696230074)) (.fork (leaf 9372076526007534436538) (.fork (leaf 2072701) (leaf 70926889607277))))))
def RootsRRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLL
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889607229) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 70926889558109) (.fork (leaf 70926889492573) (leaf 70926889492541))))) (.fork (.fork (.fork (leaf 70926889361469) (leaf 68727329366109)) (.fork (leaf 68727329366077) (.fork (leaf 68727329235005) (leaf 68726792364093)))) (.fork (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224768245) (leaf 141304224768237)) (.fork (leaf 141304224768221) (.fork (leaf 141304224768189) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 141304224719085) (leaf 141304224719069)) (.fork (leaf 141304224719037) (.fork (leaf 141304224653533) (leaf 141304224653501)))) (.fork (.fork (leaf 141304224522429) (leaf 139104664527069)) (.fork (leaf 139104664527037) (.fork (leaf 139104664395965) (leaf 139104127525053))))))
def RootsRRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRL
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)))) (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 70927023792239))))) (.fork (.fork (.fork (leaf 70927023792223) (leaf 70927023726687)) (.fork (leaf 70927023726655) (.fork (leaf 70927023595583) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 69826975227999))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 69826438225983) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 141304358985975))))) (.fork (.fork (.fork (leaf 141304358985967) (leaf 141304358985951)) (.fork (leaf 141304358985919) (.fork (leaf 141304358953199) (leaf 141304358953183)))) (.fork (.fork (leaf 141304358953151) (leaf 141304358887647)) (.fork (leaf 141304358887615) (.fork (leaf 141304358756543) (leaf 140204578889967))))))
def RootsRRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLL
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 140204310388959) (leaf 140204310388927)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 116061638510497148659695712) (leaf 116061638510497148659695680)) (.fork (leaf 116061638510497148659564608) (.fork (leaf 116061638510497148122693696) (leaf 116061638510494949099438144))))))
def RootsRRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRL
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116061638501487749844697152) (leaf 141304359002361)) (.fork (leaf 141304359002353) (.fork (leaf 141304359002337) (leaf 141304359002305)))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904033) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (leaf 3318163) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3375365) (leaf 3391749))))))
def RootsRRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLL
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3424517)) (.fork (leaf 3449251) (.fork (leaf 3457285) (leaf 3482023)))) (.fork (.fork (leaf 3490053) (leaf 3514795)) (.fork (leaf 3522821) (.fork (leaf 3547567) (leaf 3358983))))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408135)) (.fork (leaf 3424519) (.fork (leaf 3457287) (leaf 3490055)))) (.fork (.fork (leaf 3522823) (.fork (leaf 3178761) (leaf 3211529))) (.fork (leaf 3227913) (.fork (leaf 3260681) (leaf 3293449))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326217) (leaf 3358987)) (.fork (leaf 3391755) (.fork (leaf 3440907) (leaf 3457291)))) (.fork (.fork (leaf 3490059) (leaf 3522827)) (.fork (leaf 3178765) (.fork (leaf 3195149) (leaf 3244301))))) (.fork (.fork (.fork (leaf 3260685) (leaf 3293453)) (.fork (leaf 3326221) (.fork (leaf 3211535) (leaf 3244303)))) (.fork (.fork (leaf 3260687) (leaf 3293455)) (.fork (leaf 3326223) (.fork (leaf 3375377) (leaf 3408145))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (.fork (leaf 3522833) (leaf 3178773)))) (.fork (.fork (leaf 3195157) (leaf 3227925)) (.fork (leaf 3277077) (.fork (leaf 3293461) (leaf 3326229))))) (.fork (.fork (.fork (leaf 3162391) (leaf 3211543)) (.fork (leaf 3227927) (.fork (leaf 3277079) (leaf 3293463)))) (.fork (.fork (leaf 3326231) (.fork (leaf 3375385) (leaf 3408153))) (.fork (leaf 3424537) (.fork (leaf 3473689) (leaf 3490073))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522841) (leaf 3162395)) (.fork (leaf 3195163) (.fork (leaf 3244315) (leaf 3277083)))) (.fork (.fork (leaf 3293467) (leaf 3326235)) (.fork (leaf 3375389) (.fork (leaf 3391773) (leaf 3440925))))) (.fork (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3408159)))) (.fork (.fork (leaf 3440927) (leaf 3473695)) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3178785))))))
def RootsRRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLL
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211553) (leaf 3244321)) (.fork (leaf 3277089) (.fork (leaf 3293473) (leaf 3326241)))) (.fork (.fork (leaf 3178789) (leaf 3195173)) (.fork (leaf 3227941) (.fork (leaf 3260709) (leaf 3309861))))) (.fork (.fork (.fork (leaf 3326245) (leaf 3162407)) (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3260711)))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3375401) (.fork (leaf 3408169) (leaf 3424553))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3522857) (.fork (leaf 3162411) (leaf 3195179)))) (.fork (.fork (leaf 3244331) (leaf 3260715)) (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3375405))))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3506477) (leaf 3522861)))) (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3440943) (.fork (leaf 3457327) (leaf 3506479))))))
def RootsRRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRL
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522863) (leaf 3178801)) (.fork (leaf 3211569) (.fork (leaf 3244337) (leaf 3260721)))) (.fork (.fork (leaf 3309873) (leaf 3326257)) (.fork (leaf 3162419) (.fork (leaf 3195187) (leaf 3227955))))) (.fork (.fork (.fork (leaf 3277107) (leaf 3309875)) (.fork (leaf 3326259) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))) (.fork (leaf 3522869) (.fork (leaf 3359031) (leaf 3408183))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (.fork (leaf 3522871) (leaf 3178809)))) (.fork (.fork (leaf 3211577) (leaf 3277113)) (.fork (leaf 3309881) (.fork (leaf 3326265) (leaf 3359035))))) (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (.fork (leaf 3506491) (leaf 3522875)))) (.fork (.fork (leaf 3178813) (leaf 3195197)) (.fork (leaf 3244349) (.fork (leaf 3277117) (leaf 3309885))))))
def RootsRRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLL
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326269) (leaf 3211583)) (.fork (leaf 3244351) (.fork (leaf 3277119) (leaf 3309887)))) (.fork (.fork (leaf 3326271) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))))) (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3178821)))) (.fork (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3260741))) (.fork (leaf 3293509) (.fork (leaf 3342661) (leaf 3162439))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (leaf 3375433) (leaf 3408201)) (.fork (leaf 3424585) (.fork (leaf 3457353) (leaf 3490121))))) (.fork (.fork (.fork (leaf 3539273) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747)))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3375437) (.fork (leaf 3391821) (leaf 3440973))))))
def RootsRRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRL
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457357) (leaf 3490125)) (.fork (leaf 3539277) (.fork (leaf 3359055) (leaf 3408207)))) (.fork (.fork (leaf 3440975) (leaf 3457359)) (.fork (leaf 3490127) (.fork (leaf 3539279) (leaf 3178833))))) (.fork (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3260753) (.fork (leaf 3293521) (leaf 3162451)))) (.fork (.fork (leaf 3195219) (.fork (leaf 3227987) (leaf 3277139))) (.fork (leaf 3293523) (.fork (leaf 3342675) (leaf 3375445))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3473749) (.fork (leaf 3490133) (leaf 3539285)))) (.fork (.fork (leaf 3359063) (leaf 3408215)) (.fork (leaf 3424599) (.fork (leaf 3473751) (leaf 3490135))))) (.fork (.fork (.fork (leaf 3539287) (leaf 3178841)) (.fork (leaf 3211609) (.fork (leaf 3227993) (leaf 3277145)))) (.fork (.fork (leaf 3293529) (leaf 3342681)) (.fork (leaf 3359067) (.fork (leaf 3391835) (leaf 3440987))))))
def RootsRRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLL
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473755) (leaf 3490139)) (.fork (leaf 3539291) (.fork (leaf 3178845) (leaf 3195229)))) (.fork (.fork (leaf 3244381) (leaf 3277149)) (.fork (leaf 3293533) (.fork (leaf 3342685) (leaf 3162463))))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (.fork (leaf 3293535) (leaf 3318163)))) (.fork (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3408225))) (.fork (leaf 3440993) (.fork (leaf 3473761) (leaf 3490145))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3162467) (.fork (leaf 3195235) (leaf 3228003)))) (.fork (.fork (leaf 3260771) (leaf 3309923)) (.fork (leaf 3342691) (.fork (leaf 3375461) (leaf 3391845))))) (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3506533) (.fork (leaf 3539301) (leaf 3359079)))) (.fork (.fork (leaf 3408231) (leaf 3424615)) (.fork (leaf 3457383) (.fork (leaf 3506535) (leaf 3539303))))))
def RootsRRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRL
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178857) (leaf 3211625)) (.fork (leaf 3228009) (.fork (leaf 3260777) (leaf 3309929)))) (.fork (.fork (leaf 3342697) (leaf 3359083)) (.fork (leaf 3391851) (.fork (leaf 3441003) (leaf 3457387))))) (.fork (.fork (.fork (leaf 3506539) (leaf 3539307)) (.fork (leaf 3178861) (.fork (leaf 3244397) (leaf 3260781)))) (.fork (.fork (leaf 3309933) (.fork (leaf 3342701) (leaf 3162479))) (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3260783))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3506545) (leaf 3539313))))) (.fork (.fork (.fork (leaf 3178869) (leaf 3195253)) (.fork (leaf 3228021) (.fork (leaf 3277173) (leaf 3309941)))) (.fork (.fork (leaf 3342709) (leaf 3162487)) (.fork (leaf 3211639) (.fork (leaf 3228023) (leaf 3252619))))))
def RootsRRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLL
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277175) (leaf 3309943)) (.fork (leaf 3342711) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321))))) (.fork (.fork (.fork (leaf 3162491) (leaf 3187075)) (.fork (leaf 3195259) (.fork (leaf 3219847) (leaf 3244411)))) (.fork (.fork (leaf 3277179) (.fork (leaf 3309947) (leaf 3342715))) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559))))) (.fork (.fork (.fork (leaf 3539327) (leaf 3178881)) (.fork (leaf 3211649) (.fork (leaf 3244417) (leaf 3277185)))) (.fork (.fork (leaf 3309953) (leaf 3342721)) (.fork (leaf 1179664) (.fork (leaf 19) (leaf 147))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1245208) (leaf 1277980)) (.fork (leaf 1294366) (.fork (leaf 35) (leaf 163)))) (.fork (.fork (leaf 1376296) (leaf 1409068)) (.fork (leaf 1425454) (.fork (leaf 1572928) (leaf 67))))) (.fork (.fork (.fork (leaf 195) (leaf 1638472)) (.fork (leaf 1671244) (.fork (leaf 1687630) (leaf 1835104)))) (.fork (.fork (leaf 1966192) (.fork (leaf 115) (leaf 243))) (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))))))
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
namespace Cert000356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 0 1 [2, 4] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 9] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 33] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩, ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 34] (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨linkRootsLLLLLLL m, linkRootsLLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLRL {f : Assignment} (m : Model f) : RootsLLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [2, 7, 11] (by decide)), ⟨(m.upC 3 0 [2, 7, 19] (by decide)), (m.upC 3 0 [2, 7, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLRR {f : Assignment} (m : Model f) : RootsLLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 7, 11] (by decide)), (m.upC 3 0 [1, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 7, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [7, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), ⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), ⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 6, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRLR {f : Assignment} (m : Model f) : RootsLLLLRLR f :=
  ⟨⟨⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [5, 0, 20] (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 36] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 0 [0, 20, 36] (by decide)), (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [5, 6, 0] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 20] (by decide)), ⟨(m.upC 4 1 [5, 0, 36] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [6, 0, 20] (by decide)), ⟨(m.upC 4 1 [6, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩⟩, ⟨(m.upC 4 1 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [0, 20, 36] (by decide)), (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨linkRootsLLLLRLL m, linkRootsLLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRRL {f : Assignment} (m : Model f) : RootsLLLLRRL f :=
  ⟨⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [4, 7, 13] (by decide))⟩, ⟨(m.upC 5 0 [4, 7, 21] (by decide)), ⟨(m.upC 5 0 [4, 7, 37] (by decide)), (m.upC 5 0 [4, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [4, 13, 37] (by decide)), (m.upC 5 0 [4, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 1, 13] (by decide)), ⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 21, 37] (by decide)), ⟨(m.upC 5 0 [1, 13, 21] (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRRR {f : Assignment} (m : Model f) : RootsLLLLRRR f :=
  ⟨⟨⟨⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [4, 7, 13] (by decide)), ⟨(m.upC 5 1 [4, 7, 21] (by decide)), (m.upC 5 1 [4, 7, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [4, 13, 21] (by decide)), (m.upC 5 1 [4, 13, 37] (by decide))⟩, ⟨(m.upC 5 1 [4, 21, 37] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 37] (by decide)), ⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)), ⟨(m.upC 5 1 [1, 21, 37] (by decide)), (m.upC 5 1 [13, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [7, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 4, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [7, 4, 22] (by decide)), (m.upC 6 0 [7, 4, 38] (by decide))⟩, ⟨(m.upC 6 0 [7, 2, 14] (by decide)), ⟨(m.upC 6 0 [7, 2, 22] (by decide)), (m.upC 6 0 [7, 2, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)), (m.upC 6 0 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [7, 22, 38] (by decide)), ⟨(m.upC 6 0 [4, 14, 22] (by decide)), (m.upC 6 0 [4, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [4, 22, 38] (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLLR {f : Assignment} (m : Model f) : RootsLLLRLLR f :=
  ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 4, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 4, 22] (by decide)), (m.upC 6 1 [7, 4, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [4, 14, 22] (by decide)), (m.upC 6 1 [4, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [4, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [2, 14, 38] (by decide)), ⟨(m.upC 6 1 [2, 22, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨linkRootsLLLRLLL m, linkRootsLLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLRL {f : Assignment} (m : Model f) : RootsLLLRLRL f :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.sepC 7 (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 3] (by decide)), ⟨(m.upC 7 0 [6, 5, 15] (by decide)), (m.upC 7 0 [6, 5, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [6, 5, 39] (by decide)), (m.upC 7 0 [6, 3, 15] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 23] (by decide)), ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [6, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 0 [5, 3, 15] (by decide)), (m.upC 7 0 [5, 3, 23] (by decide))⟩, ⟨(m.upC 7 0 [5, 3, 39] (by decide)), ⟨(m.upC 7 0 [5, 15, 23] (by decide)), (m.upC 7 0 [5, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLRR {f : Assignment} (m : Model f) : RootsLLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 7 0 [3, 15, 23] (by decide)), (m.upC 7 0 [3, 15, 39] (by decide))⟩, ⟨(m.upC 7 0 [3, 23, 39] (by decide)), ⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 5, 15] (by decide)), (m.upC 7 1 [6, 5, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 15] (by decide)), (m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), ⟨(m.upC 7 1 [6, 15, 23] (by decide)), (m.upC 7 1 [6, 15, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), ⟨(m.upC 7 1 [5, 3, 15] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 15, 23] (by decide))⟩, ⟨(m.upC 7 1 [5, 15, 39] (by decide)), ⟨(m.upC 7 1 [5, 23, 39] (by decide)), (m.upC 7 1 [3, 15, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRLR {f : Assignment} (m : Model f) : RootsLLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 41] (by decide)), ⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 1, 25] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨linkRootsLLLRRLL m, linkRootsLLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRRL {f : Assignment} (m : Model f) : RootsLLLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRRR {f : Assignment} (m : Model f) : RootsLLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 42] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 27] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.upC 11 0 [10, 15, 27] (by decide)), (m.upC 11 0 [10, 3, 27] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 11 0 [10, 3, 43] (by decide)), (m.upC 11 0 [10, 27, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 15, 3] (by decide)), ⟨(m.upC 11 0 [9, 15, 27] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 27, 43] (by decide)), ⟨(m.upC 11 0 [15, 3, 27] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 15] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLLR {f : Assignment} (m : Model f) : RootsLLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 15, 3] (by decide)), ⟨(m.upC 11 1 [10, 15, 27] (by decide)), (m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 15, 3] (by decide)), (m.upC 11 1 [9, 15, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [9, 15, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)), (m.upC 11 1 [15, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨linkRootsLLRLLLL m, linkRootsLLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLRL {f : Assignment} (m : Model f) : RootsLLRLLRL f :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 14, 4] (by decide)), (m.upC 12 0 [13, 14, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 44] (by decide)), ⟨(m.upC 12 0 [13, 4, 28] (by decide)), (m.upC 12 0 [13, 4, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)), (m.upC 12 0 [14, 4, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 4, 44] (by decide)), ⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.upC 12 0 [4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLRR {f : Assignment} (m : Model f) : RootsLLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 12 1 [13, 14, 4] (by decide)), (m.upC 12 1 [13, 14, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 44] (by decide)), ⟨(m.upC 12 1 [13, 4, 28] (by decide)), (m.upC 12 1 [13, 4, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)), (m.upC 12 1 [14, 4, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 4, 44] (by decide)), ⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.upC 12 1 [4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 15, 29] (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 13 0 [12, 5, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 5] (by decide)), ⟨(m.upC 13 0 [15, 9, 29] (by decide)), (m.upC 13 0 [15, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 5, 29] (by decide)), ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [5, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)), ⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 15, 9] (by decide)), ⟨(m.upC 13 1 [12, 15, 5] (by decide)), (m.upC 13 1 [12, 15, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRLR {f : Assignment} (m : Model f) : RootsLLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [15, 9, 5] (by decide)), ⟨(m.upC 13 1 [15, 9, 29] (by decide)), (m.upC 13 1 [15, 9, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [15, 5, 29] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [15, 29, 45] (by decide)), ⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)), ⟨(m.upC 13 1 [5, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), ⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨linkRootsLLRLRLL m, linkRootsLLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRRL {f : Assignment} (m : Model f) : RootsLLRLRRL f :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 12, 6] (by decide)), (m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)), (m.upC 14 0 [15, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [15, 6, 30] (by decide)), ⟨(m.upC 14 0 [15, 6, 46] (by decide)), (m.upC 14 0 [15, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 30] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.upC 14 0 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 46] (by decide)), ⟨(m.upC 14 0 [10, 30, 46] (by decide)), (m.upC 14 0 [6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRRR {f : Assignment} (m : Model f) : RootsLLRLRRR f :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), ⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [15, 12, 10] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 6] (by decide)), ⟨(m.upC 14 1 [15, 12, 30] (by decide)), (m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)), (m.upC 14 1 [15, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [15, 10, 46] (by decide)), ⟨(m.upC 14 1 [15, 6, 30] (by decide)), (m.upC 14 1 [15, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [10, 6, 46] (by decide)), ⟨(m.upC 14 1 [10, 30, 46] (by decide)), (m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 11] (by decide)), ⟨(m.upC 15 0 [14, 13, 7] (by decide)), (m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)), (m.upC 15 0 [14, 11, 7] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLLR {f : Assignment} (m : Model f) : RootsLLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 7] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)), (m.upC 15 0 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 31, 47] (by decide)), ⟨(m.upC 15 0 [11, 7, 31] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), ⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)), ⟨(m.upC 15 1 [14, 13, 31] (by decide)), (m.upC 15 1 [14, 13, 47] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 11, 7] (by decide)), ⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨linkRootsLLRRLLL m, linkRootsLLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLRL {f : Assignment} (m : Model f) : RootsLLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 11, 7] (by decide)), (m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 47] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), ⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)), ⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLRR {f : Assignment} (m : Model f) : RootsLLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 1, 49] (by decide)), ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.upC 18 0 [22, 2, 50] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRLR {f : Assignment} (m : Model f) : RootsLLRRRLR f :=
  ⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [22, 26, 50] (by decide)), ⟨(m.upC 18 1 [22, 2, 50] (by decide)), (m.upC 18 1 [26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨linkRootsLLRRRLL m, linkRootsLLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRRL {f : Assignment} (m : Model f) : RootsLLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 27] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 27, 3] (by decide)), (m.upC 19 0 [18, 27, 51] (by decide))⟩, ⟨(m.upC 19 0 [18, 3, 51] (by decide)), ⟨(m.upC 19 0 [17, 23, 27] (by decide)), (m.upC 19 0 [17, 23, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.upC 19 0 [17, 27, 3] (by decide))⟩, ⟨(m.upC 19 0 [17, 27, 51] (by decide)), ⟨(m.upC 19 0 [17, 3, 51] (by decide)), (m.upC 19 0 [23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [23, 27, 51] (by decide)), (m.upC 19 0 [23, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRRR {f : Assignment} (m : Model f) : RootsLLRRRRR f :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 27, 51] (by decide)), ⟨(m.upC 19 1 [18, 3, 51] (by decide)), (m.upC 19 1 [17, 23, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)), ⟨(m.upC 19 1 [17, 23, 51] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩⟩, ⟨(m.upC 19 1 [17, 27, 51] (by decide)), ⟨(m.upC 19 1 [17, 3, 51] (by decide)), (m.upC 19 1 [23, 27, 3] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)), (m.upC 19 1 [23, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)), (m.upC 20 0 [21, 22, 4] (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 52] (by decide)), ⟨(m.upC 20 0 [21, 28, 4] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 0 [21, 4, 52] (by decide)), (m.upC 20 0 [22, 28, 4] (by decide))⟩, ⟨(m.upC 20 0 [22, 28, 52] (by decide)), ⟨(m.upC 20 0 [22, 4, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLLR {f : Assignment} (m : Model f) : RootsLRLLLLR f :=
  ⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 4] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 28, 4] (by decide)), ⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [21, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 20 1 [22, 28, 4] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩, ⟨(m.upC 20 1 [22, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨linkRootsLRLLLLL m, linkRootsLRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLRL {f : Assignment} (m : Model f) : RootsLRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 21 0 [20, 23, 5] (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 29, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 17, 5] (by decide)), ⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.upC 21 0 [23, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [23, 29, 53] (by decide)), (m.upC 21 0 [23, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 5] (by decide)), ⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [29, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLRR {f : Assignment} (m : Model f) : RootsLRLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 17] (by decide)), ⟨(m.upC 21 1 [20, 23, 29] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)), (m.upC 21 1 [20, 17, 29] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 5] (by decide)), ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 29] (by decide)), ⟨(m.upC 21 1 [23, 17, 5] (by decide)), (m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [23, 29, 5] (by decide)), ⟨(m.upC 21 1 [23, 29, 53] (by decide)), (m.upC 21 1 [23, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.upC 22 0 [23, 20, 6] (by decide)), (m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [23, 18, 30] (by decide)), (m.upC 22 0 [23, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [23, 30, 6] (by decide)), ⟨(m.upC 22 0 [23, 30, 54] (by decide)), (m.upC 22 0 [23, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)), (m.upC 22 0 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 54] (by decide)), ⟨(m.upC 22 0 [20, 30, 6] (by decide)), (m.upC 22 0 [20, 30, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRLR {f : Assignment} (m : Model f) : RootsLRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)), (m.upC 22 0 [18, 30, 6] (by decide))⟩, ⟨(m.upC 22 0 [18, 30, 54] (by decide)), ⟨(m.upC 22 0 [18, 6, 54] (by decide)), (m.upC 22 0 [30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩, ⟨(m.upC 22 1 [23, 20, 30] (by decide)), ⟨(m.upC 22 1 [23, 20, 6] (by decide)), (m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)), ⟨(m.upC 22 1 [23, 18, 6] (by decide)), (m.upC 22 1 [23, 18, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [23, 30, 6] (by decide)), ⟨(m.upC 22 1 [23, 30, 54] (by decide)), (m.upC 22 1 [23, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨linkRootsLRLLRLL m, linkRootsLRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRRL {f : Assignment} (m : Model f) : RootsLRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 54] (by decide)), ⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 54] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 19] (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRRR {f : Assignment} (m : Model f) : RootsLRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 7] (by decide)), ⟨(m.upC 23 0 [22, 19, 55] (by decide)), (m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 7, 55] (by decide)), ⟨(m.upC 23 0 [19, 31, 7] (by decide)), (m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)), ⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩⟩, ⟨(m.lowC 23 0 [22, 21, 19, 31, 55] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 21, 19] (by decide)), ⟨(m.upC 23 1 [22, 21, 31] (by decide)), (m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)), (m.upC 23 1 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 19, 7] (by decide)), ⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [22, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLLR {f : Assignment} (m : Model f) : RootsLRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), ⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), ⟨(m.pinC 24 0 (by decide)), (m.pinC 24 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [25, 26] (by decide)), (m.upC 24 0 [25, 28] (by decide))⟩, ⟨(m.upC 24 0 [26, 28] (by decide)), ⟨(m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide)), (m.upC 24 1 [25, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 24 1 [25, 28] (by decide)), ⟨(m.upC 24 1 [26, 28] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [24, 27, 29] (by decide)), (m.upC 25 0 [24, 27, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨linkRootsLRLRLLL m, linkRootsLRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLRL {f : Assignment} (m : Model f) : RootsLRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)), (m.upC 25 0 [24, 27, 57] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 17] (by decide)), ⟨(m.upC 25 0 [24, 29, 9] (by decide)), (m.upC 25 0 [24, 29, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.upC 25 0 [24, 17, 57] (by decide))⟩, ⟨(m.upC 25 0 [24, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 29, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 57] (by decide)), ⟨(m.upC 25 1 [24, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLRR {f : Assignment} (m : Model f) : RootsLRLRLRR f :=
  ⟨⟨⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [27, 24, 30] (by decide))⟩, ⟨(m.upC 26 0 [27, 24, 18] (by decide)), ⟨(m.upC 26 0 [27, 24, 10] (by decide)), (m.upC 26 0 [27, 24, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 0 [24, 30, 58] (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 30] (by decide)), ⟨(m.upC 26 1 [27, 24, 18] (by decide)), (m.upC 26 1 [27, 24, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [27, 24, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 30, 58] (by decide)), ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 26 1 [24, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [26, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [26, 19, 59] (by decide)), ⟨(m.upC 27 0 [26, 11, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 11] (by decide)), ⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 0 [19, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRLR {f : Assignment} (m : Model f) : RootsLRLRRLR f :=
  ⟨⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [26, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 19, 59] (by decide)), ⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 19, 11] (by decide)), ⟨(m.upC 27 1 [25, 19, 59] (by decide)), (m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨linkRootsLRLRRLL m, linkRootsLRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRRL {f : Assignment} (m : Model f) : RootsLRLRRRL f :=
  ⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [29, 30, 24] (by decide)), (m.upC 28 0 [29, 24, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 24, 12] (by decide)), ⟨(m.upC 28 0 [29, 24, 60] (by decide)), (m.upC 28 0 [30, 24, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [30, 24, 12] (by decide)), (m.upC 28 0 [30, 24, 60] (by decide))⟩, ⟨(m.upC 28 0 [24, 20, 12] (by decide)), ⟨(m.upC 28 0 [24, 20, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)), (m.upC 28 1 [29, 30, 24] (by decide))⟩, ⟨(m.upC 28 1 [29, 24, 20] (by decide)), ⟨(m.upC 28 1 [29, 24, 12] (by decide)), (m.upC 28 1 [29, 24, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRRR {f : Assignment} (m : Model f) : RootsLRLRRRR f :=
  ⟨⟨⟨⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 24, 12] (by decide))⟩, ⟨(m.upC 28 1 [30, 24, 60] (by decide)), ⟨(m.upC 28 1 [24, 20, 12] (by decide)), (m.upC 28 1 [24, 20, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [28, 31, 21] (by decide)), (m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 21, 61] (by decide)), ⟨(m.upC 29 0 [28, 13, 61] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)), (m.upC 29 0 [25, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [21, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 0 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))⟩, ⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), ⟨(m.upC 29 1 [28, 31, 21] (by decide)), (m.upC 29 1 [28, 31, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [28, 21, 61] (by decide)), ⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLLR {f : Assignment} (m : Model f) : RootsLRRLLLR f :=
  ⟨⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)), (m.upC 29 1 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [25, 13, 61] (by decide)), ⟨(m.upC 29 1 [21, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 14] (by decide)), ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨linkRootsLRRLLLL m, linkRootsLRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLRL {f : Assignment} (m : Model f) : RootsLRRLLRL f :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)), (m.upC 30 0 [28, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [28, 14, 62] (by decide)), ⟨(m.upC 30 0 [26, 22, 14] (by decide)), (m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)), (m.upC 30 0 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)), ⟨(m.lowC 30 0 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), (m.upC 30 1 [31, 28, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 14] (by decide)), ⟨(m.upC 30 1 [31, 28, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLRR {f : Assignment} (m : Model f) : RootsLRRLLRR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)), (m.upC 30 1 [28, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 14, 62] (by decide)), ⟨(m.upC 30 1 [26, 22, 14] (by decide)), (m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)), (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 29, 23] (by decide)), ⟨(m.upC 31 0 [30, 29, 15] (by decide)), (m.upC 31 0 [30, 29, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 27, 23] (by decide)), ⟨(m.upC 31 0 [30, 27, 15] (by decide)), (m.upC 31 0 [30, 27, 63] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 27, 23] (by decide)), ⟨(m.upC 31 0 [29, 27, 15] (by decide)), (m.upC 31 0 [29, 27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 15, 63] (by decide)), ⟨(m.upC 31 0 [27, 23, 15] (by decide)), (m.upC 31 0 [27, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 23] (by decide)), ⟨(m.upC 31 1 [30, 29, 15] (by decide)), (m.upC 31 1 [30, 29, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRLR {f : Assignment} (m : Model f) : RootsLRRLRLR f :=
  ⟨⟨⟨⟨(m.upC 31 1 [30, 27, 23] (by decide)), (m.upC 31 1 [30, 27, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 27, 63] (by decide)), ⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27, 15] (by decide)), ⟨(m.upC 31 1 [29, 27, 63] (by decide)), (m.upC 31 1 [29, 23, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)), (m.upC 31 1 [29, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [27, 23, 15] (by decide)), ⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨linkRootsLRRLRLL m, linkRootsLRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRRL {f : Assignment} (m : Model f) : RootsLRRLRRL f :=
  ⟨⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 33 (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)), (m.upC 33 0 [35, 41, 1] (by decide))⟩, ⟨(m.upC 33 0 [35, 49, 1] (by decide)), ⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.upC 33 0 [41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)), ⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 41] (by decide)), ⟨(m.upC 33 1 [35, 37, 49] (by decide)), (m.upC 33 1 [35, 37, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRRR {f : Assignment} (m : Model f) : RootsLRRLRRR f :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 49, 1] (by decide)), ⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)), (m.upC 33 1 [41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 50, 2] (by decide)), ⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLLR {f : Assignment} (m : Model f) : RootsLRRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 43] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), ⟨(m.upC 35 0 [34, 39, 3] (by decide)), (m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 3] (by decide)), ⟨(m.upC 35 0 [33, 43, 51] (by decide)), (m.upC 35 0 [33, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.upC 35 0 [39, 43, 51] (by decide)), (m.upC 35 0 [39, 43, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [39, 51, 3] (by decide)), ⟨(m.upC 35 0 [43, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨linkRootsLRRRLLL m, linkRootsLRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLRL {f : Assignment} (m : Model f) : RootsLRRRLRL f :=
  ⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)), (m.upC 35 1 [34, 33, 43] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 51] (by decide)), ⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)), (m.upC 35 1 [34, 39, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 43, 51] (by decide)), ⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [33, 39, 43] (by decide)), (m.upC 35 1 [33, 39, 51] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 3] (by decide)), ⟨(m.upC 35 1 [33, 43, 51] (by decide)), (m.upC 35 1 [33, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLRR {f : Assignment} (m : Model f) : RootsLRRRLRR f :=
  ⟨⟨⟨⟨(m.upC 35 1 [33, 51, 3] (by decide)), (m.upC 35 1 [39, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [39, 43, 3] (by decide)), ⟨(m.upC 35 1 [39, 51, 3] (by decide)), (m.upC 35 1 [43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.sepC 36 (by decide))⟩, ⟨(m.upC 36 0 [37, 38, 44] (by decide)), ⟨(m.upC 36 0 [37, 38, 52] (by decide)), (m.upC 36 0 [37, 38, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 0 [37, 44, 52] (by decide)), ⟨(m.upC 36 0 [37, 44, 4] (by decide)), (m.upC 36 0 [37, 52, 4] (by decide))⟩⟩, ⟨(m.upC 36 0 [38, 44, 52] (by decide)), ⟨(m.upC 36 0 [38, 44, 4] (by decide)), (m.upC 36 0 [38, 52, 4] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 36 0 [44, 52, 4] (by decide)), (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))⟩, ⟨(m.lowC 36 0 [37, 38, 32, 44, 4] (by decide)), ⟨(m.lowC 36 0 [37, 38, 32, 52, 4] (by decide)), (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.upC 36 1 [37, 38, 44] (by decide))⟩, ⟨(m.upC 36 1 [37, 38, 52] (by decide)), ⟨(m.upC 36 1 [37, 38, 4] (by decide)), (m.upC 36 1 [37, 44, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 36 1 [37, 44, 4] (by decide)), (m.upC 36 1 [37, 52, 4] (by decide))⟩, ⟨(m.upC 36 1 [38, 44, 52] (by decide)), ⟨(m.upC 36 1 [38, 44, 4] (by decide)), (m.upC 36 1 [38, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 1 [44, 52, 4] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))⟩, ⟨(m.lowC 36 1 [37, 38, 32, 44, 4] (by decide)), ⟨(m.lowC 36 1 [37, 38, 32, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRLR {f : Assignment} (m : Model f) : RootsLRRRRLR f :=
  ⟨⟨⟨⟨(m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 39, 45] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 53] (by decide)), ⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [36, 53, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 53] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [33, 45, 53] (by decide)), ⟨(m.upC 37 0 [33, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨linkRootsLRRRRLL m, linkRootsLRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRRL {f : Assignment} (m : Model f) : RootsLRRRRRL f :=
  ⟨⟨⟨⟨(m.upC 37 0 [45, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 33] (by decide)), ⟨(m.upC 37 1 [36, 39, 45] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)), (m.upC 37 1 [36, 33, 45] (by decide))⟩, ⟨(m.upC 37 1 [36, 33, 53] (by decide)), ⟨(m.upC 37 1 [36, 33, 5] (by decide)), (m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)), (m.upC 37 1 [36, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [39, 33, 45] (by decide)), ⟨(m.upC 37 1 [39, 33, 53] (by decide)), (m.upC 37 1 [39, 33, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRRR {f : Assignment} (m : Model f) : RootsLRRRRRR f :=
  ⟨⟨⟨⟨(m.upC 37 1 [39, 45, 53] (by decide)), (m.upC 37 1 [39, 45, 5] (by decide))⟩, ⟨(m.upC 37 1 [39, 53, 5] (by decide)), ⟨(m.upC 37 1 [33, 45, 53] (by decide)), (m.upC 37 1 [33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [33, 53, 5] (by decide)), (m.upC 37 1 [45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [39, 34, 46] (by decide)), ⟨(m.upC 38 0 [39, 34, 54] (by decide)), (m.upC 38 0 [39, 34, 6] (by decide))⟩⟩, ⟨(m.upC 38 0 [39, 46, 54] (by decide)), ⟨(m.upC 38 0 [39, 46, 6] (by decide)), (m.upC 38 0 [39, 54, 6] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩, ⟨(m.upC 38 0 [36, 34, 6] (by decide)), ⟨(m.upC 38 0 [36, 46, 54] (by decide)), (m.upC 38 0 [36, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 54, 6] (by decide)), (m.upC 38 0 [34, 46, 54] (by decide))⟩, ⟨(m.upC 38 0 [34, 46, 6] (by decide)), ⟨(m.upC 38 0 [34, 54, 6] (by decide)), (m.upC 38 0 [46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 1 [39, 36, 46] (by decide)), ⟨(m.upC 38 1 [39, 36, 54] (by decide)), (m.upC 38 1 [39, 36, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLLR {f : Assignment} (m : Model f) : RootsRLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 38 1 [39, 34, 46] (by decide)), (m.upC 38 1 [39, 34, 54] (by decide))⟩, ⟨(m.upC 38 1 [39, 34, 6] (by decide)), ⟨(m.upC 38 1 [39, 46, 54] (by decide)), (m.upC 38 1 [39, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [39, 54, 6] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 54] (by decide)), ⟨(m.upC 38 1 [36, 34, 6] (by decide)), (m.upC 38 1 [36, 46, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [36, 46, 6] (by decide)), (m.upC 38 1 [36, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 54] (by decide)), ⟨(m.upC 38 1 [34, 46, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨linkRootsRLLLLLL m, linkRootsRLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLRL {f : Assignment} (m : Model f) : RootsRLLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 0 [38, 37, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 55] (by decide)), (m.upC 39 0 [38, 37, 7] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 47] (by decide)), ⟨(m.upC 39 0 [38, 35, 55] (by decide)), (m.upC 39 0 [38, 35, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 47, 55] (by decide)), (m.upC 39 0 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [38, 55, 7] (by decide)), ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), ⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLRR {f : Assignment} (m : Model f) : RootsRLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [47, 55, 7] (by decide)), ⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.lowC 39 0 [37, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 37, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 37, 47] (by decide)), (m.upC 39 1 [38, 37, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 37, 7] (by decide)), ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 35, 7] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 7] (by decide)), ⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), ⟨(m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)), (m.pinC 40 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 40 1 (by decide)), (m.upC 40 0 [41, 42] (by decide))⟩, ⟨(m.upC 40 0 [41, 44] (by decide)), ⟨(m.upC 40 0 [42, 44] (by decide)), (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRLR {f : Assignment} (m : Model f) : RootsRLLLRLR f :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 42] (by decide)), (m.upC 40 1 [41, 44] (by decide))⟩, ⟨(m.upC 40 1 [42, 44] (by decide)), ⟨(m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 43, 45] (by decide)), (m.upC 41 0 [40, 43, 33] (by decide))⟩, ⟨(m.upC 41 0 [40, 43, 57] (by decide)), ⟨(m.upC 41 0 [40, 43, 9] (by decide)), (m.upC 41 0 [40, 45, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 0 [40, 33, 57] (by decide)), ⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [40, 43, 45] (by decide)), (m.upC 41 1 [40, 43, 33] (by decide))⟩⟩, ⟨(m.upC 41 1 [40, 43, 57] (by decide)), ⟨(m.upC 41 1 [40, 43, 9] (by decide)), (m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨linkRootsRLLLRLL m, linkRootsRLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRRL {f : Assignment} (m : Model f) : RootsRLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 33, 57] (by decide)), ⟨(m.upC 41 1 [40, 33, 9] (by decide)), (m.upC 41 1 [40, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩, ⟨(m.upC 42 0 [43, 40, 46] (by decide)), ⟨(m.upC 42 0 [43, 40, 34] (by decide)), (m.upC 42 0 [43, 40, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [43, 40, 10] (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), ⟨(m.upC 42 0 [40, 46, 58] (by decide)), (m.upC 42 0 [40, 46, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩, ⟨(m.upC 42 0 [40, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRRR {f : Assignment} (m : Model f) : RootsRLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)), (m.upC 42 1 [43, 40, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 40, 10] (by decide)), ⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [40, 34, 10] (by decide)), ⟨(m.upC 42 1 [40, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 47, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 59] (by decide)), ⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 47, 35] (by decide))⟩⟩, ⟨(m.upC 43 0 [41, 47, 59] (by decide)), ⟨(m.upC 43 0 [41, 47, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 35, 59] (by decide)), ⟨(m.upC 43 0 [47, 35, 11] (by decide)), (m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLLR {f : Assignment} (m : Model f) : RootsRLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 59] (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 46, 40] (by decide)), (m.upC 44 0 [45, 40, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [45, 40, 60] (by decide)), (m.upC 44 0 [45, 40, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 40, 36] (by decide)), ⟨(m.upC 44 0 [46, 40, 60] (by decide)), (m.upC 44 0 [46, 40, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨linkRootsRLLRLLL m, linkRootsRLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLRL {f : Assignment} (m : Model f) : RootsRLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 44 0 [40, 36, 60] (by decide)), (m.upC 44 0 [40, 36, 12] (by decide))⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.lowC 44 0 [45, 46, 36, 60, 12] (by decide)), (m.upC 44 1 [45, 46, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)), (m.upC 44 1 [45, 40, 60] (by decide))⟩, ⟨(m.upC 44 1 [45, 40, 12] (by decide)), ⟨(m.upC 44 1 [46, 40, 36] (by decide)), (m.upC 44 1 [46, 40, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [46, 40, 12] (by decide)), (m.upC 44 1 [40, 36, 60] (by decide))⟩, ⟨(m.upC 44 1 [40, 36, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [44, 47, 37] (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 61] (by decide)), ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLRR {f : Assignment} (m : Model f) : RootsRLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 37, 13] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 37] (by decide)), ⟨(m.upC 45 0 [47, 41, 61] (by decide)), (m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)), (m.upC 45 0 [47, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 61, 13] (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)), ⟨(m.upC 45 1 [44, 47, 37] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩, ⟨(m.upC 45 1 [44, 47, 13] (by decide)), ⟨(m.upC 45 1 [44, 37, 61] (by decide)), (m.upC 45 1 [44, 37, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 37] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 61] (by decide)), ⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [47, 44, 38] (by decide)), (m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRLR {f : Assignment} (m : Model f) : RootsRLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)), (m.upC 46 0 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 62] (by decide)), ⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [47, 38, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 38, 62] (by decide)), ⟨(m.upC 46 0 [44, 38, 14] (by decide)), (m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 44, 38] (by decide)), ⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨linkRootsRLLRRLL m, linkRootsRLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRRL {f : Assignment} (m : Model f) : RootsRLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [44, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [44, 38, 14] (by decide)), ⟨(m.upC 46 1 [44, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [38, 62, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.sepC 47 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRRR {f : Assignment} (m : Model f) : RootsRLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)), (m.upC 47 0 [46, 45, 39] (by decide))⟩, ⟨(m.upC 47 0 [46, 45, 63] (by decide)), ⟨(m.upC 47 0 [46, 45, 15] (by decide)), (m.upC 47 0 [46, 43, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 0 [46, 43, 63] (by decide)), (m.upC 47 0 [46, 43, 15] (by decide))⟩, ⟨(m.upC 47 0 [46, 39, 63] (by decide)), ⟨(m.upC 47 0 [45, 43, 39] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)), (m.upC 47 0 [45, 39, 63] (by decide))⟩, ⟨(m.upC 47 0 [43, 63, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 45, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), ⟨(m.upC 47 1 [46, 43, 63] (by decide)), (m.upC 47 1 [46, 43, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 63, 15] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [45, 43, 15] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [45, 39, 15] (by decide)), ⟨(m.upC 47 1 [45, 63, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.upC 47 1 [43, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLLR {f : Assignment} (m : Model f) : RootsRLRLLLR f :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩, ⟨(m.upC 48 1 [50, 52] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 33] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨linkRootsRLRLLLL m, linkRootsRLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLRL {f : Assignment} (m : Model f) : RootsRLRLLRL f :=
  ⟨⟨⟨⟨(m.upC 49 0 [48, 53, 33] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLRR {f : Assignment} (m : Model f) : RootsRLRLLRR f :=
  ⟨⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)), (m.upC 51 0 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 55, 19] (by decide)), ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 35] (by decide)), ⟨(m.upC 51 0 [49, 55, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [55, 59, 35] (by decide)), ⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRLR {f : Assignment} (m : Model f) : RootsRLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 35] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨linkRootsRLRLRLL m, linkRootsRLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRRL {f : Assignment} (m : Model f) : RootsRLRLRRL f :=
  ⟨⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩, ⟨(m.upC 52 0 [53, 54, 48] (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [53, 48, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 20] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 36] (by decide)), ⟨(m.upC 52 0 [54, 48, 20] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩, ⟨(m.lowC 52 0 [53, 54, 60, 36, 20] (by decide)), ⟨(m.upC 52 1 [53, 54, 48] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 48, 20] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 36] (by decide)), (m.upC 52 1 [54, 48, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRRR {f : Assignment} (m : Model f) : RootsRLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [48, 36, 20] (by decide)), ⟨(m.lowC 52 1 [53, 54, 60, 36, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)), (m.upC 53 0 [52, 55, 37] (by decide))⟩, ⟨(m.upC 53 0 [52, 55, 21] (by decide)), ⟨(m.upC 53 0 [52, 61, 37] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [52, 37, 21] (by decide)), (m.upC 53 0 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 0 [55, 49, 37] (by decide)), ⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)), ⟨(m.upC 53 0 [55, 37, 21] (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 61, 21] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [52, 55, 37] (by decide)), (m.upC 53 1 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 1 [52, 61, 37] (by decide)), ⟨(m.upC 53 1 [52, 61, 21] (by decide)), (m.upC 53 1 [52, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 37] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩, ⟨(m.upC 53 1 [49, 61, 21] (by decide)), ⟨(m.upC 53 1 [49, 37, 21] (by decide)), (m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLLR {f : Assignment} (m : Model f) : RootsRLRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 62] (by decide)), ⟨(m.upC 54 0 [55, 52, 38] (by decide)), (m.upC 54 0 [55, 52, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 50, 22] (by decide)), ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [55, 38, 22] (by decide)), ⟨(m.upC 54 0 [52, 62, 38] (by decide)), (m.upC 54 0 [52, 62, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [52, 38, 22] (by decide)), ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨linkRootsRLRRLLL m, linkRootsRLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLRL {f : Assignment} (m : Model f) : RootsRLRRLRL f :=
  ⟨⟨⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 52, 38] (by decide)), ⟨(m.upC 54 1 [55, 52, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [52, 62, 38] (by decide)), (m.upC 54 1 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [52, 38, 22] (by decide)), ⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLRR {f : Assignment} (m : Model f) : RootsRLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 54 1 [50, 38, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 53, 63] (by decide)), (m.upC 55 0 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 23] (by decide)), ⟨(m.upC 55 0 [54, 51, 63] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)), ⟨(m.upC 55 0 [54, 63, 39] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩⟩, ⟨(m.upC 55 0 [53, 51, 63] (by decide)), ⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.upC 55 0 [53, 39, 23] (by decide))⟩, ⟨(m.upC 55 0 [51, 63, 39] (by decide)), ⟨(m.upC 55 0 [51, 63, 23] (by decide)), (m.upC 55 0 [51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [63, 39, 23] (by decide)), (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 53, 63] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 23] (by decide)), (m.upC 55 1 [54, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRLR {f : Assignment} (m : Model f) : RootsRLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 63] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)), (m.upC 55 1 [53, 63, 23] (by decide))⟩, ⟨(m.upC 55 1 [53, 39, 23] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [51, 63, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [51, 39, 23] (by decide)), (m.upC 55 1 [63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨linkRootsRLRRRLL m, linkRootsRLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRRL {f : Assignment} (m : Model f) : RootsRLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩, ⟨(m.upC 57 0 [49, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 49, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRRR {f : Assignment} (m : Model f) : RootsRLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 57 1 [61, 49, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [62, 50, 42] (by decide)), ⟨(m.upC 58 0 [62, 50, 26] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩⟩, ⟨(m.upC 58 0 [50, 42, 26] (by decide)), ⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)), (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 50, 26] (by decide)), ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [62, 50, 26] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [50, 42, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLLR {f : Assignment} (m : Model f) : RootsRRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [58, 57, 27] (by decide))⟩, ⟨(m.upC 59 0 [58, 63, 51] (by decide)), ⟨(m.upC 59 0 [58, 63, 43] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [58, 51, 27] (by decide)), (m.upC 59 0 [58, 43, 27] (by decide))⟩, ⟨(m.upC 59 0 [57, 63, 43] (by decide)), ⟨(m.upC 59 0 [57, 63, 27] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [57, 51, 27] (by decide)), (m.upC 59 0 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 0 [63, 51, 43] (by decide)), ⟨(m.upC 59 0 [63, 51, 27] (by decide)), (m.upC 59 0 [63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨linkRootsRRLLLLL m, linkRootsRRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLRL {f : Assignment} (m : Model f) : RootsRRLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 63] (by decide)), ⟨(m.upC 59 1 [58, 57, 51] (by decide)), (m.upC 59 1 [58, 57, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.upC 59 1 [58, 63, 51] (by decide))⟩, ⟨(m.upC 59 1 [58, 63, 43] (by decide)), ⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 51] (by decide)), ⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 63, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 43, 27] (by decide)), ⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLRR {f : Assignment} (m : Model f) : RootsRRLLLRR f :=
  ⟨⟨⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.sepC 60 (by decide)), (m.upC 60 0 [61, 62, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 62, 44] (by decide)), (m.upC 60 0 [61, 62, 28] (by decide))⟩, ⟨(m.upC 60 0 [61, 52, 44] (by decide)), ⟨(m.upC 60 0 [61, 52, 28] (by decide)), (m.upC 60 0 [61, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 52, 44] (by decide)), ⟨(m.upC 60 0 [62, 52, 28] (by decide)), (m.upC 60 0 [62, 44, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [52, 44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 44, 28] (by decide)), (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62, 52] (by decide)), (m.upC 60 1 [61, 62, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 62, 28] (by decide)), (m.upC 60 1 [61, 52, 44] (by decide))⟩, ⟨(m.upC 60 1 [61, 52, 28] (by decide)), ⟨(m.upC 60 1 [61, 44, 28] (by decide)), (m.upC 60 1 [62, 52, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 52, 28] (by decide)), (m.upC 60 1 [62, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [52, 44, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 44, 28] (by decide)), (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))⟩, ⟨(m.lowC 60 1 [62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRLR {f : Assignment} (m : Model f) : RootsRRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 61 0 [60, 63, 29] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 53, 29] (by decide)), (m.upC 61 0 [60, 45, 29] (by decide))⟩, ⟨(m.upC 61 0 [63, 57, 45] (by decide)), ⟨(m.upC 61 0 [63, 53, 45] (by decide)), (m.upC 61 0 [63, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [63, 45, 29] (by decide)), (m.upC 61 0 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [57, 53, 29] (by decide)), ⟨(m.upC 61 0 [57, 45, 29] (by decide)), (m.upC 61 0 [53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), ⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩, ⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨linkRootsRRLLRLL m, linkRootsRRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRRL {f : Assignment} (m : Model f) : RootsRRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 61 1 [60, 63, 57] (by decide)), (m.upC 61 1 [60, 63, 53] (by decide))⟩, ⟨(m.upC 61 1 [60, 63, 45] (by decide)), ⟨(m.upC 61 1 [60, 63, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 29] (by decide)), ⟨(m.upC 61 1 [63, 53, 45] (by decide)), (m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)), (m.upC 61 1 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 29] (by decide)), ⟨(m.upC 61 1 [57, 45, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRRR {f : Assignment} (m : Model f) : RootsRRLLRRR f :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), ⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.upC 62 0 [63, 60, 46] (by decide)), (m.upC 62 0 [63, 58, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [63, 58, 46] (by decide)), (m.upC 62 0 [63, 54, 46] (by decide))⟩, ⟨(m.upC 62 0 [63, 54, 30] (by decide)), ⟨(m.upC 62 0 [63, 46, 30] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), ⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩⟩, ⟨(m.upC 62 0 [60, 54, 30] (by decide)), ⟨(m.upC 62 0 [60, 46, 30] (by decide)), (m.upC 62 0 [58, 54, 46] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 62 0 [58, 54, 30] (by decide)), (m.upC 62 0 [58, 46, 30] (by decide))⟩, ⟨(m.upC 62 0 [54, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [63, 60, 54] (by decide)), (m.upC 62 1 [63, 60, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 60, 30] (by decide)), ⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 30] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 54, 30] (by decide)), ⟨(m.upC 62 1 [63, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLLR {f : Assignment} (m : Model f) : RootsRRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [58, 54, 46] (by decide)), (m.upC 62 1 [58, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [58, 46, 30] (by decide)), ⟨(m.upC 62 1 [54, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 63 (by decide)), ⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), ⟨(m.upC 63 0 [62, 61, 31] (by decide)), (m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨linkRootsRRLRLLL m, linkRootsRRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLRL {f : Assignment} (m : Model f) : RootsRRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [62, 55, 47] (by decide)), ⟨(m.upC 63 0 [62, 55, 31] (by decide)), (m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)), (m.upC 63 0 [61, 59, 47] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [59, 55, 31] (by decide)), ⟨(m.upC 63 0 [59, 47, 31] (by decide)), (m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))⟩, ⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)), ⟨(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLRR {f : Assignment} (m : Model f) : RootsRRLRLRR f :=
  ⟨⟨⟨⟨(m.lowC 63 0 [61, 59, 55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 55] (by decide)), ⟨(m.upC 63 1 [62, 61, 47] (by decide)), (m.upC 63 1 [62, 61, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)), (m.upC 63 1 [62, 59, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 59, 31] (by decide)), ⟨(m.upC 63 1 [62, 55, 47] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 47] (by decide)), ⟨(m.upC 63 1 [61, 59, 31] (by decide)), (m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 47] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 55, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)), (m.bitC 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 0 5 (by decide))⟩, ⟨(m.conC 5 (by decide)), ⟨(m.bitC 1 0 (by decide)), (m.bitC 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRLR {f : Assignment} (m : Model f) : RootsRRLRRLR f :=
  ⟨⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 1 5 (by decide)), ⟨(m.conC 11 (by decide)), (m.bitC 2 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 6 (by decide)), (m.bitC 2 1 (by decide))⟩, ⟨(m.bitC 2 2 (by decide)), ⟨(m.bitC 2 3 (by decide)), (m.bitC 2 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 5 (by decide)), ⟨(m.bitC 3 0 (by decide)), (m.bitC 3 1 (by decide))⟩⟩, ⟨(m.bitC 3 2 (by decide)), ⟨(m.bitC 3 3 (by decide)), (m.bitC 3 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨linkRootsRRLRRLL m, linkRootsRRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRRL {f : Assignment} (m : Model f) : RootsRRLRRRL f :=
  ⟨⟨⟨⟨(m.bitC 3 5 (by decide)), (m.bitC 4 0 (by decide))⟩, ⟨(m.bitC 4 1 (by decide)), ⟨(m.bitC 4 2 (by decide)), (m.bitC 4 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 4 4 (by decide)), (m.bitC 4 5 (by decide))⟩, ⟨(m.bitC 5 0 (by decide)), ⟨(m.bitC 5 1 (by decide)), (m.bitC 5 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 3 (by decide)), (m.bitC 5 4 (by decide))⟩, ⟨(m.bitC 5 5 (by decide)), ⟨(m.bitC 6 1 (by decide)), (m.bitC 6 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 3 (by decide)), (m.bitC 6 4 (by decide))⟩, ⟨(m.bitC 6 5 (by decide)), ⟨(m.bitC 7 0 (by decide)), (m.bitC 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRRR {f : Assignment} (m : Model f) : RootsRRLRRRR f :=
  ⟨⟨⟨⟨(m.bitC 7 2 (by decide)), (m.bitC 7 3 (by decide))⟩, ⟨(m.bitC 7 4 (by decide)), ⟨(m.bitC 7 5 (by decide)), (m.bitC 9 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 (by decide)), (m.bitC 9 2 (by decide))⟩, ⟨(m.bitC 9 3 (by decide)), ⟨(m.bitC 9 4 (by decide)), (m.bitC 9 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩, ⟨(m.bitC 10 2 (by decide)), ⟨(m.bitC 10 3 (by decide)), (m.bitC 10 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 5 (by decide)), ⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩⟩, ⟨(m.bitC 11 2 (by decide)), ⟨(m.bitC 11 3 (by decide)), (m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 11 5 (by decide)), (m.bitC 12 0 (by decide))⟩, ⟨(m.bitC 12 1 (by decide)), ⟨(m.bitC 12 2 (by decide)), (m.bitC 12 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 4 (by decide)), (m.bitC 12 5 (by decide))⟩, ⟨(m.bitC 13 0 (by decide)), ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 3 (by decide)), (m.bitC 13 4 (by decide))⟩, ⟨(m.bitC 13 5 (by decide)), ⟨(m.bitC 14 0 (by decide)), (m.bitC 14 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 2 (by decide)), (m.bitC 14 3 (by decide))⟩, ⟨(m.bitC 14 4 (by decide)), ⟨(m.bitC 14 5 (by decide)), (m.bitC 15 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLLR {f : Assignment} (m : Model f) : RootsRRRLLLR f :=
  ⟨⟨⟨⟨(m.bitC 15 1 (by decide)), (m.bitC 15 2 (by decide))⟩, ⟨(m.bitC 15 3 (by decide)), ⟨(m.bitC 15 4 (by decide)), (m.bitC 15 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 (by decide)), (m.bitC 17 1 (by decide))⟩, ⟨(m.bitC 17 2 (by decide)), ⟨(m.bitC 17 3 (by decide)), (m.bitC 17 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 5 (by decide)), (m.bitC 18 0 (by decide))⟩, ⟨(m.bitC 18 1 (by decide)), ⟨(m.bitC 18 2 (by decide)), (m.bitC 18 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 4 (by decide)), (m.bitC 18 5 (by decide))⟩, ⟨(m.bitC 19 0 (by decide)), ⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨linkRootsRRRLLLL m, linkRootsRRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLRL {f : Assignment} (m : Model f) : RootsRRRLLRL f :=
  ⟨⟨⟨⟨(m.bitC 19 3 (by decide)), (m.bitC 19 4 (by decide))⟩, ⟨(m.bitC 19 5 (by decide)), ⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 2 (by decide)), (m.bitC 20 3 (by decide))⟩, ⟨(m.bitC 20 4 (by decide)), ⟨(m.bitC 20 5 (by decide)), (m.bitC 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 (by decide)), (m.bitC 21 2 (by decide))⟩, ⟨(m.bitC 21 3 (by decide)), ⟨(m.bitC 21 4 (by decide)), (m.bitC 21 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 (by decide)), (m.bitC 22 1 (by decide))⟩, ⟨(m.bitC 22 2 (by decide)), ⟨(m.bitC 22 3 (by decide)), (m.bitC 22 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLRR {f : Assignment} (m : Model f) : RootsRRRLLRR f :=
  ⟨⟨⟨⟨(m.bitC 22 5 (by decide)), (m.bitC 23 0 (by decide))⟩, ⟨(m.bitC 23 1 (by decide)), ⟨(m.bitC 23 2 (by decide)), (m.bitC 23 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 23 4 (by decide)), (m.bitC 23 5 (by decide))⟩, ⟨(m.bitC 24 0 (by decide)), ⟨(m.bitC 24 1 (by decide)), (m.bitC 24 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 3 (by decide)), (m.bitC 24 4 (by decide))⟩, ⟨(m.bitC 24 5 (by decide)), ⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 2 (by decide)), ⟨(m.bitC 25 3 (by decide)), (m.bitC 25 4 (by decide))⟩⟩, ⟨(m.bitC 25 5 (by decide)), ⟨(m.bitC 26 0 (by decide)), (m.bitC 26 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 26 2 (by decide)), (m.bitC 26 3 (by decide))⟩, ⟨(m.bitC 26 4 (by decide)), ⟨(m.bitC 26 5 (by decide)), (m.bitC 27 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 27 1 (by decide)), (m.bitC 27 3 (by decide))⟩, ⟨(m.bitC 27 4 (by decide)), ⟨(m.bitC 27 5 (by decide)), (m.bitC 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 28 1 (by decide)), (m.bitC 28 2 (by decide))⟩, ⟨(m.bitC 28 3 (by decide)), ⟨(m.bitC 28 4 (by decide)), (m.bitC 28 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 0 (by decide)), (m.bitC 29 1 (by decide))⟩, ⟨(m.bitC 29 2 (by decide)), ⟨(m.bitC 29 3 (by decide)), (m.bitC 29 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRLR {f : Assignment} (m : Model f) : RootsRRRLRLR f :=
  ⟨⟨⟨⟨(m.bitC 29 5 (by decide)), (m.bitC 30 1 (by decide))⟩, ⟨(m.bitC 30 2 (by decide)), ⟨(m.bitC 30 3 (by decide)), (m.bitC 30 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 5 (by decide)), (m.conC 5 (by decide))⟩, ⟨(m.bitC 31 0 (by decide)), ⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩, ⟨(m.bitC 31 5 (by decide)), ⟨(m.conC 11 (by decide)), (m.bitC 33 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 (by decide)), ⟨(m.bitC 33 2 (by decide)), (m.bitC 33 3 (by decide))⟩⟩, ⟨(m.bitC 33 4 (by decide)), ⟨(m.bitC 33 5 (by decide)), (m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨linkRootsRRRLRLL m, linkRootsRRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRRL {f : Assignment} (m : Model f) : RootsRRRLRRL f :=
  ⟨⟨⟨⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩, ⟨(m.bitC 34 3 (by decide)), ⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 (by decide)), (m.bitC 35 1 (by decide))⟩, ⟨(m.bitC 35 2 (by decide)), ⟨(m.bitC 35 3 (by decide)), (m.bitC 35 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 5 (by decide)), (m.bitC 36 0 (by decide))⟩, ⟨(m.bitC 36 1 (by decide)), ⟨(m.bitC 36 2 (by decide)), (m.bitC 36 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩, ⟨(m.bitC 37 0 (by decide)), ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRRR {f : Assignment} (m : Model f) : RootsRRRLRRR f :=
  ⟨⟨⟨⟨(m.bitC 37 3 (by decide)), (m.bitC 37 4 (by decide))⟩, ⟨(m.bitC 37 5 (by decide)), ⟨(m.bitC 38 0 (by decide)), (m.bitC 38 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 2 (by decide)), (m.bitC 38 3 (by decide))⟩, ⟨(m.bitC 38 4 (by decide)), ⟨(m.bitC 38 5 (by decide)), (m.bitC 39 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 39 1 (by decide)), (m.bitC 39 2 (by decide))⟩, ⟨(m.bitC 39 3 (by decide)), ⟨(m.bitC 39 4 (by decide)), (m.bitC 40 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 (by decide)), ⟨(m.bitC 40 2 (by decide)), (m.bitC 40 3 (by decide))⟩⟩, ⟨(m.bitC 40 4 (by decide)), ⟨(m.bitC 40 5 (by decide)), (m.bitC 41 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 41 1 (by decide)), (m.bitC 41 2 (by decide))⟩, ⟨(m.bitC 41 3 (by decide)), ⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩, ⟨(m.bitC 42 2 (by decide)), ⟨(m.bitC 42 3 (by decide)), (m.bitC 42 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 5 (by decide)), (m.bitC 43 0 (by decide))⟩, ⟨(m.bitC 43 1 (by decide)), ⟨(m.bitC 43 2 (by decide)), (m.bitC 43 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 4 (by decide)), (m.bitC 43 5 (by decide))⟩, ⟨(m.bitC 44 0 (by decide)), ⟨(m.bitC 44 1 (by decide)), (m.bitC 44 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLLR {f : Assignment} (m : Model f) : RootsRRRRLLR f :=
  ⟨⟨⟨⟨(m.bitC 44 3 (by decide)), (m.bitC 44 4 (by decide))⟩, ⟨(m.bitC 44 5 (by decide)), ⟨(m.bitC 45 0 (by decide)), (m.bitC 45 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 2 (by decide)), (m.bitC 45 3 (by decide))⟩, ⟨(m.bitC 45 4 (by decide)), ⟨(m.bitC 45 5 (by decide)), (m.bitC 46 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 1 (by decide)), (m.bitC 46 2 (by decide))⟩, ⟨(m.bitC 46 3 (by decide)), ⟨(m.bitC 46 4 (by decide)), (m.conC 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 5 (by decide)), ⟨(m.bitC 47 0 (by decide)), (m.bitC 47 1 (by decide))⟩⟩, ⟨(m.bitC 47 2 (by decide)), ⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨linkRootsRRRRLLL m, linkRootsRRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLRL {f : Assignment} (m : Model f) : RootsRRRRLRL f :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩, ⟨(m.bitC 48 0 (by decide)), ⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 3 (by decide)), (m.bitC 48 4 (by decide))⟩, ⟨(m.bitC 48 5 (by decide)), ⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩, ⟨(m.bitC 49 4 (by decide)), ⟨(m.bitC 49 5 (by decide)), (m.bitC 50 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 1 (by decide)), (m.bitC 50 2 (by decide))⟩, ⟨(m.bitC 50 3 (by decide)), ⟨(m.bitC 50 4 (by decide)), (m.bitC 50 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLRR {f : Assignment} (m : Model f) : RootsRRRRLRR f :=
  ⟨⟨⟨⟨(m.bitC 51 0 (by decide)), (m.bitC 51 1 (by decide))⟩, ⟨(m.bitC 51 2 (by decide)), ⟨(m.bitC 51 3 (by decide)), (m.bitC 51 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 5 (by decide)), (m.bitC 52 0 (by decide))⟩, ⟨(m.bitC 52 1 (by decide)), ⟨(m.bitC 52 2 (by decide)), (m.bitC 52 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 52 4 (by decide)), (m.bitC 52 5 (by decide))⟩, ⟨(m.bitC 53 0 (by decide)), ⟨(m.bitC 53 2 (by decide)), (m.bitC 53 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 4 (by decide)), ⟨(m.bitC 53 5 (by decide)), (m.bitC 54 0 (by decide))⟩⟩, ⟨(m.bitC 54 1 (by decide)), ⟨(m.bitC 54 2 (by decide)), (m.bitC 54 3 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 54 4 (by decide))⟩, ⟨(m.bitC 54 5 (by decide)), ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 2 (by decide)), (m.bitC 55 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 55 4 (by decide)), (m.bitC 55 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 0 (by decide)), (m.bitC 57 1 (by decide))⟩, ⟨(m.bitC 57 2 (by decide)), ⟨(m.bitC 57 3 (by decide)), (m.bitC 57 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 5 (by decide)), (m.bitC 58 0 (by decide))⟩, ⟨(m.bitC 58 1 (by decide)), ⟨(m.bitC 58 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRLR {f : Assignment} (m : Model f) : RootsRRRRRLR f :=
  ⟨⟨⟨⟨(m.bitC 58 3 (by decide)), (m.bitC 58 4 (by decide))⟩, ⟨(m.bitC 58 5 (by decide)), ⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 2 (by decide)), (m.conC 8 (by decide))⟩, ⟨(m.bitC 59 3 (by decide)), ⟨(m.bitC 59 4 (by decide)), (m.bitC 59 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 60 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 60 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 3 (by decide)), ⟨(m.bitC 60 4 (by decide)), (m.bitC 60 5 (by decide))⟩⟩, ⟨(m.bitC 61 0 (by decide)), ⟨(m.bitC 61 1 (by decide)), (m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨linkRootsRRRRRLL m, linkRootsRRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRRL f :=
  ⟨⟨⟨⟨(m.bitC 61 2 (by decide)), (m.bitC 61 3 (by decide))⟩, ⟨(m.bitC 61 4 (by decide)), ⟨(m.bitC 61 5 (by decide)), (m.bitC 62 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩, ⟨(m.bitC 62 2 (by decide)), ⟨(m.bitC 62 3 (by decide)), (m.bitC 62 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 5 (by decide)), (m.bitC 63 0 (by decide))⟩, ⟨(m.bitC 63 1 (by decide)), ⟨(m.bitC 63 2 (by decide)), (m.bitC 63 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 63 4 (by decide)), (m.bitC 63 5 (by decide))⟩, ⟨(m.filledC 7 (by decide)), ⟨(m.forcedC 8 0 (by decide)), (m.forcedC 8 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRRR f :=
  ⟨⟨⟨⟨(m.filledC 11 (by decide)), (m.filledC 13 (by decide))⟩, ⟨(m.filledC 14 (by decide)), ⟨(m.forcedC 16 0 (by decide)), (m.forcedC 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 19 (by decide)), (m.filledC 21 (by decide))⟩, ⟨(m.filledC 22 (by decide)), ⟨(m.filledC 31 (by decide)), (m.forcedC 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.forcedC 32 1 (by decide)), (m.filledC 35 (by decide))⟩, ⟨(m.filledC 37 (by decide)), ⟨(m.filledC 38 (by decide)), (m.filledC 47 (by decide))⟩⟩⟩, ⟨⟨(m.filledC 55 (by decide)), ⟨(m.forcedC 56 0 (by decide)), (m.forcedC 56 1 (by decide))⟩⟩, ⟨(m.filledC 59 (by decide)), ⟨(m.filledC 61 (by decide)), (m.filledC 62 (by decide))⟩⟩⟩⟩⟩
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
end Cert000356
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
namespace Packed000356
open Replay
def s0 := Cert000356.trie
theorem start {f : Nat → Bool} (c : Cert000356.Roots f) : Good f s0 := init c
end Packed000356
namespace Packed000356
open Replay
def a0 : List Nat := [1879216128,2952957953,2953023490,36243148804,37316956166,46182978195464,81367350284297,81369497767946,310099059052555,327691245096972,362875617185805,433244361363470,327692318838799,433245435105296,362878838411281,433251877556242,32987764985875,156133067296788,50581561643029,85765933731862,156134677909527,85768081215512,314497105629209,332089291673626,367273663762459,437642407940124,332090902286365,367275274375198,32988838858783,164930234191904,59377654796321,164930771062818,164933992288291,314498179502116,340886458568741,376070830657574,446439574835239,340886995439656,376071367528489,14765690922,15839498283,49129623597,50203365422,50203430959,134155721150513,134154646884402,134154646360115,116558165348404,406867894505525,538810364104758,398067505991735,538809289314361,261699070038074,138553230331963,138553229807676,120956748795965,261698532642878,420063108370495,406868431441984,406868430917697,543208410681410,420062570451011,402466089439300,543207873286213,138554841600071,270496236933192,138554303680585,420063644323914,552006114447435,552005040181324,552005039657037,23356674126,35716824136224650367058,195735889023059,195735887450196,186935499460693,486042396954710,477245229666391,477245228093528,486041322688601,538817880821850,468444840104027,538817879248988,208930563919965,261707123626078,191334082908255,490440443531360,477245765029986,490439906136163,543218612277348,472843423551589,543216462696550,208931639365735,270504290521192,27652165737,28725907562,28725973099,62016098415,63089840240,63089905777,239721723891829,239720649101430,239720648052855,222119872073848,538822174740601,503629212717178,261711956512891,230925093015676,244119232548990,244119231500415,261711417544832,543222907768962,525628573192323,525628572143748,543220759236741,543220758188166,244120844341383,270509123408008,239722259910793,244120306421898,552019000922251,525629647065228,525629646016653,552017926131854,552017925083279,452155967554119818597306512,37488234020042450866321,456992261200455085206605970,37488306086433655689363,2337507665930563637962456961174,4161693304923361432,2337443590943608688558549078171,4053719109960241311,4485994296852648100,20771693325835594526642945222512811,111946928300,309521907741557948292206765,4647736807289655472,303501183946931,333675923362456689726066868,31288920875034642354357,31288920883830735376566,336094070185633119123738807,31584104809011551080632,340930363831959589640016057,32174472685761461555386,353021097659576176104050875,355439244482743809408700605,33945288085635040743614,5512533501747531969,409067186688196,391706724463766643239162053,33650680691583862575303,394124871286929878497300680,394124871286943072636833993,33945864616764678279370,398961164933269543153111243,34536232493514588754124,34536232497912635265229,6089064631386116303,479444521849041,6377330196205408466,514633189429459,7295853388183507159,7278050121679507672,111948501209,94768632026,4594096082678911195,18986633266889553294897129575420129,4594197247685005539,3152838635922002149,45158800562499013742823,22068380843292189857609920607949033,108816016638470804534857963,1393966072005891313585665680595960831709422,2535607095438987400687659127023,20771713137713992532636097872105715,4486080067619557620,222465965343991384744136949,2535609513881102568887787426039,103894126840,2535609513437948332569987092729,2535609513438434760918873084160,37340263730895431340289,4594091681683837186,170161874024157864153910905540753985797,170161874024156654637885552544884166926,227304030166014491901694223,20771693325834561274770037698171156,2535602251470702789456286421273,28337567996603548832027,2756521867099771164,309521907741522755330183454,99064254752,2612389085765177633,110876397858,116242288931,113020539172,99063206182,115170382119,94768238888,114097164585,4090308651047897078225923150127,696973397598874853089400212353379520745776,4248764971648702732978275488049,116243075378,114094018869,94766666038,309521760131563365580149049,7223795794145579325,6953685382506090814,3496097423040248503044232188224,696962762638974773158428143053705852227905,696962762476675882247957647493331069964611,2436553755900015480045579735364,3842715797746508644749377671493,109799379270,696962762638935159074661713173158262214983,7097695004579205450,3297002176468226380,1393966071680818095081527135777478819746127,696973395326858697871029024285763966341460,4248764971648666695385163501913,3044752243523096922,2466236504464184582818021249372,2756521867371385181,268412230975930273119015262,4233764126655451487,3496097430124663032834954891616,2535607095586795555842531430753,4845895190893957476,110874825061,7368016548224176487,1049896478506511800877004755307,2703815802620548149904168456558,696962762638974773155918845341955034190191,1785982645046865806446095994108585336607090,1188492563824190901886307275125,28558900489821163023976310447444342,30992789678530975436453546179891575,4486128445322891640,22068054025910383940408691954782585,22068054025914073577486797781569914,2357267557271555189308433830271,113022112128,1743231160946945009770731671937,2060182496630230028278498070914,114096050563,2337514924208424269368581820804,2050276558464307756820955664775,309521907741557939702272392,36454621705223176130953,287752387290181791840145802,2525647953615160345673234583948,114095853965,36749841810949992124814,1012797310219742176976690935001835054076308,4305949273708499349,7367910982221435287,4305958069798900120,2864608259770290585,1733320387077744279796490441114,165507709710553130562362028559650001310,20528264722758957902355609271538080,119644719020878331031937326158367396260,309521317301597208548676005,19148773691803441130778553508630953,772530199529268380138867921325,7205886961638838702,22068054018656829184883491256865199,2535607095438987380887859663280,1355841817540776608745359685517108094177714,3621230588012564916,37340191666703249609141,28485123934798473892278,4053730089503232439,7097906136584688056,3248479195432207288451746501051,285334240503034159461437884,285334240503034133690618301,309521907597407567254327744,1010279977331705073165633163717,261155133526670056931201478,3044769835709141448,2540333691826278857,2139382853850535149607305155020,1010229197724338242540376625616,696951461847953952723757231786984982450641,851772872695809532164621668822,36159726036811086172631,128161191223776682304475609,7224006926151061978,287752387182086604690231771,287750321146750349220450780,3621265772384653790,116241502687,4485994296852124129,309513052259431098070602210,3441145982179807717,29517817271173727424999,6953579816503349736,287752387290172995747123689,309521907705489559727772138,26936109655958446917596484571894252,2357318339682664901568280400367,891386953952941700962467516913,29517529023205389668850,696951461847953957559460510245501681275379,696951461847934145683128665702586596463092,3621195377330098677,268409573888082166668005878,268405146561409287078220279,33650194223650679427576,7205957338973999609,104433684986,116241764859,1881894954818178465303507702268,268409131436453571840020991]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 197998506772790259985520699229234941415943852326769002734755480447742230816705163683542594697431613388356194542309408272861254771335869368374658490924281159841994546174420690053976034352221353906006488229774451150893795161955260591158219392260472577789171750140104336575751677604071562109988625369900551132279953058965533807928216665193545431789203461196360806197058063412442489823482562545553366994696029075628745880865510089509988605664224348338172685913785804855137605249027423586290415517863766300185819842265168489301296896294304700574931547948748882953604381588134014814338962165699787773049666671486011345965578372878385509704669452795129545453821959515902466767607690747570744457079089360711411769548240954220271377659916465975516046272113906725476314928797131748476166585453044089423139067715308961723741508199994822059137805215927555117172481531973959151772821684730227304149549172535553713971522818054243247761978263711478263167372986622560383905624776601268040989780433879834338833298908934328024333529120369133001306970640330727873483715215795575114938525520843995166385939279584144568662864483028653890488890761771481652501774939533171748420140882255702948284884293497157271532479117496783824410005898993430701088780945295146158704503720613793512174245354395007579979086231568407718337193292501099624270382872133230768321474033964179970805781420766890194583627872257675784236902831300192744489592997202414573909260345071382931526325639348644434942322192044272162455903990264025146641841303026140108094039910020543186548821373139512575325682845979754307018952326098702469679824612335485767587472209205222025681829297774724819226199202661880352660446336261949662466020948890424292779898633042713051265513398106628600901953638415301146670165024233343678841080916188795098265665526109055582699100530852636921532011300307946996862391187772130184048984607197670384854837219107258314331814405811398896354822412814230382835911180073014486916817849538497907650000832123682282272585006831399686016707970524791576027962277226235143265381536620522750443568594957778263242584468605324705955511258046566829654638879801072666612281939973671382845614305939008689660379539244603207749283066569699751195814980614896456386043312634089065640849785968573288976436522013078803700485803328169861892666242397479813528305776642916662627186583283871073626217898789524362697928195779393952593352143530624803811185495115312328522059599027744166032834381379929311839864425250102130861721393836071583185942694845800743822299350534342555484592679561345324916278449777645031399975046053455698361526698549499718096190850488614622433187970111117118588751436108345241529982284763587800850693120045145507560062172512888493979872036012622007537564283151927867677998102484303762920830389814202540935570176163070675870696805166191589333912207651102725167423580066651688474306830511465788413959573710859946643005570036525170987388518669326972356000752924989938295375823232044184061953282057659600859435344650031701460911172523477763641585940483064987652786910049879048257783565675121788906105942272053899621857908937200061476074842359820931741851861262690199397887797677592904800488642136828016673730888688336922923934065072198555214898382963585043380944486589740064514805917219591301905001070461441404694668189498971817803089386110721558903934737250761716554202096875237826054107613599246712020360012378626673941055879522786135865400756474221669835004518824449737586917065852507247115243793382211406439785891436203092774453128980051419477109165287332213056649273824585256541560120776981830841545037135015071264147355156770045241593963927430519429950755478882590549952224527713282878255018917103426848781146729010039478772098259800237422898652403958802443606314415653117577595126151271874473396372561228358765176876549755460280064456715022546217585669106730026691584928048073189916705019576858335028149082892981181757159437813754251673612184554815738413572629717651403496181430811734055383783881573074266921350051107646632662319908622802213700378199733952360857130825802068444760861896962108210012394592190583548329438059863132287492803555720842209680800569004563615326038600449322306775558729349971874705742686210575059386370)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [246643891332371825853501952,229719520333741153487622657,3477187980321133058,696962762638974773155918845341954497319427,3080776642226950661,2576369085915009542,115167760903,99061633544,261151591571659518334734857,261151591571633099990798858,22068054018656828968695315980227084,766340952447857187843473130016413831606549920041177616,2535607095438915314496654971414,3188689286015226395,3188689286016012828,2337443589319682461010925982239,309517775130387494726537760,309517775202462693835412001,268414002115584923433701922,309517479982482315373711907,4017683683385217573,4017421994785968679,4017487970315473450,4017487965483635245,4017683678553379375,4017696907860120112,4017670517969850929,4017683691438281267,4017683691440443957,4017683683386790455,4017683691439854137,3981393197230068284,267204781075763407004537407,3981454775251505730,3981650495837442628,3981650482950967878,32617771131817820164680,3981454775249932875,3981650495835869773,3981454769881223758,3927616095328932432,3765220415115891283,3765176433577038422,2540322680331571800,2540335874471105114,2540335874472022620,3765220415654728287,3765180832697291362,2540322680331965028,2535528504486444576722788487783,251482546378110312668205672,251482546053851139497529961,251482546378114711788458602,3188649703059755629,2540322671741637231,2540322680332489329,3188689286016143988,3188689285478355575,3188649703060542074,3188645303939502717,2540197327416070784,2540126954376925825,2540322671742030467,3873427740104069765,3909597298772939399,3909597298772152969,31288920868433005679242,31288920868433005810315,33650680676173249680012,287757110233195782534009485,251482546378114710714716814,251480184870609704674923151,268409573888073368427500176,268409573779986977370608273,268409573888082164520522386,212794558642941571084325523,3657228582597825173,34536232491298115261078,34536232491298115195543,3765455743623828120,4233830088764232345,3765455728591442586,3657356142858080923,3981628525200675484,165642614574912352234803871,165642614574841983490626210,3765398552374153891,2468269474676478629,2468130936211640998,2468265076630229672,2468265085220688554,2468265072335000236,2468265085219902125,2468265085220164271,3333026599868306096,3765323785583465137,2468130936211378868,2468269483267199670,3585298547746280119,285332469507516692287591096,252682173903666130755031741,252682173903670528801542850,252682173903670529877119687,252682173579406957584356044,309513052259448694551614157,309513052259448690256646862,309512757039468324679848655,2535586540748286579636283642577,285334240503047353600971474,309521907561374371651916499,309521022117658833593438932,285334240394947768404546261,285334240503047360043422422,280502669871783687829590743,280502669871783671723463384,280502669871779273676952281,280501489100014571170829018,309521317193497621741441755,280502669691635288582132444,309521317409705596817248989,309521317409705588227314398,297431763849446150641554143,229723652944902799149241056,261155133526670053709976289,261155133526665655663465186,309521022045592442388615907,280497946928765282983088868,4125730501956997861,3549128996864398055,3837500125805417192,3837500110504465130,3765446946993738475,4125765703509086956,4125730486656176878,4125730501957128943,287757110125100595384095472,287757110233186986440987377,3441161349840704243,3440890865148433142,3441027209422639864,3441161366483702522,3441027204590277373,3441152553748206335,3441161349841228545,3441161366484816643,3441161366484226821,2535598628972870446310038639368,3369068566599308042,223678138330812397652841229,3441145973321437967,31584104806807960851216,4161728521776141073,4161728521776337682,4161693328814314259,33945288083427156071188,3008701431572337430,3333030997914817303,3008767426697630488,3333031005431010073,3441126193117991706,4305817321573126939,309521907705524744099861276,302267467199971058545201949,3080767821703418655,4233759720018940704,3188924613448307489,4233759695054443298,4233794912980964131,265991427100947726281347876,227301668694507496554763045,265991427100947728428831526,20771623987893733871128480461558569,32174472683557871325994,2535603459952683477664968151855,37045277948697001300784,158197118032639091660782173011919246134,18986633266889552087789476283421496,265991427100934532141814585,287752387290181798282597178,287755044089764339914314555,4305942654892839741,33945864614548204720958,36454910071947090957119,288967807336393320505512770,2576349270274216772,170478908149190024806044487,252682173903670529875284812,3765220415652762447,3765220414042149714,3765220415117726549,3765180832699126616,4017670516896109401,3765446930887611226,3765220415654597469,3765180831623549792,3765446932498420577,2540335874471498595,2540335861586203493,2540322667446670183,2792559461285106536,2540335865881170794,2540335865881564012,3080825021809431405,2540197323121103728,2540197327416464243,3909388385120424822,3909592900725642104,3909388385118851963,3909557720916956028,3909584109196022653,3927616088885695359,3909597298770580353,3909597285885678467,3909335602118267781,309517775202462680950510470,285338963446048150155301767,265994379336696616186155912,285338963446061344294835081,3188689285479142284,3188649701986014095,4305861304722592656,2576230518723449747,2576230523018875798,2576230523018417049,3873533321407828890,3585162192466744220,276876187398713162374321058,4305887683875902371,4305931680447140772,4305887698908287909,4233830072389604263,3873533306106811305,3909592900724069291,3909592887839167405,4413996060066452399,3981650488319677361,2576160149979272116,2576364672027399094,2576355875934376888,2576355867344442298,2576364663437464508,2576364672027923390,2576355875934901184,2576364672026940354,2576355875933918148,2576364663437005766,2792537441256215496,3369033407191258057,2468269470381511627,2468269474676741069,2468269483266413519,4161763697559540688,3873533321407632337,285337192450530682981454802,3332927624226018261,2468060563172234199,3351084974279496665,280497946928769681029600218,2972668235969991644,3260968980865881054,222468326815498380091069407,280496766157000580476965856,280497946928769688545792993,4125695326173795298,4125660109321016292,3909388378676401127,3332927624225493994,3332995816763429867,3333061779677778925,3332995813542204398,3332927617783043057,3333061779676468211,3333061758201631733,3333061779676992503,3333066177722979321,4450033669553001466,3441152570390680572,4522025277055702014,4305896488560432127]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 351028084312462425328066052349038629056254537796280951128051487649583741747525919544521119637802839576612036348758526066218550199015144813680892980644756812461004979573323111658211561885353924930233004525032883473915341496368990149548541428774980159955094695116863363311699573888201892196706260260378752089734538292685094770677414523042031556590999852883233881715278022434897370423776820924695433751604143114196140639718066228153996438588703903495434578209154565101728853176864442092006198802903730874355063288414719416812598559728106097316584673309227562571160810235839273553782242250144380305779389106973169189412880080107802680345519932688952146901621053015553179437918762275160355845197520698946417502417744708579854825848911170654962854431377312694901660440966005292093859666434670275336803419053720269881608244123577178827819530637503515061041070750850689941752539271816091371860772116204528360928030924569772184634070275953437534050241319722167103317794382719032930102409560210591628920372063798058577858782847998616640302244230219755820794641690468574862684985943921600060534960532557031124551993745623535019605755966731631720224681818122335322616353857855176306115184309848467008875232924758469108902510550286716656043753151567924537584461582148652751682299317129715429952088548516929842596643784625408781824422103592069222851625904090130037062233492906625696047453136550735877770211615156151093970207683893978608612699222917937051910737592657913701264396480734859725596324117678863459952226703595229309536042236144003481219717825673069721017720758445818222249571670276094726611942557646770807076611067972896562335182457733393015505374359434619701924821220772750118933758645172627946974323365616260871996118221626773368535448551703028525134545608616145367084179839262897256035321888976937520780055790946906311428211337439089769931869450128536299833391964303612326672882948200015380379476324516412033839270601770453343245228482708016018919580352966740898699659198413193037703581735195330563520086492711107019061055548471119286579761443386899064703982518315848829194761122780093951201461442739983302095664216342776756915174127733763083250034956445652847467328606833885400425512101868518443216224276820593277843277177169986074418769413723546926027193257382652420078631100468432369133138114623072437879102354242165744231630102385259497332935128119563463141008243764639937387255834489954677602759478281063389673413455316064475659804512040982784245056620175551956879772237317786895625098786515369110393225863266473883285641334773386266151961718097413124253231534946568497188135490551587138584283755385183145517216774623091192274116772594188713941360438404385546508289565466392664294169974834455843291272853829682968789492413625734300592655231255911792805287949229024623492389534986862121900748411587123390621953866631384830380477865640165172943862200627515801652988102865118951278069273936033359896633807338464145291706891753468455583724077672852050257087700669004936122590663567453070081485903135381186403621133869099815589490802133658628946104509570372045951922671007471275846135851064568549973773188716299675726655256801896142828887508883612449211483415389535154277634290442008758549959072429594723849648281059378333930596475242380748376177004042705889460408960263575886912327797991686350826237075026419375403469038461208822303605437748666926884940916423073359312873908289341267639398977783624975044038931379149971098342417961013246877123258407477917537328614543707389149295187899889884203803249062563605477686834150195291556984734570135278619829988818626782022496695457315468606490191176915728694146231358077155339124869318594134550305587321931188334398388090214627990593530021797216908106312400956088627201441910026365369808072972329287077739003528413045204085767539831764483358944802167973311677735079039837036020551076134873399497720200574918342826676344629650065710077525237698)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4305718341635871745,4450029255668798466,4161798899111498755,4161763682258523141,4305900893047821318,4305931679373399047,4305878887782880264,3296966987800646666,2720501866173305867,2720471051125134349,3260933792198300687,3837394544501724177,2684437855522788371,4413996075367273492,4413996075367404565,4413925691322274839,3296967015986566168,4449958886924620826,4450029270969619483,229721881805248148834554908,4522152845905892381,4414031244438541343,4450095242204156960,3369033377931727906,4450064440040887332,4450064455341708325,4522157244489339942,4450064463931642919,4522157248784307240,3981522959197934633,4522130830171968555,4522130846546531372,4305958048055628846,4305958035170726961,4305949239077704755,4305949251963655220,27599661940941261673527,309521022045590243365360696,2576349265979249722,32617771131817819509820,2535603466742202376426998207550,2129479333536161973813113525312,1584732519971495642368890639428,1743213024107757189641030603847,1584732519970919102451750016075,2060125674164814610383950582862,1285060425791654276190630001054000297022551,2486288266937504857,2486288271232472155,19148773691793552450962736565064797,2535586539419544530183729714271,2357267557270960434848109696102,2535569614162417430107802309739,20515247543100524762222,32617771131810303317105,2486288271232734323,3351084959246586997,2486288279822668919,268409131166191384372647033,1881894954818052311711613326458,3441145951846077563,2139382853850445062220785915004,20515247543096229532799,170478908239262017353454722,2198841459521073872927258317957,2486288279823193223,3351084974278972553,33650194217044748309642,2198832995563516174118632690830,3351084974280283282,2535585330788908728584646366359,3927616088884122779,309521907561374371651916956,2535581703125898203714287309982,4305942642007938210,4413855324722468004,3927616095328146598,2297893584083225809989060007079,7079786172072465577,10304315859991553287773079585625259,1328619228349479589079710843453022659679412,2003803238663498913142833008695012676211895,6575488579809711290,156864157667324283719420121301984351430,280497504206911912000361674,3496097423040212474247213225163,696962762476675882247957611464534051001548,2198811229290952912372897813709,696962762638935159077171010884909080253646,2540324866469926097,2357289320592044822922542421203,2357250630242027356298186069205,32617771131817817937110,2179001770810855685107219305688,34536412626486311720155,275665047969673348611708124,696973397760896416411537729026142847669474,2357289320592044820718416762083,2297841599092084427477249955044,696973397761134109360380379437451138307302,35273453656734243788007,2357267556681097170188370384108,4413890509095081197,2337458098200297247216780973295,2337458098200423486545349448944,2337458098200405333608374867185,1881881655748592833078574388466,314498179437811,2337458098200297176846962660596,2337458098200405267637139805429,2540324870765286647,2337514919485481325738042201336,2297829508358148759673900373241,3441145956678440187,113021064444,18824334375979673149183695580828927,261155133526670052904670465,2297877872327701882032567358722,1263276372620374940490525363030946720191749,2535596212597763574395502859526,7007623012031796487,7007728578034537736,7277944555676767498,2535528505224602658023285986571,32912919032591608124684,20771346653048008691517561378837776,2535528504486444576722789012755,2297868198706238496524829201697,3496039392091609289093028386082,2297839181239922582728557204772,21105489440016006845733,696962762476675882245448349781579715056934,2060145019929479483467957277998,2535567196311643032720765097263,21105489440016006321456,17850382506481349090705630550562100,32617771131804933035317,2540324879355221302,21105561497601454314807,4449888520324814136,285330698061379751861818681,2535603463643185279893458916668,1862080656501741213910792672573,227302258719877551475922238,193450269501214867772609859,20771346653048008763627949691704647,2535528502124540636197452911944,8113607644033541349968976304805196,2337514919485571191021866587469,2535586540748286579636283643215,18824235325049277457843757078811984,2297896001934864753349690135889,2060145019928254499972876604754,2179036835857532221208899622227,119642041148529300649275443494796596567,170161468049110926119229697732172518747,158861569860352551224172192801498600796,170161062381073117681406368095678174561,123631997280780198857489844831465182566,7350072527049856359,7350107715717436776,116241896809,7007834144037279083,7079680606069724525,7079856549407626607,7079891738075207025,7151738200107652466,7151914143445554548,107652289910,107653338487,108725507448,108725245305,108727080314,7296029331521410427,109799708029,2297814997556838663640997959039,20771049448300759907544266841822596,166851983152501529862739335,3927616082441672073,2540324879355745675,2297880289441291199971204535706,1301395309280882401827870509148371052271006,154208379320358784378758921167451723167,2060145019929479553840996423074,10661041265323429516012471510356575942741333412,20367673724659588142501,20771346653048008691517574265312680,59179190848616466257322,2535603467037836549418752873900,19148753892006478568255786764735919,1247977766010317204013641569713,3496097430124663024038861870519,696973397761134129918908795707730921788856,2576349278864151994,4305942654893888956,2357267556680538594069118719422,2540324879354828224,170160332214329803777690319698201548226,297423793991242599276713411,2535581703125898208112870692292,696973397761134109364069890414766325110214,100674016711,25962752021863695096846731642181064,22717170354137377332271932745356746,337308014690730047000221132,3882325047432937501074916120013,28558900526089675536221342215968206,2535567196311643032727208334799,20771346653048008691517573726934483,2357306247029258980010930607572,27452034129870520587733,483589070908905015939306966,268409131166215599398262232,26861702303909472507353,2357267556680538523698763601371,4209121874843481996410963105244,32912919032586776286685,22286153118314570454494,33797984283043448624607,2129486587090971482838128137697,26611601009448440242394507501639138,2297839181239940788443164186083,18823898572717890104845978829592037,752720740753879132505760732646,1822466579377436357546730591719,3441145973320914409,2129486587091115738789462349290,19148456740456982623156858487313900,15416433957105092572871624823805421,2000716641832532600394349417967,1862080658273169120918363706864,4001175750142882057173043287537,2357255467422973085865621788147,88861414900,2446436722407438007721030718965,271853087890112113547679543514526389754,268530017900649823865420025863825528319]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 53588640090039099528385544973309148472520354203609895373215999351754848261703229071369516287187582677376682079060506348253251563612424641352510205849662046970126627465939298886379143551976192366290756222988190231495051694587132843213942234083425511532358493999667116513020810985105219771278733137581950428656432805803829633943256113148227063744068492309711944578675163637477573894152252669701565733513769920325823548785956073269830960850930722427108132252474893569246447406994836145686129424634100368547830209955424691782321320565658784598512678978569134569606426953211409608044005495076845103874277633365166902546416510918477040609986052257583014969968793346430637383286020700735957602110061000811504942688292042884751386626542012573698169960622059734021101196056433611364829124278707231641816265303937447998804977155465618071690316591586245778882713044709077861116800153666156277480722617791721816374886596158087639465870719493677958243100079697731239003956504330450480624231301461305545183178159246471964039959629425053351228462162347940107566746823268822880165337620023517359356994129670979842062773370777337934337580413205271883948258881646472385740717234099353607022270922933850754248931702797022651631380675370805024039209460177155011742944067023482720305403148318851077584982144670275177601291207057160694069422474754249813832980360024736885369182949800487048600351979773493330808949990611203928975001611804040406891107012995835206251975077844629494167126174043149061591592915826020771139281750029982330516606207530517307216769646711672625775508816692603473665989314785226144258778833869695560629682679553055800042689836240312605978849434562023264349878966996393927321920815690529044719576523265791460766906707735036134430960738341831091131597837761393907938797048788287729551381612230780712255871016468276197729205853339871707093203539427542971528274127737301155301479770668391203368709778928389715879441395594886695392068826719306858659424071884991645604712757792226991307485340543175179574709105275266834014799232499874949680187098822142530714866802230275953526751935264787650503906533815449162661872843172286787380405954816904686174662842438982611938798499128427891592880825394718378293346359790496369195548728749020629825170235228841951169770243567283713252843683039028404380317760113612746340979732778268880586158869902491746093226952363292600239059732358480766514335384149728985164454861087096953100705551009494216758045784931362289378661545330082134387207453372105106323796152392648348637507472720330302066964453587641033104034138710448939609465958331309634578518760861211057791076586035631477679282934482087036962278170859008527887600824739248333985717674923962148042309396766892794006418098569617131095919077003547386390998421723737263415921508907555122394166501336269053564464712907175611621674941177411380737086701275212019954392805552452186855273628919976980341875677124452191593071132894023466089467519979533493289397031859132670006542383663849165196763182583246670669295087005886879351205657327167127672932572815953210107483803580624168941410903597549321520639721762120336520628244782005841636163283340534809013362783481095068129414942995065639594741994322017502418152933433902905086535501583661489078915308404269702211098101341329909266405362745262982018075298325865373085284754438248343528766215646536806974240646518145022934563709164578033812426150092036984744478199766139818668132590868779054201673134540996427959713973591632129801033952527362356127735336302315451126813864172624265867462254078228675518466477835495457589514667492891984967576626815406365840349733768923122807719213155361215800746457497119434024064524081417708767304835389127047942834927824656587089060590218258846914077614720980822056667212092921544150155523775324910125948972421484029)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [17850382506480462602154978942129664,287755044089641181995537921,489619236894823281020048898,25962752096817538778957488199833091,2357255462403224703492628092420,2337458099824385485577154598405,18824235331102761263380620692952582,831965832067243434571559212552,696951461847934136010689091135018992277002,14273173909758304645664393396825519311105955339,2576349278865135116,287752387290181789961098766,696962762638974773158428107024908833265167,1247958420835731862951499339281,2357289320591756484780558849554,20771346653048008259128027960514070,9902717911299193722984372183793799207047829019,3179155757435102593695609001501,2139353837859670694039231665694,5709518937579396707465619949501777752474654240,1782827107431177107382933067297,170478760611187066237654562,32912919032599661188643,9736735251993327743324110404654629,11419277493767668164403594924326520708347663918,2337511298758914878794939242031,11419315606723127258917357216493996398981092925,652577296544622908001862468800376721838318154846836294,11419277493768641739905460756022164191687677514,489625730148730629444015691,26611551471292030678585439728965198,2535586539419994905539629553231,36159545993970054862416,1584732511412170262211811645012,158195008424245797188864118225007220309,3496068412215102958069067552353,5709518950208928827375268752973332364523247202,2317687328741673569109370345063,87335250045530199209172126773575656106630930765417,2486288279822407274,19313142324626225475651465726444049011457529451,1208825874566677072069824054312462682166895,2535581702978324130177254954609,36454982160312421848692,2576349278864610933,20771366472184979003472568864675449,24015403015423525781686972854834810,2576349270274676347,59769738840760411362941,2535528502123531790297965991551,2337507665930563703933154629248,75439314561,4881923987912922756,12132041001274104304084908534704678881859016329,2535598630449078342168929900171,1393960089262817137930951727350646126155406,2535581702683176220599857190544,298636409267707785222493842,298636409267694591082960531,981857264907189977982666716187461576152843330653525655,103976180712942802710533785,2357267555795653324884853855898,15416315097929127623252241193834140,2535567196015630295670635566749,11419179479152821975757118975689626126056461982,29856974723800044516414816594990751,17282475069017667747715237579462304,2792559461288580770,126291670167423157012830460627804493477,1197920223475507325054061357213522179397286,20771386279226789854671894391821991,2535528505666423584740743583401,2109672292907379716632076883627,2159189894479047164416242751151,269197228046954628977154601633943918258,2540324870764893876,1584732519970919111247843038901,2060145019929515569440654628537,2139382853850354990227701634749,2357321960409195319713827526334,2476164204180808097871294764735,31288650652455363581632,2337458098200855832109577017025,1188531254173361584019180623554,2297839182273679039108884993731,22068054023492532463342007955396293,489626320444547584414062278,158196874326765255356357791139449149129,1818685641914078588366068924530781325629132,2183432447663301632406951179011397819438800,280502669871783670918158036,25962752021863399948941552289355477,2535562359131760216436525438678,15253956771393203855371202919667415,2198811229290898735036950779608,18012938951791512731574037644056283,696973397761134129918908723650136883861212,2535567196015630361646165071581,2535598630449366774856296437472,536460199466484576901991095142261429439711024465264715762350888684,25962752021863400039028940415702765,2535603467037386314801953380078,1049900105283736312432264615664,2337458098938941770038559119089,59621047916287302211315,22068380834827200525276064625661684,29856974723800044138097054733080309,34536448580492111124215,2337458096429535850959532726008,2337458098938293044984031745785,2337507665929914912907929589498,1393963411845870250530539759157935456130814,156867727757770297386263191064871704325,2337458099823736760522090223366,4288350031454085591900639991559,11419348269842180765172916028020619478321338120,265991427100934502076552969,1188550599347946925081322854155,14809458902083316458946680356782092222738863888,488422708890709986844645137,3248617015336826597620807112466,32617771131810301744916,22068054023492532463309021801256726,696973397598874832531167016045873128019735,3927616095326574360,20771485314429932180743505152055066,20810359428275730159388,29856974740725743914876355076429597,144898833758498373021741891138355992353,18012562555148341752397725535311653,696973397761134109362889677149202493216551,696973397761173744000165855818933655836456,14317775390853366327404074667605482166704445249,2337443589319682526982161438582,6277832151531819999320094843796723644932932031979115714424,5709606070470958808314976733374191502134908803,20771485312007653286780215605598084,1393960088775930351781610060207182916294534,69429535443914703761133684873986220675630479382411,1584732519972468424298797209485,505836555573137,2227020495995798434182885968376179492558741,488422708890709986308822934,303467684174587936279107479,1584732519971495576401951070105,3654505389707286519625258637257,1285060425628464044264797557506172512638931,6277808204827358528004588892681890374326019079355363170260,268412230975796130821380054,19148595338965022782765672610404313,14328902558336458152427076321484675334896296296113997295280329098027274216394843232234,1771369312714615251417186974825331514707544948168404474644996388177135539046324223]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 63044813609514377110568750348938837545471030761645669510411719996698583545717774829728923170360259514542697441094119033885259868248280426136209441677138494428637230414730481883728935319564421570118476294445135495023701673409282675378407253640859002361651837798184380559815732480776940386340810636341402997923130636218195232930150048979657845653973425430298843639652261371527881262792082353106004512351799376626866258851671830621445366459466318392935055461234792569076516158300643977138329512113120961455368652820167326642432021848151734599245467159147291989680745948490391148011334277730122767519968853457299375506404382380698106754483304003277746286492992051361858416628808679321337087461111394297054037497949107714457493930810213324683630309713173321681550639424720196509294794734342978362739122351409096154720461683595298027835944989870428128644990876290303310158802507036201311438173784454305763874814525285879513661973856533979856781935509217187798704409916554906487353761844441858658414054748477922067972267598524070938928970381682002259764471492835745754297090508994248974304422218795981301497966463831364446141580680895018622324561152728258948441660191791771648456169568876598717147145844497015557065657381001900002549455789993449972601934001826490269915384806026368475592121625624531787606307261252287303076341316668157687254955902105711185597879509271179178529965184255641151192659742030414974071487075326343478235562948374819119913441117333436128011865238167028811517493154676595410518236641869352872083779003935372752306355711192240382169750929277901984471379261993705347899102421709841799259953633503356910110274893091323059542190983982065131060052370346249594311838408424483444536584782986473237384826795040164915071930021804678422146909282773721201766452275049001287051549864033245805987673863661522564538088873677666128125048043443903218915625973955388977509901627664331876739042188815084148150231246133322231803690233355417225455078342379454757147136963352575705365090593705192433152747225207300324174789591789455626727197627366949190610019000378256200149266155889707811729847510358504844052113567878712125719618069688629494011600608057840029472045462987650757496769705487123556234192326761711134936196009611442170875586874709093611147853493454406718721699286596700784065540650761585925083373438819220535321094973144999283630712638075541833332869829447038259792749206012236685001114318344788120751635700459324737202317182768275764932341627699949274689554040585817566955814023379223062981671211049705701664864583283934274085301469060618375303677624773877766762385647549468451475825567144913154874358521429803347745445622061853157269976911471949262059174649303909238381108708590201414548877677790910907510587974935027353327792488297145860432960415013414506265683998935595311571913808575294344628332559332218916730322629089587284368469866493515730613396609387961729977163552085369217650616653677386537583276600266844352946947084899818223586561122396724006185667089469763617667763464395114422991688178612067487750582484106771727900075699210890311240712526665039241132931230565792841306367527303471413478696026750656703894091165808110094613070922268392793810022288629265581563642371046055646031742952303990034594247576849142703252418913474729493550621605435056377585677367109903569231779196555639761687602918886846946856831998242117324061590732324990706433862505705891808664194143082095170012930097541178298359614452716862228049116521382280445505645143838548031345284306)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [269197228046971553938557159845347203149,6277808204826867884387631865297699511454052220860774684750,59621912706385495496786,116925840668767284239156126970660105611719115446388,51427804813943528808957595854472740419229673909644423154571382,6277808204826867748270032798937066920549045923442508896420,3451261559077358889072256901773222951111816187023123163132451107641560,20771445705180540323270039915927772,14280500160125372201480138131970271,3288105367866213168793392650465,17688400591091571994977751039482097,30343673333377839419892039874713848,29856974723799306268347300490549498,1344954107619481164864635131683772508182827,170160332214329803777690357082402101550,696967412583903371714232239647479789001008,421296577035810411263703235079739129774391619669528110437876898107,2357267556680664828999103813948,1881881651616035705812216584509,1034583355853405326512539021271391437330751,421296577035810411263703235079739129774397671087694570643457513792,37045277948688679803201,2535564769898696755903724460354,20771346595013665959522229243353411,261155133526654661889366340,17687845917776000616043925442664773,22068380834827200309087889349024070,2337458092001164351764633491783,2608795796580855800945373091450316445001006141417802920400527810126436249098983752,19310914114287817039656255841311049,2179001770810855548764287310154,2693894144876241131035811060043,11419348269841531728031736559176924971291384155,142907263503649847917448714821995075932,2337458092001164351764633491805,28558900509164714169729311495428446,1785982645777191018173991214962906868455775,51427804772026561709596711785996393045120650801373940707793248,1897351107350941230415390102275363453893455760994091271738642375973603265718720865,85079760468888440050887039119496976738,85077082745109147462242305299882318179,15543100271418910559562875717839777414295189594063595698083006701303726498299885066596,266532281208899125049676657594164779365,696973396706290345185493549126352236222822,15543100271418910559562875717839777414295189615841667181023068362959701373933050599783,1897351107350941230415390102275363453893444871958349781895935216141622534051141992,79660314519607288574416380706321484078056251070825,696962760934984949641799184121331427187050,2535530924108971113906584164715,6964375188060473978270151411679616856182813879909103737200,25962752021863400039013544836503921,19311141885591461835437893074950514,12489930943643326132671102526129054540544285045,2535569614458610311150005393782,27451998140660752587127,20771366472186161252558691468515704,25962752060549764262560811954510201,2535581705044936054729453869434,2535569614458574141604222998907,18012938925194554404259429281077630,59620975852096194779519,2159189894479011140004385397121,20771049489395972426120937356401030,79661474191042002843997105815915717604730947246479,2703794041512820998641948236177,2535567196311643032720763525522,1101574716629285558291918743439766298628246436045953428,144901105497323594948805149569607014806,9902707010299589232201730415498668104133384604,59767973253762607421853,1393944136741282682736682466079160144533920,269623075545000609733155233,287752387290172994941819299,29856974740725743896811370441906597,19148753873870229262128183764195752,60212208516744200100266,2297893584083135650010886314411,30992789678529794556525481970997676,59769198393410351569326,59768765887296219421103,284130332594069354269055411,3793203037191682791815397775798,59621912706385494448567,59621912717379269794233,2357267557714186926699153136058,5709518951538481341728348391263610286345820603,1897351107350941230415390102284344381767080925759493824240673568706548179496016317,231610242596550443165941174594160577867844845493866521758515840619186372778481,940938409874938997440348559859,1393944136903967890732203984196483569588724,25962752096817538760927692232366581,170160332323304808292272996518011476470,1285031175797399716763445820618158008441340,20771614065016438365984082518546943]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 289763261796802453022548484700852427596717334486893868860563506108061307579265919787057446926390458486308575181851777403503858951436315542836373463635120179515251165641168617149319917011821969263266703743016444157254955949018816443079392657702655239236931032912445000876071643230912039573482891592845897854240728758615494817004131206013276590353600571934952272860632774654446476871486306748687993745681018278371650871740703632570292503038153409683414026936090617221819144073486502366411884742611790210731775891194011024637648779256425797081739750016784644655909868998774634662015459752960366987161467661552834332927478163944800397828960730018375979940319350041060207342302746961044721190338765872729613020490504941173598405216588299411010147425591598282901661487622181876496303994881045257390003977535346584748229101500647399482650102622783383589555163053896129930202225282799408691089424869917865435141586004705181043737052691192522176417890000434596776969233893977927449482043058008081114303339498441825113189466839448318379231047822548504840787511565468553745786881908588877020676571486932694575909235243835441541759629393711401854165708266058743507759756186480697210730515181582828632190063210717235215586549239229349404411056844528626836145070473448316374329993120716617591192907821172814870389516623963915021799509906270500029669694639507924581238898418384192211324159011402298690299390463527383108820525860728630735204491988875514047891993062954763663582252952330671453377299251571090944809004111407476815103849523419302376881726939940030447288392469196975142699289000382263114967663586847668600938459478010466811142432674870447549633261229910360527331098281972797914845614016941817319171680258157275181446031568252533376764198031738472584903655941752397992421538036927054176202252097760814013085673621611975756582575293411770431561784061989101125517134394158563601335000986239407873530215822778210166398700990057752202163358171612202964843349271898000363659765178761375730709138638125495093714632476082633053717211797608086994512297815585606829215590016597313730952114018868938894209822383749862651968697112418170326072658563881104117052768313918126715853783174360513931035402614274702461462916436310715808109803537620631675813004134446336177099521686620404799801001986542863552622400144049469270214152981334686947219837322297695084421684513320258600699691485624210604967037089951745348110134122999690103285110392958895984641709898424518693404594641264894505931424246845740492551124060867945905005906971847024872837896929998641224586509308970711323474255845536310646995970448476839339577981934618743386078086842032836724616311803085634364153563361048184026075311892797762958586439299666431573529904609324165823778284548537742328254069775599124821707049728884699042517087401704217728721135210621540393609414572806874029699781048791826468310743942916745159988947299559096728781293117585831623854504135936375260339468649254010265273086649776949614498751587462432134089718037854397960253201642506246489090695894436782719542958828442379390553089262337986518530098919436519942849658857808413942549622053698763236405432260300426097714542382451675888887431870279298732986560342367979382880134889660372440504025686101047639732130961152)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [29856974723799011120437723091212803,1285060423194307459301410515946090453801481,22403298014585289290270460503160977755674147247794269608981171343498302026288185154072,2003779312559574779817875038258533947939378,126291670325893988119509943915623226030,20771485312007652241940702932769455,18823423154174188574672089817291448,231610242596550443165941195547709730725083831349870403864948282373666451004091,162184639701257199898485619834376952515,19148872702823491587216248075098873,3208575946865456958056973981799038145911011873863638346537618003729149,22403298014585289290270460503160977755674147285909218017613634194277105768554134543141,2297835554462481915968337746810,158197280420642339490379930179202194384,19148892559433029966503385352117201,231610242596550445376167639235013109146055659815795755920929200335491053689822,2535603465562097023521988746207,80937355804960870637299923793227980320372112301156888950182845787982314536462128885394664493647961085,6032614904598942982346865811831821698598241706248053922815]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13989291850618622055937745081896119943235900007335238987723848867833683716427692317430861206844426198157733301717336816427098256978024722937594681269933208243592748489368809838206943123158033403928984275920035698585061718561044790087626050598183138621768675415335870487999081428189406081936980661902209357603641756691308009047631877540856558696471919359117923494646275894154788839100935358929744686525565322672546223225871781114510326414923942683536664326522860376754099150627319251600738156040792531240131361700927426024815815933136708074135119358650854817932704144310302520783982670497984356508103347679201346945274103106949768010109403192541277256434475952283531506869708364279373412126418406081320827540998514870025141710371877512407316432962174827218001039879997059007351375607672240256992680820081569052820589745756387252155884761147263686979720300147590319691541285746939445936866927182487049408111970143197923032386045082974406640845841344022746423164872732324619949907000749200370396628889503804299397318765508991839250613322559286778088387181243225157402343640448499727503133364879022135747226357451621387289982401934629011081554055889268019359649523394714853949124982483546289088293065243260995132403880011349741866401589746255197979503665409389747053218641003412324235985817556250862110547806977518191293084492975982961125976697516158690802063027149173494532144660671495059196979061908210497366790353212053591369612829966623547830006850364987495493175461996306056387135634373376603516584347369587205768995292580132879121445766102907789180667623140699766452319246687181264887821494426013617157596745612069961247241303725206903174014204533700684018394485261014073726208857199387368586052747957171452676863924732140652806972412857382184064595997346180332807305694609979815735211077971839110665277189002020513161577995887020441562970122679298093965604842694498418772119229826789465461567410349884491572423115386972299326223619440516751955036496700005583725187870291055842883730247256574929421813160055503622062788242231219121046550136086095206220185757126235494740381426493576618465978654110493161170584285720519520615676085516138661191015601534367854390911326983271857764241001230910779809925745089908194734942684533156497493499081135959439217359174790514267709527957931346564809664347804255549709023505218575409306864445355567769743855627660465413430870312456091089026273511215233831491642541439189312925209847976791926622060631664523967835552673913044132786072692951086419031191153789568464042267540253056468687543610235456617784158679035792764721606647834823436463885725612140193282205151766836522057858557277297142465312899100396647020200677548660471400049629504433352920530040103579362428189387968598238467145099597874966197730910041787460818904879483589692123975655883362412956252260087993529465546045165212483048891184351682081404867349711417129363061230462)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [156867971245684482625929117592502803537,1228110272006355867161353657426,2208752234864608864964149386337,6277853106542474532018895573975537980896864784502731086962,231610242596550443165941174594160577867844845493886342097623570369685033360669,2535603466742940982159049760044,231610242596550443165941174594891507130594144522742799627956771076389548629300,231610242596550443165941174594160577867844845493866521754088586006101991660897,19392321039183883569389671940365667,2337458092000623915410228387174,268530017900649823865420025861409381737,86985428403147365691411020598662190646501935958095631437307246,19148872751182296015841627699682702,156867727836962198620291811660679880079,1043079802253014781102480860389422016749190691091070459324788558877878092548161062575352356351]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 107837764502843726969412698249723552447154309633725647921691395163861258132308530058750276651279902388149485114238259583068538283632346527166510136591599358977676108054301780856819639055953300254306045320329970065983770260853202959799120420401096367912042231445252421912003205031297975074758068019049943028129180306179126716901262080524391398544611250869482829055717040454576505781875585081915359780668841851637748342288661957896180262503824271140714574208049389723210839518226630593573612887536939095546555427212740203730013845669350535755851337968382953568611352238546369492690367217423176981900407501130528790963455147534206829683034299086676742272856180882550067410629976349065136726036927107872046953135203449459770033164642121894344641094203459891678069725810849574161917182616999696950594895251558707569311786933543409420566822511586357650107599150944358342460759917093134829579732829972314509903433181806149943291588632812895188966953368541789636005994736457064615864332326477840899161486268530252555035607453319744290910638396232714252714242808747442411421048375128230815361118215476202229817257333043278354054244063364905869430938893340013885904266236174974892046263974051554967117263517248176241967293804304515112563236420933594578470945127503526632008716100500706043047140645280163567634312623226454219488002731896894916711265466120650500530522980047464224223527704454412613991940335937466212880327645971653263756389198968438932661351339393886771779117223501863349288398462137623786419586796022285077819876491550739100550844475434824152790932596276532621009029258221899342036916545741732031718620175395789459859610544735620309731030652757440851089315448849835984187290828744686881322656025906185109639209369979403979191337641302495080917067587316382485183763081178149617564956420621660569460556627571641250161353833895699726961606918578493479100803175854046766240577569394072885512662729940118266360998055269987412859984815742448671477975594712897364050442617233372743152528960569947538701991034058057016510285155830058611860887992759578306129626875442229389568466479494551564727303406505124065321956151347081704147606121701338622407416719221369069242958813022264336583375353098372053966592565873633699619368655898608066267202223451841883647992303015461445029303317830991282462105217816592373123727802055167937224002250252302736190263136388718223973081574008465403571179796862891275988684112893300182923342787110281977452860231926718751590473873765843457066154105741965852717380941917781982404189994746452560326537889937441555623999022711969825596753914582018260939088093260856488187253249089546182030123033410455881615209209372965079181269014944452990774608623447051067964190287958544606599228704263283621124956050337823923178606306323696714379099523293622379386872612237111101312653420153444)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28272734691961724019279928539326242415508403990950503143809641843495050775,59179190859610240556569,22068054025910383940426286556749338,19148456700549443491572253996228123,1584655139273730809241371418141,489626615592457161813401118,269190737200471374646961355993326689826,154205863885540280115320597547844116006,2357255462404665859772507233831,158861569315635957263347276583548493354,1247919730486561180818625994284,60358917672639419686447,59768837944891062558258,18823918384599829795783226015620708,19148456699344945394951671276641911,28272734691961724019279928539326242415508403990950498421407099389162823329,170161549366933155790834472625229995683,696982703330798950306177678200551836229284,28272734691961724019279928539326242415508403990950500044756637460290379498,51427804813941700593713772484216722185778910770941547063844601,28272856018306557303702961600205490868222149211437130931311385072137707411,28272734691961724019279928539326242415508403990950498421407099389162659765,231610242596550443165941174594160577867844845493866483068166958196021247942615,231610242596550443165941174594160577867844845493866483068166958196020711006174,1897351107350941230415390102275363453893384974285754229294423721541803864056012793,47820866130201888996823086827515175053906182371352640579365618682821812223]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 459645358748326716543946887503055523583363587068484812567563646347017737275009059023361919890428659349322779928799820776218977473551270528739918818556276891765243240306081517767610784459589350743567936726805928397642147589875868138229295050204735395477670110061946971160972348958196478902228170655201981050115583321429727047011903908278846575548592436717712159537202526845778226346324108844120826954935449039658726146847724763369431092683454872219227113938718968630523018052585300544008511720554921535250635136583059519320379554374822235837369871470466912240214497562317231323659328975264370684368884871842145022707899503623487532552666702822059169177568166200216746232383579064705724081094609114138300503867524921848644802488217303405491926606572312567748697619260992058041747239604324646627050571111658923429380585605758326697518692473175702423748946065139820792772178266167301043377670811900997329135261535624456203131225521977453902691547402778748529420218753983947669719612247675946277041932251336889934811259828411958612576067097686938385125569469560412739019421302282430706569069087872557084347878075545801534582986998100226711381663682992100011745021158386562636843801585167746822419294687387882646648134093956708228197711393933035019931977038242072726573992182233600692096931120637871968444256746604576407225252118991217800402429181443635081558424865985550287326565342379288349467585457012275168254210305015015318878280300158919562746408090497015951669648923691464642311242164393776508915211209948245635629728790197406180410091658310025068494773305160308473722745450357465626041473815348249125415827369733287528036971687639858903136663540324487533187232266314274692661920320273549859090138879008920990036687430850104526933594010113928624280576207500343765563835676205589527321247376782665525265696816499887215900002498200033058018648509453687324515311188396532804930258482257650417325598422365377105056448308545065398491719335712963204628695208307344152579707878180458023741023548667435883943440294951791369325554407731386083346421105971035868330535606442955550271477922791404686504596200210051775669974374952494944590907216385972828431504229705586466213704931045613271771392591513890302448251832044753855543291792449542338618715901155024876919251975846371487302557773848741024965229285020729111149434800697305356635905979657550904416676972736595991589148469761629742708854653390725768318228997818404439431507483436620562065119437582620579935030604541348914083643552714148610829025285731276579006591091772124601748501242640328925226518284525461347605306949403093346982355039199412946071990077248252957418183440671439645484763750078109640336931525583268729721488920836074928833840753330863898006682855906899354179052817681056500917088181890043410607197159645175625618392560256751778679971353322370246804810427348962957613683145809550813400155167034498165011665)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3451261559077358889072256901773222951111865721551574514331921312161860,1197918894166381925902983607718794446512198,93545918304113605664857596685232567987183932710983,14604919593947878272028596987764809,2139382853850210652909822812235,2297839175630509098455463108685,156867727846865718932683342016377266259,2178003884341876457071997795710076939673704,170161549297591588630423411935105785961,170159196399425862488823578933936267370,1393954771863897692098695390538689092034672,20365738087149918550626082799657074,15543100271418910559562875717839777414294609709348235574023451347584157770239441838195,20771485312007652241940702932246646,1263222531421747262384181696303025456160897,59179443065590373294211,170156437417171700666830008185029959813,24015403003334267585516487288529031,9902717899333058656380080407982212407618183319,766334009378279754423194347506064202067651713257382089,1897351107350941230415390102275363453893384974284699811392502238284731263666921909,6277808204826867748234808094769677943338238929776417907133,28272734691961724019279928539326242415507998184282757546356135380852154814,21431963568472424754810729549749218302352943828268198550152304740836263206871378993616,2179035620732868011873547526610,127329077423463715303939077881146156445171113211550301756714102812871725617737872446104047,64481527915024235675257352042060564742164906923639747926827519]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14815528625131297433410101914386957305846842749896299144461480943154386154351626231982510891849784148417537827680655261546138461980811156130191574075104203116260414194313429330295607993018905771794324150985624795211323361825708482650108299601039745665610669494674015079180837264306983750601827875313876705595798158531080074478039719756362655875531305729627920759111671312346510151796719570565533300991788126377778622155633468818476689051277127682351767469838998792887470359816894900600507978016380045874263194229280227042357234223970776036168124166024757381413614245631082167591591354139277167831428177989477592801637767159901739070719774378922612937790138022851158028416284512357156040932402037631568267525166651131915861918414567123206333725220653043797307290052732454179321392185886322775492473850207936949514271791660969117698521002276672230047602722079368918775703037796850090278550811308691757998001937778118175326953268039650790014819696446724455740906651857595870839244151591170530721998357257753908826400536454597883226570565839270488140713179862518390384912566950737190587296233587632342246544254315291679799398076786300070539676432414140808131893988128341009881516943741633456286161880684930776438777861308502012280185158821200561526427294875738678440638767115545154179456637720933476237931589970342761651531404308541557312848780254582482903096917295246079765369113685758492005975945049107698364765299766054839242353345907340570246372362431762873394984040524796230609764596799611499746180538380487622313809730571483701106900860885876854796035096786865612934879676550962860398891050542421723815693744534479911981640687368553306372314194100839840376010044604399878280337842296968952595879617357747039449720963565758085944523798207031456297930824202639300730998730844776087422642223680720154195525830651920291465976524924085451769580879518403992080656481334670189707024343151831045087577304053391226144654092059323220880788639269448521054788898795329859993508751151023550849956125338866787985665550306856817774862927162470816717150618568363985669288661799464532965946275887502500564591540540565155487349662526980994440101064571416992324822464846228447370991148323824360651109344194426130983053754984909523586416519030473201796743572685037305548069542413495353596104641710319930337950829318566426761936948964994018317289029115428251523697288693407652551039031718075647833030272916234163849565535515308277301551348982868454593379124210729828383439255283451239050853416954087651718750096874280281382075873834106561726564240522929248751265754951627786663294152488066885223083942521674954524800988938529189647631510058092016975112832860665074387528132358366733239124875284096132032970965783799732443920082812754241399256534447297642756402682185937809602374878538088171515920371949349116885907252305363038617929227896537240459903943128910846891877738856112493429248388245394558637450073917)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [170161549426337339433366350341510472266,170161549297591588629378572422432432715,1228168307530111890356369236556,69999900590544460834953349052917723766798022191042827126283767377215349452022293455316249737938870982,17850382533080668709365656979251947,1584726472981538507796528243437,1187029858181503148604174435494069671830329,2535569614458610311150005396282,2297839175187787240686433870651,1285060423194693734070072814740188070421313,156867727440812914121608343705951150925,1782785992735816100224709894991,421296577035810411263703235079739129774391624097269140874685522893,19148456746493051891543448723792846,18986633224572425998730596078330835,1792749972329208997640015717332,14273173909762199323939141288564241091968115669,421296577035810411263703235079739129774391624392471089249566794724,1897351107350941230415390102284344381767080925759493824240676077463742203457741800,696973397761173744000165927876527693767659,127329077423463715303939077881146156445171113211550303750799723094813339212000243909338104,679660474975936951258362466161799209692079086402830033363854205951]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 671193669952118316275530888576627379631132002384442843669679719355376993413711326564688415165068270810433431534241600873183290438456021034096463957042943366798825601644531439261930120195104002645928182317700308862737912604300239034559100740928171087597048206682936315366608626277343931574101849830104331300895027419066689467909193908545437502625204626356251569795509606731146064075527046714604292676326338231146538377971811865990392676326753816696434103057277263943621324846485079291425000737264234533388593598944568525846911503582781133057558568875619187379494134493321008063619645617629696004755202379452710440816807970065572694668452351096521545774392514263859008602762872468314639710745605606375940924151804356174368958304437132054284587774488414030022275254319205390002812814257104790834231159818807956633909724320492330318496810671346593345529036796581594643095358650774376683057914255715549629761689453978515945216514261095090533700859158551097036936383531320990201800565326613096087878199635086574609892609522943769774210591584685885345067208515532299012624125615724431478551576457642632680062573409811984237670897382060279981981498231045462947530508949417833888846579043883515002724139062946633599390133928765150765692781381281968521209788577809873373503939097933866751169408991481619466757502832934291845788725275055067190901279671945595332806592560708087478988974384063984848652510042205381102070704007381457940356036978129495336689622011790171411611769727100725904381050130043681590845865745863596982481533204765546390581812889247997179617162363799414148422320122399786688878752883660094644380223519803659961057459471269024446910552116601364465162575096423779479856805410839830715271189068089769717052579743577983801041938278721843711259474999212115874650545971994477589287891475785816842574029806391673082103255171102237845830036117687951740778088621957544680973653611317623874896126750437907847600643302647162504250184864455073811286987515628115636486163306893406608693165308881869988618399732641306346091433596796139565066615164185119859381348620414164957301075865016078987551773953078404365022650056347750546034262533468962912885996044976845901364427935252216657207923987755690296555265563244849730803642197322427840760466755322577552931064956908908640976488722396179687261096813065028621843843056883503906297173321197090972988793302890754653014717297616037109176557283038978934985302967750800655045200745589233155168826249773308794195983245418783395973525149898159539046723056208427583652424548551916406547364002928387644350822354594739062081437600915672417140688751226569288628022432256757856557222786860810525542068921355294014840012386021296638545299270231037865312049594783307992420016930758725075771998312542581330163354667346870824837198158209867456399200797956912130789963392704204635318273058199433967377603578591145298358714917628767038479336754209375594199102083896445487017321723993040235420501)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [144901105725115440444088661122376017031,154205296017713260287461359781659223193,156867727440763347129446039427648267422,18823720296050358060243661689398436,696973394758951226550340605623593018467495,28272734691961724019279928539326242415508322861292741001611569534167721132,1897351107350941230420412568313364535995761470594463088338323387043339827218523320,1034583358044331439259095924807168682632385,231610242596550443568362339443649049161348305850858170321308634257538712904904,1203383350213417173113876480505387862992073,11419244821343368600690941681681759989612356812,1187047138469957002650700736120659651601620,7872030919707398011208704509058253592555044650211959664008385655357114956415702183081145396116721934169941206,27098557110553816461373318460024024,300364004193980843603906522294823587236834532022922175160237744474025953207513,300364004193980843603906522294823587236834532022922175159352300758487894729946,300364004193980843603906522294823587236834530724729111028319079431698448262363,421296577035810411263703235079739129774412180411337393422304486620,421296577035810411263703235079739129774412179525893677884246009053,3451261559077358889072256901773222951111865721550394517190756518536414,421296577035810411263703235079739129774391624834652510661506540767,421296577035810411263703235079739129774391624835246990214124479712,3451261559077358889072256901773222951111816148332774280691693528458465,3451261559077358889072256901773222951111964756753242127649975057720546,3451261559077358889072256901773222951111964756752651309417657771861219,3451261559077358889072256901773222951111816148332774280691693528655076,3451261559077358889072256901773222951111816188231901408794490605774053,3451261559077358889072256901773222951111816202739602062402357988107494,3451261559077358889072256901773222951111816195485161592912653824500967,3451261559077358889072256901773222951111816148332774280718082881529064,28272734691961724534282250312347528512391146880157348264610214435393316073,28272734691961724534282250312347528512391146830624029771609904560537642218,28272734691961724534282250312347528512391146880157347378680105735773791467,2727435649721465015459547745446912429347451513377108475650802416292745744698713325,231610242596550443165941213510295961196032779608275706381138697709551775950062,28272734691962126489472672945496461195187936003670645793983175444413195503,16514582935026048044045841598102186069914351489686903636904738336944326880517259699440,28272734691962327356800051278805671681770188547090369482400176815364547826,28272734691961724019279933289697223698766147908641440495327600540717196531,36665527855710552197742495397317332426371402765504723851486587960082965748,1897351107350968239738444010164628064950794333691797834427420376536910923037189365,573439732583977660587924714630578311172425957481555500445680200295816367829458497389229598052880740525302,332930529291976023566785861828517061320566714642226114890251495338399851554040,127329077423463715303939077880543456577901442828205514656079600476237590357657548900017401,1897351107350941230415390421073349897084581766157865415437306878716572554903463162,2535569614163282261979114513664,19148486465529906833361534318814481,1897352917044236098673373941052019484580094910975787537031770311559970242303665446,158861893972859456402429559615387542836,2535494642756101873691762894134,1897351107351089559492821610649655215983693325120329237555523538678602200557069631,2460581922357091070803202230639194826644148486332995522338388899247346656538404160,69999900590544460834953349052807295825249373342083371609422176720039448540483656303493124423883695434,300364004193980843603906522294823587236834531941792536745631062778236948063563,5446330523341465048934000750813045135204477585532869108813403192763725,1301396638833109500827204785276906957448529,15543100271418910559562875717839777414295100352967852923559180704182275108547139609939,17688360950410404732143796786832724,18012562555138897019431986244887902,17000250158082480311775707074808065796574953226680503887904585327211696341935861278047,17000250158082480311775707074808065796574953226680503887904585328539861915242412418402,18012661590350009419754573004547429,1187046473855741189214484081234118221505895,1034583355853385515835243902209332844701034,1187029856234074882567057119792423817192812,201432425328898616120973856341060542426754655424415512469539853980378270676697421422568814,2357267556680610651663156782447,2535528497107026248148454745456,15543100271418910559562875717839777414294609709342917282677987802607283722558693057907,1112348972156052866817875284949401622090546914055303386776680818728053612421494103555252299138,127329077423463715304262649900311101497379182350391160922581004964809065894857512615191954,10527214986814500991542271543240902627499648406,1285060423195169176804392413817361606649239,10527214986811418005842051790524375383350912410,28272734691961724019354769115349111036457102268468036401040768416271082924,1897351107350941230415390102284344381767080920442175994798635615570786706608498141,332930529291976023566785861828517061320566715372541427938258114125104405226974,24346796922599627287544566129662320511725303456477839200192933588968853894905694463457,268530017900649823865347968267371587044,24528922131245789387943265683427025409223029097638977929347398319235329737955723912677,1646052397955688221420208055312658700286031633195867860193577800357104864424962040283110745578,1650134428294337463263017831145967963559974137236811878150470483807258794711706889392828589549,11419266592768549916612976165557217615032493553,14152026461948185348733836678658232160865008007526879993461677560824831940260630611725386886587903]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 147162236441594929694443891571158400579192451884597676960770956493052418835616101225467509497106670666007417769708566993370750809062933511741858209403546757617980033620691661635674245723538185290217533307662205350402799404037823146763262598752876154127723200936310890763176039589767741560419097450708616266347975145016416849854443812837094995025733641811684506947162716205416645445792314141753552848187667148346741234905073448415822319503990257210805019234643953246837867624476093370719363830852074821996030535989589929591612531187650223937977047799716699073551980662320406028324978609269576832121763079662232370642656820457152955061676597127659128405439419813541232993718826122540317861711188311488270335800127024772755181594181369191774847653057801219101303426128693677421952342883105841925966086100028529194922841383071236057273213345741184468109399331800338417212232010915523807887282798261556792747331066264785015422995067602163781791717081801116338364781036490626857884862863668561605514883158685309689523684580626500017826391764302835197674499911016356274996483656135667171029606496754592981367483652521282766690437354074717416484036291787233809858557688081670781739557942026628163328468848486949102831562665610449312852256737940975780359046775335301314448690759154680634058534719215607386951209638359204208090385077765171060035466621613431530672922513395651673920421868520645057189659663346491922258126951096118947653404414830144277000092615689871716422374233199861802225842002608988917204621694193537222832837872840986846860768390575622572827432525022578020887566435198801873187445651130129148412884250513217626182454096525694032696304256291242555470417331704194142879500738365793040066859588007453711156693211275766854150259341325553379282624007459247319043792320740028303698215905426531637452421113764142731145812047940201314851825808673852247195955215042385020371492377754739753845780736640273041408711661456639344705567185891950457555863062721783482352903802667065783543092815375566502604644078933295862442070185058146158190942548149763317564198461852085123697982329902525392130079120385446416590625937446026297814148631251581705162464767004498356192661699226049650217131948887226163956152231950808281352686134117176059102713549143061253842456380610891558155011004906496481322341009549517040977716202910932550239871192568972934163235116629975768159774189016131235294116862422137990032050901842600234391005064004023275436141858487482418979099156382835115095521154288317822550971000478477565874537221391474949710053923828966526651528999546667389436230395055554035268126803764059856703119170406127707504243280466116669807161516341200674349599381468477572207119712818527158798822736651476356957471178317372680944833154847792873462215328830208196497886555979434182668555033260967698656778441192573333557742859360025881713372679604130651317273194884364576398952990518772526639405564150695239606694776086690658060299933678794439187708950448493067201650641711919922696206380957190729846437665272655117174022715115418138167482145513835268167227542604092985681546169071166234419024965182413577814956342890734474428436766348707362333683533031906996382697408012)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [156864157726817945433597592779833157207,1897351107350941230415390102284344381767080929082969511431987162842055328373089953,79661474180135683244002664169084091028810121357014,1499385807659605223208879965747182869990458641008101941588868980695250532519327598706433140575,766339490544735660645864263118185807366957663360165728,12282968536347485988527144679400922070961837187138371105496014690423469158360630080998275942360944,93546632004184540334842781789227486828970587727844,3451261559077358889072256901773222951111816179765140990807398932686822,25962752021863695096846729762875367,124962442171621311898807423658462291946,2535528502124540636197452916715,22068054008985422627951064696432621,1187029856234045179263211467618911785854961,3451261559077358889072256901773222951111816179765140990829392655067128,4278475532591515821982742489081,2535586539419994905539629557754,9345986361956234625233989833417787913383118453929273152724168869704748556836659287159091235006460,652586797554259765069113169196436085087014041722562559]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 20800420891428934302056334782330767756225458765188156628667200507326776546523467250968626936942029053298602924024256016561060089170715052174070094238299761416478065209912059091972822768999530945277959444613141642075106643060281518499011340523089277318269021049129334080245198391753387114523897347791189772557374496829777279314905291851280403493626459290060966802323772729455946617783002058562199648464070754494529319758035446181796864963781773062155511802549668806337016111255589360558147713717587477563811031223233310367801358701646844286518734441438817716693150123639973752866861015425789120934818481522089595034837778634516852354321193465390042121805817705365328479583489516988986642444402421305054020513900090484841913344521685840873450798579390334335934096692386418909850174136291240679129873164696747007730255766519659312656066319163637840722385111505746515331569523766331082395542066513415422446822633690748566508275357773298158853662747437904277855888385276695575650562697806472955469825908676203525976241907910448188373659515546751252821882973308062471721586550167613983070280012853471260328537416854005067654600983452486885168971059940140274966892341011791797645210311609214762685038442805977752176891442870680052122241525949056271320598991684319197515870707898964890926303171490011876349217515512367420019667918471641250433824782441791987417446837349868034508698735828234625445402633934309816772389980418400178591712118747787875986774654654027447816541535157641563583275421351811100863788666802141518734858942468060872310690985126753879961975275177004050338630418845703359894254889223456783265466447211868591513073703477485801608329641433300612800757325265513000894478586545279367925284005645283943845127082554521350066646408546074326185705919993593180553029081589971583151806782504234869881830748206955272225577758638057986025421232802362469558580068764011782372875594099891490066980404835365323654232759167113545527448089575629900423545426825593174803958349450247868028283226711827573348059054212746967437764640885160941946082277276064960033502267018811086083504570543742074442577202287731613695434248104151101943341656724827680695147740083325204799897636181781425546500341373090046055299693565869089593392749255983985045344773310625623073934131716355917616293862853632611902597538168269492905383323920596299727181776582782647341513614985811361218512409495859544962337092736367610700468645558243654677031636524215976974069539672615405184344542920816195557133109199457687295996813515698781326773585680826606088288972441652198799745432533953684240638852725984847897693468664081578862312499300925137786391989479697544470393859292058341387237933895063144196411739602383794350785961042564876738344291139782611819046533609438041619353446290807198495573657402685844622635785699435114187483242810752730173061618524735816677907666282152312865855108887508442504606650236420669128607583280158098644)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9724148596891779706975147540482822558555318346,421296577035810411263703235079739129774391623506486937354418825292,20771663599556549680883548944345165,2460581922357091070803202230639194826644148475696980927061591470119684684053325902,1143432118660368328067096513048075600965183641201027153,2460581922357091070803202230639194826644148486332995522338388899247346656538404946,231610242596550443165941174594160577867847503949432199106776068317649320552548,20771485314425504926009472880486525,421296577035810411263703235079739129774396462161244447664645908796,421296577035810411263703235079739129774391619669528110438145370452,1897351107350941230415390102275363453893357743053092266440394603821002472233904552,421296577035810411263703235079739129774391619669528132429720103375,3451261559077358889072256901773222951111816187018695908495177202313699,28272734691961724019279935847012856814336318993978464561405177315910396391,69999900590544462049328935068253013746645314792562154461762055591374019705203767317358444213288086015]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 18016432948773568716138903636562553275671010870347133159527731721862457706803988464193562531020069393577593106584774297666086807457364836192922369638038762938524361876269636611823772707598874669077909843550325348836431303284635665592307076905189075046118192980566006744426233649927602095300092781646964713530705275832591000312799654803449979737895941942771239008182520487189857190153831797842134468490932185638899945578582410342741253911150208097046810927710745523488698348446197964134639701002548219909958650895827123146233301045198520609371112195368667874745113183581529897926180426882333980377327942844985310669698715207457404864583132103827333840343616449111975968827649652428893577289111649603455253885291759924304545721848751279285193060292788088255322304137619691545172498894374500403264899455269644182437666335821134605166719001535279278007729822891774192804367210983316264728653596114358789444681151713649912448241877406054731789377530090463395097315873084925160154690551572487116792343078098477437713222465597210488120121133264842902631407673233278406530001786466194178602734091837276617450832386634677590520199793057036362499974979074652125609353581394915024248654237027326631627477759203217079216214122881827828433719659587442553721395232408532127190542296194274253865224673831808446026994127291353300172279389425613702510223229044171174743670282628477938127811730617016739176451363485893166120092532278882727901086269015547699039850849830816320139477444728594133108781898558314495719420219119157495423043224388864154819842424818361139230827690713732412385416148005625641409590507373990834770073283291766292534595181383550360348713849226463385085841958444473643882767207096200949786671868704635249270149850022522701437155784496478387652117534770758143335344192136447305557359170428249082402867825993591316928410861325133604335745747775733627770593012581194303157577032857770302843571927256384511014397117563721409952602825689413998831075581997092777771940136768472742185245764288035523511005237113673306400360182389755619126683038670778855304787375161928935355375161119123624296729159099644019331721464535128281755572743507635852765133770933616454658150017281408680487767659249566315659950465429019467418441054560427330395858121983433157293903049366573150771032147832325850255231727328008352492201275941783533969043086183316648221580891581204924669653040790387820266997619100575449674820947383699616357138240947685607049448211374022120046962662102032440042967861547536031110103365471122575694495729782090810572279497311359519118358883932490099920422326546930155910057015179665682434999371465767151382726386360555935993793935152711727672136071409662193951761920858247657177550378383021777136536874424047385045473274332063730249379622971125586687625471462417786165434060881597630973877269553653152986932773591037248938824544530010255318447053963028111301)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15543115096426603164987665465977701548421480033001428714155268392385510922796644903515,51427804813941700593806351885219703986959308342500322068867681,421296577035810411263703305861130229909065546654611934839336479331,421296577035810411263703316750165971379096377483175837810027342436,3451261559077358889072257437056447248100278271973060116602134375377513,51427804813941700593713773813444717990038039510440443168696938,51427804813941700593713773813444717990038039834704018144176810,51427804813941700593713773813688146527828697306670127624694617,28272734696901050568508676099841666348325168505954708053641604315569138542,51427804813941700593713773813444717990038630634917535115324304,51427804813941700593713773813444717990038039510440445853248440,3451261559077358889072256901773222951111816171302660253504997931396078,421296577035810411263703235079739129774391622473523316824017415151,28272734691961724019279928539326242415507998223896841607429438775564741620,127329077423463715303939077880543456577901442738980750474941487601858795662213585468009471]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 73601085638365199653882635535141979257205813775369272649780607547370163045998179187000299794088320077945007416397265922546242938575938934570070788384066722307970544808094026665593959569966587961927481436718414248509451191155069529205371708884969109505753212662239043875479491982174305000148798514950693841532131679531228135870724150890314051317328769237283765396775608102438611322838899048572238611073451198992309069645510032621715026104672152890892874083754933918995612860721159283236812666274798091044898799531401817620287968274399037459633344257396050270460340585944170414348477974455086408352146734551142737335190384061078686872290583643809639310919823785621058473025696956193463342279956930112397988079549994297326389387177355283612730297139126325697934339630485943945407459184453579476716893653201664792447284033959125911358747418900976241761173532999085841117419840485931701721193191796531213960147937672420446006362161321152680545421146952987327383702560708154445597071983626896037227322323858922664043526756773487063611251466531340996820032073863196650181368095932748919901722014018125596247753791401129306593990426830665986007116934114407144911180396580602385658775615403558173010593228698099226796340550125494614169367107054131109440450872300443905947019300355586620637441537798349320219651966563091820223962387483257225582509167042751519629135068095576660967238141363046555792223828810033715195455513685124477315360337317848796330482779571564147947126389731373426560791616364852631962600512034732292794845253159126919123364815768841694554773158622951679309091014927711443694277820273881220281863843453835762480892107507766337958764605746259959540320175911614973040527795110004882909002111296502843936847669550965545629175433607095890420007678475826693103995792070707052430937828267285190670732753724248405342694462900486596770528862726014309311686896061718753450597204023277271402668701637553969727443455960162694516823076069926555366513293818929546550737098133281710516770791785249193074788075884606274319067410834961784294829507049255024393907356126572922553256116769412761891200250254801857249664168546820152984775145407144367287862733053653667778190624092836753443667022216439832688092209351917785817164748992044618033043139141295848521023949871507480705712693492731929787788251301657222313149153614888888559305270111813318580733978365012909589652507122901265544445795163013026886946024687557426606996919200702610764512150994948321901425053669520485604529323285189168234023831595519951757066214953345715241731692637622097638098003008081868485290015940672504377444971923440496014112739345377595234333010036466933551834602568269005219188966625126172316123996191819010809637463690539755543696759493893995091363599886746415187621896762203567768621668542645475914606862561538541892973521265096472962931916204513470499478649363801221371077288661426893581955995292745716770398703825148741071151885082069898421777779921141426690279535626371557036953555905922454395240523972777833770195106388)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6277808204826867748256075904961513426518315369926811921437]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 30 s14 11264 (Replay.Compact.unpack 30 11264 1192644179875143716949255227234534679170745458335628502910809591687823514469967753701487177749416759895877744879917669281557263085701617084378113214601934103424978)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert000356.Roots f) : Sat f 115792206567425340030221919006252407858870887448370786164469036448287905808384 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11293
  rw [show get s15 11293 = 115792206567425340030221919006252407858870887448370786164469036448287905808384 by decide +kernel] at h
  exact h
end Packed000356
open Q7.Orbit000356
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed000356.last (assign z) (Cert000356.linkRoots (h.model cut))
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
  have bit8 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have bit12 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792206567425340030221919006252407858870887448370786164469036448287905808384 : Nat).testBit i → i=30 ∨ i=44 ∨ i=46 ∨ i=92 ∨ i=113 ∨ i=120 ∨ i=124 ∨ i=128 ∨ i=160 ∨ i=188 ∨ i=218 ∨ i=232 ∨ i=236 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792206567425340030221919006252407858870887448370786164469036448287905808384 : Nat) < 2^k := lt_of_lt_of_le (show (115792206567425340030221919006252407858870887448370786164469036448287905808384 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792206567425340030221919006252407858870887448370786164469036448287905808384 : Nat).testBit i.val → i.val=30 ∨ i.val=44 ∨ i.val=46 ∨ i.val=92 ∨ i.val=113 ∨ i.val=120 ∨ i.val=124 ∨ i.val=128 ∨ i.val=160 ∨ i.val=188 ∨ i.val=218 ∨ i.val=232 ∨ i.val=236 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
