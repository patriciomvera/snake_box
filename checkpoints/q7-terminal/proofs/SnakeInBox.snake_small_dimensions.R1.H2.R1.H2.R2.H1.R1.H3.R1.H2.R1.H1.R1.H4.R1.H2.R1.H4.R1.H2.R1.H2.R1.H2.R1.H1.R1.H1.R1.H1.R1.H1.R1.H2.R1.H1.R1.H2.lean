import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def a0 : List Nat := [2952957952,36243148802,37316890627,37316956164,28589718409222,46181904453639,151735020720136,46182978195465,81367350284298,151736094461963,151742536912908,310099059052557,327691245096974,362875617185807,433244361363472,327692318838801,362878838411282,433247582588947,32987764985876,85764323119125,156133067296790,85765933731863,156134677909528,156141120360473,314497105629210,332089291673627,367273663762460,437642407940125,332090902286366,437644018552863,32988838858784,59377117925409,94561490014242,59377654796323,94562026885156,164930771062821,164933992288294,164938287255591,314498179502120,340886458568745,376070830657578,446439574835243,340886995439660,376071367528493,376074588753966,446443332931631,446447627898928,14765690929,15839432754,15839498291,49129623605,50203365430,50203430967,134155721150521,125358553862202,125358553337915,257301023461436,116558165348413,257299948671038,406867894505535,406867893981248,538810364104769,398067505991746,538809289838659,538809289314372,138553767727173,125359090798662,125359090274375,261699070038088,420063108370505,406868431441994,543208410681420,543210021294157,543207873286222,543207872761935,138554304204880,138554303680593,270496773804114,270495699013715,420063644848212,420063644323925,552005039657046,24430415959,57720606810,195735889023069,257309614444638,195735887450207,186935499460704,257308538605665,486042396954722,477245229666403,538818955087972,477245228093541,486041322688614,538820028829799,486041321115752,468444840104041,538817879249002,208931102888043,261707661021292,208930565492845,261709271634030,261707123626095,490440443531376,477245766602865,490439906136179,543218612277364,543216464269429,543216462696566,208931639365751,270505364787320,208931637792889,270504290521210,200131249803387,270504288948348,62016098432,63089840257,63089905794,257313909936262,230924556079239,257314983678088,538822175789193,538822174740618,503629212717195,244119770468492,230925093015693,230925091967118,244119232549007,244119231500432,261711418593425,543222907768978,525628573192339,525628572143764,543220759236757,543220758188182,508027796164759,244120844341400,270509123408025,239722258862234,270509660278939,244120306421916,244120305373341,235315622416542,525629647065248,449738115878857364645482657,37193050081667495628962,452155967554119818597306531,37488234020042450866340,456992556348360264559431845,52243215087895449145513,280497946748621297888268458,49881743580895807770798,4161693304923361456,2337514924208424416737233342641,4053719109960241333,4485994296852648122,111946928316,3496053900972332122110742368446,4647736807289655489,303501183946948,333675923362456689726066885,31288920883830735376582,336094070185633119392731335,340930363831959589640016072,32174472685761461555401,353021097659576176104050890,33650104151658132017355,355439244482730615269167308,33945288085635040743629,33945288098829180276942,360275538129065881878466767,34535655966782997729488,5512533501747531987,409067186688214,391706724463775439332184279,33650680682787769553112,394124871286929878497300697,394124871286943072636834010,33945864616764678279387,33945864629958817812700,398961164933265145106600157,398961164933269543153111262,34536232497912905830623,34536232493514588754144,34536232497912635265249,6089064631386116323,479444521849061,6377330196205408486,514633189429479,107651109096,7295853388183507179,7278050121679507692,309520136673916904034275565,102283251951,111948501232,94768632049,18986633266889553294897129575420151,4594197247685005561,3152838635922002171,36749967913939387486460,2525698735436568861288082116861,22068380843292189857609920607949054,108816016638470804534857984,891420807270470208267959341314,4486080067619557636,222465965343991384744136965,2535609513438434760918873084167,2525698735879290719057111355656,4594091681683837193,227304030166014491901694218,25962752094399687247799223449456907,29856974723800044084053859204632845,2069164037672353656825278883439172069757203,2756521867099771156,17525586645792822491294567518408983,102284431641,309521760131525973593854236,4017696910280003871,309521907741522755330183456,99064254754,2612389085765177635,111950074148,110876397861,2535602257226591429380282224934,116242288935,170161874014249504594538507279076757803,99063206189,115170382126,94768238895,30830530399282434369966269044265264,4594197216543314226,114097164595,3496097430124626995241842905396,82418962742,110873776439,7007798955369697594,696973397598874853089400212353379520745787,309521317193497621741441340,4248764971648702732978275488061,116243075390,3496097423040248511840325210432,2703815797897569098311773720898,696951461847934145683128665702587133333827,114094018884,94766666053,696962762476675882245448349781580251926855,309521760131563365580149066,298636409267707789789958476,270832296512713954319896909,2703815797897605135904885707086,3621230587740950863,4341995668552257873,261154985952724064328225108,7223795794145579352,30830530399283614961586988066378074,27746785449999948222815,6953685382506090848,4341929675571073377,114632462690,696962762638974773158428143053705852227940,4594201648686043494,109799379303,35569628529988433580392,4341995668553306473,75975725418,2535592586410186189923180581227,435604634599296103630390143554670028919149,2535609512110035015813855416686,7097695004579205487,3297002176468226417,110335922546,4341964877123031411,108725637492,696973395326858697871029024285763966341497,2535586541190791994123202630012,598950139931196099836867516921279926243711,2337514924208424412321736495488,99062616453,696973397761173723443703835238857208959367,2466236504464184582819367489929,1263250449266665662953578849690532402434446,23466870864039798509967,2466236504464184582818021249424,2756521867371385233,268412230975930273119015314,104433029523,4233764126655451540,2060145019929821992367610532246,2003721497389057236782257601476487126749596,4209150892753006033583738458526,3496097430124663032834954891679,4845895190893957538,110874825123,891420808303109475073901334948,7870466350650305379332008483885478,400270552830375,309521759915366393673683370,7368016548224176556,1393950783287484247089670631166430627402165,17931759766760229898516205987336631,135935397294865507953166956285364412917731604206017,831958574084548691962072535491,65891129546532762988453691663775334569625080119715274372026824,128989874804273542436981939900046756260468633539022,2703815802620548149904168456655,696962762638974773155918845341955034190288,9170836486834725180029747534246387170085136972304245330390,1785982645046865806446095994108585336607193,1188492563824190901886307275228,1312287668741527517590002014844786460463585,25714074058439664095308806908845172627604616208236381873508846,119847773295306081816792803508038807212423460819442,30992789678530975436453546179891699,4486128445322891764,4341929691677397493,35569628158309206692344,22068054025914073577486797781570042,99385679887898596653519462602082930643578277466623]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 209175771168837984032104543367357790186499112921327153079650242443969870049138002760056670892152288911789906076385089359596187149283462391375024703200358373002717855053057294157885864933026669796772865909376787388326555996924471117415912196371200705270681950249145824590781308240365410741407484647503309195774104437900726200173118054544566709367644123872225254766445655795999691864608465536190398666000126361231727442971456299135639899577157733806215530469936001981731267934224481767114295935300044777206998331363984434958799551698671652001197992932362416623785171628528096209279120427561568932815244592165236554097279422909218950114804092126568387656151817302068336113078336324628846506661997552110389402558165018610392358073404915349214063134637091587988413995452920518726944282148102278536976569871318361969927254728681823203336893789737626621961927740842826054124977323285535725872940293186042507893586664769444036154920977194933463960601390725922739799519113392789050451595955071584306083849265739160952597516658446412376546754311744943405576942393999485463281585576901470585092652946516640272059571797215428977363443819960635098730847889486256681522869964983591625034064537679695314052588881798483118056793675280180962127386957164282473099157958910491914903005760763435894360802695973833199899846816911153480668710641165822558538708558909217442624327459580877004508185781972952224501358574249469752911814099483117464917845914186810956308233627178738740294855694328637454000692559130696799634529929657219854392642129108728850210222307060263197656822847187708130609011289805176993711122804903695284803748032127469687427676772782713653304832805953648024759997192585424804214292588764505295020825172914355739642507627924409129751392251919251454957067823397471222311710381687480259788523528300070794643890726435640220385798261899183774752378466093658962784352780222718033886171798897916139356606025164921256986155127744297590419114432470821651010215749213758289975158467386226648487961021348458403742350982719330078895923918728060355666718973078679676671521764049847697066722350349940687991707156730665316167273131226657386845606280320348440238586425557216498045274291673336085223745755566409335273179664405919361636909657269931829321564217586282826265453284073873859681304761093417210414174417031145074473890694083420653320532391703404212312439382203567103397715424420799660585505229497764676057583957755374674910093987602355282318844419918431806025901210715442228819034350360607154396839946821050056837756297964887830342831955067337822619321350840285855376974638906477399797005903221809261646952670452612901763900483431962033856673212233510302484718682249585105495150865232596960557641913537228373734471353342836827112882544670059467454698268882375494932558636144612615503383618099669704750949948375388385781513865519328699538641168875095706485718087530942067414449051716868097507765068193558641581261650038855265193904006583699377446130740068205253831675936309022205567996037416125944432264124900584719872591848870671208104655597542393952558661160838096554855338668154427633475895729172198580903982102579371486851479368102184233381407297682784803201001144562271767406664291483057194613319573517813236347911276634777188271025968836853947166750371302564279726243577507299772940635192362657237405493786801446448025069621914723580352942091098343894434541786847474257644261231453191632059693042659661729151103441654841973705023149098870474853863040588475919916969819961295262930191349869818925636869352613335687164259418415390466411570076311977256499678577540323607263787587693742561386064372723893747387494402595794667575002682066539243989277636555024234311479627427534219262045169566394421549526174318864636636517866317909542384010725346294044224961945428173722630245739831172915247941793751733540208062495379627377355155393760021388692725664593629097092768020581792659057413634399426180116129468386613435390447774957822811178639547220484905885247164374133093003192287340131206597343705369506075842561145696161406723456837970832964584699316860570095730139082410628370979980465615311053258754)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2357267557271555189308433830406,113022112287,1743231160946945009770731672217,2060182496630230028278498071194,231610242596560322219989421586367987974787410799882267893966617879208446563172,26611393012549150402588005091251045,114096051046,2337514924208424269368581821287,95303078761,2050276558464307756820955665258,29856974723799453842299890167157611,2178967920740494672307977294700,19148912367679633755966131069653870,287752387290181791840146287,2525647953615160345673234584435,1188563897679536638595142652790,114095854455,107654255484,128161191223882248307217279,3248595252310890292860302922624,4305949273708499841,7367910982221435779,4305958069798900612,2864608259770291077,2476109802223759482598520624006,165507709710553130562362028559650001802,70125667467859048995623819,309521317301597208548676492,231610242596560322219989421586367987974787411773517172749862860985694262039442,1840417201046476048857088632561198783140757,421297581470209698132942429551758994081449269623048421102607143885,1897355630921327576876729702009836071939146944413669764625542297326533445951820780,19148773691803441130778553508631536,539780133465875752286100637713250242949990700124086320379551945714,981841194277267611972884552823094653498914711635530745,123502597873411505192520206898042460600707978597371,1194410767352066170535603450119391593753117996310238207]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7354820550817053946643025040600701474826974941938221582986163978712494741116209352892063301758868453109498615254872902265594912161539409495485485935683035848755143634958529925820144353280000688881178332755834743879052787140586437204414382771803776588617512409342960144474545160219096781367736318436626289273853166958259018171537852802638792808342434658202787937974363922119019495013011747071714008175854267703453449885001195768744192890511331239017151295276200531879671805992656845454295726220259283289490674702430301234761671203461011407886644277723109943644960374855514156803029125649662450036922528219503969005393514906917975537941572725280761537545210711037094659771215508079645574384186238793689679266051795090471301384426933399887702354997627156713154568798879334656599099374440656099461031462202908232315290502551943051911709267906736239852017736551989242479900554057151878736987837071735034494541631084021421386375067291928104830971282801502798007587216735906228379877314384278980435111512547782959320588705730753749722001181992903025853650832117229566710397866557080058783513980023687620883271106048362297107355827428869179769769897430380651601435286544219374952868033615924466870374319403470010588433449289359998924750703397672844093801973016035479770443969484147130753959884736305583280536569661246395666258420546355609537103001230068263737302536492661389058221652644390492972822930800326147989928236944378176313492290293812454142857552355981081383239560219342286367232894888085017984641116399211850338712341800193170487484720405784958869052528848274834960506497206655378441625358782062346114334068134198265547681095282269296834356657799266752778492950015090951624605865184073080845887336403455478714180065337999910779313387942068950901943772652518528917735986879068534043065202800179536605198030610496852676627684094238383169324211034028010594259814552984534016717615265134520266268733333943485535596121114037640444184375708938665504409234891941080175289660008925423929158570699244527597192559776943536966702306217594750045329277976569206137375866418509525648581061358640880640954005804074094879469876595300538005512417448989088927287623482851859174192171183481728973727517492553106363596333658891562695096230737694142530405307729034945598889750099541902797158291295361562658968520347261013094732130134133503975485859003162898502203886626817803328352777173047883388396584846295168941343169796530162048888874947234358163024671850430896089695026583767939757566780981710791241305955239010212023638949017701123867827553981949904748020086830661405456780402404098401861926743869327634121966773165897142026972208601188224785393227777763461379057604446760774478297275883586249460700550485454667452208450618036761534344407159316599667259763964276409355802712933927827743536023627496814146127616095757063833316004771879371336789758170315619065548643093728107324836572158292677255613266747253441985361627104)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [19554610084607645923389050624250928,2535609512110035015813586785564,160191365813174745799542774030102041885,7205886961638839584,5530618277592175907,15543100271419573531664035817975346927300277616945230538756660021524046059868028048679,2535592586410168171126624589096,170161873905298692911435617877407274304,22068054018656829184883491256866113,15543137328507515765967715583939854353175914517194952145642842526949279306356514788736,1355841817540776608745359685517108094178718,15543129914194418284555752155873948030864733566890150819309839951119007229539623507413,38482852321235503409643358135644098411758913663017303180162099934229458267530688741065164321722192311151866746367]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2274255038599045847616773718491669246892475653237086265884789587824176109550243043286705542571804823159457774445910440619160080032616839106364519206822436962274555230536332599237317017900523296154808924511147468589834986051097388949995125990184715696723057270094320619271962891763016987049307459114271872879982536806297224574472078283263343772001553441674995723170261501245824923808111017421566747576213847137931617390096094099518441029707788710519903061919635455487074538837586350762614037753897783937906902663294285338663396642076052291477290005939464628211086247081061149745265218030129260402078437968001499951972649150367716865829880707494645677414794105548147813362020764944171058595728196529027570818161936791083288450192693606622196515315359258461098390085266801985098583045904331610963162114756912779701466946032811310275204320120500429559989211572489719291949431309649957180227637904576999150621732593318954708133929752257606655640387660577278332873610411843126625754469713726505688269932443415712198618844531709596056742064082826444636253185807555488242778136843332096477621488788991085677501782944691431686785029276156833508009179565978473899464048107152345356055888349215730031023479020111556107901752522769661268194596192886445704377104861653493290757635971505069653663396909941476060493295738418326638640569274082325396570965790703950911744883831224337741235456271283197056233347386639534782393282857385670383235835541243992363719617504173994051625522102368273669348925932457137204657725606063778785082558884755110321172059304581095685544801666660025469903468596460558976517618198856199625415396557357068408363917272631019767212932845505494669480145113379905916156233101742645324801162586157711675093912563102522545198684829471383148069335154091973666368143043081996206175522971069291055834951851535731920877508665669472845523323581999050568108007064232629260347988441530102589086374934103410663071447424635934845790830414007479030063603976052726180401166329329445691117283991638202267013086116146229577563961852566408568273859546990829825047819328020794724579938679278980462228988790498350794274729887202632572101916831647281618833579368473297773193916224037231131225081663901519602737912787513383321105449609673760528793568939818965144775561177352001679005968066790942560155244685501548420667693379574910283634397057206429950130179632951406333490243843554562457409764250232891407768093426823958303944577756618968005688433061151982281596672950765786834169037848068607332643730428488489216183954444706582878572534002673192432435718096780634475311230105596763074059616158330296753100105789015693005947724750806294336982056070559175002165817880372077730173845298516456332891387862255893151547594071509709564521637047239914056363156354215716011242025031824486852039196159198432589420039276)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1897351107351022159626957497311440428198943963114990569821128318692621319301142043,3621230588012566045,1137533498096707745451840290305031067154137910244546084,4053730089503233573,7097906136584689195,24502408681281089408283712038573614,285334240503034159461439023,25962752094399687139712832392566322,309521907597407567254328883,128161191223952625642378807,2228558066273720922737705195066,261155133526670056931202619,3044769835709142589,2139382853850535149607305156161,3188933411691042370,696951461847953952723757231786984982451792,36159726036811086173787,128161191223776682304476770,29517817271175069603428,7224006926151063141,5098096770026706538,2535592586410618537685625902704,287750321146750349220451953,158197117666166523939796770622433203829,3621265772384654967,696951462983798605926077764982827076818554,116241503867,4485994296852125309,3441145982179808910,29517817253581541381785,25962752094399687247799223449458330,6953579816503350939,287752387290172995747124892,285338963446048150155302557,26936278015803789729313870852790001,4414031268329297650,20771574467875787367040189879064388,231610794790201124242707865682118274948773216036025451219413077373325102815046,891386953952941700962467518284,102284826446,2357318339682664956559164118863,696951461847953957559460510245501681276752,696951461847934145683128665702586596464465,696950798207541436638927841594730799699797,2060145019929713888383021815638,3621195377330100057,268409573888082166668007349,268405146561409287078221750,7205957338974001086,231610794790201124242658810857206923190196237877669348269903802670096071792586,1881894954818178465303507703755,268409131436453571840022478,231610794790201124242658810849898745959407695885016616373118233245338064132051,15543137328507515779447693135727588337288180513290853148877047473336467229733137684456,229719520333741153487624169,193450860229511532757587946,696962762638974773155918845341954497320939,3080776642226952173,108816016638576370537601006,2060180081139792085641148504049,2576369085915011058,115167762419,99061635060,261151591571659518334736373,261151591571633099990800374,116242487287,1049894052832678383850199586809,598959445987807122646819913032512791910394,4053716906636220411,2828570640079394813,304681924314013959180949503]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 408533674315082941236242183374754546189442659780115372659744475856103334177706073229622485190872107442529862623272326786611516157768111614639857457316723656338829077962187896141702523782390705258938777284969361731797739503762767707355352432868936628811609735694969656260034567974590844480499782064278240757001469545430603468437016703631200985946529112749413455597871192956856366667323910098806257034589995303722376739143322920261005407827918560649947969810999574563720658348505898896358954384342643944520912592508601018526157145502030535425907052720215112549666009141436766871447158673333615956553702163789485567578758426599443626184731381551622044679736299368630019650363414714254811694581290833315288424498491986939565830232329190376801873865889281260266767684117956463461532266537577524649699059199640427259288234806196682113077827352868935997684413032508885972897684843714680132350272012034838146542816193913655033524622870866876515756361594310545406589998412925235346639331457699579390465679655795963059086733029002936963675786334714385498078312305373710007402835455029796337499548968637018390439678009434027883589559746007024184038242185734321455506625331649111240671035904013111605019821526208814909881673805391474019128090140133919404464204106688850550860740629267046853659439308514140685632890243101335653978559521180805280307425386345991028320137689795235200392016464345026173122795748778261623589793032520001039171497574914006694557342351837912432489315122298070808652506747234382219845072162320786697506604141482772198623169592649894914269618582298638048324939656857389585950412990646516063440899359441646535202045959227760408791637765146007061131133811277218748099167265313898259477599098160728125724927544218653090173527042401704656893094710422492034115234613649908732922434976785059037056398795775551318955587587435146807445584696420815844788872099886285080723445089125990597445006854738198606616384862668496591995764645454593833664960388149158271873280733774083329216310543005681549132820064771210367912599960067859094320139123573007532713539023030329988500326708176682604359979645282395978126634821056977248781749668135485030501537677884639926729779399828086757750014979587830772538560851683388332921049779197501200413600842671238558839249902712127609499960165650816549317290838234402284086216746127591135817282565679440821261786195582694705425419631063157519049817637155269867378010228238396979763567685339690481417191988888304416537345806586773334859348582571321665952596913077107712118843171371372484894412890016355602941554781898569739992973460914533085241735480497060722383226329717143818601572208096786310753603834993253770019307214148112156609538254492164087689275310219091749026048910849068308257864480199664299914464018223136054687626282051313461213288107876128417495101151675789305212273069396903070397009330218741224681441964315030529904909671250888971897549250951209489321738117421144628467110461507452603156723318774792502166351073848943723303168350786928171645335313491967812550401193305716968849318485388614649377454832539354595172912421913391589336500752209231147234391873262398276964177160634773850295293)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [267204781075824979655694336,309519841453954130643523585,309520136673969680592410626,287759176700890805498812419,309520136673969689182345220,309517775130387494726539269,268414002115584923433703430,309517479982482315373713415,4017683683385219081,4017421994785970187,4017487970315474958,4017487965483636753,4017683678553380883,269622632751087438440929301,4017688111767099414,4017696907860121623,4017683691438282777,4017683691440445467,4017683683386791965,267204781075824985025976352,3981393197230069795,267204781075824985024403494,3981650488321251368,3981650482950969386,3927616095328933932,3765255599487981615,3765255604858656818,3765255599489816629,3765220415115892792,3765176433577039931,2540322680331573309,2540335874471106623,2540335874472024129,3765220415654729796,3765180832697292871,2540322680331966537,251482546378110312668207178,251482546053851139497531467,251482546378114711788460108,213996547099471265573410897,3188649703059757140,2540322671741638742,2540322680332490840,3188649703060543579,3188645303939504222,2540197327416072289,2540126954376927330,2540322671742031972,3188911412866324581,3873427740104071271,3873427768289990760,3909597298772940906,3909597298772154476,33650680676173249550445,31288920868433005811822,287757110233195782534010991,251482546378114710714718320,251480184870609704674924657,268409573888073368427501682,268409573888082164520523891,212794558642941571084327028,172896759824452483052771447,165642614574912356529772666,3657228582597826684,34536232491282277505150,34536232491298115262591,34536232491298115197056,3657356142858082433,3981628525200676994,3765398552374155395,2468130936211642500,2468265085220690054,2468265072335001736,2468265085219903625,2468130931916413068,3909456565845629069,3332991415495694478,2468265085220165776,3765323785583466641,2468130936211380372,2468269483267201174,3585298547746281623,285332469507516692287592600,252679812396165522761750685,252682173903670529877121186,252682173579406957584357543,285334240503047353600972968,285334240394947768404547753,285334240503047360043423914,309520136601859309996349611,280502669871783687829592236,280502669871783671723464877,280502669871779273676953774,280501489100014571170830511,309521317193497621741443248,280502669691635288582133937,309521317409705596817250482,309521317409705588227315891,297431763849446150641555636,261155133526670053709977781,261155133526670053709977782,261155133526665655663466679,309521317409670403855227064,309521022045592442388617401,280497946928765282983090362,4125730501956999355,4125765703508957372,3549128996864399550,3837500110504466624,4125765703509088449,4125730486656178371,4125730501957130436,287757110125100595384096965,3441161345008867527,3441161366483704009,3441027204590278860,230932283580475674310711503,3369068566599309521,3441145973321439443,3297002200359180500,4161728521776142549,33945288083427156269270,33945288083427156072663,3008701431572338905,3008767426697631962,4305808519037655259,34535655960177066612956,3369068591563806941,3369068591563872478,3080767821703420128,4233759720018942177,4305861303111981282,4305817315130677475,4233759695054444772,4233794912980965605,4233794912981031142,265991427100947726281349351,265987294922175630145362152,227301668694507496554764521,265991427100947728428833002,32174472683557871327467,18986633266889552087789476283422957,265991427100934532141816046,287752387290181798282598639,287755044089764339914316016,36159726133572135721201,4305942654892841203,288967807336362525052082422,33945594255619286931705,33945864614548204919034,33945864614548204722427,36454910071947090958588,2576349270274218238,3765255600024852737,3765255598414240003,3765220415652763910,3765255604856690953,3765255604858722572,3765255600026818830,3765255600026687761,3765255604858525971,3765220414042151190,3765220415117728025,3765180832699128092,3765446930887612701,3765220415654598944,3765180831623551267,4305900887143356708,2540335874471500070,2792559461285108007,2540335865881172265,2540335865881565483,3080825021809432876,3765323786657208621,2540197323121105200,2540197327416465715,3909388385120426294,3909592894283192632,3909592900725643578,3909388385118853437,3909557720916957502,3927616088885696832,3909597292329703746,3909597292328130884,3909597298770581830,3909597285885679944,3909335602118269258,3909452167799118155,3909531335857543500,309517775202445088764467533,309517775202462680950511950,2198842669479839115695202507088,2535567196311643032727208335701,285338963446048150155303254,285338963446061359327222103,285338963446061344294836568,3188794838595410267,3188794839132281182,3188794839132412256,3188794838594623843,3188863033280043364,3765398553984768357,4305718350762678632,2576230518723451243,2576230523018877294,4305687555310295409,4305718350763727218,4305949248205560180,3585162192466745718,4305887683875903863,4305931680447142264,4305887698908289401,4233830072389605755,3873533306106812797,3909592894281619839,3909592900724070785,3909592887839168899,3981650488319678853,2576160149979273608,2576364672027400586,2576355875934378380,2576355867344443790,2576364663437466000,2576364659142039954,2576364672027924884,2576355875934902678,2576364672026941848,2576355875933919642,2576364663437007260,2792537441256216990,3369033407191259551,3369033407191194016,2468269470381513122,2468269474676742564,2468269483266677158,2468269483266415016,3873427768289794473,3296967015986370986,285337192450530682981456299,2468060563172235693,3351084974279498159,280497946928769681029601712,2972668235969993138,3260968980865882548,280496766157000580476967349,280497946928769688545794486,261158675986180504375531959,3260969004756769208,4125695326173927865,4125660133211773370,4125660109321017788,4125660133211904445,3909388378676402624,3332995816763431361,3332995813542205890,3332927617783044549,3333061779676469703,3333061758201633225,3333066177722980811,3333066177723505101,3441152570390682063,4305718341635873234,4450029255668799955,4161763682258524629,4305931679373400534,3333066156248144344,3296966987800648154,2720501866173307355,2720471051125135837,3260933820384025054,3837464945726593503,3260933792198302177,3837394544501725667,2684437855522789861,3837394572687448550,4413996075367274983,3296967015986567656,4449958886924622314,4450029270969620971,229721881805248148834556396,3441091004450413037,4017551756753836526,2792563859868555759,4414031259739363824,3369033377931729394,4450064440040888820,4450082049675434485,4450064463931644406,3981522959197936119,4305958048057793017,4305958044298582523,4305958048056678909,4305958035170728446,4341995669353339391]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 568286492558490302802238562928583796080588057751181825497176001242434577770238985824199315317886929233682981089097985855289793954856655288808318566890899410238852733674241065565587051885213836906578119264752714966389820082864973203573549129754357202334828866777887954925492827207973765182004147733309136469535439998875826158766594000378910069775447157692236123444981449397269207427287725637399816441295978422273845930444468047847839482590198088058462609761926652651246392897381417373229289845379036702979657608263368080502562266747733605117295500161676462770121272654117524433282822038928239832262468179554450008963524816609653607928709527504196845950326066389564173745706927156437032434118646413912595376900619694292883187783861524462665949554474757556030560843235360381650836267071187956376478998537171122407012697583020734001441273432289522216967201135335090666640752252812016583756035608959727573414377352906157775147016383699055939435273873650966531939922514753976183635321919457458455996969351400634009410280786236547063339870201678127399229587402056657062244098805201834989845329313466873913644828111550015064826914222809069520201314516242972863957686530921554736455803053143814642204401126724414719397088291796825697912193193737443154433762303091624590851701522782298283520568000056640108867161031913053575445667292474460168780624617418113305664822568680759791570539860549073685648380338647937188855178589342414397734585449604919268530437678408288787175220483847522389887395264014769410936145602167340100910388372445653367438412449811515416507769473831906547637419484248187055201899725158861559846920334545249552517709531942017861741428074390605592788042908768810159542345560148155313562737801964174257241752620918837600151942352330732234370250353928219519867845133517216331609388956271312693369103715560106805846995065154850289256525328945178273074900902758493864787875557645466314025176569533068226268984377136182642407302916465472084174866272753922655435891066578663943387544042641876644672444974262830450649615021861663132208997190849317354458935743293481340046520136848780579825378580249194926276895134790766686995084888286375704420805903082563550573117283269874313955064872479516792283878702853581606145632296490426868327089467236671200801461413368946627097733036568675692888361588997181666104744714998889425827368574192908173926903305328476598621191148292088834900323531899365245495645477859059160429567468822085851422866114832154084888074429447813918394838739872374621814567583078530978956362216309960523938748277283364363169675863894136371673549649310639621634130528925655838528872634781189795129669742709183171064781245998825795687578426332374651945968593197540074315334960012380154691852320729533764766027316213340297701483594643266069421837141924626707688880643023952532819545381241485607857907417711320982309855889829650194138334264225263304510263975851128415215614156315269021510627509875039897504152557870488305619744585785282562050715413234191385679801693755038788122976094443025225630977630072479083319495781437560814426873873765404647123065652356675755912475286154727990713026295535593361486572286305492824935338165167846422385594036311278479606677840887385135238366375484291905179098291892635105374200090911243228748572198199122127767988095509832554395744565607521287097728586804507684097566426592373180994716068610151661818132349003189370656064498815103496242967046119574151718687090915107125575437754302714184790859704407313228016183730954843297572114956676121563352639136346286035995455686612197444061238544683947337362504846480891015600151950919805230697748742966940337660525454955131705418013822198942917413204623249574831543964781930795907980025252295746535827728451423305894304706076835520340459928364911848875293055427647536979589371318462030728549063273591074792104443145993803888599921534402490237467138338589722915412816113224409033878292651277939077756370182205270880089173797517847150129297313524096588)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4305949248204511744,4305949251964770818,4305949251963656707,309521317193497621741443588,309521022045590243365362181,309521021739275082776975879,261154985952713065987054088,298636409267707788443720202,2297877871588534939454990981645,309519841453954130643524110,2576349265979251216,309519250959996385597594129,2129479333536161973813113526803,1584732519971495642368890640919,1743213024107757189641030605338,2060125674164814610383950584349,2535586541189314916798713567777,2535586532924921295438964267563,28272734691961724019279928539370843895271235355328435434043533219405929023,2178967919116874929226134723137,1285060425791654276190630001054000297024069,2486288266937506375,19148773691793552450962736565066313,2357267557270960434848109697612,158861894388802469915731108244277697104,19392320981155297266424431200442964,20515247543100524501591,32617771131810303318618,2179035627817570697265577663069,2486288271232735839,2060145019929407491846227630690,2486288279822670436,268409131166191384372648550,20771524945420801474918799690177133,309519841453954130643524206,2535586541190792097475954219633,1881894954818052311711613327987,280497946928769688545794676,2476109802223759482593148344949,3441145951846079094,2139382853850445062220785916535,309521317409705596817250936,4305942654895004282,309519841453954130643524219,4305942651135793789,2198841459521073872927258319488,2486288279823194754,309521022045592442388617859,3351084974278974085,4305942651134745223,28272734691961724632361964928165850642294028819875274865964808149660342987,2139379227072769823420271303377,3927616088884124373,1187047138631998389944036878533286798760666,4305942642007939806,7079786172072467170,2357267556681169027643910658787,114095987428,21105615351680445455077,280497504206911915490024167,280497504206911912000363241,2198811229290952912372897815274,2535586541191152526205646281451,33945288083427961576172,154209109150353389096905698611574348525,22068054025910384210657657361930990,2535596212596916686551268465393,2198841456863986147951077235442,2357289321182340631077122415347,30830530401702795054690306990414580,2297841599092084427477249956597,2337511295659501472079985187574,696973397761134109360380379437451138308858,35273453656734243789563,2297835552986742222944731929341,2297868198706238467936451566334,154206512368014182297086232701035649793,2436495720376259437047006337794,2436534411020596069551852690183,4413890509095082775,2337458098200297247216780974873,2337458098200405333608374868763,314498179439400,2337458098200297176846962662191,2337458098200405267637139807024,2540324870765288242,2337514919485481325738042202931,5709682289067471820298855831950676913814018885,114095004486,113021066055,261155133526670052904672073,17526101666330588254428186716937035,7007623012031798093,7007728578034539342,2139382856949714259147785771855,18824354183020596863168875810003794,7277944555676769107,32912919032591608126296,20771346662726499518734839623588699,20771346653048008691517561378839388,24015403061363887644788582022126429,2535581697221642876505220914015,76513057635,2357317126034334710875909725035,1049894054456190038320753122166,2297839181239922582728557206392,21105489440016006847353,20771346653048008259132414195669882,2060145019929479483467957279613,21105489440016006323071,17850382506481349090705630550563715,32617771131804933036932,2540324879355222917,21105561497601454316422,18986633266889552087657533812775815,2129486587091187761173358189448,17444754154092892712842677080300425,1203383350700462413157406403466695136779146,16876708003261853747156888519711628,2535603463643185279893458918287,2535586541190792097476491221904,259948273562194914059492244,193450269501214867772611481,2535586541190215636732778650522,881476175655963902958842878876,2535564769898696760301770906525,18824235325049277457843757078813598,2535581697221372627541961415583,2297896001934864753349690137504,2060145019928254499972876606369,2535581703126456656680988711842,170161143510746600582706759779553909669,158861569860352551224172192801498602406,156867727460606663355209004654871714727,220660610311515117315659491222436912040,2060145019927750066026674920363,7350072527049857964,7350107715717438381,4129908222390964493297386658735,4169522303648096662094158633905,115168156594,4248694845243004673459409361844,116241898421,7007834144037280695,105504414648,105507363769,7079680606069726139,7079856549407628221,7079891738075208639,7151738200107654080,7151843766110395330,7151914143445556164,7151949332113136581,107652422598,107652225991,108725509064,108727016393,108727213002,108727868363,7296029331521412044,109799709645,109799185358,18824235244051099969711012697086927,170160332352904133005210667697480113106,10527225905097153047103909914191234050213288916,1295952119826757639775134222402884578712536,2297874244812192959687752424409,9318674416408229850744134519977042403340999446009347742682,1285051120221969664477587237565871904693213,2109701312734860569394761440223,2297893587625306828938919812064,3927616082441673698,2540324879355747300,10616341757652173485239268293603540000408607719,13203217283064499404560336448744858308112030700,154208379320358784378758921167451724794,10661041265323429516012471510356575942741335036,20771346662726499518734852510063614,29856974723800044624501207652080639]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 65635084049701445915793264887813627679400430658673134584719633438438402995775995949859663720047674050745903470765950633846547607291758315247815036498830173300144690021750818795253769583163649066095093404313887990319546145380415981020004113113556516670921280680020301515139871504144732042325819296874559564437841251368459662236104062200760466830735890090064379078944761385710616293845419231606201724004208375903729378213907450338025688669951485237353247411779275967844398118083067704443678508595648922219119087276757809057278538856856598502211799060427897672914833635113462518333724220659289973212747298684580227487382289976023468137248171871528853570157374898529100710811546290485605402369938618951882703999281813307195527670648890095707948726588605651943525084448971765099892564695450556957131275009393824257451069115868263134331346336683850128847268463911825796912110959978749619605742389625063856669746890229007406739000432975432665939812189791296633313258424315047258057658223760311150794691096657570381227654347183245345771780354440168129077874262934046736911700124751407744299038094795055635355230145653826032106327797938492084623728233594910199577257162705565008292047528034926703101212204428929448507876209729116441970745255763683011411223743610972323485684109778272861837182057439901976419846220043567758224672093843557816277560567022172245027765165362580599812393548603250659029575107890108617377138562587697224291888109139136025323828643874170242981752639395917699363759912051413444622382782284393306988328240359829554906672898913651795929443952233353205221322845941463628189492218167784979562296137717792614549771298895380317692766577327771143198512436721346188667001658530874140428797358653048752777209355167141001746359518446961947494269506408342165352361468652896953627490987761804805032823930086351641894655985890874260191875896003750336343358326720839303193502022927968623788165869306983639704397197659133723077525858570294136152426589456585251747436955181611031343927717157329301667550162526136736712601573097819489676606246997469650386811118340032111548143074464893173134602817749183231408881062725304695990565630718628244890778961066815496275448501997561908037456133011343365849898850689822809391737221959207816495984953470086333670804001227064495476919188764727365760084309464595128308539715373432952354722107085708376575767758185962295217801278455549606682210356718905401539276284503346027705974957062435900265785705925338164881687028219587321378020585731736946477781562254396130744281639996278211237516660732290741240842011139507226092470117608097293030024156427260543027088326359539696639934535245644402592634841545118242708820354062505424006063062580870156991010667820257829952745704668221098348637266683976075035889440487629204923910571725530111387087420818118402769795143872516856498183738024260709643955101081494953939166504588646227586263994358703581638452058961272980190252442111283515623940222855321038726612629222514959604738703997814336992064335902620939233606360255760867412932545086396527443131760479083368989355400582631904699048664889064143710594173574243815995320927902269696442955488807150536694161630233492345607265797261462219442104927962004185231607733206152182726068038661228108636055604622923446847102398891575857173634457088757417844900501941109293366123915866220390893885244087800156138682043847466141224357346437530625024126569382568744288778529788860130891986471857806558127429089224070233008403964063533367828124526572498196275604023502674291114290433183135594176055293)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [59179190848616466258945,1247977766010317204013641571331,3496097430124663024038861872132,696973397761134129918908795707730921790469,2576349278864153607,4305942654893890569,2540324879354829835,59621912717379268746257,297423793991242599276715026,88861940755,696973397761134109364069890414766325111829,2535569613720560404210083699734,30830530399282877380157778788490263,24502170959317879224885553920416792,30992789678532008454115072281517083,3882325047432937501074916121628,28558900526089675536221342215969822,2535567196311643032727208336416,20771346653048008691517573726936100,2357306247029258980010930609190,27452034129870520589354,268409131166215599398263869,26861702303909472508990,2357267556680538523698763603008,32912919032586776288326,22286153118314570456135,2129486587090971482838128139337,18823898572717890104845978829593676,752720740753879132505760734285,3441145973320916048,2129486587091115738789462350929,19148456740456982623156858487315539,11419244822007820913773619712323046611696753764,1187047138469739101024383808493027397999736,17525824338741370083870488637742203,1862080658273169120918363708540,493256050697661503903145085,2357255467422973085865621789823,4040789836122957239969099586689,149078876526704300752105565387371021991616629185671,494460253574262133794053256,271853087890112113547679543514526391436,268530017900649823865420025863825530001,17850382506480462602154978942131346,489619236894823281020050713,9724148598221007692856542212795180753129053493,25714123113262748659289045236786032940240981357223797374262582,25962752096817538760927694648515896,2227076339148521954737043378286728133483836,2357255462403224703492628094269,25962752094399687139723831803911518,25962752021863400147115333083209086,831965832067243434571559214477,5709682307678043093893745630193588814542839204,18012938888921466829241764239285671,14273173909758304645664393396825519311105957288,238179490944592499980049834,158195819156070044876919148013293411755,1247958420835731862951499341229,2357289321182052295134969044398,1010224359954790181413889121713,17850679679801250138328677804350898,3308016377443215516224092315059,30830530401702795054723292607684020,18824354134656184083781184285580727,18824344240809047281115889746582970,696951461847953957559460510245502218280379,4288379048182891887777912724924,156867890106181238792257118623939042752,30830530401702795036675900158877122,3892148773182187080211010559428,154209027941433613187184559264287694279,3451261559077358889078104335592020663865547064824790228692382109146569,16950624463719226726149319009527892331441495498,5709518937579396707465619949501777752474656204,2297868198706220453537942085071,32912919032599661190609,3927616095326576083,1393953442635089719385133852608760056651227,15543100271418910559562878329212194018104287535327736971625397330272289786910258798066,422081678436879241794239061854702491241205734496804339,2535586541190792128280534654452,1043079802253014755769869101243648757359708828765724554086998982265230726961507670891688402431]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 48477818698785206676638758320165414592324984146212046551099160284564164982120684854352641022691022179551118411410160324610286223566250529535999718253512792375029236118775200123913480116821103047747054754378957136830741627555888492714145911328858778387643412267833759251714686706581081164878688126527566692187526706452680444863898021655203714991024461899663924051643659438460091817461968105146811065373057762504214208788446917660883151659413294881279045518528080838494436330858021762346424616653372116809243195191406064157915906400790346313689219523296006690339914586972070131243228224584136034458964055655334713870776298322772586664120616374151518450509675191292531822379750785284308732241854728360360325147265804320601760185527526532260934815853185133274567915800898703149427540080362026868199081690305822188604208328984409760140249819627101873310817719891834736608724581669020159686934918966488552285523149441125853138745854171292905257646130545166986987888464792052334781219402241838959267286395369303606087512449634111155353406991256402865690717908639340957768880421949693434355543300970623035458708111883580600973696522671838867423398546884965959126044353054533653129431391006735998797869216277046776306560138728665993171225115096633659943295487208384368968646526037259410986337073535298792406001637647684801486318145028647666071301770435041939801359522411029626934865923623608997283094681594675423544244018863527712243286895292426636437393774594429873747634234679216363008726946351222173563393713056412321937598909530308812829164203106842599404341210330592322800524918183063792495191376477694769442255309534316436344039503348978181985016640162503459187951757030983494018821103077114105163696395781745265762041127386572049987549025257926765134728810906950577594650097980990289938242637449954831834935328282178350865792435946001440502905424767081268280736426667187406904682120256663412115326728005243274313549897502329721450269077941894184555644197774222940526449673189264490815084440906343338885448950197422614041408493620356813006684422582724912454149789805358724106053553522972099291155877265050738193470433806406465814367522793059496054565831487547005099469053277116189053705568586055033690100011826278591401508127621061475101019248115778056703647975942718689853059779153362609432335696582542592961239498544516774309284873635806854788821017185757972414617793298799769992194520734139205935920527179574084965543023328951930402360612234376439392050887613402956193539429332745664084403787912543629370321775328728162710831235078271712418523551351737592338450308878216394413047593771717915516680196518382957147065458557853638477800888739315446120560691368994781909607904182935588858511197605234745319272744262008358577302075790745727425998409481652746148880731938428733760169580673003371639904272434523506823492517603182946801354120130129313902858055873163289984806076101014971109612098043448956554664127019295238153564384992381036559736908719658981285848613958751425719342743788020124459035195504151514483149962206119151468167528464217925851838704513594208963417730435922047399080514715260497912048530562855237585676142140932360456621417151322012423558429038939618244698772606875752854)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [32175031259649205345803,652577296544622908001862468800376721838318154846838313,59178001702577609252399,5709682277768952587823653360977623746905251377,489625730148730629444017714,20771346653048008799656746712178230,4906724791497629753156223719398483573592038970,30992789678532008454115071475818043,1257898213794543779478813417021,10616439774926368269729400073811279219729374792,493260478042353177901801048,2139353838154818594820001111641,180151050738293605136866906,86969874559965582008610647941269015329775830900316,2139385271702120302679136411229,22068054018656829292969882313531045,170160007794845211404404102277705244380,24502240283960079206180949076451044,223674152753151596517138149,2535581703126456656680988712678,2178019835159183295443569801168635781193447,1208825874566677072069824054312462682169093,16876549522757570884368575517695756,2297868198410802226814945599246,143574068170146599573028280929601724175,4001100796446809951994853498647,2535581702978324130177254956880,57163619223396328672542280139178909522,2139385271702120335664485244760,2535598631334684310440485265254,24502240267034084713908012895903637,141457604099935738328653719,2576349278864613272,2535561150205940601794465636249,2720488672305749914,170159034140139353899405374532292059037,493260478006304589136502686,421296577035810411263703235080403743762380561719293882615752040356,1301393980134075680076742030593410623872936,1862055269945405398586735075241,2297877871588516804109127655339,2198774960040570770264945467308,2576349270274678701,17526131347870817692237095525687214,4706053881014352280918179847544751,59769738840760411365297,276869250846410317944463287,154209109467304727731111256596968382392,1881894954817565711844282146751,298636409267707785222496193,4450046858860928964,59767937220565662834629,21105489440007416389574,126291670167423157012830460627804495817,1197920223475507325054061357213522179399626,144898833639636786141795410726619717593,2109672292907379716632076885979,3451261559077358889072256901778667467684476991431165328978425492021213,2159189894479047164416242753505,5709682289068445385870604981367811541683937251,2198811229291168951014592618468,1034575380485549454411643663547001010135017,3001649409549373096878098770913893002674198390262469425450914832266311713216536556,958341496065615059066021558382589309886448,2540324870764896242,1584732519970919111247843041267,172895135267945310522449908,1187048469645321601046928168900318854914038,32174941049094033645559,22286153118314570457080,696973397761134109362446703070060436987898,3763492480381156539301717778428,2183473656165228515773789308201765716500479]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 114375399817963834360091980947819817484687960009573965412546176802258694657794529030904243900610711418821763973070606377317323337102154372446118893314976693413070111710279861628395342437888182188423878028033117855959709984220620737430916775547985424722805557306495956227237319200040509975662599384547345234881371790640840815148105802882356010725850338961261313534180293995949568780086333815074824611077180457495510107639836114912014150715201332124151525287254043115675335886674379905971178351511787897438608067328286101203057964843301110621381521350219196192020213190050822148481690696956394565606104968938432764761700912473193530876487801115498605685709489660086429929213418730945274863370449984843607146499534044928268417407527603712140156063130366171694320689752428046723719725783569410159298310006382110012170729691674099767846581465951132662555741431859289187805594779130856308907606026848954678290157130951681134996183309233473746203578977007921842211582682432817611840429357369010995147757425866462451838532544903414821887598936763545064079766289872627764446150818586138669249033340897785332999863395290176178779443101994159136271369366743626992657554278754067728953840905235045991594301802043048415556285438185474106387538499836002292129612339353149857604408136221437437851168951791436612873542534435252318342812756879286484700358153915728935980725865112627150792849491413063342588968392174149479257131208667661996142937941692851950031095521877109351811905529085653034571520482155145735078249035590008684420453404498508628112086489500460075268465056264830008898336738671134680300172707175385098043331703591145914230966717777365474171539197235153010127345187613522468835067871313812288837373751180969745780873643005177911414531362803453055671538673544150372155444222798714107328713603390376828586071405025982307745556675907284413177635626099749352652632904891477250206824999522367676452199284762382699244182609350606728038338801490863028911840127545538035986527975411301896987784694816615517440118288511733296184476000160749542304834076045297881138516717156735398780048725468641460121678863408900503510904396460004278356279026940281315783474077628920773694707218890092202937614627934337102387528817077486398503002273085071148760222652646349201686399272976291298914201071843523060705125894050834333491355970146148920391196284338634105397338054820077021056034142043626089147535522970324719026145006760267234580887462988084343459210982951810863132198440443828063073347635886424911896983006080189528493572727288421905030769886487099978186308050037097482552131770257244014553222997254876210706676318794315241777083245974637479528526856291247837187981014492741883685709361033458053352282936453165457822437605661451214876671185786435890772539083685686118307614304160739958995144206550236492932782826253928059885757217791375575908445187750940388418982527706078214941093198122078527493658215557725969911809706285946270990547623026677726011436004799572228062484337138562437598172562484336155509850074432294199991791439133742077534249717376711347276192130401828810729351083209083892653238045592914584875078757261556039506465262990542272465)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [9367612506434016898967695942514409375543174525041206501378,60212424696122579525636,36454910069748067704837,2139382853850354990227701637129,10304563497570829888943978639237130,1188531254173361584019180625931,22068054023492532463342007955398669,489626320444547584414064654,10141848604399298868258665431965711,488424479039453955238862864,2183432447663301632406951179011397819441172,280502669871783670918160408,18012938956630758649625435167399965,15253956767765983728719339501527070,2535562359131760216436525441063,15253956771393203855371202919669800,2198811229290898735036950781993,5709671388733048858518411170995801035949482029,1897351107350941230418805630269105180166360644086827022245826816443559398427336781,231610242596550443165941174594525953271729729146709651891446967028435034841167,18012938951791512731574037644058704,696973397761134129918908723650136883863633,2535567196015630361646165074002,3451261559077358889072256901778667467278719858215642197852156947112020,19148654842304933054021154170478677,156867727440816534405272837293307863127,25962752021863400039028940415705176,29856974738307892221553315073531994,1611771365463421965865442631299681082286173,3763492480381210615491990528094,30830530401702795144795285155094623,1049900105283736312432264618081,288962345226542295420248162,59621047916287302213732,22068380834827200525276064625664101,29856974723800044138097054733082726,1644442456963958651839307561939773518323817,26713858097986676334699,22342589611703235256804227318572745782996925325874691013808570024681460178826488750188,2535581703125898208112870695021,29856974738307892383742283876933742,309521021757291680312828015,10304702167407854444902561756094577,2822658050524519784743469719667,268533912123291314218844622687231778934,713101823203118649439032582264,2337458096429535850959532728441,2337458098938293044984031748218,1079607039448622191983248679035,156867727757770297386263191064871706749,26936109655958446917596484842332289,1188550599347946925081322856579,488422708890709986844647556,17688400557238106874589214168326282,170160981390137193494027351115397603469,713101823203316810022465511566,108814835884826063856312463,20771346595012485367905909341954192,488415624476188987383652497,4906724791497629753156223719830835735426375826,2703815804982019656899515392148,32617771131810301747349,1862087911827978722332151521430,22068054023492532463309021801259160,696973397598874832531167016045873128022169,3927616095326576794,29856974740725743914876355076432027,489621007782247759798804636,144898833758498373021741891138355994784,18012562555148341752397725535314084,17525824364132058995003374994989223,696973397761134109362889677149202493218985,17688380755033181875220115165683882,2129479333535945748254441611436,3179184780067605673664686071981,35274030187855292440753,2822600010720362419547904811186,22068054023492532301205824300589235,3451261559077358889072256901778667467278719850962087280164381898875061,4209150892753042062380757426358,17688083615570287614787753702334647,144900781176851225354445751981615882432,2535598631333927586947778158785,103770720077674406865442578806159044462895352324295,25962128094038233149460105430835401,147561995378043447339112745236609900748,29856974723800339286002233817473230,156864157617867130210737895910184329424,271192368114861145964760323198849163480,505836555575513,3704061686203061237807553159389,2227020495995798434182885968376179492561121,11419244813363295205992229915311923060334665962,271853087890109695696076343053195944174,147562239341434204127787271652483801329,24015492193046716192168374759071995,212686865177201814554436091401967935778,139587948095300148512998662095176100030937361260840,2060103912908684798025424970025,59621912706385495499053,29856974738307892329692482688753967,20771346595010123860400902228156721,3451261559077358889072256901778667467278690144027921889881671843979590,3451261559077358889072256901778667467278690144027921889881671843979591,14273173905106006680224228322780475583086993740,18823660820516627768486284319269217,17688400591091571994977751039484259,17688083615570288047133317929902437,8544909740056696879266767566960025779628091521819034184707881391963097741472368121599400711037295,1546430503900968174631862885430652624839026,17688083615570288281518411183038839,5709682289068445385870604981331756356117471608,8544909740056696879266766241784279046909868646068457498763626613825389969286837665283782560129415,8544909740056696879266766241784279046909868646068457498763626613825389969286837665283782559801747,2139417916241583265550804197828,46606549178756309341726571230917335737259667944260761115173326,17688083640961272322330971614224851,14085965166336582264874858572319017319773193191867062569871803542757255535816260198911]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 848855968524037327900004574453298690290785357535134782496713650033126194384729693069411437446983280655686752638835137005208720118987668248169430307939441821898632339541777264859348373933299932650911685052333519430800453283770258880802298183930506605276483884830368329685460728327327448336544918655096285557271429279216038021593263056521844735327825803178024091899781125787005204152610122756933092868159802788099107744030535294690925869908868166859695503355114483091073697654774132223235365055741988310389875212254788846321670600245256687136687526710426685095458410260295904446240479035164597867899700655985436314843046448557726546717661734976868058509047661952569979333088542205979614791801689093653340700624508342651347088897127327163394350362682350934988863579913256442712305124214304088800120674823748214471237366016637226787695632719231437249638546415861961960415470962473478876503118741358770849462912472053746867879789840900122495658892295704161537665215721307457307420357780142706873524601303015645513346766370533886221546566051385682237556127565653933464480437920246797733461856260566334640269818772818870906792578051689249153984077980575346995696952272026380817880828025881582856811192025122813111875877667801575983493867268617287796828051865563428786025289819185745099144944376462415174240804709218257685053280811717843228612372693257311949521167615283190501953248722627972631928316828082814183817575393471894144750825297332832878244691870438454458375371039022865869037811859452236042692615155244085037638749208918926534790325223057767314442461187355478276268982635261753247224927945889129773930172916729890624925325875150075602299617708573160358784662405755353891995402232462933138722046549210462241550882036291346127107010068683156510935470452076920679783958198272465737394935680657411855939008848247682559373272699027002696617367039880597550550486479204173438898384375088918427236814614188160643672829027766799459222707780832237799898794825115523570065362283158135997660186947661370885182925122624266043571487944410974898805073661871683841080645242161926430619582699125153322042458021651478952668083352410436108937873946998968419272745873302265001127840883185299520137573279533682429360399041644696904837673095925055974894483662193439438241352560759065802422974107950002012765891639970590001857527662620410355722225453355235192510097741465729891186406304409833628666592925959601652991565649709375136750182262514248512087924043052623498927632438949578297764743289829824232944453502631662884437787212694577857467663291451769029348810830348461033359745330379112207374647934929139086426966991492836919567394468742232444804689049695377548306776593316863296788079038534162979202437796941873086468582461116552132154288376702050594752571406664934295439942210753780673928388310535725158162441281106580795357597039190317843287918428084804711504117386788560606225553976169805656747301650876659691537208076607614084579292490880598861808891665730528394737422876994404826686443054034274451246896301909665516563103360025249956235836114185885423968400652070697345305708967702431536262121147131135970852025349577415495002210708822670489090294578766487938670140045417297663307009278502218817131777471011708142158718267735094216482766748984801121955700450398350595094307451222275844550598583163447069630583559297)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3138931044100170301745219352829463943005953986770309653044,25714123113268595022650292026084920122727886034109120744694369,51427706692310486218385478187162790842583953585341676908978853,298639951474963872143057575,28272734691961724019327830717169833278386561604581628299538613892285211306,2535586541189062640452252476076,29856974723799306268347300490551982,28272734691961724019279928539370843905905465237223901255300578282360545968,2069161379216362076111282237900927050195634,29856974723799896564153261149889309,103776340246623228996257025902850718830734864687903,29856974738307892383680710420472611,29856974723800339267987835307991921,20771247559810523129104635360191419,3451261559077358889072257258606927522722831435298138600722962208793534,3451261559077358889072257258606927522722663075452795789005575927899073,3451261559077358948945595905621355039456690088312936849325099112211395,1023693656796189876373413852322678677447623,16950624463719226726149316943456498691650429898,5709682289068607763990886891839209158946595788,1852110639953311783665374077904,2582540502757767550675416872516644047307920330521506316271314538784281749553979941690615317806630030112048506004631462911]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 338703206541850528715602483598687575018085654966874042124180733225736341759774905213144491445308122840827148469844867859756169736313030436285770830422910723588594540756454550184513323513624739345359485654962858475486435439345785342633359047599341922334395925603484294814179246104630073660532390962653345286414645040456883242764785103611665037914579060625781359184909171476835233255276136097529894695119984045153427698304272532683866581959055682491417982953499182966052733307902073651794972194627817069062253492847898667529480353719022105557210467639041062291667145688292917638340416049767912482853039498201289196976053520141506641947685300019239048794270109449490516510850934391447242110471087350858128675296784031685317729089772286341795988936869803637887956499296556821118850662532164947243955224334454570280224973582995261609746402851521364580554623329291422444813998145889266123460330429268871229394640839732442607159009398349996493617985158098540731237142483855018194325274259505020482215076287458837861788722388840041403351473726579559494267987387750671146379899704722825047276571392528871128619367029781803573568045008407348111525418696909465441450432051400901167397362953209994548490731893365655438729662441983923780133351554743841706980028650795627378664646152708467483564019496618204397064368154338692071177105862707206295058611669286514056790737090473896938740290227947133527157309863995051130251180283642663267471179743901375573561229304055753895457902782728876277801811335399068395038028761606446564786839233711124479358448896585227658160745774788819552879457155514007887171877167400077838163262982368936507275370984883807815713821143381648510417255475810046805673004069612421221972411935666431160100253784594207529767057452140404469932436262544030275782752737566440151130126215918162662998658747965886121572451716078900742341620959598495627270014091300037317374566920233144939923893977838801706747167931490602304060584755120900723969551121396509567474938578015403389899841884196934199081796720510774645278149680313507036614264884560382069169669594625443275075222928554390110610957043516869464627655765744292453947462541796293734568679948041112533005280958287617179798750334040444001298481366118480253188509031147383099477392129067797239637361723384496994259396920355561426850749153090550137786821799363695584046586285260758684207663862760521945244853357688756292932591239134718828998309623007826848317095622882213620374753666020779938949741411384602969500222334276580612623509242673589355690076733016223294509559996350074225662927481367598961149441279390719242478347423811597519755155360399216385606954979854801692820236977909021103971123041422922004732787753918670554156043631047882533569385909122785913278257294914018863277238960631867208115427757486078649534471917226519926226073062694479598144909483318242807438631206913563493127056887285580)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2183496254501797399830991266934135991870556,1393934827601656282996547479041105613038686,13471272607448749275867607547464667857569424519,2535562359131760282412054946961,1296104966386426581354152136503131743961725065587074458,1034583355853405326512539021271391437333918,51427804813941700593713773813525847603061219447449513286444530,30830530399282434369977264160548339,3451261559077358889072256901778667468982600736965808258703683872368116,3451261559077358889072256901778667468982551206064872236111049574327797,3451261559077358889078104335592020663865398512020813852822342596306422,2535564778163991066412287665655,20771346595013665959522229243356664,261155133526654661889369593,17687845917776000616043925442668026,2337458092001164351764633495035,19310914119123371843299313092896252,16514582935026048044045841598102189063068768008621933077955554996797922119375164515837,21371255165590370721344496365160992317813617719827367253472045031538741606736657655294,2990996126346934166977589487103]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3724475329031982771167838215650150283675575877616308311140387311284111256964210489578435743225860556670987580388160254024225830773509491018360782705784517859484850292936853203170299647899234718186043635134551369290075984231508504924022047383479819152132838567614089488276084773847082917918909591151431125569709910357370767709623765016748618118497424236223302439085878886808125340473838455526445115840958455663989817759711104793888316169659115180328292470094890057525375266206399954659712720450390844589356897576216541113276985953395376334416338351356439920240937376509924048883114676708506591442429896358229594771344422466581151939529120321645925135097678053143249379765067967083308338703582217397237436014763987957641777078226678709446375942418520812329126741206283603623011580535640259026940129621202406352172492864413172254272573978012424116420152758564687584319397205152757979542771730035719355274262824096675705376040910134954773847007850790879881899833700241014879639975131938352340140935402222397903390125962415652978383067777667063446882514561972831558190335180753359669670621397780107812608975122634793950983138038648829127197496478170447590817971957960113970577580322823252035677068260435816023124234575167550869273795996132056003875669401612607551701178329744273353577940958843222500291774793483296886346405130356244987672668346388643379152353930616884450424364801095324102606963998335141855106514468637420009807597096258069024371971539986960613041299290748014124639308575402703090155423036408915304813142557959658927464416345603865314525664728275712572285931962857070859142415910392573764208134106817025301875550358044210783735915234914173445902211474577400205245898287617305207762868036077495474594785726418870759209360022425601537913134195738472667579540962631353951349340891135428468438752002290279142703884179781884438469802642773772038097928409221283089123314232472086286247996264480404204254732707030243084781322737083452080084693651100535484599347113192756954098568246710664285547737943821678394946069371086937928413637731547284985325704961314135866358090616766633152114306924899022979972527336923517518206492099495714775066574498778461764586367811259915970719946866110787114853196818877540314516031560076973142657625800627631683122238664621466041278804275962676513696471563098490174444617784657963043381709824589044227665789416193695455612950950322178181795120724048854987787548408923664584215822034359128064198398123007855491669597032802789541933119253161778288107776757464050842272542464676646884084062788806799809838475453981854369033081996262583972307115845711453166078235426046138244967835677924098526565037624562324888237087123138691191592812752830607171642732548274458327681149846346352217886479709759276576959909102119627006826532052140216344805901615827456348862347113638173581144931848331771767274879309922385959820820025755912178331767814276)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2727366895959867585059109780099212131713491861068687867896553810462971983844386304,318456518137311499138839488702431117440398363295768595348576238449762432198146,2727366895959867585059109780099212131713491865056371795830179543476164160394110467,16514582935026048044045841598102189063068768041289040302365647489281884432824912979460,3169205089604276505301820122629,3644650234838350142494383318534,142907263503649847917448714821995079176,1336430887938826605977677195130923726782567929977733276843863502199226811181607695968391898633,15543100271418910559562875717864297342949043815797329250517383842947739132597969364490,127329077423463715303939077880744323833438566938984484671800069403148911505225930984793611,127329077423463715303939077880744323833438566939011721220238636242947436929649382840346124,266532281208899125049676657594164782605,15543100271418910559562875717864297342948954612816534965725926789604152978777163179534,79660314519607288574416380706321484078056251074063,696981370694952253237110738640348077368848,8544909740056696879266766241784279046307414005033954482185164291255379177162059093198414698391057,3451261559077358889072256901778667467684476991429984359024551445177875,3451261559077358889072256901778667467278719858216823167806030993958421,2297829508062208075816005019159,1285060423357250169706763863113414275769883,25962752021863400039013544836507195,2535588959633159482657773856354,27451998140660752590435,28272734691961724019279928539415472623545395088388128947758272403760490113,1176157438114538596962915975028069429421754,170158871861062745287392095275282474684,2535562352047345801003602487001,891420808303019387686580528919,64474860344543020802610130435006670616,11419244813367757771899824172063608570794223428,20771544731919726676854928321750912,421296577035810411263703235080403743762380560095764231347197716420,3451261559077358889072256901778667468901421564023340521618783368652743,28558900489821163132062714121168840,2608795796580855800945373091450315714071737947600903299206138721634960934836119498,16514582935026048044045841598102189063068991119529063903336517855133074057245644695499,18012938925194554404259429281081294,1187027199563222591386551627663300679706577,17688380750200577757825984449226707,9858116426217908842985648500739030877219858390,172896759878495678581221335,2159189894479011140004385400793,29856974740725743914825768951588826,696981373372557175779851961884057707489245,573439185637740223159937835439692299897145387790797020229456502589314598112648886979972366519592672503790,127329077423463715303939077880744323833438566403663148749148832082272395195253554091075568,13202618345552396130552150908934776269224290289,10348721926232929098928945886092824718680532981,180151051026528380409096182,127329077423463715303939077881146180965099767556415663081686121998469612308927617591683065,148226609653247774029852590385908164604,5709682289068445385870602472340339958569248766,22068054025910384210624670670792703]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 175210167867470259234165560685743166833727629402616119024168286293104890980176855793783772469611714047143805520022632784526648510957155717157067199490091014452978047918279305348538864462314403771500585078734540283636194961031858078751901004338323280325893153381916695742863896165553019798190074268324368486329869691914756749229923902292390598576924609766349786599513637549751562764048337282808921199280552602414424637974861754917885689521164961846749751084471450250110443369409769316440669218151461960774654951409080854063019722855071676111694735049854414116678830158683566670980254094481717592503998741950891101166284381705251241528290446586033000666946343052815506472894367420079439954274677755880206319395849599716469594327048931349797954343458033078661741704889146478464279009437153395424601865932811664663356387112614753614437230036942081371093882642683770429588041738891069381448645618254950024110902739518393590464037076950009841809660567116084230815096259062991541390748879202443402923626747415795552287545496623481738634186391047700035551180716842589469218768915468747194383554666021502740547984079627420704891494756208343360429610639629276940543680894560638925688395258224904477159420875387831978030751482299484867815917738445464033611832482714378412488686613318225145582759667867207042382942231387001824952492072003848696583085388253520924024692219722511895768746043120640290579351775390498938115334559517521360889529420267788602617262865114686440089695571042674357520937256395124861611780647972199100700747423280763880847576871408868090809419545469286710880273268551241522117504734944430374210318971956286537979010758415027211094029490470695817919851347223865351951419887280008337751974401878495210118826454308060852531125174399933944356887625870139236469118686676194446996262757265664812784485815453964048703060882716933668309414278765772716534550260284401537560193215881806083801004752273115330205202519608640123647166689185865189262398895583984930328140253031149047075279115963687754331759569890065426845596784127275097741796849531453414237573136432652473178087974288634586264070743785747602275597520973397872076995854659477847967790227617394040200549393914958396037039971750519341271458105191707185455494828096756408817827815320670506783083666419710605839881418051400108908540828619634693364290591003495315680072774795034122490194048269096086821383912522846309126206491492521141999490032453800637826357682855701997442664314819981584244770624576287342176766867157835920405676317581721379848035840134366036298817575601087674998605877074268279257424589749889755813061127017397593909014234912172615375849202041546376964926850508366654445645331888052172421215199566898921930992521966331556228068753239902038325397755920972006116923208924342350606204578538030814626696100086732721804884619079831616940695210723324737331961972909491594210078051443846870774725018510973999350977946486694403384648840480998841129519305421165829479146662284832662704439752959312156125012421933386179051954)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3138931039715442344183583122629185081208814156705337583631,2535567196311643032720763529241,2727366895959867585059109780099212131713491863727143800045263818146309689790179355,17525844174799464983669766884173855,16514582935026048044045841598102189063068768008621933077955554996502666112410249832482,126956527554227231844258626250740607012,144901105497323594948805149569607018535,9902707010299589232201730415498668104133388333,9724301048711181987792615455918060837056292911,59767973253762607425584,75110388201605818484186083177116346423,17525844174799465019931660905097273,144903377384730629611498784473513470013,29856974740725743896811370441910334,13471272639354115664757836877939298203653843010,2990996125461364350649159329860,60212208516744200104006,4449923704697628744,20771524945428623434912774615214177,1897351107350941230415390102278356609202009941834540595825606097012524725987485818,59768765887296219424891,2015940299685796880376689648205833625862886723790166042627719920360113912517240957,19310656601006213294058390300862592,20771346653048008259119220593141891,1247958420245400010600829888644,28558900526089675608278936253900933,28558900489821163132062714121169030,2337482280554747352785014368391,706469440187136850835882956302515996533463697082165390,2199829808114022267629842256589382533556370,22068053988431322295070557187778707,59621912706385494452372,59621912717379269798038,5709518951538481341728348391263610286345824407,15543100271418910559562875717913352168591280197510949889326155829825748295656483334297,17688360972177268600057402129066138,1285060425629375262436123669375944691230883,1285060425629206832473083320010066277312677,940938409874938997440348563623,29856974723799306268279130501195948,2003779312559574779817875038258533947943087,96250113366281166646457277938145020626191457209901254029503037726385432523332021268362206488262027445,10527215005425964899126396536847147796341729465,24015403004543193405109126230681786,1295952120800135020464813383941136126978239,2337458092000623915410228390082,59622128788995844024515,1634253748024645260954664118474,99385679871564377615921090039223795551063079299280,18199411749658153023428416570924750509144582354,60359998551944226089172,1584655139273730809241371420886,234619127087842266135828566005085907159,2357255462404665859772507236568,1301392646118856747139855271109110810290397,1247919730486561180818625997023,24502269994521022055307546924099808,29856974738307892329639714452154593,59768837944891062560994,127329077423463715303939077880744323833436374151245273325923005362992969631900537389852901,2199851091338855307828227602078066115881192,1248248822275992944388460172566336577511222326958827757,1197918894166381925902983607718794446514415,26611551480964470271198206395427057,84776819092009860324297593578326113656233368758522,14604919593947878272028596987767036,1782769067774341495416264009982,1208826538856354488515300857182894311614804,2139382853850210652909822814550,23041728512206244876054221960915337,3451261559077358889072256901778667467278680227208243161618208839707019,2297839175630509098455463111053,175073322316516316949254114223398849067529156316224302142732570853858896680035206543714723,269190737200464121092313899589083474366,1650134428294337463263017831145967963584494058217247269674659063748184234952220338042167667136,127329077423463715303939077881146180965099401690362703428502085746752888758648614442019292,5541701936801785725341475742303505718725887348176969796095137654650901488390146487725966969573347674271820284,9655130190197250631852274317666815]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2435371670232616553613467952850303259341647996233588535723771494944392931276561831922513644920591639689200801442100491301082546852038020292875343499252664741039819259341690252634699670527240315673570799749136444364799865081513743782186375050556461394685879918668643232716225263642872533526028790009313904497808513346906724106558756263094133955077234584630676592679643633491661030879899751280474967303778787692815851760377863958146637643026483519089352215680596219238168592179157264389630612157180870298684969724757777121585584710684326683508556035603623033499114149295536513361367140461690654307937764581808543204907171102083032515679524423582559239398277854405855953934792111412902024576808907557452724785377773141631766331896637077697670969954404265237772460554474423941083391552520439962031687475731300218483311166198522653222846197631694100449578499259906671275037698550990189861598974023757207141056401413441466207104763478540807525716962114532174923855467954216171573413496974608866211036373425907667236276585648312695651027111663483575347529693481407808955939414228583406843538007955459740288382899964881768207708659845570434773982192733590440972087401613583537688908926309336047552896621058167446885553439582372017221848353428881377580217587339314149957308733445503469877786244339216794043626496763841848668385000687083092361400379818784780811840846557839205473258256882857939109121410279271130139431363318967669894504322942419861421548140053807131055878634882212001431866499569997829427222510798271655365265241977465909072675713057618697646421635673544937008787534863980007006871631110176933804150528594601669466912268857352083138453476174851314008766303020859867239010132333671184547363823741131461472107186454485594171414726015683705266103947582592397740319743267750896573564630517712265581851603390224792292593892307231589092761646284100268747237233512400745922888284332830737989037592603309686299936616588969579766183298620972061223857905909630622098151883938328980079196622672519426571015792280481096615449457896024103415761145270420054590630675825103479654823992717952676243502558973369200991564602315638221939591686777841753397038088080507532569067413219198771731690007912064324932320302583535878006008549321337707432001829610829763154301644933029293102260614384752898569790356551364627193294047726165622989321017743289114423623061859933400032577119894132075260657155446578111860286192362980196872624885837692584131435211981018396543126981295686817884138741755981783949414642300726036988273239683240949082487042552591865774890153260291947320224246646210575170234813676281117204010808682047473847345133459100497205730269180855029107742584448833887967216417650625081824999594169150695988969926996892898568254928726803048406809789066606463035145830420813443513274554951298191537447084485032575670076830766549084069838410942346185690180682277837185327548812076503627779798400399564025439946033245909588089434054245702990561409416028916775914871196196618804533170870056465767680798019935813103258455491604414172209750518799271365272662577680101571884017481846679792951840432112966750)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [170160332352974254245370004612622592540,25962752094399687193756031947647517,814182104702661885935980214155045683425100935180364322,93546632004183210782328438378043535795162077473338,1208827866136931908512754277527544067271232,1897351107350941230415390102278356609202037173064200762070384468572709970101447343,156867727846865718932683342016377268917,117291216001875430144654031266762057298339415993022,25962752021863400075057739045579456,269190737200433897799141494878982515396,158213261912458972970802206050748150697112153500366,127329077423463715303939077880744323833436374374318050219621723263273074211947364925975275,271192368114861145964219820874552093423,2205210519146122851825721363252154397502192,9168748552504958927012242972093171,20365738087149918550626082799659765,146167112996422546762295596321345123016007817177870,1897351107350941230415390102278356608532987591859498637509858570671763247596022581,138848365217851096055019329619387294582587517119290,5122600516453308298715001636279929081487256078425159796750403701648200,60277694458116400328463756246749482255801598154186402310629564855742616510623123317889540928103900737388522777433,493816066616125243927893845304138631906882276156441789493637108256703104855167066585789871892303519623067879305128794,15543100271418910559562875717864297337102234227285779715389216522418457776336648317906,87771980241658410162325918629336341563839619284512132873676737723889715718658875155250704757119560703]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 86706186181655276168822784848434712234319361410384872054844734144553107612488370780919195874996797410357393757007840767463531154443070129867752309949094134395935294904049526815970898504049327594974506409743400536976913734454415540405922062213996507568998971634994227521049169754749258316614535764011714923819441589686799469924863595060752020987418088194400532344600398666271727816128485421669883930496091160772091194041030006586070906452116108033523402083778330988831282555342479862377898926716174907763530378654092655639850287135106230857343356935136871761054045534933855829792038511013079077832047362838464592386086716593367109996501132919458400809583783858613985564829450521851042947939978461741165640958936204516062535313471756107756536204889758044467835778906702178892317412420258592658722460142912592939121916841887101655394411538005359992198674771762519535496622722799719442819619722351751124521225387709715673623842163618039682261058224012817586934281999475918690781420531606197159881010147287199269574415086708218975349135378204469364280426101542902027289463860735053992237317998812313869143204665982776789070389276866788664836612335812263148038799956612263299925884024495809919203827484469696818234074800437239392682005657160879635452660227468586402047966813289494232129409183020146777513428702672895140471752552600965529185128677535465899456304210750924627291516461569587599910368982160082042575733967433649275003572741618366319235985613967190611080072778634534180746603840536623595355882100668354701390799293453744955701683413812733999967643063822149547298203723112219792449084906585708867347247707713769770105217138932767110334024046464614281782038437855185679402372604848673147400984250906404590486730828884179081049831777689143125760230020036128703775844096443520592258833098196093742015789946012817407123541521807721308385147608546158162448280370577838065458559026562782648103800633589615640319649175657528179653178914192140462621346386768949157371452628415112230086119388696554640412089874049318831768229175829033442651776023403137774310932761372076685401927201467368904375002754286458519120916686011930274652865053254492865810819574703258493513156016748241012890812657015125507294828623915034564222921069842148278760129033852268973886617540629978558904549832588180493835094050018895115631913024991570457200507057441903082537511647266096195742302193516979779207551864054457852683362768381012797693312038034824013310625734266409596690869550071533897236589821983110195989264823559639750344097747294081718964496333640759588051289076076937945754449170285290060001693883722203774477620458660125024970665329998781658402171028162467007582838807061271301830814012220010911807217999433398118377316572448825280187992223264563179195556305443140045544620149985262605423869520473505881351673002106136023028259397714208)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [127329077423463715303939077880744323785541502789941443640617847432104255604289820200315906,127329077423463715303939077880744323785541503949591082999302584658509559014997975709953044,158197279955104343265212578823561751573,15543100271418910559562875717864297337102234352513013163137965563433535340020450470936,664860179739107267377360217625508301397984080610319990227231648802,9269637552255874639185112659090452950951944903707656629296,86238945335343853861812022206782314138483542666301,25317301352923882896649653363396259108792397108974765864001187479955191689307044228223,1646084227857016160849304398117060254662715943325555077832214991604006113587012314301844958432,19428586273364641650425034458337467423032378283539014263235219718316129119719274589498,1248192555935022678412926467839231161636574112231599429,12667340563112713338459511208453308424271834442,31473688983663845018506293117351878110673362937508602114678556809350622557,1263222531421747262384181696303025456164200,10527215006749675574400232049056778404999474552,149087484783150927689211610725629678958599328771457,2337458096429535850959532731778,9590333222041642534799031387416055550250102148,8544909740056939935226251190628576529973699496978195761716100974403597023799377482643189533126027,4413993872049221026,9724148582267025864577163297364421870510419423,8544909740056696879266766241784279043695869945934586218971120211033699788573834452420057291304423,8544942334622461316669786250907688982849418903584653238933616815635316640132849845562963101527540,573439185637740223159937835441502103525555886165885780942954749527843701216327302556416175964714353339900,1043079802253014755769868926002349514466097291802804585514997334035450161931241348284868505087]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2701162109902337560494982249409749602514847957290125785733409503805312752372385309868967311056998819690628737665584320874982046359661112443336221927157672228754028246837020840518360435181492507427841398997490870171370999457283726418588013062158849171049179110315998814488800555177840049453086623345035398076483171125337578745891140535187801164584669684959653232215002054543793167354645723303088117312898969961415150516225819038760610563828294481607030743207006485177027799565353484159355850682688804957712970477941890853770785787178007924489986165871358283598814323785343350428662153987653670226937096495929180354179715526253818418071397827743016599997586878000037384551388990596433816971502700480141317023331397584735009956845213246763177201336242926482701728805190099687967211751351203597495359529587413707119845979583647264570571682578328122782108622743201213833738036110138761713048540623884649390355604668375843857265164589722654871394839853587732858879935389972268110882645937945004561928300816270076210274610653921993597270718767496735886663424742005972568099427629174301305927004183721294529941506924812550371321948144266485613263581214175671114127030684470358877365493492155819036803369047122118771079665409778137867629268224795801831740186467369042881362747032855107579155143413383917337850012846936675336607484829337243471967210996250839418034788986811185663963886911030162139427511537245683046787391589480306358524992799245431246114578527626172933574114067288555774245893055252678554879085414310103711630220714649262926646357302160071791442526171426268322967777545681588620985000045119978464688886530641338443344816456990549744231709569377192723403086795335195929779158929510089040538011167232051642411887618845185735995793870762096734129072876903409990966710070590911678587795917751076607642925396042093061422780029952026488667715522246441908237819543870321360914940470055365822508503902920524775548124236038527131710572002088024391449043941747452490566134042562700088053741299160152360596924951621798890314699870450173378085830406138426078305422018345898703195817540923454087388879669439713336607352188305481951934703804876389048240040483454782175121334764466694643697508338049085676994790925793745176412665369854962721571513179806299858803795769532263261194233380435672582780425675267076924034385096691717648069852610312417410810725057842704923536658690927114891356019459630563391549605067672541058242807948256222957519346552496187074650860742709506481884115679858926305859592669565277944185230906030145316760221178870580882887525383547643557599413927121024812246257631225361937813501633921376379473667905357839937129991884368156966997995496407246578386170117179730600142649680883275847387701867767212431000523357279028806314053008501542497432145038785437836435642686759579641087234622365564301515163225)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [214859181229299248321684694075144467220740005608385289922529981650223796059745977501494956,9724148582267513058355504137342368970647023277,1187029856234104600385982681645239040225000,20771366402055180401711710380765054,9902717899333058656380080407982212407618187188,3451261559077358889072256901778667467278670333360515864977576800563125,696973397761134109362889677157998586245046,127329077423463715303939077881146180965099767378009701494090173973500719581307037584994232,127329077423463715303939077880744323833431989066475784525356647607900087776345570415259596,15543100271418910559562875717913352168591280132160782513868136893551243931484777361360,2208748597904583215632318476241,5709682307679341316682947077697062921047125972,231610242596550443165941174594525953162830066973789475865223955181501590286312,8544909740056696879266767566960025779627699187990045335314368630924360531144412905796287681048575]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1324399601232771460135677143218667952429479267623695228466856835786952057623164860920182568166473549987356905208036279256759226969965421266776131236124885522564416345148208076395138949689777488279103706590858871143542872228938567735350519694997301414623716314955790892750589898892896772650212826017211438011575427894522408268316653255812057793318772959784328144085920377482489335666044087505787923872666686225763083121396969924282595199835446417340479709718691729945948709797231249198567605055853742765948815092903412765733510301806562922037924548679407319740134693048562548393197991684374197074453807938731223631519480420928926855056057615494075814183855791753234672243195932692372556785077634612148405879672109410106567163419015209395075868118784013826476552883185801491638244304953828020264951940950966797478129571766826752333067637946475592817086993721824232887931724767900319747675711524488014850243701892608547570545337120108401989205674608049198109035899770582414681319000104025731311350816702030278865876609164736094191278357503382556386027760895345252196778934567876068115272533464326519770262916953694041240646065928771003822758153373342231218917870843541637427924005137392227344439760428012764303575314006988348430941690911791181332324695106398778277256759924834904969660851070726182906962294410653656527013813634976780353169056354012944876773504745264784931995161547750008234574484202133804443142333908765692645575986525950307206762808594013178237698707361690802567771412033120179676511002336158117069344415150944601935018734140667803700791955438743443568326153977630837238854700997836653080586016688222102590237789004597376577345812204832064285148146510132908623969785343377641451680430994371095151048778350824937577181430011634259946873216089095027116648195793855499069053156536446456926356794685155040509143183218496018114026881448746399508870479981532870726755157418495831441298896420213190787520540745500026832416288873544583621562736896336310867628379146512167720937821798688721076217254529791670102289770023755881212327299461868097292799802375832718633197897600377890526792817134018352606217390590951631787673987531659770445356879896359610956706140399123499259565227040236700254580151439916372856175449063827737040360169800478592151390900149154751747128839556295215078835438767147293753147747175023699735816325611081829693500275868758505147755659874811110293005437050701234091537172602897336946297932477458604240093339250964918046470696591192550836889197743244200861589175917929686644061295101727488428401098022283317816965769557247447733725371194490519263684478138210275862297193003844240476458502304390657454475383908700087440857306993649148339595922032498444003308428624072505412317519922948470165737764247293535584648753601590597819388651306259137914566821531434055401003050232658914737923030431447288637876647921)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [60212208527737974403078,3351084952804143160,17850382533080668709365656979255355,1584726472981538507796528246845,1301393980296008099628418603436498260078660,2535569614457565388069080412229,696982702600493519017820012839601997623385,1137533498096707745451840290305030476498021988088590461,1187029858181503148604174435494069671833737,1137533498096707745451840290305030476588111572822044812,1295952117392591113813550745191674431877263,2297839175187787240686433874130,421296577035810411263703235080403743564290812177797346796067631366,139590088019492433168769442833036984305649240977672,24502240263406274219309022769819913,14273173909762199323939141288564241091968119062,1187029857937886428213723251794465247736088,3451261559077358889072256901778667467278670323686010182974376367632829,1187011244283419103557686928734492044308931,15745023092866194076272163017518111797342646777,3451261559077358889072256901778667467684476985385355297010990527033852,421296577035810411263703235080403743603924236690765207428664144382,20771346595010123824363310727049727]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1133644082135138241267087241402144880796677003443822210753157458034742018617696726125219926798135461720514120549727323411164839985145814019569583301453674066241460933186149859211945615699778069017171610983775776033045732903993979222306697483304892799953656884029109474225930362287631340157196202434313100754661320331531515679977735906699240422859157868361055568645411713467295975157499144104947779653413116406386033894626336533570568479285444552966895842792546086146864793095347972396913492484935466671646103837841633281328099495756660335060629673021319782985959867931829003436062216458121855636372688563456686049642462192118529898058863384784966328856841727472414600553898545321567803024604506085574572190730295704223376286812378935742843577443174612078450412608281440064815476320869280069709163645613352081845450124698284446787588482327527185558352620153848767625880499593141248684118200976453363763753966452389329763864171373267596253496137664245988582912908375155491853866775974602020305848532882613985377439923980934507802144627812936166755738670384035914975172872041225272969095750585047834742248605274970236549088415735559581208627443154016022927598928916292443342500350453416059262770989475346543465690837806758765163070507351755775901751016711878050762350302998518506550735670505053807181850580196747371913439710286845594376076818018375285375303077132941480881682555538108696139236164676750166008714094374286117948105417420854572169182474903194797915074206917681983355503133468466058831998116571420692602318481863723498876771357747644991607277443379974132494958052982912041584326109001986244715822506461896961916835111331900387957619813228322956663000281945518583338186978931305805077471135917066032159358600692339026125314332264963054687213788243469224441883926889322239817678997501747098978902497678205403782707898405818148033681545545286248465456503910050500850511905094538885113074759289990031779606179273769917372024955611056200038072483424841894832775693751468041699606904963974375994594394536584811428520030834439665736385712106480786354193515053701836685501544187629211607012953751334895615195092676235568059376781860102150459562585732792231446640552463173819262723869569828781932832038936383933846485290919666919350663967381550320979647060771850434692381552541605931872841676868078847495174893329033730709380284884158846601665700431177586186255608611416238812588045244066781643767165751261068514245167380190248551936622898164367044773246459132496434957470239085767707164334368135857042433045094374678720147152386937180605739757135700288146330305781543147472013122255829589373346791264567209574885587508808025409387905172366597823218821918211964324791128606242807026820198780372246501419061433303530343880907978790872305095158985542122861313281966647738371323287102418972946881008521945716642378692567261556458771896553476639898059224393919623007389073576101122720286877615341183184474059075305983724026796569308757807359180)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [46773717464498529025187471349637891679599356457474,144901105725115440444088661122376020538,51427804813941700593713773813525847603062843139261156362564292,1208826538856156389094795525587810258793158,2337458098938293044984031752905,1034583358044331439259095924807168682636000,19311181499672718967606689846801127,1187031187734057101261796801243773986943722,20770772142477224166873189696942830,15543100271418910559562875717864297342948240820168857910900888346563484894978231546653,127329077423463715303939077880744323833431988798823284670714075227507480469116495132668704,15543100271418910559562875717864297342583088521739274186918730295744681598544981308270,7872030919707398011208704509058253592555058130182079240604201316818744349674022348001528116999616043686179696,25802968575980315164379518840102138835453712442589471285274920334563259539263435879290,7847227272127080076896247042436247337420065218300335240082,28272734691961724019279932924009587597046649411073591421892269897901716382,22068054025910383670181719196283807,421296577035810411263703235080403743772304636133693614945737651116,421296577035810411263703235080403743732680883470004529115568026541,1897351107350941230415390102278356608309969249509872225016394014987552099070587822,300364004193980843603906522294823631838321604715985931809630607293416774972335,300364004193980843603906522294823631838321604715985924556075689605641726735280,300364004193980843603906522294823631838310969918404563131926580546496264287153,3451261559077358889072256901778667468982719597345090262907998249431986,421296577035810411263703235080403743732688137024922216890616263603,3451261559077358889072256901778667468982719590091535345220223201194932,3451261559077358889072256901778667468982551206063691266157175527486389,3451261559077358889072256901778667467278640617963869737368271655711670,3451261559077358889072256901778667467278561359573044534007749624902583,3451261559077358889072256901778667468495773373159675654612236546880440,3451261559077358889072256901778667467278561359573044534007749625099193,3451261559077358889072256901778667467278700046339310353309241862108090,3451261559077358889072256901778667467278759465043935086476694012048315,3451261559077358889072256901778667467278561359573044624095136409105340,3451261559077432538671881259619832969047217082149683607036442671068093,3451261559077432538671881259619832969047217088198297580162665100882878,231610242596550447384840194558750998174988038073752055636285558099370788303807,231610242596550447384840194558750998174998671897718334963268788555853031060416,20157087107949290052019832673396287013023994613600013004778083589524702650282977473473,3451261559479436768948532846260406676026745287601603420369777175835586,5500250416675766328523334780987085061165710144290672610288881233572803,104452370333812333891294236134264418548061437655417362644654154001220375653370373187990756585487086532,1897351107350941230415390102278356608309914790373378285098746427852591156334703557,300364004193980843603906522294823631838316952418000683395149624354076619060166,16514582935026048044045841598102189063068768046733558173070948716975570181248101036999,16514582935026048044045841598102189063068768046733558173070948716680314174283723224008,1897351107350941230415390102278356609246709445518031024273914322657711965631951817,332930529291976023566785861828517105922057112433639142486731149505413300106186,69999900590544460834953349052917737246771356036096909813949568575111606032901523424978156845195998155,13918439546541909829221434011568328766735403452225434944807917035724959064760250228701605533135820,1108274900203383894645338393572582463935769377495788054126526504004634488792851757525524591565,44726767588761930701466290244456903599350464701023677921987164719844373454,231610242596550443165941174594525953271733053352444717672016232050513192465359,127329077423463715303939077880744323785542234745092909938953947479936245170366239402636240,421296577035810411263703235080403743564277511632382171658209473489,421296577035810411263703235080403743564277511632382171658209473490,1897351107350941230415390421046411133574490720576577500813599955198306529250653154,127329077423463715303939077880744323833437835652877150404995299684950848005723449981285349,1214272388551312946289798497851092000060393,15543100271418910559562875717864297341121586884418341695766679596240154253786117190635,17688360950410404732143796786836460,18012562555138897019431986244891629,17687845917783084742228982213915631,17525844145781701808674257547047920,18012661590350009419754573004551155,1176142816606555252329142071454884883608564,1034583355853385515835243902209332844704759,10661041265320995329638356966369515531871859707,1285060423195139411832341327766446901441535]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4425785491926851956718979416487659731814641226108889500090111001816630998520867440340484225973202512480542978768779419301970394242166581644213372620040880298095923929351597002455595463576991675327132033988696510419444006408952293058685778902284609842675333563277533927375026607510109074075248531670903370792973573695145931662261912875046415366301587771736220192220405023647384125940867902579937307714834174396359028619447903638407207286162471183574532241749079785836065013613772884883423628843734371833393019418658722642705522747688116671325892436111655750083575826078937799072672767772666364187090296311632952978897030608122865512638286561373943846463436897026327172410781430693317204198924431976401584003272308909350639442809834004583697556709014042430204495175717893775631803601595328914228987202932553354359676419932636103127311938482211235932341390354293927715032310716900945263520763945296638211885307834490024283949637086856576660483224757737090839918299366508229912939557587047966671685517286690793850637323912412185459974335751592250755453307519999339308654638453155526695929578176610994771265555223639621201532558357077701927075887278317553780113180597869726302721228142016372874596681699465512762783952241572748142854883753065950518999120534937675440554164698870278338032624950874490502169337564360640314062851305563147823616024020383914126503740877325164614250055731651235342251336984697712069917937461112003227130166166827591681470561487394133041758333814303467923928298492483350092508313616879738828893533770254141246569288287366043668363944069896974324688961909841817623668661553257312990087986360184433232154961746933409915928275844608266446595927759315720771013345682145008130390923339648649683163365941247240563145004107080772757133719867010248445720523078496948772551075352686575170257338002914156026903752779583652221266175257924509524268477721823234804307178281374347545993505001866239481749628490299217906392768051249257339264567703022134919098478288182752072211763404677057176256222655449939612432510101321140484252315226619296716746414218456052824162438556591143659383386265500406576807623752679406525005173607275406547583694908867007690089832304070818143569416606870275023166493839189657689649397173649917637815884303096197563260172756216516781561076819015786062843852380289142146536789000432090556322691512969006468720106940304225617251216181206953237139446659967442715531300923438663522886338702798412113889182062020822260124503678372586358341421058447705173976094732209882532067934757767043874367170576254458109592156550152865159848155556996572210913115370519217740148832962477022610899460474884238554258481455949848556682978922069698832649004085600497437097312957231515808404397390915601482660954819615820042203905637622788976202811454587677591498372575451165221130090598374273349825362291516142234577017919717942304447476877527111542905062748248299498708652279074313817661402857883478887171024802500628879823427454651231040955827264047200240750437511838466983401546224107631281620295625043688101710564035936842621636445932198136584249671426691051140866189840218112422272477301097496)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1285060425467036682489814633910243285021702,87500109223226031022366146363249768190517073213781678421576839587933762799428041532511022986134205455,1897351107350941230415390102278356609246676778410644315290511368199833741444035601,1187029856234074882567057119792423817196576,625365657896137116828657624963628076468289509616241651132668458020,1897351107350941230415390102278356609157495582334144662482448772226244712560211023,2734777589671055821566218323139768157816101132109730082013869783997211173508756581,28272734691961724019279928539370843891946542773082135516441758954277975278,81488440582245219724739362025733046634782130976016,1764200484583088414423777905240402633651536721008124672976352432129165966492689064141659714930,9724301044721388154421747974515217103959373182,28272734691961724019279928539370843905905059390942076023812202128323524091,10348732783362005541268413174394841822791480828,28272734691961724019279928539370843891947029620262654864778486949307889149,231610242596550443165941174594525953271732388738516159527243344286866620167679]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1559981154550184687281730656055345711017842974566775026707910947427955434585531766435039562114625726127661276077049368456666792062125195394699574945472837259504766605925258094798626843998004055445374189239148040577919733863181395902886766940741993598787336833225509510595932854002405008867165830010355550260389765563248621929444127006224631404499885800415002413499426468519309621476645660230156290602905306195343167517065541840409023422377262632613750625191168916780932799391968225193438661949786705755141610169342903226395013095538147515823783930067652696613362196709153105821581382288072124560786612751788250581176886073441979603326506603291341005218056904339630815678101652970280843126990968826316502725479734673788118057393789253182639043197983275544452746514709470265174045726081367203979491968106398488678219119082701050060016068731265492486082835939947069798779833440287441435797935032365971009737755968361352363401040561704099037164640165365679760231189442342030050315676985161274043555069836572851001492358989932435132339322359098463725373292444865994810942353056049463525123214730879782803321442364117365870849771157985863604307963155679154857227407900879604148260981262414371022510359283445486190583227550230631801060633483069080083636388053251069635829850741755533550580700441122174083913079530129195192090465559586427200165412791894163110353639472390204592861639711751127645718443798219685559335191897450616141339489022591577326085426306303629461774226829475662096857730849632052694648689426178160264256346356032186261072185984122482608574057431769303116051988153897986599631486847580162859596454120128997138512697005239091020155866962055150734632617858179873464779199798787799522791279491877169858016558205390166049121725900905873331383262477456121094659196001035333408002997627950485864473484594441035512063311640229778576712636290095128717616519495248957320295783341100080153410150403729460773246766228068950153660994549186717208047975412366074523988288022798184861410165240168360694626947977585824432245365975213755044212155938094172180240189729201658379486576833934277822527445713596806479520834908000945600190918022181769491480844335292140085050813726365775999088866076649462154284258430116597368219259879523499896368412519605965801944265752528695908505643074605222682733777505546936586993075731149558301271652853071076609671296939671674520836368511232503486393850914311194725207468817956291886595870912030932170931700416224445091930197468652358743471570005342614098211843236330159085730484839707709886764644800070002834542369529979955665038690763444140805457393138432773694755194635600333576469622460001022764404452855339424437476273302377623535746510813188753321731315590004122961616119988027316967983723125476682737502226386366218658128454503988954351139031758005312513150343251993181402910063692363704346735934787788101787257198809421829581575623729083767548706934)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [268530017900649823865347968267371591259,1303838312317474828597382064116373676205744431294038041724988605347177195875504959991117821583,124962442171621311898807423658462295751,421296577035810411263703235080403743564285975293548934405321963289,13918439546541909829221434011568328766735403452225435435440648280243260627702994794928427248269084,1352719217363522224997551876181707843261975523597945487783878970670026726539378521990454720289,2535586523479900099315469006628,2337514919484832745819049703205,17688360950410404732077826089170726,28272734691961724632361964927764420891843146213250614442680710174325094186,144901105497323588454614486901351790379,119643501620653125369217164322420832046,79660046779984514257346162459358674259080962127668,1897351107350941230415390102278356609246660441531771184749990026360770360584189762,1897351107350941230415390102278356609246682219603254144633200896584733624558204741,15543100271418910559562875717864297342948776168741327783522781059636395711343111190343,40640933751461916939304914773988904531501112179325953815842218159729325898,156867727638886949546559791358499108686,6092208796981668222254389480444423637624483288937226921069299377530060656794329952190322679516040051684685652,10080231905554047466057278544913573098281840440401750300267510166820901666558801421957191493400410,24346796922599627287544566129662320510994374193737179747551938755347061911371194840925,15543100271418910559562878530079449550478116552322860345567100725276291307705473742714,3451261559077358889072256901778667467603347333669465438432718402140043,1187031185462060773637565009085193029171104,2139379227073022200921264502689,28272734691961724019279928539370843905905384107566141031599949222708295601,9724148595562551622041622991608912200768174004,135287463403733385576823534376072286001133540650747527345397039495913672539916051495139287,15543100271418910937048209613404000027724786898920019824912497930780282446123192858622,3853604909526856067627791866832668827901472952782187958363373658914759074679071916893628629981511791145999922516669413375]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1298988756097431128626000267448376827527885754712776641328247771119235017019467557066047299659783860276916996124702695129378490685873017229630114215379121301172793101226582177447308413642257984965631178156808386276259396683391015944617933892218845413253374185573768682982147097559109656121799201247892606030426515345537756992221263876789951164369286182936904042478102011623966929928313842409061912308516501308699703649877035572149212716006003985522226048686805530998164935529527239613850289959863631072749351247180826555854161984718354685080725090942197562088053783224244374829230660234970909697955901472449302678334282835604102919773206102982728935470996453765843524667459608390520833680688897860796027943174900055766833173366614736659217458492853883835773996994393819995997818200622265632188826710545537191440004191341314852830087881630537502389598116739154929811798869193196457794419121789572790368831361995620671086406683009203942257837831171999869047755463709003370678475969057057104138527062497626832406979625381794008366650178278141191618850534350279200528075016167016878215721599380159372624682556143589746713393915137060830184698399916777794835198162576738482149335954360952747040252401960491734357579071918216547897844631118470741827872580425441282440285849148186776616145931563241877721744783694386755061565012364779435124285323843827289824366572367529902225655581089931668399128974304971201980394022189326027452834736077457581322173524196157532872046614028403100053197734246379346510719680390338822331601476224700951673510738252328128807663273302536746281362021418014996258816660814631268144535556174820645722759479527515286975664553505689955098408246974465237209026598324151769575327236882304799312744077767580564673519651945123634099987373467281068722068752850473038527677679271668896596207028999131277739189073026001660793784911790073789667307259482868826515971607246797241616987516103208102642769868494048681432575939712620484167800220588209085685200174537467215180162848781954066610014839962093018472973101534689300327777856044270496429123833486812456968964816594349157014197052651089907601636492876155547602971629649292932465264934126418198747474924618073940628663884409279987223896524661264858509401116814942968070843650876946558553254514222228800375923959055277426970716468921861777164395484608281765417931703480758835781179266633134872374154279658451998642019064148675873356872510129943317464371629763305261639884719579580065728728055408089315079103204675700894695046882272657114211181280239302349801966333295963746507933668798847472853711800503094572553724834903190632887142408056848543174157551043143301161595310866585365169455442343680347434721557034875885607341144067658427733623866218924426132152350095910549795064114762795446118199119927413273952346212194125934193519403176060004239750505425531341348685962605018119316395576213854908267896410802225275025556609178620133966170826594668200432293868)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [421296577035810411263703235080403743603924235067073395785588062580,4745371909995548414272658358550535402303701723685247419442707521124728,5709426375457951992979013502305279861953149305,3451261559077358889072256901778667467278561361992962496832229851314665,28272734691961724019351775959995862791796787995913027317704707569881758207]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 643967678380358700784551157682609232961746381238690981723368734570896196862932047220310281688283151932810468297600067298132498669015869327390688724665028121373166285681775001479402563115814573101042411229380173716676604956748232805190338765613640264625967054911219460034556817347684125459805622877495595180837157940239867772514810894225839986956016269587670324448946013569350916293590520622197728142994416836738473433288684066347084727622249657358928610542274456241342742989939718553047354825724132145723383150652178489978252138220346670200847798644743562673062996487094973507778997140382586730234525325376104729210480144016946474403131847557960078662661762007725083227928715891940509470478244538744368126211214178018775537754152669302134714919165224649732154168322771071915251458960481253088926152750920606959370828537108104448553290518096051761224718245830278571152386750418201193458735165583431584460241156258233467136178548571994828309662582529210255507503165364494940586007688085543031987176866871089428259600972022550264982162815634824800353894987523874230834524957484412370873769384383226760171641229127492936996168749026140611971942730311810461592583027891414003750262972286522245793289708675611904997256326423358757369197807026540611864736419291016306513495080877228712274077614387148933458118921594774189659533277749399851322306488329378965880960924672294226110048033211210959149743426581036123263870014309267918063233989423429371238257973574747888792196972697612824203640108803020826141944414143787436395034688729006730344035112275033256086423593809407180549524649638807985793222152123076470934106710399028980565227652573100304607696510854603964209777726794544974485058203516078747157895722184623449320013081165748276760752064687324777651093699986696285147488091685583947182456970474775798316872155506720610921560537731941459268425380490213072219683901786212752403506683752503520734918288736222087953504835958397999658826299158631101033899588592051065134117713147325369921659173112129073057849070066093860982070734732479617820528761812545412673493972118213442645982985635700863619093082606756360971217719119872066810550677305345955621219560395253201963897785236487158143678020237876839440164269756692926675175132539124244007551160372818648532547567053295273807826771704098174179997365228106384798463576623730113841391405760372136184523322555900285984483214454417708280500955911363607485024196356684257510352209164028277593418578205226281413853561343249420312401859815819777876371627613979159133513467252425197128525796493281245948081693245301815703842827174057490363194037499223578513921956332026344320290114748048079830517727425710751791413934996995867935269680957005482982648595781844513229719208656180688478629395948806018126959567978390178981779137524033)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6277808204826867748256075904971416943733059014581239429959]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 328 s21 14848 (Replay.Compact.unpack 328 14848 19648036696662050531337279147955331062611065635546598169098226736654775348119849741701610985222752170345248409552612143567078839232423036414060408468320126224302287001623562400502854467672946531509989630586608517274244866029111038195832080040088029869815488962805053095279024763071226015057146218861839773603959491471278907317246071016579144505109726747019349349294969513416079471868518421285324512247710357470674855107308895195749624795190466360132099288599397176411572644185728393657202514973725112858054741983771947290104340540499149039505881234141725062402927861022125309555459728283701870060372634690515959768390575966036302074804730339887077086949959188392249176126599978902311310648878321368481679905729687306312410216321947319548013216476408985155095657203890210988832472806203110122183596623427712351034150680634148162470433421633720585177223313249352212215455982159350330581773877758352987240236412409355269254184810663525788040973072402619863621996222709491661954183448457359870420091508479589713490873987599456854543194778295609079830015927702285675725195384999807867751108715566292097532981756915931323077671948155386931024355947558232575847815974987082003722488783452885448789533202727258330629462466553145597005035145210782489462649307365857158764915087473378862471400921627851833050167182723327272855865752801088599931045424493694340845564187494074388089556727538027681602197127164717738765673258736859007999712720928100906132989959050397640125090861999901194201441631689584784804021025700403127008990324753835321018739502348007734900043847254750166919793592785752210352046677430063419973172829180431099453351005556988341442487501670469106860687988643518640095670385528396094516056887547377366744207623890020341580362101358478774195917702850324)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert000356.Roots f) : Sat f 115792206567425340030221919006252407858892144711709627748817133718038424584192 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 15175
  rw [show get s22 15175 = 115792206567425340030221919006252407858892144711709627748817133718038424584192 by decide +kernel] at h
  exact h
end Packed000356
open Q7.Orbit000356
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have bit9 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 12 = false := by
    have eq : assign z 12 = true ↔ Seen z 11 0 := cell (x:=11) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (115792206567425340030221919006252407858892144711709627748817133718038424584192 : Nat).testBit i → i=24 ∨ i=30 ∨ i=44 ∨ i=65 ∨ i=92 ∨ i=120 ∨ i=125 ∨ i=128 ∨ i=160 ∨ i=188 ∨ i=218 ∨ i=232 ∨ i=236 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792206567425340030221919006252407858892144711709627748817133718038424584192 : Nat) < 2^k := lt_of_lt_of_le (show (115792206567425340030221919006252407858892144711709627748817133718038424584192 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792206567425340030221919006252407858892144711709627748817133718038424584192 : Nat).testBit i.val → i.val=24 ∨ i.val=30 ∨ i.val=44 ∨ i.val=65 ∨ i.val=92 ∨ i.val=120 ∨ i.val=125 ∨ i.val=128 ∨ i.val=160 ∨ i.val=188 ∨ i.val=218 ∨ i.val=232 ∨ i.val=236 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
