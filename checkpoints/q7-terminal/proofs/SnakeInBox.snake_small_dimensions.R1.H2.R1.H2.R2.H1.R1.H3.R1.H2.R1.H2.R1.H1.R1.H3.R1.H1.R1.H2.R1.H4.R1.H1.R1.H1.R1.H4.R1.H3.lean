import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit012456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 18 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 18) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 18 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 18, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 18, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 18 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit012456
namespace Q7.Orbit012456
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
    (ports : Ports p a b c d e len = [0, 18, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit012456
namespace Cert012456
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
end Cert012456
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
namespace Cert012456
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9866092675) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379)))))
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1122313)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))))
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 6198790635083801870468) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558)))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217805837))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)))))
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113811198828687) (leaf 6420178585566483398790)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 26939175854093) (leaf 44531361898509))) (.fork (.fork (leaf 18143082831881) (leaf 26939175854089)) (.fork (leaf 44531361898505) (leaf 44533509398543)))) (.fork (.fork (.fork (leaf 26939175837705) (leaf 44531361882121)) (.fork (leaf 44533509398541) (leaf 26940249612297))) (.fork (.fork (leaf 44533509398537) (leaf 44533509529617)) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 79724190736521) (leaf 88520417992845)) (.fork (leaf 97316511015053) (leaf 114908697059469)))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 97317584773263)) (.fork (leaf 114910844559503) (leaf 97316510998665))) (.fork (.fork (leaf 114908697043081) (leaf 114910844559501)) (.fork (leaf 114910844559497) (.fork (leaf 114910844690577) (leaf 6493974569610265067656))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039090167811)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459)))))
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98416425328771) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 29138736029715)))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 46732801122323))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283)))))
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136283269)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060)))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (leaf 47830433718291))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371475) (leaf 47832447049751))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622)))))
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 31337759301653) (leaf 18143619768329)))) (.fork (.fork (.fork (leaf 31338296188951) (leaf 48930482233367)) (.fork (leaf 31337759301641) (leaf 48932092846103))) (.fork (.fork (leaf 18143619751945) (leaf 31338296188949)) (.fork (leaf 31337759285257) (.fork (leaf 48932092846101) (leaf 31338296188937))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48932092911641) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 88520954929289)) (.fork (leaf 101715631349911) (leaf 119307817394327))) (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 119309428007063) (.fork (leaf 101715631349909) (leaf 119307817394325))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119309428007061)) (.fork (leaf 101715631349897) (leaf 119307817394313))) (.fork (.fork (leaf 119309428072601) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50029859659795))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (leaf 85232590957989897410068490)))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120407194820755)))))
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))) (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 33537319477269) (.fork (leaf 51129505521685) (leaf 33537319477261))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51129505521677) (leaf 51131384602653)) (.fork (leaf 51129237020685) (leaf 51131384569877))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397517) (leaf 103914654638235))) (.fork (.fork (leaf 121506840682651) (leaf 103914386186389)) (.fork (leaf 103914386186381) (leaf 121506572230797)))))
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 88521223348365)) (.fork (leaf 103914654638221) (leaf 121506840682637))) (.fork (.fork (leaf 121508719763613) (leaf 103914386137229)) (.fork (leaf 121506572181645) (leaf 121508719730837)))) (.fork (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022454295))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 18144022421519) (leaf 34636831121431))) (.fork (.fork (leaf 34636831121423) (leaf 52229017165839)) (.fork (leaf 52231030448159) (leaf 17044242358287)))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 34636696838159)) (.fork (leaf 52228882882575) (leaf 52231030431767)))))
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52231030431759) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 105014166282391) (leaf 122606352326807))) (.fork (.fork (leaf 122606352326799) (leaf 122608365609119)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 105014031999119))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 122608365592719) (leaf 7010483411371519295630)))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673)))))
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 87045020344130017658339344)) (.fork (leaf 87046200935750735069642768) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 123705863938201)))))
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 7084274890716363292816)))) (.fork (.fork (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671624741008))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013)))))
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)))) (.fork (.fork (.fork (leaf 38) (leaf 166)) (.fork (leaf 3154452519) (leaf 3691323431))) (.fork (.fork (leaf 3691372583) (leaf 6912598055)) (.fork (leaf 6912663591) (.fork (leaf 727939572700659322220980748294) (leaf 11745435815))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12282306727) (leaf 15503532199)) (.fork (leaf 12282355879) (leaf 15503581351))) (.fork (.fork (leaf 15503646887) (leaf 69519950026402713170100358)) (.fork (leaf 1384489) (leaf 26940786663461)))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 57727112241189) (leaf 31339370061863))) (.fork (.fork (leaf 26940786663433) (leaf 57727649128487)) (.fork (leaf 31338833174537) (leaf 57728185999399)))))
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 97318121824393)))) (.fork (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 58827831877675))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90067113590792198824411146) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 129205167038635) (leaf 129205167055019)))) (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 26941055131661) (.fork (leaf 59926672416811) (leaf 24741897609229))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 33538393350181) (leaf 26941055082509))) (.fork (.fork (leaf 59926672416805) (leaf 59926672416781)) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 103915728511147) (.fork (leaf 97318390292621) (leaf 130304007577771))))))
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
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (leaf 97318390243469)))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 103915728511117)) (.fork (leaf 130304812916909) (leaf 130304007577741))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 130304812884109)))))
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349415)))) (.fork (.fork (.fork (leaf 34637904994343) (leaf 26941189316623)) (.fork (leaf 61026184060967) (leaf 34637770743847))) (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)) (.fork (leaf 105015240155303) (leaf 97318524477583))) (.fork (.fork (leaf 131403519221927) (leaf 105015105904807)) (.fork (leaf 96218744414351) (leaf 131403384971431)))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 8781505959783715651726))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))))
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 62126769446929) (leaf 91880723694654925561987088)) (.fork (leaf 91882494582086001678942224) (.fork (leaf 91882494649641645491159056) (leaf 106114751783085))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 132503030849681) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 7084346957107568115856)))))
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 8855234388183685070992)) (.fork (leaf 8855301943827497320592) (leaf 8855301943827497287824))) (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225878437907) (leaf 92484965266054652776169490))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163411))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 6863008549520194945170)) (.fork (leaf 1482805) (leaf 33538930286643))) (.fork (.fork (leaf 31339638579237) (leaf 31339638579221)) (.fork (leaf 33538661834789) (leaf 29140480991253)))) (.fork (.fork (.fork (leaf 33538930286629) (leaf 33538930286613)) (.fork (leaf 64325524332597) (leaf 31339638464533))) (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 103916265447603))) (.fork (.fork (leaf 101716973740197) (leaf 103915996995749)) (.fork (leaf 99517816152213) (leaf 103916265447589)))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 134702859493557)) (.fork (leaf 101716973625493) (leaf 134702591025317))) (.fork (.fork (leaf 134702591025301) (leaf 134702859460757)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 31339772796967) (leaf 34638441930791)) (.fork (leaf 31339772698647) (leaf 65424767508519)))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 30239992635415)) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (.fork (leaf 65424633159703) (leaf 93696104730989123407855638)) (.fork (leaf 101717107957927) (leaf 105015777091751)))))
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107859607) (leaf 135802102669479)) (.fork (leaf 105015642841255) (leaf 100617327796375))) (.fork (.fork (leaf 105015642742935) (leaf 135802505322663)) (.fork (leaf 135801968320663) (leaf 9076653869361651925142)))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593)))) (.fork (.fork (.fork (leaf 94298575369917379513745432) (leaf 94300641405253634983526424)) (.fork (leaf 94300641436780481776779288) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (leaf 136902151184567)))))
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 106115288604825)))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 7084382990303170461848))) (.fork (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008)) (.fork (leaf 9150418326558640242840) (.fork (leaf 9150449853405433495704) (leaf 9150449853405299277976))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 34638710399019)) (.fork (leaf 33539064487963) (leaf 33539064422427))) (.fork (.fork (leaf 34638576115755) (leaf 34638576115739)) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924883483)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105016045559979) (leaf 105016045559963)) (.fork (leaf 103916399583387) (leaf 105015911211163))) (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (.fork (leaf 35738222026781) (leaf 68723839311931))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 95509714830349899919687724))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95509714830349899919622172) (leaf 106115557187765)) (.fork (leaf 106115557187757) (leaf 106115557187741))) (.fork (.fork (leaf 139101174472891) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (.fork (leaf 103916399599773) (leaf 139100906021037)) (.fork (leaf 139100906021021) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (leaf 139100905906333))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412)))) (.fork (.fork (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211743)))))
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 96111964126363120197550110))) (.fork (.fork (leaf 96114251527134608856891438) (leaf 96114251527134608588390430)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691405495) (leaf 106115691405487))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)))))
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588751483038)) (.fork (leaf 9371810785588483047582) (leaf 9371806279240076607646))) (.fork (.fork (leaf 1581121) (leaf 35738356260921)) (.fork (leaf 35738356260913) (leaf 35738356228145)))) (.fork (.fork (.fork (leaf 35738356228129) (leaf 70922862583865)) (.fork (leaf 35738356162593) (leaf 70922862583857))) (.fork (.fork (leaf 70922862583841) (leaf 70922862567473)) (.fork (leaf 35737953509409) (.fork (leaf 70922862534705) (leaf 70922862534689))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862469153) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 106115691421881)))) (.fork (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 141300197744829) (leaf 106115691389105))) (.fork (.fork (leaf 106115691389089) (leaf 141300197744825)) (.fork (leaf 106115691323553) (leaf 141300197744817)))))
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197744801) (leaf 106115557171377)) (.fork (leaf 106115557171361) (leaf 141300197728441))) (.fork (.fork (leaf 106115557105825) (leaf 141300197728433)) (.fork (leaf 141300197728417) (leaf 106115288670369)))) (.fork (.fork (.fork (leaf 141300197695665) (leaf 141300197695649)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))))
def RootsLRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRL
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (leaf 1630279)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630687899719)) (.fork (leaf 56630687948871) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127008023060679))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 7896134315035445444742)) (.fork (leaf 8486430125394151096454) (leaf 8486466154191170060422))) (.fork (.fork (leaf 8486466157489704943750) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 57729259987013)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 48933703852101)))))
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 44535120437257)) (.fork (leaf 57729259970569) (leaf 57729796874249))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119311039013061) (leaf 128107132035269))) (.fork (.fork (leaf 114912455598217) (leaf 128107668906181)) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (.fork (leaf 128107668971721) (leaf 128107132035209)) (.fork (leaf 128107668906121) (leaf 8560262142083443769540))) (.fork (.fork (leaf 7969930299079227113608) (leaf 8560226109437932765320)) (.fork (leaf 8560262138234951729288) (leaf 8560262142083443769480)))))
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 5302231115))) (.fork (.fork (leaf 6107537483) (leaf 7181279307)) (.fork (leaf 6107553867) (leaf 7181295691)))) (.fork (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 14698537163)) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 70730204155725631133859978))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 59928551710733)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541)))))
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232238784587) (leaf 61028331806795)) (.fork (leaf 44535523139599) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 114912858300615)) (.fork (leaf 122609573945547) (leaf 131405666967755))) (.fork (.fork (leaf 114912858300559) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (leaf 8781650092566125265038))) (.fork (.fork (leaf 1712209) (leaf 53331750412361)) (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62128917192783))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)) (.fork (leaf 101553901350691461298487312) (.fork (leaf 123709085573321) (leaf 132505178595529))))))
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
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))))
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)) (.fork (leaf 8855446076609906933904) (leaf 8855446076609772716176))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (.fork (leaf 63228026216531) (leaf 63227757748243)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51132995625029) (leaf 51132995624981))) (.fork (.fork (leaf 46734814781461) (leaf 51133264076869)) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510599237843) (leaf 119311307530437)) (.fork (leaf 121510330785989) (leaf 117112149942421))) (.fork (.fork (leaf 121510599237829) (leaf 134705007239381)) (.fork (leaf 121510599237781) (leaf 134704738771141)))) (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 52232775720983)) (.fork (leaf 52232641470535) (leaf 47834326425623)))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (leaf 122610110882003)))))
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804653084887)) (.fork (leaf 122610110881943) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 135804250415255)) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571270) (leaf 8191327264458147414166))) (.fork (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734)) (.fork (leaf 9076798002144061472918) (.fork (leaf 9076798001593970114710) (leaf 1777753))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882121)))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))))
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 1794139)))))
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398278219)) (.fork (leaf 51133398212635) (leaf 67626341195851))) (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 138003676356811))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 53332555816989) (leaf 68725718605909))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165)))))
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (leaf 53332690034775)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855)))))
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825364451415) (leaf 52232909938719)) (.fork (leaf 69825364451359) (leaf 69825364418639))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579599)) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161194654))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018385)) (.fork (leaf 70925010329681) (leaf 53332689952801))) (.fork (.fork (leaf 70925010329633) (leaf 70925010313305)) (.fork (leaf 70925010313297) (leaf 70925010313249)))) (.fork (.fork (.fork (leaf 70925010214945) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212121) (leaf 123710025212113))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345490653) (leaf 123710025212065)) (.fork (leaf 123710025179345) (leaf 141302345490649))) (.fork (.fork (leaf 123710025179297) (leaf 141302345490641)) (.fork (leaf 123710025113761) (leaf 141302345490593)))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 123709890961569) (leaf 141302345474257))) (.fork (.fork (leaf 123709890896033) (leaf 141302345474209)) (.fork (leaf 141302345441489) (leaf 123709622460577)))))
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 141302345375905)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63229100089443))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606435250403) (leaf 8634112179769926238370))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (.fork (leaf 59930162520101) (leaf 55531981545509)) (.fork (leaf 59930430971973) (leaf 59930430971941)))) (.fork (.fork (.fork (leaf 57731139018789) (leaf 59930162274341)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))))
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132933) (leaf 130307766132901)))) (.fork (.fork (.fork (leaf 128108474179749) (leaf 134706081079493)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 57731273482279)) (.fork (leaf 61029942616103) (leaf 65427989127207))) (.fork (.fork (leaf 57731273252903) (leaf 61029808365607)) (.fork (leaf 56631493189671) (leaf 65428391780391)))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798918)) (.fork (leaf 128108608643239) (leaf 131407277777063))) (.fork (.fork (leaf 135805324288167) (leaf 128108608413863)) (.fork (leaf 131407143526567) (leaf 127008828350631)))))
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394310) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 57731273498697) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 108807751456828358694338600) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659657)) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))))
def RootsRLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRL
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930565173323) (leaf 67627280851019))) (.fork (.fork (leaf 59930564976683) (leaf 61030076801099)) (.fork (leaf 67627415068747) (.fork (leaf 61030076604459) (leaf 58830516477995))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765)))))
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))))
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929895) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324327) (leaf 69826438324271)) (.fork (leaf 69826438291535) (leaf 69826438094895))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773485287)))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773255855) (leaf 9372026984762366017742))) (.fork (.fork (leaf 9372026984762366017710) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)))))
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129856913457) (leaf 62129856716849)))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 70926084186193) (leaf 62129722499121))) (.fork (.fork (leaf 70926084153425) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 132507192107185) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 141303419363537) (leaf 141303419363505))) (.fork (.fork (leaf 132507191877809) (leaf 141303419347177)) (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 141303419347153))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419347121) (leaf 132507057660081)) (.fork (leaf 141303419314353) (leaf 132506789224625))) (.fork (.fork (leaf 141303419117745) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219))))))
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
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))))
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 139104933028053)))))
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660215895)) (.fork (leaf 65428660084791) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376855)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 70926621139001) (leaf 66528440295513)) (.fork (leaf 66528440295481) (leaf 70926621024313)))) (.fork (.fork (.fork (leaf 70926620893241) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956299961) (leaf 136905775456473)) (.fork (leaf 136905775456441) (leaf 136905775325369))) (.fork (.fork (leaf 141303956283625) (leaf 141303956283609)) (.fork (leaf 141303956283577) (leaf 136905641238745)))) (.fork (.fork (.fork (leaf 136905641238713) (leaf 136905641107641)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 141303956054201) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))))
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (leaf 2072701)))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732019293)) (.fork (leaf 68727732019261) (leaf 70926889492573))) (.fork (.fork (leaf 70926889361469) (leaf 68727329366109)) (.fork (leaf 68726792364093) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (.fork (leaf 141304224719085) (leaf 141304224719069)) (.fork (leaf 141304224719037) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 139104664527069) (leaf 139104664527037)))))
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664395965) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243663455)) (.fork (leaf 69826975227967) (leaf 69826438225983))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)) (.fork (leaf 141304358985951) (leaf 141304358985919))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953183)) (.fork (leaf 141304358953151) (leaf 141304358887647)))) (.fork (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140204310257855)))))
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 2105473)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969585)))))
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (leaf 141304358904001))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3318163)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3375365))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391749) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3522821) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3211529) (leaf 3227913)) (.fork (leaf 3293449) (.fork (leaf 3178765) (leaf 3195149))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244301) (leaf 3326221)) (.fork (leaf 3162383) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3293455)) (.fork (leaf 3326223) (leaf 3375377)))) (.fork (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (leaf 3490065))) (.fork (.fork (leaf 3522833) (leaf 3358995)) (.fork (leaf 3178773) (leaf 3195157)))))
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162391) (leaf 3211543)) (.fork (leaf 3227927) (leaf 3277079))) (.fork (.fork (leaf 3293463) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3424537) (leaf 3473689)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3162395) (leaf 3195163)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3293467))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3473695) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3244321) (leaf 3178789)))))
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195173) (leaf 3309861)) (.fork (leaf 3162407) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3260711)) (.fork (leaf 3309863) (leaf 3326247)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3162411) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3260715)) (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3375405))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3506477))) (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3522863)))) (.fork (.fork (.fork (leaf 3178801) (leaf 3211569)) (.fork (leaf 3244337) (leaf 3309873))) (.fork (.fork (leaf 3326257) (leaf 3195187)) (.fork (leaf 3277107) (leaf 3309875)))))
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183)))) (.fork (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3178809) (leaf 3211577))) (.fork (.fork (leaf 3277113) (leaf 3309881)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3244349))) (.fork (.fork (leaf 3211583) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3293509))))))
def RootsRRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRL
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3375433)))) (.fork (.fork (.fork (leaf 3408201) (leaf 3424585)) (.fork (leaf 3457353) (leaf 3490121))) (.fork (.fork (leaf 3539273) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391821) (leaf 3457357))) (.fork (.fork (leaf 3457359) (leaf 3539279)) (.fork (leaf 3178833) (leaf 3211601)))) (.fork (.fork (.fork (leaf 3244369) (leaf 3342673)) (.fork (leaf 3277139) (leaf 3342675))) (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749)))))
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3408215))) (.fork (.fork (leaf 3424599) (leaf 3473751)) (.fork (leaf 3490135) (leaf 3539287)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3391835) (leaf 3440987))) (.fork (.fork (leaf 3490139) (leaf 3539291)) (.fork (leaf 3178845) (.fork (leaf 3244381) (leaf 3277149))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162463) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))) (.fork (.fork (leaf 3195235) (leaf 3228003)) (.fork (leaf 3309923) (leaf 3342691)))))
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3506533) (leaf 3539301)) (.fork (leaf 3359079) (leaf 3408231)))) (.fork (.fork (.fork (leaf 3424615) (leaf 3506535)) (.fork (leaf 3539303) (leaf 3178857))) (.fork (.fork (leaf 3359083) (leaf 3391851)) (.fork (leaf 3441003) (.fork (leaf 3178861) (leaf 3162479))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3539313) (leaf 3359091)) (.fork (leaf 3391859) (leaf 3424627)))))
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473779) (leaf 3506547)) (.fork (leaf 3539315) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3506559)))) (.fork (.fork (.fork (leaf 3539327) (leaf 7)) (.fork (leaf 135) (leaf 11))) (.fork (.fork (leaf 139) (leaf 1179664)) (.fork (leaf 1245208) (.fork (leaf 1277980) (leaf 1294366))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35) (leaf 163)) (.fork (leaf 1409068) (leaf 1474612))) (.fork (.fork (leaf 1523770) (leaf 1572928)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1638472) (leaf 1736788)) (.fork (leaf 1753174) (leaf 1835104))) (.fork (.fork (leaf 1867876) (leaf 1966192)) (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))))))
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
end Cert012456
namespace Cert012456
open Q7.Orbit012456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 18, 36, 56]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert012456
namespace Q7.Orbit012456
open Cert012456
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
end Q7.Orbit012456
namespace Q7.Orbit012456
open Cert012456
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
end Q7.Orbit012456
namespace Q7.Orbit012456
open Cert012456
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 18 36 56 = [0, 1, 2, 4, 5, 6] := by decide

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
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit012456
namespace Cert012456
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 8] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 11] (by decide)), ⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 13, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 21] (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [1, 13, 37] (by decide)), (m.upC 5 1 [1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 23] (by decide)), (m.upC 7 0 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 3, 15] (by decide)), (m.upC 7 0 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [5, 3, 23] (by decide)), (m.upC 7 0 [5, 3, 39] (by decide))⟩, ⟨(m.upC 7 0 [5, 23, 39] (by decide)), (m.upC 7 0 [3, 15, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [3, 23, 39] (by decide)), (m.upC 7 0 [15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 15] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 15, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 23, 39] (by decide)), ⟨(m.upC 7 1 [15, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [10, 0, 24] (by decide))⟩, ⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)), (m.upC 8 1 [9, 10, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [9, 0, 40] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)), (m.upC 8 1 [10, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩, ⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [8, 11, 13] (by decide)), (m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)), (m.upC 9 0 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 41] (by decide)), (m.upC 9 0 [8, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), (m.upC 9 1 [8, 11, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)), (m.upC 9 1 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [8, 13, 41] (by decide)), (m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 8, 14] (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 26] (by decide)), (m.upC 10 0 [11, 8, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [8, 14, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)), (m.upC 10 1 [11, 8, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 42] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [8, 14, 26] (by decide)), (m.upC 10 1 [8, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 15, 27] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 27] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), ⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 15, 27] (by decide)), (m.upC 11 1 [10, 15, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 15, 27] (by decide)), (m.upC 11 1 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [15, 3, 27] (by decide)), (m.upC 11 1 [15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.sepC 12 (by decide)), (m.upC 12 0 [13, 14, 8] (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 28] (by decide)), ⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)), (m.upC 12 0 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 8, 28] (by decide)), (m.upC 12 0 [14, 8, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)), (m.upC 12 1 [13, 14, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8, 28] (by decide)), (m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.upC 12 1 [8, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 29] (by decide)), ⟨(m.upC 13 0 [15, 9, 45] (by decide)), (m.upC 13 0 [15, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 15, 5] (by decide)), (m.upC 13 1 [12, 15, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [15, 5, 29] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)), (m.upC 13 1 [9, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [9, 5, 45] (by decide)), (m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [15, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [15, 6, 30] (by decide)), (m.upC 14 0 [15, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 30, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 6, 30] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.upC 14 0 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 46] (by decide)), (m.upC 14 0 [10, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [6, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩, ⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 10] (by decide)), (m.upC 14 1 [15, 12, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)), (m.upC 14 1 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 10, 30] (by decide)), (m.upC 14 1 [15, 10, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)), (m.upC 14 1 [10, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 7] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 47] (by decide)), (m.upC 15 0 [13, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 7, 31] (by decide)), ⟨(m.upC 15 0 [11, 7, 47] (by decide)), (m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 11, 7] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.upC 17 0 [25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 18 0 (by decide)), (m.pinC 18 1 (by decide))⟩, ⟨(m.upC 18 0 [19, 22] (by decide)), (m.upC 18 0 [19, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [22, 26] (by decide)), (m.upC 18 0 [22, 50] (by decide))⟩, ⟨(m.upC 18 0 [26, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26] (by decide)), (m.upC 18 1 [19, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26] (by decide)), (m.upC 18 1 [22, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)), (m.upC 19 0 [18, 23, 51] (by decide))⟩, ⟨(m.upC 19 0 [18, 27, 3] (by decide)), (m.upC 19 0 [18, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 27, 51] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 28] (by decide)), ⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 5] (by decide)), ⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 17, 29] (by decide)), (m.upC 21 0 [23, 17, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.upC 21 0 [23, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 29] (by decide)), ⟨(m.upC 21 1 [20, 23, 5] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [23, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [23, 29, 53] (by decide)), (m.upC 21 1 [23, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [23, 18, 30] (by decide)), (m.upC 22 0 [23, 18, 6] (by decide))⟩, ⟨(m.upC 22 0 [23, 18, 54] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [18, 30, 6] (by decide)), ⟨(m.upC 22 0 [18, 30, 54] (by decide)), (m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩, ⟨(m.upC 22 1 [23, 18, 30] (by decide)), (m.upC 22 1 [23, 18, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 7] (by decide)), (m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)), (m.upC 23 0 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [22, 7, 55] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)), (m.upC 23 1 [22, 21, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), (m.sepC 24 (by decide))⟩, ⟨(m.upC 24 0 [25, 26, 56] (by decide)), (m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)), (m.upC 24 0 [26, 28, 56] (by decide))⟩, ⟨(m.upC 24 0 [28, 8, 56] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 8, 56] (by decide)), ⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩, ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 27, 17] (by decide)), (m.upC 25 0 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [27, 29, 57] (by decide)), (m.upC 25 0 [27, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 29, 57] (by decide))⟩, ⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [27, 24, 18] (by decide)), (m.upC 26 0 [27, 30, 18] (by decide))⟩, ⟨(m.upC 26 0 [27, 18, 10] (by decide)), (m.upC 26 0 [27, 18, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.upC 26 0 [30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 18] (by decide)), (m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 11, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)), (m.upC 27 1 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 24, 12] (by decide)), (m.upC 28 0 [29, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 24, 12] (by decide))⟩, ⟨(m.upC 28 0 [30, 20, 12] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 30, 12] (by decide))⟩, ⟨(m.upC 28 1 [29, 20, 12] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 21] (by decide)), ⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 61] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)), (m.upC 29 0 [28, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)), (m.upC 29 0 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [25, 13, 61] (by decide)), ⟨(m.upC 29 0 [21, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.upC 29 1 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 21] (by decide)), (m.upC 29 1 [28, 31, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 13] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)), (m.upC 29 1 [28, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)), (m.upC 29 1 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [25, 13, 61] (by decide)), (m.upC 29 1 [21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 26] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [28, 22, 14] (by decide)), (m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 28, 26] (by decide)), (m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 28, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 23] (by decide)), (m.upC 31 0 [30, 27, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 27, 15] (by decide)), (m.upC 31 0 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [27, 23, 15] (by decide)), ⟨(m.upC 31 0 [27, 23, 63] (by decide)), (m.upC 31 0 [27, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 31 0 [23, 15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)), (m.upC 31 1 [30, 29, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 63] (by decide)), (m.upC 31 1 [30, 27, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27, 15] (by decide)), (m.upC 31 1 [29, 27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 23, 15] (by decide)), (m.upC 31 1 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 15, 63] (by decide)), (m.upC 31 1 [27, 23, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 49] (by decide)), (m.upC 33 0 [35, 41, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [41, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)), (m.upC 33 1 [37, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 39] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 51] (by decide)), ⟨(m.upC 35 1 [34, 39, 3] (by decide)), (m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 43] (by decide)), (m.upC 35 1 [33, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 39, 3] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.upC 35 1 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.pinC 36 0 (by decide))⟩, ⟨(m.pinC 36 1 (by decide)), (m.upC 36 0 [37, 38] (by decide))⟩⟩, ⟨⟨(m.upC 36 0 [37, 44] (by decide)), (m.upC 36 0 [37, 52] (by decide))⟩, ⟨(m.upC 36 0 [38, 44] (by decide)), (m.upC 36 0 [38, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)), (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.upC 36 1 [37, 38] (by decide)), (m.upC 36 1 [37, 44] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 52] (by decide)), (m.upC 36 1 [38, 44] (by decide))⟩, ⟨(m.upC 36 1 [38, 52] (by decide)), ⟨(m.upC 36 1 [44, 52] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 45] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)), (m.upC 37 0 [36, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 33] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 5] (by decide)), (m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.upC 38 0 [36, 46, 54] (by decide)), ⟨(m.upC 38 0 [36, 46, 6] (by decide)), (m.upC 38 0 [36, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 1 [39, 36, 46] (by decide)), (m.upC 38 1 [39, 36, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 6] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [36, 46, 54] (by decide)), (m.upC 38 1 [36, 46, 6] (by decide))⟩, ⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 55] (by decide)), ⟨(m.upC 39 0 [38, 35, 7] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 0 [38, 47, 7] (by decide)), (m.upC 39 0 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), (m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)), (m.upC 39 0 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [35, 55, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.sepC 40 (by decide)), (m.upC 40 0 [41, 42, 56] (by decide))⟩, ⟨(m.upC 40 0 [41, 44, 56] (by decide)), (m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 40 0 [42, 44, 56] (by decide)), (m.upC 40 0 [42, 56, 8] (by decide))⟩, ⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)), (m.upC 40 1 [41, 42, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)), (m.upC 40 1 [41, 56, 8] (by decide))⟩, ⟨(m.upC 40 1 [42, 44, 56] (by decide)), ⟨(m.upC 40 1 [42, 56, 8] (by decide)), (m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [43, 45, 33] (by decide))⟩, ⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [45, 33, 57] (by decide)), (m.upC 41 0 [45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)), (m.upC 41 1 [40, 43, 33] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [43, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.upC 41 1 [33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [43, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 35] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), (m.upC 43 0 [41, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)), (m.upC 44 0 [45, 40, 36] (by decide))⟩, ⟨(m.upC 44 0 [45, 36, 12] (by decide)), (m.upC 44 0 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)), (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 36] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)), (m.upC 44 1 [45, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 40, 36] (by decide)), (m.upC 44 1 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [36, 60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 61] (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 41, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 37] (by decide)), (m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)), (m.upC 45 0 [47, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [47, 37, 13] (by decide)), (m.upC 45 0 [47, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 61] (by decide)), ⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 38] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [47, 38, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 0 [44, 42, 62] (by decide)), (m.upC 46 0 [44, 42, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 62, 14] (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 42] (by decide)), (m.upC 46 1 [47, 44, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.sepC 47 (by decide)), ⟨(m.upC 47 0 [46, 45, 39] (by decide)), (m.upC 47 0 [46, 45, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)), (m.upC 47 0 [46, 43, 39] (by decide))⟩, ⟨(m.upC 47 0 [46, 39, 63] (by decide)), (m.upC 47 0 [46, 39, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [46, 63, 15] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 0 [45, 39, 63] (by decide)), (m.upC 47 0 [45, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [39, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 45, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 15] (by decide)), (m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 15] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)), (m.upC 47 1 [45, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 48 (by decide)), (m.upC 48 0 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 0 [49, 52, 56] (by decide)), (m.upC 48 0 [50, 52, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)), (m.upC 48 1 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 52, 56] (by decide)), ⟨(m.upC 48 1 [50, 52, 56] (by decide)), (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 0 [51, 53, 33] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.upC 49 0 [53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [51, 53, 33] (by decide)), (m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)), (m.upC 49 1 [53, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [53, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 18] (by decide)), (m.upC 50 0 [51, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 0 [54, 58, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)), (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [51, 54, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 58, 18] (by decide)), (m.upC 50 1 [51, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)), (m.upC 50 1 [58, 34, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 48, 54, 58, 34] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩, ⟨(m.upC 51 0 [50, 49, 35] (by decide)), (m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 55, 35] (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 59] (by decide)), (m.upC 51 0 [49, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [55, 59, 35] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 49, 55] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)), (m.upC 51 1 [50, 49, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 36] (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 36] (by decide)), (m.upC 52 0 [53, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)), (m.upC 52 0 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 0 [54, 60, 36] (by decide)), ⟨(m.upC 52 0 [54, 36, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)), (m.upC 52 1 [53, 54, 36] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)), (m.upC 52 1 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 1 [54, 36, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [52, 55, 49] (by decide)), (m.upC 53 0 [52, 55, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)), (m.upC 53 0 [52, 49, 61] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 21] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)), (m.upC 53 1 [52, 55, 61] (by decide))⟩, ⟨(m.upC 53 1 [52, 55, 21] (by decide)), ⟨(m.upC 53 1 [52, 49, 61] (by decide)), (m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 50] (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)), (m.upC 54 0 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 63] (by decide)), (m.upC 55 0 [54, 53, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 23] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 51, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.upC 55 0 [53, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [51, 63, 39] (by decide)), (m.upC 55 0 [51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 23] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 23] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.pinC 56 0 (by decide))⟩⟩, ⟨⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 58] (by decide))⟩, ⟨(m.upC 56 0 [57, 60] (by decide)), ⟨(m.upC 56 0 [57, 40] (by decide)), (m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)), (m.upC 56 0 [58, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [58, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [60, 48] (by decide)), (m.upC 56 0 [60, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 24] (by decide)), (m.upC 56 0 [48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)), (m.upC 56 0 [40, 24] (by decide))⟩, ⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)), (m.upC 56 1 [57, 58] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [57, 60] (by decide)), (m.upC 56 1 [57, 48] (by decide))⟩, ⟨(m.upC 56 1 [57, 40] (by decide)), (m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)), (m.upC 56 1 [58, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 40] (by decide)), (m.upC 56 1 [58, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [60, 48] (by decide)), (m.upC 56 1 [60, 40] (by decide))⟩, ⟨(m.upC 56 1 [60, 24] (by decide)), (m.upC 56 1 [48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)), (m.upC 56 1 [40, 24] (by decide))⟩, ⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)), (m.upC 57 0 [56, 59, 49] (by decide))⟩, ⟨(m.upC 57 0 [56, 59, 41] (by decide)), ⟨(m.upC 57 0 [56, 59, 25] (by decide)), (m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 49, 41] (by decide)), (m.upC 57 0 [56, 49, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 49] (by decide)), (m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)), (m.upC 57 1 [56, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 62] (by decide)), (m.upC 58 0 [59, 56, 50] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 50] (by decide)), (m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)), (m.upC 58 0 [56, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [56, 42, 26] (by decide)), (m.upC 58 1 [59, 56, 62] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)), (m.upC 58 1 [59, 56, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 26] (by decide)), ⟨(m.upC 58 1 [56, 62, 50] (by decide)), (m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)), (m.upC 58 1 [56, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [58, 63, 27] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 27] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)), (m.upC 59 0 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)), (m.upC 59 1 [57, 63, 43] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 27] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)), (m.upC 60 0 [61, 56, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 56, 44] (by decide)), (m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩, ⟨(m.upC 60 0 [62, 56, 28] (by decide)), (m.upC 60 0 [56, 52, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 52] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)), (m.upC 60 1 [62, 56, 52] (by decide))⟩, ⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 56, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [60, 53, 29] (by decide)), (m.upC 61 0 [63, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 45, 29] (by decide)), (m.upC 61 0 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [53, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)), (m.upC 61 1 [60, 63, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 29] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)), (m.upC 61 1 [63, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 45] (by decide)), (m.upC 61 1 [57, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [57, 45, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 0 [58, 54, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 1 [63, 60, 46] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 30] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.upC 62 1 [58, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.upC 62 1 [58, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 0 5 (by decide)), ⟨(m.conC 5 (by decide)), (m.bitC 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.bitC 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 1 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.conC 6 (by decide)), (m.bitC 3 0 (by decide))⟩⟩, ⟨⟨(m.bitC 3 1 (by decide)), (m.bitC 3 2 (by decide))⟩, ⟨(m.bitC 3 4 (by decide)), ⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 5 2 (by decide)), (m.bitC 5 5 (by decide))⟩, ⟨(m.bitC 6 0 (by decide)), (m.bitC 6 1 (by decide))⟩⟩, ⟨⟨(m.bitC 6 2 (by decide)), (m.bitC 6 4 (by decide))⟩, ⟨(m.bitC 6 5 (by decide)), (m.bitC 7 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 (by decide)), (m.bitC 7 2 (by decide))⟩, ⟨(m.bitC 7 3 (by decide)), (m.bitC 7 4 (by decide))⟩⟩, ⟨⟨(m.bitC 7 5 (by decide)), (m.bitC 8 0 (by decide))⟩, ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩, ⟨(m.bitC 10 2 (by decide)), (m.bitC 10 3 (by decide))⟩⟩, ⟨⟨(m.bitC 10 4 (by decide)), (m.bitC 10 5 (by decide))⟩, ⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩, ⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 (by decide)), (m.bitC 12 1 (by decide))⟩, ⟨(m.bitC 12 2 (by decide)), ⟨(m.bitC 12 3 (by decide)), (m.bitC 12 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 12 5 (by decide)), (m.bitC 13 0 (by decide))⟩, ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩, ⟨⟨(m.bitC 13 3 (by decide)), (m.bitC 13 4 (by decide))⟩, ⟨(m.bitC 13 5 (by decide)), (m.bitC 14 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 (by decide)), (m.bitC 14 2 (by decide))⟩, ⟨(m.bitC 14 3 (by decide)), (m.bitC 14 4 (by decide))⟩⟩, ⟨⟨(m.bitC 14 5 (by decide)), (m.bitC 15 0 (by decide))⟩, ⟨(m.bitC 15 2 (by decide)), (m.bitC 17 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 1 (by decide)), (m.bitC 17 4 (by decide))⟩, ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩⟩, ⟨⟨(m.bitC 18 2 (by decide)), (m.bitC 18 3 (by decide))⟩, ⟨(m.bitC 18 4 (by decide)), (m.bitC 18 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩, ⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩⟩, ⟨⟨(m.bitC 20 2 (by decide)), (m.bitC 20 3 (by decide))⟩, ⟨(m.bitC 20 4 (by decide)), ⟨(m.bitC 20 5 (by decide)), (m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 21 1 (by decide)), (m.bitC 21 2 (by decide))⟩, ⟨(m.bitC 21 3 (by decide)), (m.bitC 21 4 (by decide))⟩⟩, ⟨⟨(m.bitC 21 5 (by decide)), (m.bitC 22 0 (by decide))⟩, ⟨(m.bitC 22 3 (by decide)), (m.bitC 22 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 23 0 (by decide)), (m.bitC 23 1 (by decide))⟩, ⟨(m.bitC 23 2 (by decide)), (m.bitC 23 4 (by decide))⟩⟩, ⟨⟨(m.bitC 23 5 (by decide)), (m.bitC 24 1 (by decide))⟩, ⟨(m.bitC 24 3 (by decide)), (m.bitC 24 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩, ⟨(m.bitC 25 2 (by decide)), (m.bitC 25 3 (by decide))⟩⟩, ⟨⟨(m.bitC 25 4 (by decide)), (m.bitC 25 5 (by decide))⟩, ⟨(m.bitC 26 0 (by decide)), (m.bitC 26 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩, ⟨(m.bitC 27 0 (by decide)), (m.bitC 27 1 (by decide))⟩⟩, ⟨⟨(m.bitC 27 3 (by decide)), (m.bitC 27 4 (by decide))⟩, ⟨(m.bitC 28 0 (by decide)), ⟨(m.bitC 28 1 (by decide)), (m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 28 3 (by decide)), (m.bitC 28 4 (by decide))⟩, ⟨(m.bitC 28 5 (by decide)), (m.bitC 29 2 (by decide))⟩⟩, ⟨⟨(m.bitC 30 1 (by decide)), (m.bitC 30 2 (by decide))⟩, ⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩, ⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩⟩, ⟨⟨(m.bitC 31 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.bitC 33 0 (by decide)), ⟨(m.bitC 33 1 (by decide)), (m.bitC 33 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 5 (by decide)), (m.bitC 34 0 (by decide))⟩, ⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩⟩, ⟨⟨(m.bitC 34 3 (by decide)), (m.bitC 34 4 (by decide))⟩, ⟨(m.bitC 34 5 (by decide)), (m.bitC 35 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 (by decide)), (m.bitC 35 2 (by decide))⟩, ⟨(m.bitC 35 3 (by decide)), (m.bitC 35 4 (by decide))⟩⟩, ⟨⟨(m.bitC 35 5 (by decide)), (m.bitC 36 0 (by decide))⟩, ⟨(m.bitC 36 1 (by decide)), ⟨(m.bitC 36 2 (by decide)), (m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 3 (by decide))⟩⟩, ⟨⟨(m.bitC 38 3 (by decide)), (m.bitC 38 5 (by decide))⟩, ⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 39 2 (by decide)), (m.bitC 39 5 (by decide))⟩, ⟨(m.bitC 40 3 (by decide)), (m.bitC 40 5 (by decide))⟩⟩, ⟨⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩, ⟨⟨(m.bitC 42 2 (by decide)), (m.bitC 42 3 (by decide))⟩, ⟨(m.bitC 42 4 (by decide)), (m.bitC 42 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 43 0 (by decide)), (m.bitC 44 0 (by decide))⟩, ⟨(m.bitC 44 1 (by decide)), (m.bitC 44 2 (by decide))⟩⟩, ⟨⟨(m.bitC 44 4 (by decide)), (m.bitC 44 5 (by decide))⟩, ⟨(m.bitC 45 0 (by decide)), ⟨(m.bitC 45 2 (by decide)), (m.bitC 45 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 46 0 (by decide)), (m.bitC 46 1 (by decide))⟩, ⟨(m.bitC 46 2 (by decide)), (m.bitC 46 3 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 47 0 (by decide))⟩, ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩, ⟨(m.bitC 48 4 (by decide)), (m.bitC 48 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩, ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨⟨(m.bitC 49 4 (by decide)), (m.bitC 49 5 (by decide))⟩, ⟨(m.bitC 50 0 (by decide)), (m.bitC 50 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 50 2 (by decide)), (m.bitC 50 4 (by decide))⟩, ⟨(m.bitC 50 5 (by decide)), (m.bitC 51 0 (by decide))⟩⟩, ⟨⟨(m.bitC 52 0 (by decide)), (m.bitC 52 1 (by decide))⟩, ⟨(m.bitC 52 2 (by decide)), ⟨(m.bitC 53 0 (by decide)), (m.bitC 54 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩, ⟨(m.bitC 54 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩, ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 55 2 (by decide)), (m.bitC 55 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.bitC 55 4 (by decide))⟩⟩, ⟨⟨(m.bitC 55 5 (by decide)), (m.bitC 56 0 (by decide))⟩, ⟨(m.bitC 56 1 (by decide)), (m.bitC 56 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 56 3 (by decide)), (m.bitC 56 4 (by decide))⟩, ⟨(m.bitC 56 5 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩, ⟨(m.bitC 59 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 59 3 (by decide)), (m.bitC 59 4 (by decide))⟩, ⟨(m.bitC 59 5 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 61 0 (by decide))⟩, ⟨(m.bitC 61 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩, ⟨(m.bitC 61 5 (by decide)), (m.bitC 62 0 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩, ⟨(m.bitC 62 2 (by decide)), (m.bitC 62 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 62 5 (by decide)), (m.unitC 2 0 (by decide))⟩, ⟨(m.unitC 2 1 (by decide)), (m.unitC 4 0 (by decide))⟩⟩, ⟨⟨(m.unitC 4 1 (by decide)), (m.unitC 7 0 (by decide))⟩, ⟨(m.unitC 11 0 (by decide)), ⟨(m.unitC 13 0 (by decide)), (m.unitC 14 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.unitC 16 0 (by decide)), (m.unitC 16 1 (by decide))⟩, ⟨(m.unitC 21 0 (by decide)), (m.unitC 25 0 (by decide))⟩⟩, ⟨⟨(m.unitC 28 0 (by decide)), (m.unitC 31 0 (by decide))⟩, ⟨(m.unitC 32 0 (by decide)), (m.unitC 32 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.unitC 35 0 (by decide)), (m.unitC 41 0 (by decide))⟩, ⟨(m.unitC 42 0 (by decide)), (m.unitC 47 0 (by decide))⟩⟩, ⟨⟨(m.unitC 49 0 (by decide)), (m.unitC 55 0 (by decide))⟩, ⟨(m.unitC 59 0 (by decide)), ⟨(m.unitC 61 0 (by decide)), (m.unitC 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
end Cert012456
namespace Q7.Orbit012456
open Cert012456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 18, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit012456
namespace Packed012456
open Replay
def s0 := Cert012456.trie
theorem start {f : Nat → Bool} (c : Cert012456.Roots f) : Good f s0 := init c
end Packed012456
namespace Packed012456
open Replay
def a0 : List Nat := [39464374273,327691245096963,362875617185796,433244361363461,362878838411270,433247582588935,433251877556232,332092513292297,340888606314506,393665164447755,464033908625420,340889143185421,393665701318670,464034445496335,464035519238160,46981746705,49129230354,62014132243,49129426964,62014328853,62014590998,107763146592280,90169885888537,230908448903194,107763145674779,230912744001564,406864673280029,371679226531870,512417789546527,406866820894752,389272486318113,512419937161250,406864672362531,512422084644900,512417788629029,389274098044966,420060960624679,525614076891176,420060423622697,525613539889194,525617834987563,406868431835180,420063108370477,406868430917678,543208410681391,402469310664752,420062570450993,28725121074,55572860980,58794086453,63089053750,58794151991,63089119288,63089512505,178141555494971,239715280654396,239714206650429,459650896138302,486040249208895,521224621297728,486039175204929,521223547293762,521227842523203,486039173369924,459651433074757,490438295785542,525622667874375,490437758652488,525622130741321,525626425970762,490441517404235,486042933760076,552014168559693,486042931925070,512434434576463,525629111111760,543221297156177,512434433658962,525628574109779,525628573192276,244120844341333,244120305373270,525630184984663,521231601340504,521231599505497,525629647851610,525629646016603,516831405510748,31947657309,33021399134,31409672287,31408623712,33021464673,31947067490,31946543203,31945494628,33020809317,33020285030,33019236455,26577834088,26576785513,22281818218,66311589995,67385331820,65774129261,65773604974,65772556399,67385397360,66311000177,66310475890,66309427315,67384742004,67384217717,67383169142,60941766775,60940718200,56645750905,302267762492004626020765818,274910391472251,266113224183932,266113223659645,266113222611070,274909317206143,274909316681856,274909315633281,257312835670146,257312834621571,257308539654276,556419732115589,547622564827270,547622564302983,547622563254408,556418657849481,556418657325194,556418656276619,538822176313484,538822175264909,538817880297614,279308438048911,266113760596112,279307900129425,560817778692242,547623101763731,547623101239444,547623100190869,560817241297046,560817240772759,560817239724184,543220759761049,279309511921818,274910928015515,274910927491228,279308974526621,279308974002334,560818852565151,556420268658848,556420268134561,556420267085986,560818315169955,560818314645668,560818313597093,3723878398533908750322635640999,295011697808224143180173488,398064284766390,398065358508220,19797929666750622442888318721102016,25962752079892577376412472009822401,305892473645230301950415044,468440545136842,30506893365331175986269552153202894,2416735833167861125340178550992,454574999821002989960433874,468433028944088,3723878398533656513549465063642,130083280804198016664320581103066182614669075943658,3763492480381300689685440237803,2069153403848387370242970064074006318682348,36011917996005155180784,28883389355891336869634975299932401,111413072114,102286266611,36750057930947762262263,113023029496,102285611257,86176993531,468434102685953,111950074114,102285480195,101212262661,236619865813851644096680911161841193225,32470161148251430588683,295005647095979992025796876,1938453072505124126963317885607733932200206,277153449228916991009379161167478526225,250568889313218673551303019961871634706,297431763849446150641553683,3723878398533872666546276143380,3723878398533872686337485443349,30506576413988409151515739703447832,2416739461273719718727813075225,101210689818,16771336546733791791863159814881778714424381731,101211738405,28558900489821163078034899139006758,28558900489821163059899554081837351,3763492480381300689685441286440,110875087145,696976719776319439693567222224401157886254,27747505070471363116819264557584688,32470107067667943395634,30506011840789485334709264214954292,30506972598331164416485742591906105,3909597323735077178,111412285756,309521907741522755330183485,3763492480381354750475570647358,85080571636512317136627024050283909440,3855294611787321665,3098725050708693314,2416686261009979831326678323525,295012731510465797989470534,20528215269236653302680787537269066,4107722697297137996,295005647204097169408266573,30506011840789780536686226666983758,30506893365324092436534248543588692,567352831906136,39195906396,24795162540335207420253,29517817253581004345694,26861305980577678692703,31583672463447323906400,31584104822205959606625,31584104822205691007330,27451601799733551108451,32173968282603196322148,32174472690159777059173,26566410312165588341094,33649960036470056161639,4143711926126645609,43978947525521274409323,4215751927441756525,4215778315720823151,402469848453488,411265941475697,398071264022898,411266478346611,411265403556212,27452034198080779260277,391704363136410020340699510,391706724319651455163306359,33650680691584670011768,33650536567599693697401,33650680691583862575482,48110946184425621393788,3855534333513404798,4143764709665116544,4143782303461773698,48701314078768254816644,4215848693592887686,191337842971015,200133935993224,472847183614345,481643276636554,468448598135179,481643813507468,472846644646285,481642737668494,32174977212080062009743,235322603573648,508035851194769,516831944216978,516832481087891,4215875087778288021,2047375332365407694500056957029581749096855,4486062474086584728,30992789678531565876379095108882841,2436561010782828160068721873311,38223563444901229498786,3763488852275532137509664199075,2069153403604909313644324564816465576989092,295012731618618168333963685,2416739460830457272853517996455,2416732202847744546635873948073,101211410858,111411237291,102284431788,19798018802064361204413032713818543,37635699906033354150321,92082573747,20203696715578226576055978371223990,1137511580746470614783996993217666788812770241674645946,301058098604396090381242811,4139811735620833014505708589500,2466271564641623431916009689533,233964330687431858985564340729951556034,301058541002038669656854980,3763492480381030438512956445126,459410703171527897864081864,3763492480381300654490598871497,3169357424292756897252252848587,393640733708749,1181601951116881242089172329829217628230101,2416744296976998177242364416470,30506893365320402961618717065875927,547623098323416,4060598090105047969224826229209,275160580959274943604685319674409390555,295005647258146966304592348,113023685085,3496097431305398786334775841246,468448596136415,2416716486811801317281138250210,2416686261453242209024809800163,36750256177291491480036,102821302758,308312834257907733994901994,102823268844,696982703574227489305465317472948042207726,2069121502376488532262019579972065099387376,3723878398533872666537954480625,2047343430893508856516154993875841633620466,309522645683396082896179699,297427631472515647007330805,4233764126655844854,4630230433353634295,297428516934245611226206712,295010370129103360006689274,20771713134087215127826616226353659,309521907705489559727772156,20690533973234595540424794495193597,4110115682525797128192438309374,2535609509748563508814213517823]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 45534551839565501872157733004464544085823709035993655691753092619021864514881143488039515628860177955697187919658716099152705143877000075766729923037435963173662253787370946252513096297992763268129146565927201657397200273445720624013264135330998657149342536496172061981676155537958487629510469862712029703701008258932418318091319326388569896798756359615945499850540984609224695210049725819863268266806892863688595337843690460529453042883067058120451303604135532474869104026573281336741953052103495325351507922870184410002433106787747450017468664901305272733000093408039978782857862433447208331656890626543336921955444559861644260382355787294836533879179994533004246391938677080489245874672680271994849405822530608599477515810582463484445269298354978870533316862143421313740538601505844348860263000272320880789850938661505280296735657222758890185497699672048577114384945914841002563673828459168181035324299500720946793569466599598225752535035251822129083801135372685872923442758071195022930119427819636815947584157014225152767523673047923729567437964536618058238184409706262884717651720679371828761760355017631275876671378354979595425797068663545930896130588263013838252437113536252054577202142306161661721167922445832152721417566241167174464994053035534968214568289308265896939368292296523891088229311800089729029413298031499142902209792609316153228153495503226125420961669822935060326656710714262320159175913382073466466274454657108632852071234649739312115636611063898526688957623113235168227900847588665166720002307696067716320753554172152272702620127665704673080059195064853051298447250341941137003080259216080014140472547066589131812057246543253547290762945452142519752399366615391533606442421946219375405335146823420470437467569291330779573453184857754137091519354448522062545398524308429236016336332935898842180876577608264099932720748989779125909865947740244334175836480692208297637555820377559150362922994644348663718796624539395490665815341793514160476341100259113870460213189022348180635986500162459084104699073733010920933962434958461985887619296799240172350646495232725907779783666053110886797132674102324148829701202942597667828076868547331451566145894681319892803819045018050749885555665563994351621441393872204501978782336903179129082223507699850601486514918933880656876419437298098772265992702887001957614620306647581269237170295994239182712762719857821458298463814347553219540579100611536895969311461180048254443512599842701281723043639583798890049773516547514844477481150173793344109948812636668400375365240974457997919395049763698697558947523936741796930908195345323617023666402325468076216270865106611377356533357074504456159258995307395835830364627527926197091851944444932567558703834895239244003259140911729055257321277382846586181272132018833554719925612389797315698114779711903210910604177373892433621605028234549600458002932714520980915151878186277139824870178295301191777314047855987600598909315143098340503570831362595078767803305335359489714663380833222602963021030100997600153162300752006025971346917013769402052451648453857257812860049468878241510505922116689288476467779343402134357169414610463889096960253957674558922777040771635145608847470521639792983726495637810535406657978102223606093050113808690939110995410254872531016863383087880041525427731363338796928254245209724502654273499545218729184120389966552806155072296105429382000357344228638116959991414627903356545779612940516693996098162682862466489053345367104703816436833292350730911305010937663064338535240993235444695003485396505687084098801617268478579318307387777996109495326603951273738205592577206503886238303612871289561670499497531007531688419304575934923785185955646384264129543682345306852156210730301350253044155788875794813668035870653828699468793189833182699453233803318774432397993452470688562835499895457864088266978706370712118646225355149884392609111400910943709808037400647110891772735077206600064011271948193355288773212108563839223478730386716442679471535953689568459555335322878124506758828394323552289904311603038361014367118323603070229018857463070531130490882)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [115168023041,101209379330,114632462851,309517775202462680950510085,2535609512109710710468713058823,37783526058004213338633,112486945290,3733781919438559667069225144844,3169340499331282292443806962189,20771415992205140432098727211340309,3535711512562530955135843832343,261155133526665655663464984,95841587738,2535592583753909079911220318747,237277583079404843588110059891242177057,113021456930,102284038691,3783299521305122741461758972452,2047375331797450693488095628601432407675430,2416724951801295813707712205353,111949287978,275167477691614204853775309866681635378,2466273990020326953752115188276,302259202013680962824376885,308312096280054001072411192,2139414292858685480646556488255,301051014243997462827766336,3783375683779422487672324592196,3621230590160048709,2139420336602033732033748537928,28640030164507824100883262134850131,36750112053307322602069,295011697808224134318658134,8656304126262166553449275062318221505101878979251976573559,308312834257920928134238841,30506001942105612290022095569293946,3763488853161065929439659823741,110876398206,82955899519,92084540033,113022505602,91545834115,309522645737434884141355652,3909566521305731718,4149686241715012907255869084296,3909566521306518153,94768894602,309522350517476503427224203,3333000191993844365,4558164037853516430,86177911440,115169989265,91546620562,111948763796,101211345557,309521021829358088429114006,111946928791,279293744178296237845058207,111947715234,116243075747,631625224389899330441326747595227770786468,543216461877925,268413411711560621195203239,413470488450011326327755434,538817878430380,309522645665377284733538989,538809288495790,152736556182827011896477696010168569419336030360239,3367343204000553657863777161905,525612734583475,2139419128709628192471013135032,3733769825604958437173826884281,393664624464571,3367337155829644656380692009660,372358007887384040822149822,411048357058066173695496896,30506011840786680853116314387256002,4630195248981480131,115170382534,3723869932510838033847187837640,116241896137,3733781915305984538622387294922,309521760131528172884660939,547622561387217,305894982708713084797326037,85078462236202976420017857306657690326,30505942512520507606339600282030807,4053730104537191134,388074043542374220093330143,2525703575124884535462131929824,36601799413621196591842,295009779743183624014009059,102285087460,3377255188124370147898277368549,696981374102595169701268721568162486293224,309521021829358072054551275,116241765100,3377206820907361338047855203054,37340551996459176792816,4269795122701570802,308309292032646041167401716,393664624661237,253896560878414829542281975,20771713123204816301605542233117433,85075865770822368599975559560033866490,85075865770822368156947448218371363579,4110115690790947402684741456637,2525699940082239386080355619582,111409926911,91545703168,309522350427347328490181377,305885979526554850129711874,479174071467806083449182671936804593734405,3050430545678742365154717602566,2535602258555117275268959965959,3763492480381246631094869955336,3763488851832684163550658040585,3723874771756413820453822173965,2535602259293131199588933604110,80427462354874916752865515037598028566,309522350427347330101252887,80426164181583972883107887513596465957,2466271568036058535243105211177,3525793482629349026009961337642,116242682667,301054408678979835053249325,113020539694,19797543371422103634332423969346367,20528274693979708235415436524557124,3763492480381246611295070229317,301058836167914263832040262,308313424553731295431005000,2505891698054791874441326793545,115168154442,3763492480381408740888366945099,2535602259293131225977212670796,2466273990020489103136084235085,308313423688925805147919184,3733733552221550857218802979665,696978715159736631650144885105955707687762,295010370147111160102130526,114094936928,3050430546416738266279014175585,28558900526089675608296515823440739,28558890615315806407566541582209892,18256347678913287934654244387066728,1125508632103991030462686182256869025419969172814435181,37783417958417406104431,4159633288820155353187686028144,301056917436033109177439089,2505862676308218940559023149940,25962752096817538851017276966015861,4630248034129548150,4125695326173926264,3367302095947641991225313727353,30992789678530974949919636929090429,3723878398533872664338930373502,3723982367187467326339911816063,22717170371062338806881139238245248,3260977809439724419,658865094681134689895133317838673648685958,455778612383807453159625607,309521760131561166825886601,2505891698054629703074910245774,115708171151,261158970269176840963724176,3763492480381354750471275680657,2535573240645719407059767661458,305894982168248144163705747,696959437215928667055878524734971201328020,111947453333,86177649558,696981374102783336584288512231770889917336,3724005336778040008708385936281,128620753196453763107427412763645526889897198064539,76513317788,538817876071325,25070296340731645169339422460744612,4630261234711532453,85080409288097755299539031581388313511,85080409377229438570808282338099336105,3387150241382492785279350117290,4486062470865818539,551988664079277,3387186512698874105117072888750,305886717450398385488663472,170161874024146978508079233787874284473,3405132584231769018,34399838300349620723728113476441022,1377628528437742151896590535685921410192328,272040189260608449105826761,4630248025539613642,301054408372735060392055755,3367340786149004507199608329164,2047364698541441415170712255066095569474509,205376111140952779020607747143664014291,35274390528624593081300,85080409565408419409273415886410093525,3723878398533872664343494792150,137391190420599654524171460926016194129685206799323,3723869935315049426208776000477,85080409565408419114035370538346451934,3773395996563116707419159270367,276875892503038181134439392,19960169131705718057456368527971300,298640689741153570307314661,272040188053505202720510954,464033369691115,3405119387944752108,32470161110855148245997,3367343204000643734258934485999,301058541290275644221690865,3525793482629348993020049101810,1938453072505084509250413354152988680786931,3783299521305050677263940031476,305894982708768070848746485,3060342538067312797524101567478,464033369756663,261150115777978264850502649,301058098532389076026004475,3773395991840173693419876520956,25962742186043669650287302724785149,2228553227175755047148752344063]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1748553621239938364966972381530603677264345745177481976075188051517479113524635031950255293399810954924211624572564811147302951897483784370784878389905084777486596703620493438551663486252454129829061060498493316583402040280305583802076525752160965495442224261920245943349238487571976960667720779189635204167937710857645035002725275522372070081008297150627531966678913894079333884805664719683666303942537261463300196256376366631068004148881536725348085497675044865105798686751288087263711786372724069095318637215180358239749510383720413704005750060068771230878691369268456787333115514536192864653494972581154863692548885242213981236792786146643998608861070148904588345059934674452223323079036472960965976614412708463269567098564388049356126884804565847153206839133660277799320855623935651155493410189629346335392891062634092543214993596238620448090755872991243391268972339516021059665805966226482065258724521232876499372100230917936069392133584765258796133483876824530275398269909619549582396615673007828192593033911787686305388032007989418177922751441659809511437711717039050495992040103114252167895578227515868642261578145816276751370108556094803396186118578229653828012200628924878778097424193623921041136606987574374504696096064699956560717328688267259308346839609556164979054069353016401325793535524870176427830612165990998874092742496580581343424612590306505123694193617511367748479555510592149979399615214042960294723328449854493794060155136728648769189865982682838429771678540556363209798333385143371289700685819627919561270985037312804506549916518088752269621640600298336516387789699646894406082970674352911362210274774474976850926486804177924903358498194100262358337197933814883857648643698250367753942356449214944805719363022395231697848019939354141094333243725464338273281263140872766883625241055380330769554736415831394479520950165626741787184055265869664709796842648807222814515455741117516677446507878620741718391188269639367489036868093265053395542761515532718435537111997426706588534779819267310240363478179953185083531727517836900170855151615308800737318161222917857285615434238076330985469791194185267731739611336241597501019275543060137123689338318204066161800636299970044120054204072907002083537718100575692018407244249140794685510946512910510996038055191641486205367998817010855220143104042327468691149935386557942639325034535096600237185540366576124954638809201641753799210925625245768270334278001109808854430731777641895065675808049475781337776550170220248000698989197412269510322947092638407461299898066678960470161161922616262648524176485876697832723779348340323589297814629496512065518248834646863137963819337924557972381111975388217718653353311637708561950512561272939274150340291188505017108191776930614473434239534185375582585919610406842286308700365249947838570245379975736332798779921800844396099816110206443832884565478004420937410608974612302267543651052309932822993998848684822601488606389155018421217367507085939630814955100388943909408009927693859830189795872971892375974219869064218185613180156790983051799183187582526880279102929501884916432449360357164316292805569406786110518677963895253945219052405170424359214769533030989747427473002994615332832302280940968320732939690726987942202062862698423462961249154284407778411968248408000720708967635058692739087594688598214556247284717662350213630173479638364954746210218391300356999905831877534346268707790634163598298263569138007961143412018079358047913814320527035652283842557487404931222023366681474350506740813770677367338882655808854684718477402686839281625110452260107418058752722423028880465253737738243390922964808546659592780997231641902)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [308309292032635029942899712,2505885651211994240328923124742,261159413819881673613480968,2047288275071379202564536148503400390857741,213350911158652800849216742856032130070,631625224633317973171051116414000811086872,4630248007016649753,3377240671420984715371491234843,4485992089236018204,2466271568036058467073384289310,301058098586432271553434656,29517763210385475900449,301050276302176912354677795,80427705743796209186721612236208444452,4120019211105230444888230466634,45677323447882897803023700617724614946240108106829,4630230441943569486,15745023091536398202709564798879574753651922006,2525669720921750189614031705175,94768239705,696962762638974782829834699979537490383963,80757600544266084901756893431337685036722810917987,85080734143377154207030551772196115558,277818063068330149456789276096889230441,305894244658814945802490987,3733767402735228284338795320429,4238846938763663436497638003822,5174273838200919420804549104320636114019161199,276875892503018377040204913,2069121502376488532259658396730630276256882,189425375231147869802389764286326641784,2900654636356605050,23762162853617411593340,3723878398533908695342758237309,308313424697861878548534398,2535607095586705494855033197696,4594091676042859649,309521317409670403855225986,2069142770024421090913625362110526580724867,275160580959274943605189786606227821701,27586206572935639493346091229549707,85080734133502650473727616095751115918,27666474501114692461457323891496086,3169357432705607112966095770776,680645160006108070821134200514281959724187,9817686608908242480069699531576480,295011108088938316237149346,20528235079903912113953252200715430,170161711527160271948743985524848071849,3909592909584798890,37340479921228655137965,4125765703511381166,85080409446555291025315261403993478320,3050430545678742395942117086387,1245245808433158783942446447983615822915921939998217421,2047284952002013639084030076255025559803094,32470161148255189767384,3783433712218764044866279118041,37783490024808610927835,2535607091159018465829089350879,4486128434318415073,3763492480381300687475947508963,30830500685096632955806388292818148,295011108088938300935804138,4594096082679305454,16771407327461332594139393022149968706108167412,16771407327461332594139391546356399613815592187,2254189915986193810902692570383336735905034,33798488866542829999376,16771385549389606205713556529441638531110540563,10214966459026624975600966478395274782433776939,85080734133506275479722491174544250167,340164553166588664636622419346913823517300823422991979531389491029277105591663,10884026937243248534613395312752691284942165361,19960208737324494452344765805172084,9318321265368873911149021615724841558600435135439221626238,30992789678531565876357098164426111,2387020436816935488611519829377,217135016478381409652224084068420905109591016102550170989244361983740493305231,217135016478381409652199564139766471052141254927329392217858334009683444110743,257530865419563517665383844,1393964077190173596047091837218573157537191,291385068013400438760281512,1026787493574709557215508456266298907619152233212792799624361923247109004480648587582913779119,546560061247250072357191577117188770541303582284274640342971554860803786685223485962392774835090296804812,199393368086580535796344335721319241166,16770857370669050256147540917158155108311930320,49106553873811235439160268596194495010595737380720730960072754358535599669159065299840707717206244232422519100567524368114247780656139537363972076475903]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 973782937603923954480995763836716220907033317723665147611520495129095637305480964481309421882068866899789946965526828869968144107375064441413172370086895051600726157737978990346461988947187892122460796001705867912336096122704015219132410779021745427578721817136014522384448719334816060569207755234370672987333561367242754457448794898681631888095021215608796773337963972486151539825263420998565301175331796406556109620338924294917435392447596997538146480509430753001548082126328689336054118652613993648982274382442802574154492017667492013289545818252429702221455779206547177770204606165717753110998047381734357955523645368051985730428916115614254631733448844869664045214412994710053764665274088563601417629549624407842578638649588812896559570260407486513583198735443038199175392829892402319360936975399535595050830402963847174199114844950969744680594509660240896886663298255532859938671516673479736926736997510054610741934664334508943746126227745788567570560200965775430335667671226250706959616714483491681584973159809673255086504173394833160057083095161311322612813174990284846865002424019364748231278950482837025701191566928841016683372761630982345788435516341883932873801550218184514223689082752805081955934464735461077483955666415913362202245784179878233469265853430725700709983520346420626148776456846363406830797286308888684478822489586060462298045105553344058695730693081865084307344504215809597905419448617508781901922152995251093502814542384299130325462733478284673913423356422523029262357631710780752109693457398661813911251234671375485869811833674269433697001933589048495309876763729111278189314799266863394984815463890771998318696441505645467643197662318567484891391017049493295395603178538118014928132155412529383988214353297028040152527176832187790425319834921298139421643809905782736783833705155095295787068732576985196417397251963778505915305324292414494231434375245899538650464464065174864274280543436957881226334680729087598132970241324757392110391382078656503456869244401862688447924836461493208741883006119698695668612425769929337100654709593276593975137433448418731307234922234582654562112077153174745946628002353592235280737817091488839924127615354147355572149527939056007106342808076077821588093948715844560302494451337602522039356835986388217827058303101189334706779207877669662951708186409705493343489099595975521088710007693312980788987736073431224675103765461615372529122908527671804630062295453606551351551526586191297950016705478412252635777658699282528051305447325884237386703612576194138812056964525855593101057871007436093225941058395324793044323733923556149909751855655893179025061689682079251761020960990213905543608285257917492168733021280997274146411163034011113982534814283979245133580408445566275338462976380291959436621668289404359988376407734107898535203075823684828042624395575153701937981027199935596829768263689900592580546104468683050852922824094719722042090627843449199718931116789661626711875057168698473302139256074984763144504854922941959451301872363143551267755812439679999828764303999340383230)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [13661028604479801705528346209477786185266614905414078129411852555423755157861581329942,10304702164991478401066422056654361,1039985999959138825356941495696395294742048,1388479008453439567994210513017646779209251,1039985999959138827778777631649972953814567,2535609509748473419240485951017,3367337155829698741366789117482,2535609509748473419229479867948,37635573774458804377134,419654487516093363934557049697246568487154819267143248089994663505,162184477164676966329528653120705009241,51227354421148629341869851631004975380720161408952157336409753,20203587728492718965585551045695131,281708053610262798514525853,1393966072005891313583303992896390014178976,37635663831053085709985,20771713134087215055784415351215780,27748544965491805048157392490763942,302259497341747723753035431,6253339161641208275998520509468317727600386323840885987070,37340551996411657492226,1388520224420263662784452688411045382625048,1393966072005891313579614427823081800898341,25962603507745050052983010431604519,301058541002001273374512936,35274444571820121528118,58490900147502390790198005455852803897,3367453216250228667713392875326,51227354412164047446161214563809099201881103674187007683598244,419654487344441879404530800379415411800827509313881780801843795897,170161143768255052534732516515558234045,3367345621852282965716307154878,766338759883163532131249006029093184024580621872011210,3723869934872273547238477404108,3437809562736467351158237335177340729040264134299953080970334645393392,25560616674922184014086060121713918177976344471818673577237170015956201434313424246783]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 148911401172650399970705173590554437945317752683469880029192659836403860527869005148244425103753684800379917371472601185168285345178065366532249775705990541817776601856308510777840980707192708368154885896356840612501570756190319482439736584044187168562732024487146409667504425426598564364952641296824863278708635088205907610768001077592233542049520759181983133838701799695592516083610330324286951872724869048485286407898798183562691042128169225618293281065771425694092169135421200694896109350031491854557753323960470735132990891866766503520079415295261464068029220247619856275537944199057857003774735227488621445122285304342368728975002186864179286274037630704441183608364659467143025146587764812381043063499685995199471244649819321335444984541208363433534535609652801162174710303404475570286412099363470618490456659726150642013337211709698080669681424435104153584285756276058423122313976814585952275191974851218333613319886016420817796674869100617161968359583494935477890991187191847973935345483735733379714846969545810563874692534434701786182866829840738014616072750115536000935799888198061857235176022672081000316229999612754070183223760234292568321466059126949766362805077159881058340351313814896995723763721812564760480384570967360784821961891343377995400173062986692422821650406702310084909179791895970503441272932329850459453199669570753695614016528630781296480344177468895300612055911163931389133916075215833372390038055337834742638568825376276078943565970178319219964484321323324669835924383728523490089342275764976428646356728478579686570410136956481365387555537569117460511684037497045716317744091422075453276877527620961335818508382646190954825817982303991261210327113568731496483217154312597600043217897279989070170120491573321621181270573261592279286723416130246374741591504887496218421109424577718257138469175243025560643675652059002329137083710099209521045941058051545906899535957944589652255097596510770116634664057289036795800009874764424859213141654110960334674988995590400417116464723776035114839801085276763330765226135896382417776531641018216565264590596384519704167826808504550721308321810634381815401762408884275120941364600644717622411080261267958862775398968426349502409978144834849381739407427311681103822613772601772435494421619272567804452616300051042366649531216829639329303378869944779990100606187102269492739450691260114118011671003603922397717884074893644887329363143443406319363249874723273853418145292292754641088081610449340436239551985635606116023430302339060380894414838821086358716685346238445816822942491487819551417278598821037215503978114802690604942677022634624227450463168165812237592081097576935640319517434340104395582409392037155398947597172016233680300153402661060561605956460836413302819619419766097820567011057658368733459328853904425861847838585853346175231564696453124348109531543261063459633627508)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [6253339161641029494325321451467551741428025666789265774643,3477198972749944884,102822352966,696982703330798934589699265315005591984200,128159419940173977735010381,3367308141019678125708655859794,114096773288,5174360963117194696409208404110017364249680042,2436534410725430145578361460910,28558890615315806407443396011268360,416360263961302281967763655694126814127831146465438446331013503275,105503627568,50825227534324406443157845764373343912880246332629282879576380,11419359170177658461755825555295426930434808186,302259497341747693687249276,2505877187550125012810652817791,3410823282371012813808573721668020594887627167672289638687068844857767,11419337390112333528039775472589852789741230509,206907837579405655784259681497152507973228571140704555166955331133094338141602707675683327]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 28934148336876856800212854763044568462767111597000880353046610517192285571002586251199249904260756274071407291428944986181084431395739413784330140342476205391112429627669561077140830164061992226537442036518351051131900748926211980995095804372082272788329452073185022453032706955556498758009959865523485671135131980148837784635798003159731538206302673081883645897841926942574929646791307098861599375000702143960190293547322606543221505626962921027413670586829582969139643160345752586735113602334998740432358312303323383056069635246496654867514756302219596897353472526332630257854963370281319589507811054716150239586062113188556271641511296546769496668265829595718064520036620577604158927802353326346969584970057939710900453052975875618567897576853223188387448795358166991144507046151537076236344416515130857283180800731990310637532466419215472898024762988460215938672676342404659122625351490813772270225592895401923786942738423825531655349609427710199716751705221088016587568011216773778322052488322606949633209754007691933030153530948194084328660334663292919602598512061662274156595873277288024618843608988899319994869542180308477049786793522826798401707262051809279307969077499687305673496531164577451786100227540069358319112831969037871738524570856966358187922862987525737187000880909158719784004890767058529403946016885383007744804755074745701153097289149099461759849378186817527796285322991705350195511585645304160859479827253010487472464414591535812300265205274147000729606931461707732009146673044444361049971131017968741623565455438806400011329551656452367619451108443583009649365119332839907985599869676924838522974199031860917705115014756425636832253692168659403815752101292151553889743366528200052279305892154228996688218665682106933532387429846519868978780517876238735549703203233355913757093966684179759102325773596950382096675999121240118923397424273270714131521347095309296538549224652333804785292247993038175168965266720021391295593722601110059792295100652844821357061036486589164285007756849351135383509322678812291402559888476825018867243459652398489595817948979844426622965546191742147442624224599563261000645080573448501012504681404598333245260310488066622059797157549074234956373045300824008579247950324877490320436106779142567343068347498774038657156891140446454947266343490579039372048413168023547213842749085607800957350808080738065755185363185470495304073570904510157157627114241413177128486688343601818594557326643934248583817928863743229482585705910210292445141441384444637366655231410038736650243445855462924291853519045144455219306107168517480407348738410093792469376950839983691632219800171796363933500092499143491661221026495230885487574944107170832804487417548233201213228286840755074385525071246010963960616111228304238700695879044919398615150303347242392393022889917945908978389725)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [472846642584065,225993748123297664182642430146966592007,4269801720039971337,28558900526089675608296515823442442,4558164054496516619,20771653705711036570010122649639439,4486062439458413075,15165900697084577683212991300057834766845221400,302259497341730127272024601,302259497341730101501991561,3377211657200935615718815570572,500954137036049498684588010755248139672211,11419337388782780924555013006094598384135019163,22717170354137377332263135310551708,1524614558913474683103209827691860658264734,22717170371062338806881139238247073,1393964741804221002479084519859043618003632,696978715322035523773821349377396588550836,115706862261,3050424506805154581182138686134,1524523496896422342922441930696009271876279,3387157494051966750919270111928,3152895787706751674,112546777481662147083346864021991273999884108831422,84415795329816962539971963397509618459,302259497341747719458069276,416360263961185526985748403766488742869196836813524178111801203591,58441194949686898072456,7552895380291110379426857609833251629599042566976658873228,512428528081808,231612120100759109832651726339257297434407258846965092998894280365143891516328,41292238765518344354198577185791502672497559870379,5709682301696516845443603174216382146270600118,163513948826715592325604758328233827259,1889955794154136005098758281581492056466265084870211016819642634736922400722918343,2535609513438380744113234320329,35274372424054317784010,35274372443847674567627,8544979008233592882727716879020381984996070120223027453982450759397260718065319210209604519992282,28272923439567194979762881815366616677394205694733970234955784846869928947,20771653705708675008455315686431738,11419337386788452123331754910467157347444202495]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 261882445983391618607518006590126920445112934714604181729097809913244658471908031451252771555940154305815297922805123564265374640459860361050539924611767688253969682512313274174494709347412684166638779057786220496263511866870162574546408675639480559608735205214752997053318021612788980893490668163938976742621693306849878170059939897220409137930310598510545407101413990126167244272977033490792486656580973309228198292481342661426613550157854562992028260300526617285250426502750070748323225479498457042252085450282508359363656508177138591041008198301494190903836618814608742477327723874683222536854344159356518620609866561389508803711539686887400095348459853771881931874398733419984063595148578367765035466719584841822485231621912339501052618953172311001633012551824365446097654524211536605395072093991820682050279887231545439483693015962029310025462035613651691131566078386083682242804837969109414943355035963711355026710014544071597603797347219396013403070039541456494967870453293485759406245925984001580879642648084020162873843957757335628349282950203509255577218962114770576387925917764155019318625042454334155172112964902801419507190792714714475691703481116787028820137157891781489965208524379075995892784212124110675968452792216526809802120173562704770951487887317530414067408798927569694642574769728118723542167862252787584279304116702622093300429057094519873668481352777168074269577758450692336539742573927761657044065982773039436027419421249180212083832904318232657061722241711577259985694990105268560387180794044314213344031556606433537700293256914710050696418979441646743128102176601745366486933558085653941592871638739016522095800873262543569234934491413701706207009955116894956557063929649900273945248971042771914652717771346804605639928555835875026161602259522612160429353218404167660450433863171174694858392364091551431971489867014315368553594342084758524924477802878788021101891645510432575380334636939273946798394156232969894604867325917706914733999586505028953447713403891095392362971732103786617728798924962482624282298432826964001242738271480638660278065728022758431579218577382509412523158308257175215727749057534333470935186463334943918317127713555728095470494570344188311452699871838845490963474337842810026124234843473978152898715357360251441772677108998175128627585383772273717297461718276484339577479617146026226960105346021776495158758777296165176963096944848268661433060002265536453523828501659238400432582342646104734983574335783293336429747304864325830498885032873892174695866054792446171151603616950945015592732768278364162201838762334531436289738221960291055540435090578498352980434264469216975633273876127787966223515880645125448240349048818577046157750658251049489619367815620786247967747329291477913327804760716437650615453319862187890563852704362769268518510548351190875164684818119858826110135245550618590250337277331901898793684313286157085527568140672339342853409980)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [272032071576140767028026451,27941464329163248700375171472338991841152503762714598746314299744817913021,1377623212498373719080254356883194757389508,28558900526089675608296530587425989,28884409520033919664532302991105224,5397422866262004092265109251983708565042502857,30992789678531565876357098969734346,4594223630059445452,4269832506096917709,4288379048182891878979671694542,231612120114239079951443528751531812263011406300707310541928166189078531153103,27747218134252147842257,3387150244924393752633693904083,308311653612226236653706452,19797890041791246993900453969009879,3723995678507222218809292889309,3723877190198438995841274092766,261155133526670056931204319,3733781919438559667073520114914,4107742508908584165,2535609513438380717723344641254,249914742197525363140272459832631237877,29856974738307892383735692444310774,3477168185889266935,296222099457449857416764668,27057879023950306507087396519842311360955425551667396478035635230925266385,1334056433762129096304667555606841535536615,4413996037783592427,27057879023950306531607325173696533094688977986072343415935461185862901247]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3108789855075963848295873327318811049667348699604988442595266148691237584541947438647761288517985510322989442280228602494105462018212334118260572623334346667721456840512852648239787836379376702861675130416448166546821715809304322293725229464196870896319059224014944467473708847915122117326995765467867511366265189564167746893190373335331220316203832407245917208991359434083037981367132406305903124308447751811351213970948769796915310658578799562756116047133487234343607505551450548088020241718794695979427881590095523639595482155151767533315891071568960533562436951263644614089381325444732911847672273407863797147331251565585055575517528986458013940789014203529896123483927886356779438996159129636980879476067177712682495997407528878527678849006218042636338880077842636500863655659960134501792467736133880023292759221022495464867559159142131638041360575199254387833586795910888632113029538832294367583961705236345145879139060606970050996327468518993140471672897654211356767919589720904305211297186912659805801768684142151661911293627292606946057218829969356242170198645626410594412237407084675602029519527626675380302374774303692951519756067584193139200650618749159564802969476659309647148684340436963532494166791555869731118979784559846448227559813488082865492322117469303317174235996256452344312585027050425877172855099583531147499583015204908101419620237196611498629618281325373941305279809384588164562608709995599083645934575365246175928108305595571660713005515005916210153853506124845187684297511014119675090611580936056510205014057296417580105326038328448242936594212015361056081010607883399894788230224812714660688413542957079091793814353610585543555686081004787462208540687761353148829924369977941436780476934330420713551799085258445998813017749337374246177615352679906878686579765146100668593532513909930375693798178511204107956615905269333041329086879392587630817396456486067172156419825081979313077285284024855553766652245072038316584191279562818060464045070383475358951925651226478042305210909121704375062942829647108700086455548488075172130952991134202096180776943461490124439232541046962308640446604405112427529134834854992166995823549802589567004480673379462517997784104238716148306412772341098318171518504567221063753384213242765397804519620331702425210013938536393317088261369600714966275245353243423248562228910365135196424141292270774673961098908210870460524691902046431985023864395226883838100788766308347224182934210454949803484936213920296796958628887928779788368981108670701253731701766536640890409437205272811321269861011511154693040465706378367550271588575846580779117758611886014748728010157079268219660954929297033185794890162248572489199775570211798774295499945963560615837079791272965448763645737160798261258585991445763526780473942383603038348933922745876366416457792174037074954883719697962506036)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [460609592719251970575703553,696981374102783347463882910898697907346948,18256347675286510475810356862950958,658863766020897815031130392129531162435179,658863765777508899787310347042164147002988,3302963748040808696231895554063647059906392705364458973457355299233490,4110191854149645906175587262163,3302963749648237139063962914040283823296243406825419963759246887231300,3050428136091370625695794995019,658573108305156260400954346303379627886815133409386329,10385792148212051807656014795906907,85080409446555289696609179166680162140,2525689064472805861821340196702,237277583079410889398664550437978120078,696981374102832885625458337764288428253071,696981374021653717518251031100181190549395,2535609509748563508813944889236,126951659389628234818737558537022480277,85080734133502651802055275002784915351,307865153359516350140404817103449320224471769582591982447893842166778294094316894433490727853536574932119763537764351]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 427837278630116511422773649625240474810938454828686762784783590616458474487711643327719570862220065540690242501630693516056233811750967141581236583774482478292833027458153008920089834590028100089471347640500641632506762607644936556773006311968271967719767276637267471967290456848843800545093961734705774664219250269314959161892787746884767673113062863024555059288950687436523618674597050453025418000888489203449300669684048250094338721592099321825895386193387160110940986103584506851226038241364022274104927641191509784699482898860482738133361340342567346326696217924201350168032588618410094674039795533700128197501472739816539459844199446465418570323230200003800946384645307531154909847243527737341921136631562105220079086837960412918573128312987318726030867815767879767449638632898824707772038068590719877435521511724766686849164167826617431805775240135421900744944404114346897573606876238576643352585817803405302969376321072159124667749671891619110320223349220977631141328158055367354206312948420810734526175404372946804972658910019191760218978575742608077800421239778859569305445295518361988789241461255466027006954497375416805220030796783427992550165960476019531730696849442172003782560641948067515814748004098584495585837633041095401888412373013244388877493279742565283808081208326383386783299472380584583222812490987064699147737472260504863411965617272898534233024828566458693582524911406557542425277563454888714120933782789172193790167445939770015092976964401505728276774974216383424666944701529334045245590929433283120594604359068633163274944041059246246948818447530496750436157155584850824260370119597066753614704460721991187389397026508105716002600003907367828814190301196087405934484654172953548258026303698376166702954221758221695941865685365744723567222368421143195433706373186445629434281325000430421254457501816003990829735694528118836789508969552741511990796643982201112692851915753803948407284915628406586215548185723896675872106440633351384338125277839997512250935083096250247177745042483769554729347974568215036145974220619711397909781590469007285632717092795825503268238419645116038895264176287285491808121134968469377514027420294443516472271924242316574423925038631494360121638992010233216316496707645315911382725903716158856543854405022348040007943005854363069454333829747660957018060981197332949881685566835547323314561003310650189806995515524388555139763750153253820012437224730813653088027071758213893078627835550368038527191893017443000130292981655443649267741668295821568319875412359231420439020293621337659740797993307853461493842681311568019948795179842105168874973267012606650605662207025580367583561109552269427621116018913883263153114316858677624623853889894234449815210527367978731966890423126086258392791393915815038049879026898408273005279589409519429)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [403193816899210467591803035011258956374171042614003312718021533724,151279871043618473493724145106590477321612292136995,85080409327713050205361769213288128550,2525703573353618755830309888039,2535609513880561791650951241771,2535609513438380735317409570875,230707494403592574645276961072279948071066579973640154589650351218986689372372,93182014901860987682717662618940824765372864307470,230707494336161442587342236541316328168067867459371320290750385107427622527311,230707494336161441579965466774282009683534363876252718473440565787320897642940,3837508939080606141,265995560126508718927520191,70000534797267178604988861440561466347770228627519131222813553369324640537662919738649307440606487032,11419370059878176188968051240542739731419472383]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 24714380160836248462673389120129284281962152804538772009896555941799005722747700339935487903541601237008507699589726187193153598493499444471783405913615438292899622421729295636832432185894332251075811751724594547192546258760576257146437370745248087338847778657792279834517252771589787822186441010628455560429498788760160893868701086308221182722134296880951378840178220479788169121201113399772836275042508457893817386083566160184779229431393377955899810383203901428796451462385847750079479981546126972395500190811684465617478962947481123719035951189920456601707614699057668031084797881829693244621004090370739707098210160563014149106295662525971960277778131283969013496166448052717267437674150302427865418139459041580641843178535590520810490567129389561519680852666321524017049074538021641121559509127440570934941746079815334892740180258082749185741058638138030895921094471225851617533343465143031162667870516734335423630322869050402340842697367192771900680669283646936916970697345032366355805704359025299682262772212535400170602727777676627208845666244578327278095318262076153329650600816532059264807075478411081310423466394415074978809086239124975480936364377248951788102375334034962996360635764486520438044214128899129755389840042156860927629334029995093265656667227993866525471896954226379762924041268754336235928414998182536337071501145861032361799600328377827785899880651813513823787091332325677104734748047627785596714836694263709126642582133144100561726220820425477979192613153853209112919376229058951820460645433461013404029226031787003305031182922609130733525664061295744698470248210796161130206832476897899273367588813814388264289909135362133281045964216834133481490609135387566095932024525469032407803665900168309535202045285522877056519374074651048260948418811995513949948241471162145312067922438873082321630097015072337580606119580875566870170943272815071386981294661492229258593054107015208100830000847750623025753247514917669518080160044494780419720905819680166127185130880869984093865207447695777293480281599263810488420102402714058938330920350048862452105707533753479841077909223876897474463251581109977010081070465763906230821390747679632443462079658508048066447866869054936385949717205377177906999659037173346410435615023546730514977458795059713903665583932684159808134401240797906320504992005207591589007798201518516838333789846321139548791555491259908122909980405271397601061021124117753612350534714883513374379809287125618595891480296893946736913610874029282316770023720936724602515995553405718455291158531630803019104801804552743038217867851842555749111827771110099555832905231955852335154403131494068836312399165991691750407042901946921225244729496454444451625189041202491684242188107849160664943228063353754412438199681856586110747052)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20771713134087215073818610707603984,20690563683795981453724519863493141,10036386238300503480278954014842997435781784096,80425352617804778330648790246408102433,295012731618618159744033328,24340010744287881665600219194466892,309513495017317664118579901,230707494080027113793209071681263635674354175603106394403532713301016666317614,2535609513881156660471224083250,305891440393341992135467834,230707494080027127251584920551542496136617744088645482119308889859899697275825,302259497341747693687251890,1889955791503582277474908472374932553764584435201327648173029833464662410234307516,2416730996873926539914798474181,1889955791503582282411422144338550680229491982873379163121237430365402000280134599,159158918168989293215398845093353707712367628709150588034755441401060899923282626256970715,126832786289194808742098422751550506775842439162416773586688370686861356031475863162856444,3723878398533872664346716021757,20284756968898734161355280655164415]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 515850502559822129545211037720083927279885550407297678698781994516222266551672133443714989481118048723849704559286571725006590274438100278845622715088093055716135407923895283090113345345803228873068918802945574863521854152308313775488893244695111752389379571633727877846371491313340689964173718639176767915060059302817493358930496945059133038006724973831641097451859851577972120780351868532997018959690988854007291546091436992256534115358603779319827743145271474343117486663880253457663529039373868246908053854383267994668416724579242369910037657915545968712211693721448684504350422290314026234307101703850301192303801075066134129070877212642695495376198981870343156926907861344012896508553800525081703139599441200168012152642983205192284047381021970746179478961743268841760753573111449974855906964450458384335255998661822989571778585590967701739356508233371698065198147279350838981839142093297855031088866376459427784402698486409751006242076213631937493648820330717199312253810146851468909492538656951157171958267904649308589587705031375230799716976480129896863318204022854571022257016508378332770810065125583143366109027462918650180539011318811693303015536534085447005127455181510932921461465650961364151126249585133939560830040083152414743580888626504173587546561484732945080856781394770216574260836998866299249076515392728755044508584307472225842166536801399558668343061646625039708699203130941219023962644542572262292442610172103162017107490452659291154915732561753840877481876210532151089659116582766703227630286104328059696639508848247442157638323544818707448530810555105682897708364094895156445952650676198339255201993079376854496883695349498981258555830966958420979527877129952633775293665197216484490081299244553048205407471615015551977026900295866177661990162616706647969729351440607082599708926053398944136308656547260422597520081496088518694758952059640928705150457481952770953153151937184083187073704782078016954727646828879380187321475286715070137083603386831334181117315667035971949996678085137732019805582251258363788268201116274695700531227223370200024561404165114873648365331763000111447014102344937468195521665812216913647986766803982177304258924121202679092368413835722725098854287651446593878159996275539243679115989157000097489605242090033042202506491758016916164404683126931784749249069326160129211082677667481059112580520006236846624119088042469782463376114469046374350360554576670681220591753717692727756198831752583681557169476509704179086783779915026901540592194445348157693591982219421563342273866754025092324688763048637920302020669617736253970734742954376984028125432397572426635701796855268483029437539542673432405272256718807023992182795378969358807530261428563986134012304951880941466753190661560820997642166066604079197391856430858516637569965342064298099427261518543809029650520807709101)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1361291652728855717537015272974824359437312,309520579431803472500270082,37635916076618324092054,37635916048028336596121,143573987109859426783292477270082626716,28162535898440809789210091757966752393678464300189908376797076530053391520,3260969004756772001,37635663806857926157475,37635807867068273140900,1393966071762452872272037522319671197082797,20771713134083672740419935598290095,1393966071762383533127007692584784856622259,8073768195720804406244718581195259217887765694,18555613971247211487010452786793984828210193648,3763492480381300654496773186801,1388501613280131897320932553352704697345272,3405119383647626489,25962752021863695313028309848728826,93180765929396965399372434329674339281044310205693,8544987143942777976030246919742157397139195221389867345059324714304786936198304323117857846207751,10142403239017879329867730445280522,16771837385879624552580341709830894660703003919,1529994602086104729265390968916284338382101,1128513115656149547521669260328633063972963357056574785,573444380758737685475194951051719533712024610779005753359272925186114734144353491637923069742682151724380,275160580959274943604685319674408871308,22828256851946782815527547550288067397470673917347019227962272581404827953604740654489,8544987143942717267571274869683123893147982069908466846211236333203822492528130169900271084381612,169494825839859850747184156176257066432,127330230972053134337127754776463864503163477551568191745676069428868996505611332372014570,766340951198340258738589802700610099970483455058159083,308313129117545159704913388,20771713103860527412232169717474800,20771713129248412454085742837114354,127330230831241809542048935684325140470376133335278086234370546183302254532249916471911925,2525686645587860659281306330616,2525686645587860679074663114233,9219945187081156918701755454257443554974213635319333004799]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 658554668640722162668401408621953062819352510325385122534684223887108204054083907357619328388305499359772656060787746112295748837911445502248038884852718819418655994289018847121140553719737831276402547875097077240903694069907498588246356946803848345775481718880132336895676337562493037025836103190060971138080862373745288099764476350617676167467350788740406042542487637700710676878355742820019638292616562677176435652714728932065105151981418393263177030491711753023888705230171316969172535519367671697531801770217388245864332407824418626396474871293808510766973020479647822530548409232727788779523087305931813215805952703474814760995990667477902814105353905184778862631641271912143984537864203295885684900704977676464920551775101403939286737073143538290113590914784360530968010267828574036162028474269839985631919290195170637664133321825652352893801168461467271284690701313392067648414592402352846590139799304623612703302958577063037161946990346687980767761716833588674130921986535092719322692597831866938912698797693927836447651238156752944088868817555948301929293307865192633315269576952963554490756836391576427237440452831545534429556015503106091372589539829216292596841600737151819808504338702241634507595433207533049853530007558314898555697788355180787894540418793248606767334285762286006458632550620039691875297511232969849077236468046284506001943246309605149517806187288148927499066927895769138057120583120710272685419329877622021276109698431733965929498903064043711611266285861262203196027010030198909386635943768331947768539583553264673879681532659814304017626945100894628723631228673660861729017359776881709406944257999939119345091222177335453143656664487453544204301251161371396077189039750498403489537647826433698624849706494730869713956695197998347401314700700557912721096368786155866605269720285352758887809198038753221835260161876668156194488689062191053733192275062943138475969016031445283731132687773911475264223764026752822646292212887672885205594218844520157216017176618455710670345837339210298649440256632920572960963920748438240317282873752179639154813836195203877625160002911669002600135900028445706106289458459551313166754505466927504960394536885063156190738497117264269195059011240306867693099028196837016844079581588022346611724671524665610718927432079341140324474575623748173167985130970894126141412129481689015529682222917720746579065938868436280171070316327416635495264263153791024863684045931763508210055756942664192421955137166228223511539431090428738548794766638087887169585474926479465079027623011137101400781365698575363513477490218309377718876460812381024587858480511406861461388842914145633381464657803916884932439942548987570090936503833278141771323326063805727849317604460624160367795527324307110282783224528406729237408290675803495438079746382243640430292876529410962765973948412530850923299403311578596494929567689)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3693384937730352650,1393966071437825365387176421834016080832127,308311358410295443220342401,27585225991437814761618774327338627,170161873994446093104884662605880501896,1043089252123059281015529431398410910382726727907837819517411700541756172246976614340875134721,35569538438201992587010,560818309375747,3333000207026235142,4697656361980691765913839056176405213442196677231907604005061090145020538787058886959545975622803096040777514,2535609513290770745133011085099,295011697790203145453446958,20771713126829232270789476226213683,11374605215989866659952534544913617236760766296,20771713134085296324112199046670205,1043089252123059276490744526442517291340500784599019932890464658386850746682425733218056677316,1043089250969532839536837877630857623946871035431430567659265194953697181099280449523677276105,4594197233455867850,20771713134087657903736380098127852,1043089252123059281920155128564943687129375048288212099621083455742073078805238989402696460282,15701113137996055871772701717654303875408078847]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 65752721230212837572065875134399424724395915421713971456496284388625415104093049733212292900595851596422389773092221172018473075138334278073341943704911421709937828109444947175365234558754826185338062505087546038660907746963569601763889524654969386194579498439838513282922952315216644117524398131288473337028570618427264553128847094027412869695361618342252233965725228166688828588082881192690962343071818456229580032512010527898884486267881047005492628893793729774451928481502211357356575484718452277723929288714442695201356401740752942625755937320128083243316879899511477542985243774487732396448747572136564543896381999019858547651981451290011217379993018446914035786507161274449084927341993188293555698730666103723230488522779677967578513911533578009571828567821004264160373453661815234895605928693631749008666683867290580084931412660381637663930662796466682854028970671576841799386826016753516007920837774786250503932223577512266245572255186320074956423658814748282572378067049571266963985118980902382849641023612240759061117511902792847754875134969310028287766054757013408628120516078459178736061133680381632245500302186517378241366325998890340577044545198109930554373032334232436831653166385784366881973982472530801363104826521222356378673722302356601463311651930472420674952670169470795184769056917715372439542742588532051664879979824500313946946904154957434665077119770682910404375890416153463360914528301602754322074614504442717342117516059341423724348699605201846262158730529293933137667577307712664264403459999834261735353554650724660073465374171671627579938516145750318131720762602374381728127495700895399969394870464863301340815868371041404583954252107604599151649267780467790316950629029907446628611424226344572986305622421395078322425611555032223442820780151097971893909359723106813645588021106084672465967457216324201133632408231928352966154504620964739350437143720878314394751905171802226320998652816526361105312785431188484580873879044958204681412831071965561526299046075585426107367453526368800396082878266626400999538267782707341100747850644626864886100066840297336341411116076681089706507857919405771571721935881642055369005841849940793429437027205748605371106557061255906026881359983123017952202333236693522725914176190056972173671494428929334952101763662134734507043989476139892227346906982946476506830548707865892810587545946492153148961945669567260287725244755979285093472789204818656515024800861688872100895019493783786959427732068288430843912579054204289569114120649281683400557167348459193727200404857041884081704789675984152128751428478500085269960150043042793950399175247003577385770068266874478556775475859998074887215238761360281398769161276178956813270384233343246105298426954133938132417126955019401948527281133264129253582448942332850860754122794836428213235369226717133998121494427116074285307140)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [309522645683371894986713160,667516031248460165039283364100076107028929202350598235,696981371668616879535610481117577068816484,127330230972053134337127603388638520163480982803304179638631093739962430596703960569096330,11419370059213399892184681947863272733923813524,6253336172870716588360138270242547704919833111692288469158,295011108016880720856885424,48102849751575280086304123563068114453373402887558801700289834899825296431075730196365088513033181786388868245732,2476175089826243235139169102053,295010370147117771401079142,2535609512847940792173610346857,2535609511667114938090986908011,151542377351283815596458987877606107514,1043089252123059276489750513208898643708635618768416452741317013487005974735562955749045971403,250569863037253999955964889059222497740,231612340929682258052840907077758834928596945366792790040299006147865029519836,70000534760588096553608946509431863161281387816197312569848266100856176264717140626811567556308117983,2582563900254674859081457695714506787864675831790750987800140500635583431960853853228474769380055713439710902915713608191]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 45270882018322817552342657728753010755785438565882759877616337472689227060755991837730011475501993134629268229953850980107797773310014525559993178007845760563051937949630049155695003766587425902987724578463710970466298312688913329030883713619686074864910525937573293613428460797598549411105253404733549007177243614417225133967179904259254220002553089505259797721986065010607678988578438732666117301746073363806371580811421680205974745870073222271316351327037351062940461025317182616793863012851932700354128788652586398990675764515821587342386966299348133445184350340210608421980508890976750980487720344874893974107519453149095942834279162729944149675420977485482197525052681046474008977210813065064667736021167151428291965158575739799695573986546751299927340071601605055593686702142278549272385465144764783609901211670535687299079623857297656705080725271286701701851793530094072149275609498830548052393752338528488203126453651404079377757835075211202573958442068499577993992359267445959234997770109843861783867084277736192495772274627344293165656717969596814507218299251064148297419381599159678006957157646245485112747142607398299050596580904943052149125607193452278584964306871454206092934435352319314119861685148728807713334795310762017660748532865707148530853122090461215742948911771676672044311772200056208055488376295862048609871911957920683721039263943842283870181349658384571923019264329194679684943649612518419810081190466447678834082369634729725732338886612238230525955295979059652812207168022123260474463907551173811103508741944762108153317299563588301687161584420393330974174074073295505088712264282822891811901274647923623339282500006719100703473402322782806161154963436961328385251640093572014218816999563373917187014959336957266314056067350969660961822367535978126372678874117680892133177821549365628330690674298741033032792696761465844258352728925355255714967438747825177971154973550401210479161695079014801757277665985148487923326832085257822847992648504236579696544656011634813889199639271597042215585370096903608334537171524251812122950715228637788402752864181239653326307449867068149691712876594382530499288467658228067388923822467020817989902798042756834788339096461510252481375948783438575673903304827115520559237645059200209406529745134107222721095978414354103417015807398293690938961323118030575167346263550772078887309180792123832750722119962490220202947877423357320168831176514669421119820904338060521065477108004374327402750678572863940988382573492831029722189570783348430782802686946413853255385553993831150252780877167399106004876495516155907963741238458506967838573619662521505811035035970497318456897458766384088205338210319169787158998579257754982853501338775885106069791998481193865517954201734863776433309758879679130809411498979779880870399539259695737596907217964501656)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1361274370817997264504687130654354963311243,170161873717110042143558576968635263846,170161873717110042143486514976281897840,3405132584229153649,1125515574459775812213600940895481980455807484165893058,3333061792829811651,15543241085455704875137646897929074405235351374296608084471155853791619674357108976580,37635699906023689300939,1043089250969577389649590380187265593994660943891345704596775690694034236956882874987467385833,3763627880072827276981866212330,308310029451976447767686124,21073640682713534636423591708832088480015617695735341812468868447766090916676961203877352405962168785735897119898648958872575]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1186430969148354941623083587432287326984147925944064149661657258685835862057284754957964285629831580214095865012332632476875462077078396275621898899620574970605975737358081194375461498202138735490935654173630446281359790654119331505686340394159919514880860630638691263313839185993814219663496050155339708750675429712112754834760728419794184226066279293746933853549206932141441876517260727594028059737443882436420690916278139663121976264488152634665059049516843827657825229918234928960607070259935037281731253093006589561141688685655718478630385785836657749070084111421689801114743308526149036176362815768075084303954357418446912363033343364249786643405295544069925958178991464880324490910812781063461825101343622007506628926567891056373341577660763526053782467953226173170629186805100231919178915203534392345543585463455493944579624910600501568297536237510702909697624971963305759697122824047403295752769837700675800497273663567874314527790334839184474697259433758607737417522393344675843801383953898391440040801457243717748191286565992588387063597790683746459165593129072655126161244109109509944998341236129364685777704865326876725973826473014421703158537889630721966384628977573299897450190368770845401243634495463383666991908582114606401909235158943187633719330703840104091559112264995049206370302671374871992791130905686544114479651965484079789090062219861904058749499181914237042577474282748274192810313550835174789541668872965809171706794285959794178066192802005383705044993002549303666163478595173730631664379154245849677637874568059257952404387386520127610049634197314281799937241299631159854343541754333476345218646502143154383980020141278620029950698552799736261242966617419624641652894432521587108756379140018093988096136579435199859907877232581463553107094939165480009440461746094978439161358743822707583325819636890484196407186184097376305164006495344860796901308366396209312017515374219058384375101544931454576939864001823773199812680600876641333395071108908595987768550986156007354043616031288171095488814066058435595333058673862848567913774713323701661006588390778986435976810964601559378882824197490675916703663812369329760478301278815627222608414773315120444774395776190059843185254805859443310090562857783706026208107324033043861915707633984752280992821248243708540222426277271556277602975546491345328731840130485065900956647882795460398708547780428523782647966066996070809213470234206659506546194568464965114017596477384752539781795331968716688154073501083956551041604315606269163963695852697706556339591009945582521397780998910070714106511177464876860858659496040609867264752522975021215390515067670918810039958893639251046884381504721052412377595087033316408155663693368383126899533264963950608356829231406549910113820407673958431121919626058973843453)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [15543241068266822453962125742619154910696186455417992836772598928511851992954119007511,22717160465124173262914251028999458,28883300214535773545686455465159985,2254115479218380338013271559651699272363314,3367337157157936372267916504395,3525801946881099906468215401804,25962752079892577412450061631663438,1043089252183767679370478710417934694133063416641094520060526845827639700158494472004637437380,3763488852275532122107911187909,1043089250969532911917937361764632501911444230004246032222851341672652325770295981054137347561,421300393955108069852671012428862421758986141468826590147240570366,309521760077484977357630975]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8585783540239096251274430385344851270979727824859030924609412007257791539469631865353409118528582915289477822518421542385419679720356708886163829892489828892574831148051231781111647575025311694563443563542610077556807919210942665809680075623697621994112603743925321707555416496717388506727465768188886535087779481720915369346599786905886313878441736555182620598057102041557393441167381423543822308727892386711990761432053175921901991135618414581519903924389594569134663875651994024725027386741070593109021335375366193204046984484864128768312777283346853058566090886940293957149391840561061724814925474564696174539014172030282592742515163498553922412081569296602250002113023226350249309459744149143731848697894341263677145803454610903246413920346381074483627996948187068368786623333536829905877848404902268730239589248451225853655504232140809202239130438315228448657324298411452190588029286110976821714443810889323629408018129101469727674497943710237652279072026819190532311245997747281101077557622464257540016229293714323458980881864792671233759194495126805121114987796409302634666874070972872705802019346389605199447995315387882970716363477160990398941334300409093014948761018762583925623506151079524112179420462147665167487671752900654845741492586310114647003719682374338095233567973614584389908843235724166669966691329102869639725837389146550959201593165219324148061590544262905812863029570806817189991675626654486890168433215712240244502346828259231501559068681975044346821918459684192345577104310638503426012122249309347418398759946062928183302444213364208590646885557021187791982520006856837287189367705372449343716098183303990779015093026944079470992820908193400479625308615674298582951219606325169171282069864966081658718121181867047022318101282269156116261646010605987448133802111901251787876153560882218438146734151076495853799335114913783318160465800117940267904618586045938665291362876077424141192170990883143702704090103552162878046369271736672561606417768081048095114898853184994175931286919260361731537846953151003879984606885122401147482327725167723777808856788336647804961427758521000956662200330196119270447832523913512554988322212585381152037388438855790775139639585771196207939437317944521724866587329379287991950489243943753982585458083858662028632254013711320501931172626390538999357674463862703323310440166475183758226473494638785066855466132503325003102101534072096220384782737306531292561595477316625181764511431774568645065446683479742568640012311965505754020051667304081858694849445355330871573347872592401353976809735887902352990217195796423142831013768218903866342825689907710920298235794002771334562206960821198811321359523880163612293158553791017046474292868838204081872722663591531367481966460338797477060290710411807121253420649587303874102765740603975809965254745459390650122952655424)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [309521760077484973330574848,3525939764424463910002218905094,15543241068266822453815673627404143053343558032587347199926872528060619461247654571677,13661021196501403980894153600998733142076204620139754350838071343791107442191775182503,126831086327924173856122156097793504687866137329886394035174984936713137986908018687749872,2525669720331399946787579735796,12549840609659448304035840689217051723968838456407888355628274061524545395581105746280256706326287,8010868158327514378946419563606718922632774215462343004059470174673181990855052769059065884192541,15603727142195578174169935541748690356818336961879299647744696600894874540170052513579,1039003740582426525508138440298025188720385583091647929956820200910562236676434669637040484199,295012141214655439283826566,295012731618552189046370192,16949894967450083475840103564243658275897094035,26713858069393739001750,696981374021653712680776631060791145672600,89522684957933788478152869608737755516313903443925,1039009708886288962079500324776797549815421514769530317994267681317956366463959815574322819048,69726794647571425765556579346014681143124190055271231286625338968267467259552333418561297405574262783]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 6287714547082716549063815978800356342466294971922816997933377076315708968757439406165363028724752741977876716055428023883797287378379832353803831723347734072143764909193290594453235663205860105462927320391553343407340237124204111060212310824446097406016589013802384246452440933546207943864778079516660616459451774155543109978367236710784712502276543904938870320241604656930342622446893283395186154373910118495401934998475196087384565619795553122663553656731655936018088396063506225780366057230929923998098278540468937833719493508885483199269096703922372728400092816264384906091163303172582462299942139722367482151223475439876392389381637203831360879894949258260336429523900269106364000132426067266231958406508313254187946197626924730262962291122851563366391129864480608967509720386028143308366517466061545850052416039486556601178744356312712861236181516917420929783692674693190344152085373007299096664529414253157493608247404322380476023689385669966133678355316538755109182926583144218858843076055106383279240522494706170215065343731168968217581095547643693758980412079776948182891735169046083638792139375797764708064416842770355779294289471646546896796303221124174714692995312339035452963279228731458791518336969703329598023728218666418669715699191810611980642379973999292910765981138073549697831284034380212034965868026965587570588679333636295744575804047211671207396402328656671423042365920545860576272903604105753770644129035088694860476501041788185361310916947071083814591537515059514132042741484214283169615326886242773105571256564048515178592562512692794812650434926461905772488140802988908302004155444279445663438539398379327629712541207156452546205824693983419878336275293821099771393254448513178928159226754738602663271363272909073524324074255832640604129072529851420471712311718219218838115261744424795328590484952776697335019769258330049135336797266596378120765957925875040481720024700043979993175264637263114102147770828357505518567499726448541555805949722011302447257242830220982677757002502333196660923422618815544480061475188895261647966567921218418077469630947306507075066145606603652957277319759234150763151280788715856809770578825460119937347379827308667639477528365642977426199814545605529877065826774130776691123882664036106876605139629141380870679144358458117568735076369634472709596895908347436109186871041653664404340527514749724264383159024668623397076382820591759083890954969771782086364974739372746187629960579227427385944031369950193254283430023759079001749269621950785603450165194660595121882257175875895002645718701023637720482527634417824998701804134785911282277312483382226081739099326663587862488665486745862071792322985212557031296956709082098675978168753501983224668301905492964202388112023213505799156389341620487782409864643966114991016)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [206900552393192304171705722410760188687272850335633751313851347174854176343890940862148638,308309292032646025866489893,21842746550680366231616,3621195402294603843,33797804233620110848068,80757600544274061323891967377606375058472657891425,327668424520020,2684411477176922454,14273865442630990773737380889439089728961917281,261151591571659518334742882,25962752089563983969340706750509539,538787542872549,66719157974042180683292825323454296785765154833903330968345480127432447667511768796920743053580448242,15482406683591678220328819597584218635067238461123651622954078460404878092849943556606,169496935438353250797771188803591254527]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 442053144943754317762516941904362818560955188248573502847980211391567393512564195591726061655114952731764262773409316748305962254720578961143124666696976168579223268986641407270828992154600526714392920191934466761510503453312410144111404191632442883334857954719948399558289162261507273143310867942896736244750060903701226173500251277576039009677245767820583101294169551970871398507056357630682942910408358170445484024550450844719665323541121143753366980679077110053486090662655752698668066820129656878478162042521735995338368647025679469277714746245290184359897883023142658344956817851729096813271930622379676326194294076785009117570486838562029669547733405436687520962069528851447574579688459580551752876867299474088694793238343983046476069536491862523645494854728881318076079111013252819365457414851834016825494732851938931391291731119519333738839045654059510149656610308483008138825905179498175978365482829327274516647287664586229639486973429037464722233106943227553799538197742515817702081350895375785635817212125481369098852685280075521992916380317907849465940676991984520542729739710270131514535752986432081677084655372188866273384351239038481104753013404823042839156452681646428635398155313343609105914764465930598413838567128890643293273405016197564615741418166682249096804618745095710453242028707677156692173860901264264277301592575748712022248312430694545490680418396004555003801135429337299572462346262965330189575903828108373506381455412458734409603671971158545906601485919426148301818980055525635171699987009793148203553228163029122358113369895514309305673090444803958919441727954670485261396076034116767206005728706533638918704821019121060105534821959512029632480026928123582300644460068881923481450002995512435796191171534420594368951881182133609116344128397159075305934898951207493868087461693371124617039629948402784933009769409677594895530022635957425116004779873179201303140884700000952933138417837227620327384131474182337098065292592256909774525840837046941041257062735664379341266178428479040408233573347214686245183148508289130081833933275911330113965039801222313996570423692266114744952506842671180914529082899232203964163431935478979743669262757200692974861975092634996953535143243749626615764596384422415544415419410211670651785012170878461485033876668180165567753651877081090666317529523670155426362590640112627868478561699565491158396456245319673207127352061125457036562218971161804665687558130640282615947361059395288880061900612452792632136432251086122422545824757803851008327962441667902709216954524210061335262440995681399192016961241255655881172819363470905078989818537971659515759282690845366907565091075723951679239076480929470181615662375572695889639293525751627254855498264129602057034477883982979493122731188957260816651506024729414398049421080830653096836799088062771294508736445071265)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20690543876752105810274801710051840,299847991454552811915325953,2069037098021378679838237494041271326290438,85080734133488141592878647091749597704,34831632655246777528843,25962752079892577376412468519678476,332092512809496,230704402030263909662664804400102762791488976033742929593175350917557110583838,37192869922289237242522,37192617700917553017500,10385792154261403776670171677897385,19797969280835569518417393873236652,1889930460989886459978372815991800204303320170231029912373250149385179605986587435,295011698258590702987817772,8511490122358276483358712376111314919417311453057104324701555980446817549423219284201557343744871,4594096082679313256,2416724952245188607386301281140,1039000258773373722080999126808969228060252755193734599094949741355860763599394953002251072486,8511555309499176390372462172221903424946045532925623157672590182173128166137767778382791888221171,33208084960996975358965,3437799688704885237958316430484445656411563732663466290777537777382399]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 11130576392099470671672198091974044335339879164191784841199501761526201644879239464674002014253992769648349668239184101636373533487320453351138800165569080177633051286043293706622876747994893696508891219453289387622562672571770901297135412214349416149412731026153878464489951826079497870417982598737791657128913952028317743791541464211592955813329113932128542606754578741731401112889090632469653759914849569405856318519431608195805070052508914392141376641330329730417113365787964241682761736872990631214674923270239058372754456900538045001045162974348652934464500228224733589265256407504922617726269456051173171238477920434741973366320049688711668868668655010433051868324950799256293469366911074215309409009003755379734852400542094855106069921023603865572578835963360352696729315668153510247411550960042933415024377668572571725748130978389983021290144017250716440138644067301321430929848841696774772798555206353753136071739499492328855083335591103465208782195041483916456372130797815616288770561769553258394816233095247642060636355335052344272220404558613445052818637879820064150993795876612727971030852237812950744700770359645479742702752736030557897679320316487691603717619084567726301137159210203265275237520457388274256855317701378207608207095866056032842279827318594658700339338454929306465207436377703266642150835372993068897557476209331251505682463442993347260453582270793943368173434487381170435949990153745013821271910754584811612999324090371856535015285177928281216503904801269370202981844638617839958477568632638081618447338052163778176741833455494637176866782609088531123485999582684601881824894104158011790203995325145215035437409082015363719268031864723003954545520561544413988007671536199942547191908331587048311376285478813658218823413236807308983644831529767641599907312034516968186681903094955719111824001397445818538348946149521328442727823573324907754901064012687486373092460955051516886012552082776042635054956325198579355244278198630624731172998584129984572631439666782019251789996951262015552964802994675936826028348430937614917258505169712463225858957629469840920847671064379872425059938068660842840293365954681329298006916141124571190228209202225189448233472748498351291876879724151537195838738201187649723139658276393343602194754790805043253065891704876575441512262748108110062006054023679474061898213259216919294928165137422575264717645876425331629838581687339138383736789006479350152412423629112424077156707267371351007420188813560193900981461954294029518497006929774865084224991074191704720692547056612260490692215933039279074930526232303844110076469513905338088992079170557592176675083390896244524841852703724545304673335067203508631680818707508649504089324095092510865208680119230646908141362011389202739975339217099385263250728652792943762744290600867590587320360313719702532243281287633475087985748978280810430932)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [35569466310229545759765,15482310336431469257852679564895346944344111133144757445852654293925651253228784989577,4594096082679313802,30506893262560675186602127021323659,30506893262560675186564740404753805,1181545458683631829659652038791913268491662,19797870205722820133627166364710288,464029343233425,464016995136914,36011575443127452579221,295006827147071980487456151,3909313615108519322,3909335605877945757,3909313611885720992,295010368921859365391840675,3909388382436472230,3909388382434506153,3909388385120892332,481642735678893,3909335605878338992,4017487970317317554,2720464469087761845,543190959207863,3909313615106946489,3909335605876372924,3549128999011890622,3693384937729832383,3549129003306857921,3909557724138583490,3549129003307251140,3693384928871462342,538792912631240,538787543922122,464029343167947,538793987552716,4197618765568030159,4197618765567112658,3332927621004277203,3333035391398327765,3909388381899208150,3909388382436079064,3909388378676409818,32469800785501563270619,295010370038993982719669724,295010370147111172987041245,261158675986180504375539166,2436561007091605847881825433055,309521317409705596817257952,538793986897378,3549056431244457445,4269685152475919848,538792913155562,4269863279803905516,4269929250501572078,4269685155698980337,4197601170159842804,19797929617176841428231210399315447,4197618762345887226,253900693057180352771143163,3404994012746495486,552005038650879]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1072232794929239772807672745362083327678686832523132839366819616623258339228062581646549249373531504323914811196647504434897830540065937441183978847843004499573952887965856497609239071093347438758427312419335366693409149571600937411844678148767841769746163444127213255621388443605523756648916540401850306632178148264463606313719714535763281259461313373081572460130868526348467027431279744476996629516027378982092896967344605867835855748610341716415808348153328601046451773063139553942886278204495443754614626139394463938191910256262980289002036045144450706023818206309199792371577379755972321724106617278664032376286886823417135772274806300489866581351438099545291133355064460869854750086397826771336798077626156332627649962462118946544754907367228956902842902707735224864651595792504914565994957902718495172727277223290446301762176808784225319252572063338167837645999565375312573398017445714583660322752819572937343074938370803488775425026485657638806130114114463363271839155327698559449754763091076307039121226530628589608028497546623710732888117667094408941164783447447821168954671289340911277853749014934118133514869647943340024948194516833137413409991907021181816086603229021566734679549545166684997740137729207329712097262745639014139199033243567329657471655288090487677976519824073803220357449814211562175837580500281692445900939036956446163352422089602917434539345765794001082120106214056090364452119548872838656714916600823869956618573822954851712556722094459067550518441508721741332114877882952044384388694183757541729675606793008057856589144057689080827072680259938154821194901952608742540981265066171809554771229000369054934252156571461042860624798809212620931575573433329523150713024348790988920447334482611919515341200235419958179395694049015204517452780896832366977109062627800397223917135671745368253554910462442851524809533493113464748139701290687272313514700014870620231897085335290057161598487338239344851081229061137347151174950625875021052392464591981004719743830355479671943319609029870737022147437467228063139983423895748746615774255193033421526012222042134770601300557610003786793288366560185532793989131129290042616445723977282412059908110265881004554458572331431000847412726001203447696652320990488170687478742377022816638225987772383860528751797508164846204144948867702478635524424045599465906093771404532127000589187319023454382521746081376896337909385872219416845322283142894118396718340023311165694583527180779875695008681795013860406749680748196828736129509778953701336699400650869982574392343763205227416428987479490579508620145299498997951189131333874842138702150285265187392640224501382311053284720191509861163056935046705761901118294080679199577932063392769228580268774514608110574050479507004214993406066006321603905746942458153566165254601837950575002619612233633961737241614289610238237309662659298226244613133992991099435510876134386895895920305373420846335738845571995021669755463509347450971520743616407404869337377630964273738305057601550434760)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [551988125054464,309521021829358071515526657,393660598138370,3404862071351162373,3404994012746757639,26861179837974454253066,26861179837989486835213,340889142703630,464034445014543,280499716879306876570187283,297428516934245598341314068,3188794843964257814,4629973125887440409,3404994014357370396,4629964329794418207,4629973128034924065,4630107279459366434,3332927624225502756,3332804475701966373,2436561009454662877050690352679,3333066162691520041,3333066177724298795,3333066162690602541,3332927624226420272,4629977526081435187,3404994014357567030,3404862071351424569,4629977527156749884,4629977527157012030,4629977526083008065,4629977526082483780,4629977527155177031,4629977527156225610,4629977523933951564,4629977523935000142,543192569820751,543192570934864,551988661925458,543220756854355,3441027209423042134,222465965343991384744146519,261155133346521670568654424,295005647204031185825707609,295005647204097173703243354,27747218096864454391387,295005056800169633320154716,130083280787847178787715108692435880935307416843871,37783111678449780799072,309521317409705588227323489,229723652944902799149250146,309517479982482315373721187,309521907705524752689804900,309521907705524744099870309,309517775202462693835421286,309517775202445088764474983,309517775130387494726547048,37783219778036588033641,309521907741557939702281834,309521907741557948292216427,309513052187373504032683628,309513052259448690256655981,309513052259448694551623278,309513052259431098070611567,309512757039468324679857776,20771366387544971171058219896583794,4269898481625085555,4630186451814725236,3404994011135882870,4630116075552388727,3405128185109558904,3405128180814591609,3441165773926577786,3404848875601016444,3441165776610735741,3441165772315768446,262354761052225871796811395,34831632582670418065028,19797929663126354065530604550764166,30108635455098540701320,267204780931648221076174475,30108635455098540308109,552017923552910,552013628585615,552013628651152,552017923618449,285334240503034159461447314,4269929250501965459,4269929247278511765,4269929250499737239,4269929247280346777,516831403194010,4305958048057800348,4233759698275677853,295012584026615990945003166,4269658764196853409,4269863279804298915,4269685155697145509,4269863276582680231,4269863279802070697,4269863276580845227,4269788524017235628,4269924866682533549,286549955228785299640727216,286549955228758911361660595,4305962459794519732,24794892297939217594038,24794892297952102495928,24795396701117885101754,24795396701105000199868,223678138114639618760292031,223678138114762767283828418,223678138114762767284745925,281713661005989285024937672,281713661005989281802794699,280502669871779273676961484,309520136601859309996357325,280502669871783671723472590,20810305314711457543890,223678138114762764062602965,280502669871783687829599958,280502669691635288582141655,280501489100014571170838232,297427631382417280946878169,297428516826132819005355738,481642737186523,3981663682461054685,3981663689977640671,3981663689977247457,481642735613666,3945494157616559844,4017692479480084198,4017692487533147880,2535564777426914143719394916073,302259497161586142177212138,281713661005971689616750317,281713661005989285024020208,4143764709392561905,4215875087505733362,4143764709393020659,288967807336567047101921013,214005550966207418919859960,214005550966101865803593467,33945342142012089972477,288967807336567059718846206,3711403721937434368,269622632606906276981487363,269622632606972250363508486,269622632606972247679153929,309520136673969689182353162,309520136673916904034285323,302267762383909433500448524,2416686261009979831313793169166,2416695927988831702742238639887,32173914188796843177746,267204780931709796948555541,22286062947366245021465,19797870205722967851824703669188379,30506893262559937046592414670403357,262354761052225875018037026,262351219097215336421570343,538793986373416,4629973128036497195,3981454775251777326,538793985324847,262354761052225875019609908,262354761052221473750300473,262354760872077488655480638,538792911583040,538783247906625,4414040056906135362,327677015373636,327677014456134,340888605833031,464033908143944,3981632903651669834,267204779508510738827097934,3981659301863241551,4630186457182517072,3981641709677197137,3981632903652063059,4017696910007613268,4017696894975227733,3981632896135477079,3981659311526524760,4630186444297615193,3909584125302159194,3981659315284621147,3909309213839210334,30506893262559937262784987995092832,3909584115639269217,3909335605341075300,3909388385120827239,3909388385120434026,3909388381897635693,3981659314748143470,4629946733313406833,4629973121592473459,4629977519638984566,4629964329795467129,4629964325499451260,4629973125888489343,4629973128035972992,3909335605339502466,3909335602118276996,3909388385118861191,3765255604858533770,3765464512067811212,4017688098882205581,3765460118317053839,4197726519855429521,4197862859297273747,4269924863460915092,4197862857149396886,4197726517707552664,4197832090420262809,4197862857148479387,4197862859295963037,4197726519854118815,4630212839019919264,4305962474826905505,4197788097068677026,4197788104585787299,4305953663701497764,4450068853925099429,543207871756198,543207871952807,4450033669553010600,543220755543977,543220756658090,310712384565024142766684079,194651372802360576362198964,310712679785004512639498169,310712679785004508343482302,310712679784986916157437891,3909531339078776772,3332995813542213573,30506576349909879917184437866739655,3333017807532865480,3441165780369029065,3333035391397410763,3333066177723905997,3333035376365025231,3333035391398721489,3333035376365942739,3405128181887940564,4630116081994840021,4630107283754334166,285334240503047353600980951,3333017803774769112,3405110588628547545,2900529283439802330,3333052994590619611,4630120473598900188,3441156977833555933,3909478559836288990,3296967015181072352,3296967002833041378,2468265085220173795,3333066177722988517,3909456565845637094,3693384924576102376,393660597942249,3224940212033042410,402469307430891,402469307627500,309520136673969680592418797,287759176700890805498820590,309519841453954130643531759,4089701713528895472,508035310172145,3765460118316267507,302267467199971058545211380,37783183744840985622517,2972668238117615606,3044796222642993143,3044796200899721208,2972668251002779642,3044796222643255291,3044796213784885245,2972595670350182399]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 147512831541919960773080406714963957485587681559850796655716426140407278688904350084744028631365036518567331015806311853295029012372745862721546325015819362055424541110615782507086784979076267435448230346659925160949801468948812239664187591202676498822080814828094444346024778774402117919348003183934114829671901951602757532271993856880950757712172981906331273480843906419654263646353428480360140587541073073588237263096722278057588969375892958033201734992261416129284258913328135029282714621947822993844225603611408473628775865476144841520450959140875478421166677349942963047198977388428498338641720088555816897759574053890376041372567928449493295849752230566733403232623049498197968269469181810051188566501337117485068529437063923279045383313202410030990918757991866356093080488509281546193420492011617517619671018664550477359351719981189981012341377610888395991873791368479410308958528321392759734990946795348608280172755386018140140818337459041802990021064060445396983344741726217115457427540492533129395025989869024927963610229373347865843909697417678027394822081655966012835113141169889922696892200033296386966966218810359952198787721961067961258518180038722761322269363221599982140183458098101301106648297191738333006089246581784072883829117780717235993222939686303633353250905889542481250829616484668461128591873793933503297337630963136450383387460560333763509798080449110484949705640514655275749601334019507620707716679252764741228981211310039275868346118243455025594634313199454550221612351636998388882054301603288345967694452710953826459958822856397893120913487483079311575283356105136466129827398392708450852486758039054706985799303957441730328785687988672790827429036538371076405870190112067385986104153143506851900355178050392129919182197130326575682217258705831738955782770420026622750160199926067644552109173559441677691828227075167649322345569015326490892811566656380248893610584703259366215462792079051839977276329525291927959340150960790399968239054541346549652428557775865251370827158142654022317915369921017281182096726541223211699553604354802153177501883891130285445656757551667187302414045793924448307610785967376861745387674231224925564442758952286240739879524926288271408540190371369649830485049143246479156096862205454802316074683504482420697330565258784016264940300869041255427917221490727990245797407164881626172799448536379408964035009162731207125705651308296268065316126607116652131879029053103879252938067445255827529564109860621294429278642202946939766499910675001412415869391951157519902213711609992450888715459680823945629391558905906106461060719777442415754204505178127986331821453900141382376094373792969576209939948626938257822181118107243171523238306667723194661776708259821769746614360400374915796566930322696442255120518794698583721735932459461329993236973174128982684475451404734831587296976807017904236040551310470755108429467274593568102463379983265330835131214830108007129862194912638482585212993799070155444388122424126304601865377722670434214761458678401059040758972332674763150048138630826711587260954681935269813811610537948049550379685575138709410647672603974448923608352035398108508034827107954106149629025301995100994688474248427685157798108771405602374549766399092460755883994307473593530875484944983370166741747569525598078028628638036530432145519150266787385896704125482541825907854570602233026610589638795069420912143816966606345491101186486178595740523033766742169472985129840243648261798231463807756111097849593382678820990010510547366247240804662908983898903729363439922069188208750660094666662421785447945201438576693097996453811457504581621173534488402681869230814075401888935306923248015265081237937804228287001728113794591992602961083347120003347973084248132187166320908188345926690511053827926602723570147081045870879637316726764371294889594059180030357813181044120619400133949886757990567576648555977938743211066877)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4215751927169202176,288967807336567059718387713,3333066159469377539,3333035373143799812,3044734633616619526,3188920201175382024,3188920201174726666,3188920188289824780,3765464516362778638,3765464516363565072,4305900887143364625,4305953672291432466,4017688111767107603,4305962468384454676,4017666091201017878,4017666099254081560,4017666099254409242,4522139652303304731,4450082058265376796,4630226043360196637,3585298547746289694,3188933395314915360,4630120477893867553,3441156982128523298,3188924613448316963,3188933382429358117,3441152570391607335,3441152570391803945,3441152553748609067,3729418120178448429,4161763684406016047,35274102256442300446768,3441134978205759538,4305931677227497523,3441134978205562933,3441134961562564663,4233768524702365752,4305949251964778554,4305958076243523643,4305826106662467644,4305896488559982653,4305896475406645311,215211524550189711525492803,253896560878381844193458244,2436561007091750084027724609608,297427630913880183925651530,288960574339203587943446606,309521021829217316309973073,309521021829217317921044564,2139411874859382312565744089174,2535586537648440792181857597529,227302258882196275537262684,279293744088092273029691486,34388009956585591945312,19797097653767791632988659221411938,227304324917506126621849701,295012731402221048802195560,309521022027578026697701482,295011993460532464421451884,297429992673582371053254767,19960169120815644304629995424495731,170155463524823686767427400600671008887,222468621639056406016047226,2139341748600753815682359769214,261155132806010540784629890,280502668286327467560155270,23761730499256014092423,261150115507762287208282248,24352170440183073257610,2416724939404651450613618489484,227305210361248067991779471,261149820359863701973776531,261156904197888751336831126,2535596211121753634608466639001,1393962747637560196879402538445858148464796,3302751453645303636086153898858498880477102792016168166433441047525535,403167902056311479014423061577348261391907569023855581837314373793,2535562341126368820440664422568,295009779653006064391698602,23854134055210069560118147632662845895123677900590600366124803244412778669,390028974789345039565596938547961901198379210746453123123980417199,267204928253599367701543090,90257583720652679400493801682338681352596862449845,261146278386880552751478968,1039986664816535571641845541278057019488441,32470161141624292915387,295010370038774063212279998,19797810808792143845019493331155137,170159033932141251440337205470414125252,28041321078955369511112,287757109908769475543447755,20771623968550035493797628031809741,2535598631334360073257549314255,2535603468218824695829374122192,20771663611648611601989458031818962,114901268664105978437502841025709360080018253123012222684109885540447658588375,20771623995127216659456479262947549,295010368723722972020095200,32468071220708540954852,170161468177813165923924059079623653608,1393954106114065040293544507804626042173676,15165900695090572202071140444275536405828614383,35273904049691459270896,766293813310365502726520218184501278040963363367729394,295010370146974803480033524,20771544684763355480449786313718012,3723985993964836054261940631806,137393643507961509819169372123854432335940641503495,231611788749496740767922537164756995245778129336724349207894627298651863922953,20771663609228546569633141534505227,34536322565486465267981,34536232504485276039439,297429992673586770173770002,709457110850014017378176800633736704932205871294462242,34977260795473318557988,26174401425197585105516530546443366460216631785358220497155597969828231461,1290433157317732867077861960576318361450791,4522067079435598120,3441134961562564905,2535552680641041085551484877101,2179035627816958242905461045553,2535552680641041085551486449973,309520136169463166354864438,1393950783449644545547652123200559959685434,194655800579454989729806652,1393962748205616195613820747478534190676288,4449939106989619521,37928235323162301872454,20771663582629964478425108410546504,309521021757291681923479881,2535603467923100116571523135820,35124870803259837331792,2198842661361722366229431204180,20771604179638571621174652308568407,163513948826649093879038051512514001242,81484425958058340947725492758567557959920558684508,295012729672812405223930211,11419310151569971976482688010827401681598789990,3765442532842060135,4269801719767415144,35273453658931121895786,2535588959633141468272687069551,309516888839801699788667250,15542951961640889392103879103252454249977013428809426520025817672907634692807217789301,12549803909188733822723532535102099793224133985526413465744314398597114774870666702407770700921207,24351954225629182441848,14273816436651943170311017570728062706644957561,20365975776477002337445484609943932,281707020430324315832629631,2069015164136825735363048723402710308239744,34683860315545277479299,32617572777710674950534,19797969277208054009418049148828041,1600823835056824748183848664302996837758716392310350011318394996400411165549803916,3441027209423042958,2416724952243531265129094723983,32322586938345965369746,33945288105411483810196,3441027209423042966,1600823835056824753120965256792284585681834714303211109506858612121556717098121667,38483109224442389449136149830294256011451941063748450754574770924170020530875071333231069488381543950682708916735]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 22677664938901454891744270463253745801017780915327270640185365232492825333472613039307520999318712683826833382697132203955893754028442005282833759463757146953967563414703090895781425528297006430697776031178080013329009726460034092910248954504983643357344647296139379008937847386525120875428981710112133609111049612475435169419310814346553170018946064114818768590806432597764465726131076364907125697431088960825492644129379173754941417251969431252477468231653094672033209939305138510770789928483732827419280622164763588935958332547955046834251593334573228794565738033226421717042883897643306455814310875094998242071841715506800162990820717159945392916608154831984012143069248060567128155797764689521257887307641991124569454931337375889522534586690789169333517506625926941234464654399055249974602022955819061939146113876058998970878676192831432953324000512023727710428889603055023748800051518207010130603826720649391545033899092717337340318209682932933502267323314160038839275969846223967408306084595438235355177234911944550068139398407099844482245676992056619549653154099517325405401999835614666112938994059986463432903620307604984156353852336420700643013938585511238678898084339416932941183570172024735639576230120613697144451551645234831871278698985439416662202761912565995295018522480402951400147262550835405057344725071803840209167338954548162045713002945081695110659602641749297391690971833877787476532405874311470059317874578509227069521411199822407739970732347457806615768106960875794243824805240454982834145793191001048995475910537049751103088632626466141146794876071346415481375588494310209704309588266653490903013153043049503521564417658113485818013578526809785472386764646746673350706241377138951304242839260258914953356959935185457193701035261976909548025293944630418104661502703196055913694598107387145537614690967446755150096401936861110408379315475451577593714098722349142560807911211511778412739601008581061296070274004031573460015392396200674049406013116798387687994351426342377293085609847623194158235752225318409694090251485440759172573912094578794301324262303486524104104625322825087550428929012224596130158119868925024589914947046717407670803280527004642061555529914760773671953736062110997204086439180622486380755726452828406039137589213928929988644853906529971746024935075056865711868915806583381473172547118153629044201491737659381539987370365358210531450371202471183046278210860035875673295053938314347622450055795919075824946148069921432819116445685736054534152911525684231973939069609863470772030902769186679486051152490992869410908447557757095319903539904015235881090261909677989437767538380428686384567432151538679872440415579161531550627251948523630405197520119779391605437864774342895655028094867511189582397254050656600052844747015393194138710760977618332547276078795122325917650433330097036458019002726473218995829812699568067049119007525721913143904874097155315189177896468572644726260796603809852012421588848113682217913858875191680292107434745862890975484531298607488708517776615665515972865829449571071545772279159671615061128290126642151879323043614947677490525755771614114118067316189833390538668872109191729139686307071545484702755444519712825739342940802274162562718569016188107230433663592879272740611427532455419091069761987447224820602714870985767762389065049545261107205293019077632006267402566788440349046518932043479667321619894)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [83085188219319142924822189584050436678,287123064924724094276169424281807764041,297428516934113639766047309,213994186204497591103175275,20771544757314549063708646326680173,281706577618392367849552501,949368685853710761295031323052502823262073554636240986353131259978904628267352599357875698424,20771524916416913422198791711767289,2535598631332954802822607354673,35274372424055123098483,949368685853710761295031323052503626780150509773704391029917967141684096774956266365858757578,696981374021534866810227271243581487496147,85080734133488141592428278340436245467,7777081568631124263341842453320428257751641963437789742625416228259841878387424719531236300831743]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 10921711115437455624176336716820135640804970810697438852204928260503572541138728013654589123940692866889408113788537419773709680604504640555109029627399061601117413584528443359929066245608583351554863503931704577203668278707772378810797320011478862654324418711590391368919966163138355692784377356155796858719265855053630961232313157126249836947848397939236675515802021282503867357461428443947129621887945564572885755125257400135195101668482278544046489982491194609865743383711145686631758217258210746751830644566380887741695099823317863498754028742609634115268720836735272385637789062439938691361915166459191299946537236541295585191387013753656637643337095964876577450203126354014183251586857331343179574801364705596952302702921341683892993157842605035647356839580362659934889039730091556719206541070807997135334605555721371333819801623877258411955859313091163981525731063991717683239874515204501768596597801480196793192977165229903004011794474997397152408907960167597494872941132161701644745640937683236198117282614449397576472909366272314653168849193669950436299638274190667663883050563319689362594580541808092068717653054569698211838332005762456696482451775648157225165141300015865487621245632193683456582458565531735505786150470694056358039023122136723202902800574437148531074361542999451776573227082632367679156201338326634435428098595036923291365091458229236526246508990135860500567625357722093942955372343687968805962350248178500515781509871456498237795982496638714417280920644936984165278491182931259767196526380281895727016145772530507679938689188104669268927488674797295401014478066043508859077336241757721875283356741326646691498084519809032890810670917117425444984497241639286949170344773010436512519480541363884627831419378277652486288259082396930839814727133392514339058587283283626184618609160754395410979197159541786253279508909140708770604104160613979663919153260027769215926229793437829412214127466745808265938164488990270021809562338614411811847537010660017344290729824093034170875260290576111291790071628274171857030252941941844243168871118478312345654252957230115295707683943487620948081212932341623936711424373088444489711021435926792055824374404580571071338069501337459123254720018457400500052838492573051416131836722150161250780796538662759402778843680403224668208049500270540506123095789528880530735569390817275801064826350245761829309951326762766137604634450862692142255282344920428940620461260148405409601677687304102908629694158291045401438467549981143098547079116283817476245987580325013569990779039937621643485750449644506888576945732396309526517912446480161108159474653719788562568845176228893469800884804766230031490300947158768515478105581090417617675731619490951650739765083575673597558695658666782807761537286144435667123245305971147582972886687606595354438943289209898765823414211652470942143187514624894884604)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3723878399419406515654096600149,115889732159876801915897378302307473542733588212431761029434968259142598344605140254866527,48701656424907702418539,60429643859372114783358076924154283995078103585799545196616672004016069155486379307145966332103769237,3367337155829680722555200912535,2069153403604909313644324564816467725270168,766334739058591863637252520679912258530940036696652965,2535530923371389792445954538662,170160575652757818778642468789777218728,337363990844961667821824095071458985597783723483659050828228345012,15543003910688212439756163129859675600836432214881188904701700104944187311702642408650,36454964027177931062481,696981374021505145368362236227499430132947,573434810335242524894197609504599477513371641191695635418538422238853951523777404450889111129195609734466,23855199012595531386107962554466870345100342823706356400719331930000211267,2763552520302290840192813418701244343849763916993498938530140858236229,227302996751809671010336071,3723878398829110705291095981384,309521022117588448206273867,295012730825764712262679884,20771663611646397596335467165924685,253228318989209752806616308317693295955,227304325025605711818472789,68697178672112576322855961288889438056367640952157,309520136601788924071296350,1465880603761299216141966261600,46773628250644650302941334939132853495569905237356,11419184925000570179506708031067646754269445489,122302606976210525231227183333777128820,215211524946524076824608118,227304324917462142935252344,4305947072536493433,20771663611646398244932978344476026,15254972987513483053308414391003070317294009724,93547078084425386124579238983620977641053162782080,85080896402660028639841881043818790275,3525789856442185996880531570053,114633653638,297427631382437072156179848,30505962323187913631267886192147849,2476175091301586310109243391370,309521907561303985727094155,19960208737324494362259564620627340,2535598632218290407782499499406,128988983101170572015581946255177935021575626866071,5709682305021128614987110789295840127351766426,309521906696472113339317659,766339125258540128622677788609202236422039522379840929,26122913731888301882787,19482031767178800020905,9813471342456739109941762838562727475481951664,1624356273226471383263620119986,2297853678904484611162687847861,5709671416650406949497135959607394583182622139,16771336503528364846031643914741271408909499840,7650148133238378195742058993770759833831019795298133283222985510111768603163403369921,295009779274655323624324546,309516889110017677432470979,261155132914114527249055172,297427630913871382464183750,696982703574168036743981425088598631235016,7832310417064112969320080732170227200588241205342486493128441307349970413586588253644,3783299521305122719465619832269,28558900489821163060016102583025103,27155877354625513438675,33913100087572523981766689873870293,85080733846266708632088552369308712414,1862084287411306759111644626400,80427056746302973590760540080161865191,27748544975168081707646068865154537,27748544975168081707646068865154539,27747218061667197402604,288959394504172196780883437,2367161405736433252528250469870,30506011840789780536712614140755440,18012364437589522808855196717825522,658863765047480833564429114803056401858036,1290506929471498934744806764433229389151734,309521907597321788165471736,2535494647183644741355243322873,204716121522546432317279392719275900412,225986365603534355321372514157873249791]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 7048128571710678075198349982399097510649814498650599356646727625539642445579862624631969652440057403264818246757887357006793914972231753937240670958718410411168694491002158704440385504656328715774322384106082808495999763547960758046829604348866218483742108687041010896533915503827303942492064468034089161603526210354891027501667071827541374546479157212411281370078579579999366939319814692658929555960245810274977736986853752103193902474099226920911356811970720368024826255644270369037936665281773143350359612011725242241254515783118992357606775396308948223803482305504856575869214303600278324454391176465404770956361047718336249039075458752434535895752311426011164563741094893897702763536543443691196904974911935600174462807740694419700862799945852863188980109157466624375216982658326260619497197040407471658115144494391842442421714248683238957696687711286094477040366354348655229896817535553700708241172712069718832792920710277661854125796758374858444940111689832244607736999870739532825267644795844108989036144635701182059769212515034448339692596785566479701610539412332908423406827801371416899655215400140605074451640550164863933652795504646260087211678801504046087999166623336972810344033638041019885229973904361142885979740143554083175886146228782604837518434561626300744127439765282533306277093409351452722060223151993682334895889829322342453226940057807910472161926938538951168207171773608295444177281729187167266159332816361090988718905326319934856648243713082888259315945698044474101191834283437459638819754105682923131555229609737511571966395792050352899005544764112684264374713954419772032595160355037092296143426491716639753490872207306357347519352262130308319559003026948765218313584082741403294943412297450360670793024137538838541919082356262296906023385291674991320455746555882442617613589545500581684586909123779675300559506225162740677758293501056145891259351739746038531740239077911227266099166412770886241877972698466188054159373368728033853653961952060630018922434535453097557437299562840476616526034028714093809300666543604927994660338474758886941172216637042642019220483979585732069682697737765323767196791464998588064301683278874805220270824454713070051766480885714689484240919368266754659479952075127875387330853959129905839263187015223411577638949466095323905935216446436447784153802765128480239272144797740753609517631507764009084370235595722215104214123582431858227509553254740300015633783822720853875249109494588240480973144306455388784018594335123657604159929047709938893160941916079118286870600495916684887928855220073160662341228678600402572836814585283732963088383275842781432571258966048303301982749348318743558627512615026526800096760579480532898878185445938835776485380841147229209167926223475924069987385808990633818584023137876707136756573033816728631121365972180036641950897903621649654392267906426022529063498276337981246178311521020943910993911642815932917723932335052676834024146319298854519192453557268318573503919427395754807147366559064985788795575877857981877475239068869997941276745952893327857401620293177654102915699979362429920)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [27586226269962689858565979925822976,170160007675944926353579140730567704073,1268695627613262038052636153318143704874514,302267613945190943207276051,309521317193286483294436902,1007320886820101421965167302425823148817974,5689174233956457076325491031761074603148864278230521921082,3451274714273353054630903726250744958672992009042911816409409086963260,28272923431328421174468006914567685939306394430585678620044665318938132029,34643504541972847946087474830392894,275159607076763946997125635692680592962,20771663541514236550072381660642886,20771663597138697861373962836721226,309521907597427358463639115,3763492480676610742041685409356,20771663611641675229852597520711245,11151712076953426178616785884384918095436234321,27746569437756197060178,11419310161540560920952526444180803385414958676,2535598632220308038011507195477,696978715322273232442685178436080498785879,3387157494051966757516339887704,1181544793663738137769156596524914416598623,309512756606876443808939617,680631866995914133150873128832839021379182,30830520495764186554722439661010544,28964152526570973050110250131799667,29074789135630457388662,2178967913803419855137935212151,17850105160760309445463618707537529,1393962748367875472442148667154574142258814,866419994672767,309521317301526822622412417,298631539093010370434973314,284130922385447976535473797,34388009956583444463239,10142403245063541571758180453596809,20771544740387521481586836091715213,261155132914114519732600463,2139382847946568092348486041234,2416724948111604731999782223508,5709671412660775642841675329738924394325786261,1257898213499503969488221257367,1393934830117289168279579051821067371822747,1938453072505124126963317885601132298518172,277816521605200270749173371189756313245,3367337155829680722554127007390,76536456906872050965186229684583797560962217028181845045034669,2535598632220019807639113580206,19960030355466986186761991059455666,9342829212262023143661583951170334551668384975390646255291,30830520495764186554687263879347900,16770982599232943103752733316568403291256143556,2535523668783166131400230125253,4103816282623949280801146951076617601673477906,170159196300359219305725800727160962838,3451240164504418286475506887108549209683077802116873597563111796391731,38482907342795542465273844229308474918402881618913389915328641090454781463172175662460577626198449366359171284802,13174679517986043711716849910031259192783722463478165508417320965163884978032047439860,19960169128078940508553665413693429,1339510256959229231974047556741453926678518,230923870838344153307103223,20771326824241697713866615808114684,309521317013296446470701053,170159196122078923669389811512146411518,631625224633317973171051116414002153275391]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 373613074533358334417929166390247803716421505559816954047959402212328162728294736891898294763230560493511219435544778933540256716169483106208013048784492438484231126758774501671297619398980922421312260439281986193282478529072407883685213234642221281215928147661839829657139114017144747016739688091600567856743986895744264976797497151053940111872283308492155845932709419460003556752676482762534073055375205415985803052400220570658759355167354426253063163684717150874939972877909088336376248572887495660204624651963708455928639289509783926678803596242057145418135384253377213626103100065504788572081125532019694271604383030696015688983566616017543289141231522045771130512528314513906314725891740930085226246152190535657160611739521962647703516198014949100476264037686069424594479710012623399130641922215925338025100921180414372129025745549225368973874201801110252163407595418473421556699534273313112725304786765473194675456018340396161833042380930389283407006212246548259747521154274861361006058391335495986623539634740200798387744332231080719296927472440048937249986744294310321204172611173453103993082765311651173716012359056260087851025124493508698697559643097510160469237310466440032378933674812381976526221781996045286977287247448503439780047590161615522550495562148561310068394561652303263282953073153621262989551570983496114382986319565195467079803540743915238243554947252844620698790916260117993400296641218569298643791077654744918996707647258302423055744545215475941464501362722016404601335091845510330436788523904997339745647260711764385369239942851496148749412374680299321018341326333481130677875652652266978909174010622905145385873212104309357545908057909876367852818458640695230761644376134526669038124505337250009545573339115671396069067248029512165731681638124831095175065252151676355871203685512751727898067017410786267516821763198350012666532730200400896069611949153912129369559679651958353067611255471040277826456341932294773985900235892377080992316209285076903125806560841419581896505688138561355060384444891573862549466916257320086155675245453700679165245773340921353444642689695649583163510251634191437251529397057853901634083554678365849576473120477554187353171555842225951206437232531671590980370898164860126457099619264357789905809527132300716729662614420589060155679681381217582030423801849651899094315750656341210209019851465165824627367399052017233440689113200248036510812240929521153863177336334035786687630298392662320996119685739726158076394162691409527561469526568494718988219141347206019851562340883007284912662371079217016563521877126331286222101633033170616356178558966614266531456796281889690747628105648978261365245401220235424626906339827738999125860806252310075538500275083020298574350616441543248214592518869000909895763698430172451295431975890070438984517649049212977716077959831958103839851931470366658640865886598365203193450482257376739573416869006117783268958248716628839267286112616185990082339239648055296901040988459559413738243938055499623697933970446560571635754757657185640089723029160214340)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [7832310417968738666486613308049619988595009497663810563560683877660823446260036026498,60702549476155653604543718273734672385824761124789910476077093534545862909936004842063239505525227657,1072658424582349537143467203701044407615661,9679220397535906300379796911529086679696294079,696981374021416008849682349984063517507777,28558900489821163078034899139018946,12683172728631123140886041525205649265948907968299777229498767112662037324766957597512796773433541,1267796893830737765706001858782,76335589549566549297405889044357019713593262335067371366432999,5709671416650406979207696902906889940396294385,25714074061432819448606065522519506158437178938601305219940596,669752800788960767915570952884723338592501,13174649871589493611515133551814296981861628305057194247003168004442810230574359396611,162183341310009009383586569518409466121,62172750979481889591397029616503274632404510335585688284462207487004104255305813552415011,19797771156016109621097509833818407,696981374021534855929305049270319038742886,509319176023915639532724574464763914649272914014547425840590900689614187806786616339162349976,62172750979481890364433083414914465379578790241934638478540574575991958165976518922224045,2139398573428091102713608946095,62172750979481889591397044426847808621163922369431345571253389062595524961152833698283967,2139382853850444941256790131138,17850125221137632523030607654174656743392669492833862580929790365052066028282015784516881252867433857388216315790472488567295]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 43121010032806321049103417053362289247100323183752986235755807848272447582880648011076696347861963415641040130688703576904670436282292591305488438616185495592957397167097340863084260450501362778607819832329239497449170011826014510153029612294229622295938736014778803944543944507306384272450609711810292053739900914311329622348856225996617729100945543534011196075808852381376241984468873487911900109037799964229319687673026308194129705357515651057696479870058945071073779884179409907435658651659661963136823319309225559324487092394042775113178495838985295957790649968291853767453964518577436930407646276175334455193671998668822391404687283578063622482441050158967609437827921905376617296082345682633139747163937465878228738876568026655867090772436758649216817849845471825512044772234968030081155172239796132597175416132764974000234040790698579873429308767032168982024318119006427144372666881319924971413772029913575309227177902068882341262619588466664353212558431788480067990083917344487339763431149180503464313762142151929630318483692825816090693224243767185324818964758540364808937666917755219045098157733113094830551359341615279021443899839331966954387938256059213764475583630012004868998915249868926238588745449682911853281205398312090762097541351757209360686022833014504014744153638830625862644437615419435598144322144938192150227585465180602646097239406603594392813365816613918607417792796111071900279615197967642847987534290475543217615805017850456768163615722126605975126434249746914283121695073559451107244577002255919134125684326856569347921655610399333397203659525314394648171892507366103562571788150921322526305484439221908442121327812363248903080142524782325366906504616962812431626407486681448365680075674960460022015169299453735965202642169035892701516288161177005636166264410785298520561059566878794465719611342150520264141709258751950256402050420019001296855998972205476379912661999655457852906955322134253977309485386183139736412796876936742633571690891098650046283256734777453626946993600098257362721048972706579481896159936642591011020769922088261759515521997628215191979462659527926906899537880057062982146317401135950002471063582731745078029703639081600149332007223295327141326902931449507631194215002088172911334926429112060017496353455500767167020144882052049547963034826459101011329348479525866973418048079729749603653010353122074128861188004277927131376635750682520391173783274894804489361177837762860011941997832999136779494779593256603433645237047679617074700158792631117967714030821839853219204075630082576630833909065897154087241392310490573341662865241459902784098472036111394957473226756060765948547418742391230070709092812328118019970746649274105586785843313315443889964562278174332524814090535826376410500007528272178806303307943644377682644413392153847065764504423373244825371739236297000973264001722683337329919291496159225380857)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [85080734133473633892297085828121543201,11151712112845340789462122867077162191831745060,5296687758795051841809182444337147830413737544231387316788,19797771156017880778713777266508342,261155132445660990427251264,295005056259517751550952014,128983229165866174076626465393364325508516498063954,261158970233154638063092309,128620530134518711471289370543785052138927674999547,926446183768349342532496167309396192806927734873118514315100900865546526539268887,2535567196014909728527961309980,20771366353693719840076122569884456,1328617233046934563349871148308126406165294,34075359360771270033037099039867707,309521021757291680311755580,309521021180690184077525821,7242840350412035868029102948611679347232080095092472362868602317345836203960756694271692510479178,66718356811819507289220037984315453261352488017739849154622062168813783697914834304988505013192115021,42388365009856058952984241292279078079973869372238,5174360963117194696409209141979780315047674704,91515064761270830467734500988315247885369033439833035324968105689239585852751638729737157,1951196625802976387225718539206,2535523660517745601351355515860,170161468306616958448945057085981213656,277818063226809448945831058095985017818,680641837828663489052670360903226650936290,315251075001727922311917731054182590002562821368239411000800888185763291964776307675209461266204005462052640785581055]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 45627564246707557688034227087090793246364618203267087853935866883184624684466259247870804738749769584457197639135806488266947415598148963245779713789149332885587941102134876609458750808989418276910193093840593942214760090407000193391555064101237937338693129851778722528117290067272901869411441812208660896103945558979941307250477668557707390428402307356520856800802323403783274542238457094035157846891196678773873945426045951288354962349024103316571987138966124517302024190435477350595588286996994444299010732363361836061894700714355594075361086015314156302835918169140443950335412629443902323318230370097713610242323158280725636452473354051372953298631435839346422338210564778985063061299464322836824506784396720572513011995040575712677248669263942751093420141856316070985216338543360370711846434649195753774788396123187583574676203537009961303923270187657871118667199920663091912285046040479175217596515943474975287867667597670891286566425121337017939861272338028021242949860406741910195506374890957551504104520150471109988453383178526475989687819625960204565934882666189003130446265933269027011078076257884998227197163193537001334262742143603246982078850858832116558690357548359940657347418555517687461432379926816067509237236200420563230838818607370273361764154365651484118563437556848323641787867740651329935351836742167737961214150212023199715492389692076301179181988379646981745828855974969636200576742020304632487035203504365649986559484285508124310652609217740916472269067230412426209105135072330315793628573795564288478984605181338310374298530609130146992996149990921196457756144040682286733232992733358048823875627011729714358207626810696525185503099140255637155810116342106169214562550718933347097532543907890457718147750444886764226603488008649028253296916772993813015636297689605971679110879413492915752030399279189097074342652826426457178782070333385546762734882922236375706527564115534291664192896846232500518672098364851835030094251828582867763754242213697526821784566237072388962275438069865032310324252657978497653314389247476362830543593730161988637360162115244335384009885441359164086491588793703976661172441092960231581502188232231694700439879232585939092085538151680845893920221722113841158222799355995788181482484483983515641320179718535139653511458747219267908911026543978737390957212377018729417050462756479793257728339874566410960223968911844937330566338702037293683633119368099968218235966132070968408484476111852255950896082516263364222110199868356858877945016403279069679893952064082221153911258516816712852094193013005211519552243970923497148594748012643432073543223317309459416693503497663115374336024906676182411279013076350374310891346361660685590444511465184861536246802194362856728706496742210996035016215142135744933523866102806569516004676117659793194843332688810217606720591611698711903256133114906604529421)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2139382852079053137811956057368,261145687928841642823140633,309521316328595364503635269,3763491271455481050865130685766,3763488851832612105955277456727,691536854203569667852945535539870905550311,113088372608445275035273833174451477888272235014803267066461851741736705082877,34977260815278487684607]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 104458468891081620562995398920018940742848908012017213338575206493859119444641883088844518248118183202631525656292849039930497486553841605283720167529359601546855173176039347268826073431523122770876443781517729005800687849417773351237104359021084813013189547056228850719996351668385255233212331184942548360591990719421271336809359652016052298536247063810614824482265463331388965784683566943446393909024303291063860967433477893591149943134955328020464964849329734523360767944555344314685679871111966106768196515628414619533554500015394369468689541603120574924674390769803080033425265009302338534860433726537754527007930203641448908268348065499684531539954093959755719770653418515247268186762233914482470958344246179585240261498868789592047974610734950123173645576706717377616125934878225329264561412594744907148100872065592078446450915639013390191246982233177076578467197990723061731051102572209858559312557662147510165900738056544550313413751756581507999720941910486962146961747583616752460210411073788722246601510585350646755052290335523697331445462617515227119862582955457656052517905543047041401599504560877804047335439058036956612048630836383170802637600848935407004533047639729574335511827898941842430070210476640326362288828146262340551536897220801823816493772931053239765002285376852566352436930850302572600032428973130373937851965592459393158433327724520020844471468590325434578176954284425774215451247869211747116060727891633817768126826095053589730326864710649502364018476738897636566249077101870108043581940428632842742013405519143779117189206119192021646645061836302209663150342696705122946763963182604498039405649123514278468164734676361489570607573168644854907754849416109465978857462866939877207434181310296852663356756604688229720466954362940535914040540634017577413521741775182509934818068069783820199616775896940859297565307222783734393716844145009684791734495221051806575319495194411759267784511658078415764382887071214803339758529808439392974078652377921736748378680828682581166841124634984062172906679205577612091110033516107232606066248535881976622275621137746726048665979479320265142981195053680589596132345098144914893065749732097840780318744937542468486784942694326193793991143142595079571524392051977570704230274894241228702008723351261676817667993836818279025395255021100093803504226776008269777504731881465843760844856067150602977519007168660168013622551199013983925225144235316732286728516120740804706976706500166972050528011030899337630778645563078139955124140548460952467453412745791656572331618708554064680557687413775765323789176846052517113645398791683931172706839267174976764626177811543357882303881295463520381534812413397990930502177473798748880965815347904839267891253208658705003240657738855374570029922905062924751702070946914579569912688562559692040921879712553519579401934395465576)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [265982276867214867974407681,3549230175824266759,295012729708867590521964043,13356782464694338258788500496304449495604230973232956285358995843472539333859179906583,1822400080781674378109314156070,2535603466890064579184571401773,2476107382896074436482007123506,6277835138839203726278978996409780940882912530005119092322,573434807431174758907847256247687352267129628344614291389718426379617232270159637373128608265854758569574,288967807336604443114194535,85080409585220295445897991634620663414,11171027990116875752342998131583091867093993090092754115395347083199953077228233967293,3376314443405580805909960855676890142919200999778630815653305211831219766419081950158997381055132236244993735,93547256452272025230042140412008119280048630712019,6277850114117916709369285306512331933640334888129493649110,107930313358563830073800569136639850742453226120792492887141665262252418409823226483066617,3451274701417064029911137919070331467570812658591807002074122358769402,24795396738501280450324,20284756968898734161355306425992981,170156112542091316681658199807118722850,295012730663685696769378089,13175087102518453717469052955853689787401682252519291705772980996280024110551879796557,3733749273570877078898041571175,5397422868256819770357688302587926526751819624,10571228424747354662625285058721382733783385963,4103816282623949518489261861678327824063547245,107926488729182260669692196446010791939605773882328108987459200756570744942011728728836044,20771366446794585816978292242794452,107926488699529534610919194044417468249502536427795081729410689351262556470856365738444757,32468539656637070854104,20771663601974991489778396503754721,231611788614692074133795846450181986408028635549208656285484414183549015214056,691534195747578101651962115841722040502253,896403756075873410206935464818281753509236911839489600443440811329754989033205136193665255413,127329927385585417529214619421688322606536029682254107939575699203058179266932078160037887]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1968119847429066313816778734261428196666352541173500915857796835491800593001048059109426364945847506139399932305025721906316587161865633208979143145500536427224024266667504777403189587365197176489503117639786332014018727695105823614761789175601225633095487803007159924817726588153477018693275225534461242083182682790523934510776984829069626428252061064655678556855725832995767028559754949832472972696999878558058697397606914126958449191286162791345425977672302932619694407611094626720174786905368974837043077426260916881897032086628559360367335757496208619379847192472764822435738794501318928385934994903270669956719409537712088957588137071448911695111134517454673069219287489106045862843574705412918566885699027277413921116576546589476095174134807752007305674883061714870985583337992582681508233456272956416382613995854095670122583947331151378361806977302359341034207745997642490510717948753336279115030696259279250757826584976494521869852131322577466350430730898476510074758115025846389701334909101498538192789120837041505407794014578385597372336610314587428951287569566256655686946750984770970445964505311478856828275236358796461602982051771984935480566576847944223641596571471677435717271465800469684332491380291344210042025552382430885566944285119327845336053230271017732312855359807211954288672147873608388799196065918289276888457693323999947813783177566496300847139313299452278301923832069734302937864436569944517101514995492924803376149998870166056948105612410198524610310850050024557931024588364668605274429641653169147525957321770867386272477124425849405654142912344848810568127543212600197669536580709637349690591477848291262868560154382767972151854487133164772043028162421450294368639560490293982620530432324466447890222446843030890763238193151316567670372972340841672510930406958938667799503725653076124998890930462786962737762569737816599715995567327431460041792905337961692149539296482891241616057930754900226220640433455473368325175804013150321737839833278845105958705544577041250073729316681413513011982374378140548225082554415737394506942629176828515566540134128931619426993294011131119258856237721117148202925075780964088083241270606594297666340135480668998212790050991461609262114872204010516128127961671500242264315971500413739774570711723499424230280128642534619622861975449123988829215516044063642140859561832935945008750388367118727420357535131174561636693068920190077079196126369205162517947447809706224537859797486787639130083364897992688152912651695323845058516406663625539115427033707101967797161449605981183754130807317509146814036585036565666472514707943018076980257482557605179758618992386576118652340685806233581011272706560512094368430534456623406478499524631943722066576355419596527314912411824763683512668867097031265158388284385176708691531639697433431127586869925742107798869850610182024610650117891613733167111894570589624228219490168943440760885133062485418538581174690701650)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [15254035992299359008612283017775184,302266581756288517379803217,37045277922313553987844,691534195747578101651667040046919189449000,1608230005197667101186482127040550594246981404584410155379427155504139033859213635,287123064924724095604334960205500664133,2416720115655601801582084770118,261155132878006552507337037,2416720112407803767952223390110,7650155540312371847492441787186826536604600604231664703615829576290206747556975888883,94499065006703531532856161726819408611921832968714491828151379136688543434488021235419645,28272923233848590058562096898228261900695447527657259324027007619534572031]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 32371832599580957713835266487097804715224850283793663147880348129729728540489002248776686581312946990376846041542785365938927737088660945318826159718088436523478691961396514111422828625521886849748433684584895682465991734484429828736664400699015303838493081460246160722956479452729219963200204742945224699516347116372691554486557224696646468092946148140763604600317280892130057567066386203481059907199873842994599802297592341008582017369850999552419097067507061598175251521907347518196038979273425559603274813245259044136271468474460554998322385648464403844971394531195671267348207682935977558995317749221463612565058711727679892410109722628940654742526447962284379955015959974058561476545573881471637543949602512683316593959384566305283974866063675085582843795854626369104060646877646857563841582322745002033384395488090345137085011089208284148275432006190798250288447114978439662880624419767586969105374006225217159306078158008685361259988511063573877365466792017420486336689072082337995454367673639495393411553010345618057613636736170730098551664994201328501680786143905838229509004082974357636651190271740618684741600031343699794989786624751421364753459996084709583562807306346449405010337096700665188790984398880955430327491799737299596381743730170995102301065501054276877117360332904267355639078099497046696013669765523409776372554188201113083695409811529334514630302781749345639351321171114501102674686334676201566962812465829150772679584864310484355275175214173465682034396749593322040913784959613535812045268619147749907761259580825172206726268554767572686672959774320147747143468930725311545895411846335106859987240172134584714333292482984962209503971850291178910806193680680734386033783159928061813744458380209120435420990812960320444972820604471899933136960921919493564548823580511911093128676442549493215351945056304510963714519589914487799687531668019264741633206616215638750498063089822972006840679647003205678169806419563897264313072526930212628554807404950733257409236890032235577649929224921090732409428557416217941081306027405108777809392332955455675094078012880572657098395882218899557362874424638022898733188936123032048580820924286899412287117454718773861519213270413631420240322193326068481348268561482642664357826553429144389200851597819391439670364280828927436633400432124007876967815398857519882547905574338620201997949769496184386941540587395707432572610544452537816822340283276854597043101976144126437357946898156895850961684218475434460364069170985963401844248116857499380400104996190074953299412769601949639139884375536538728423468667998201778928844286168075285737763615243518274666017610162033183316894282706281758659153958023845556038132854306247557831498896289052983620711730533478553837685430265410646421549308586018746036392116287135163075969463351989536883815704520109279388259042216048125352)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [19797969265108021131307258585827881,170161467098244811510783239547822197461,933856877479537579039604710349952218909537013891719510413626186242052966836226805,6277850113384979840490344642184207058169728918094546488061,309521021829408666232441601,2783042754880701183365567269675,170160169955086836293912956040779615037,11419310148911515955226479741719239709822765888,143572607945603528713495913032230292372,84415795379343029543531424819310283710,896777173563630747060529069202882402450289033166864379422816976309571716840049644,261146277720231247856028653,60181940294120679821608566503653140049069723947375342482253786670423824323641978548014077,646568329886435111386448538768257554378029959106808831]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 51376511567105547057437277721101691519418934153587950590606968492140905665881011872378289527706917289950172827825526805251062049079752581792418484729763684235694557924554423349560551716175989676447765484364718596257386415432839239343606836452665408851717187156732664168668610754813256209309351564658146661550196301513931066107024088178841010672642479468163652066990918829256249938837836899652905611314392652093336261970770929631861961158239260674525417637792230681207952330269579939615818736422460019147393698300502054155693322133182066371719653502272726896418195768604697583320274893562698736984920919730051226366579826815744699285264523066132583316156760870888096136374343428693700017511926091199659025025841169354508219717386433674184260420462642182483400258174970194150085898368858123036135711387824521609121052602291904248005197295332190876369596375855817506288591204455789287586665988546302944906674179223992737478979412256998010204269074431239090967922453816269706303189625996407414604345695781349550030488653620303911635149174155392784049090643382840016610021344848896800494294933311638663716942740364109389323635803441624845110796662691239738324589772860024833244630795613684233648393992284238385983971699586410774602508334598929490351470525460302428702696177442735993022054544475875636068362135604479056762724486338406013501359283400531019804804712555128926906642985649258154406317820932165336901298759859873697293411328723452365043859585241528640411926376075039162453834321772399742386309568245178403234189372026401083499492089179000622542690691981649596685294567476303608054104322676326489084087069003526233037061326050668498802630049930699741475321090731135414841701906276049104895679672730698359999364116413603983810853356371898869945054974206073959612652043784839669350902059067944591221502359197659372857862764678172428701439803108187735778743516932597868853542131894131784289569066819415984982065147932753895691411975450491487205819455162708934241825113460864522431795137139847133194799645819820022135238478197536001444093189948741737351553443801880397422045119584110047896004508872092603297425707746192445054680556047993883651920717231918555886959200370093488849347261142531558242592487258208980734212289869692775248701657654907438246025693338151542033189314373917945586294344610457819503750621269053010180447698147578069989675954245184633911162421429125325637436721150811482671958486047020085840233331419060401562201914321397710098729371148347928376077673348644292546943985754498731501105326950575864280257021126626276206165480544591788410504843463775467832042889866751033810824331628699959260839645618734824459108533762558645404998598875956258020220933552456045903945430434908530803810734339484921098823421946346714934466104974713614608251929968343142458983741913600299375616671572190047075914327236895947426975301182301985052)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [309521022099644417903316056,303476393019532904718552376,33503214829785167580484,20771663611645807696890254180502853,284130480582260752565325215,10160462628677941942793126904692875313265614763653746679054859009039420920,10200673489565896232112036059367440890833298876276614516223]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 113056349435060120879408903985551358810235915650880532563147855383349428572228133580291878221490991480834361135840416169149402538793721035567587464944482312125137786662917517954509922911183287409986364287273010308152613677037287515550967952547760783280664842534871103071459899568929284622108379281304568392709060846366821489771986511343289306775245260062551480454883862884638391682037816297918330549287179508721285643866036214651013036179180124967834387032125989367635754231715882285312208571418582456861821714297223788832791235808735265203644429145593334556501665016122185456419374396566108399462213674387992893884814536219290513129401768548158995582984618143370889947192835321234937097275620938289906953278875210126763746143462778684525126597545994279996035758917196908609707172095666102930109188286576061963628569620271752544030662588485892201716070208423437625441220595212511747167731219378895587332701249137747859532080840345879257637149905618292551341317382270444001247405187338237019379578109955863932848457457037192347672904916058712880676078191429271822148408942923165568678157106708524770906125069561756058856926098871312504651222426242901537442417414831383258414006775625520138482407526193505165773525402536406871809556602942014931134472341906389768343160926721244069661312172936690627057121375888089544677675192247417431717589119562653904928765555994952749239988208503116973652883141316233272705579994523453824832760437174576342984145030907234192773846573336479858149561268927835337345744499297446195651104773628665014039767531897391023611757377079998503001726274130057957815154728417061565130261717028968039130749465910631916064299826906943486380020948952716123348577387208670871001197568482026550282883084699004039822767176932201546997668519305649250119132780292288010524632369043361082752493238695601984642266123436286906686396864140428610306646852795519608686091536148375486080069738672557815453796850742570916800036922772614507884471184301109600504132628817026761969099788531807155052925440302259193775011264974854077782616268090717016579687109772922878578566261065289444732016404716171087973036691784006573337429020071586275874373236539198986904964100827528334233613430637626837394908540185590276428446930466048630841483248061107954866250460420027767674701332444272678794875457043497708904918852326554566131647864962527438421842179363714542376039829276711419528526713368938551572942185243827246008873118313880023924038052104389602048774242760550506746265652048182342211320429161142976374712963493095295344265427078511762721551280975001431596650146797425109908111246666246352420804511602172229428967710446772417002437513508617227494758080966139299556988631432606674965881677250540445341773407780751267388506555718848566928084094204657136873714520583176205411347785242350963925441463264524)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [9679204061322215421855278233762353743143947785,454574999820965605759798835,213351479155282400882202658588556283508,9244779440161534910760419624682398889352559214151657868921,6302358065398380747788847981462787703861675893425423011465,309521022117447692461952658,280501931785632422989287091,28041284905011002592977,83086567284490264807868770145950027475,309521022117658816411422420,421293561427583607262889777709463147405892745971533959138722729720,85080896432364544363243069945636605742,14273685695107717237237790073166099473943777127,1056672997900147023849678062582036941655210341344235391,1916614522040920727313632339907962356125571,2476109800747425380368759017348,28041825482103433351046,1921999889021909641032771957429504897306508,1608211008058026603997366929327917573747976213206914311993420801990634485602996155,3763491271455481086040912351175,3763491271455571158033459761096,31878207810898504994761,16771488995222497312867021495400051543255076814,4239092292818102920079638270711071186152524339924888447637537185036820296855506590720288874450943]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 115490679395190847467568038398250206503466991595971781137029460331608042193997299685865076354281541616134646303247896959618405710147265094830471562760968132462445708158495874297475542322731098221220020709009311023835820571210516567169020240799795950286538951221161428185919204820692256085112151746481317426518619559474749741132445754632570841734837651318874201632995746432044001706922481007175606859167143088383840215452404436181505182140326756674504308087425048363931099853917702551334667536921303086741395750778342862406800630096102727526223483642032506306532599844957906136962328812502152607995212070888225000805458563472520778065496661621543509770737317662430612293534291687524454034494727335590501728793351965019294544526304813146391429813775951878911153763838669230495505393255962129354521808129708855043112465707606565737881516311979705649498515092559733196951235926739856135098824564749211312001273217303205165583077451493675575469832966767550586902263656983669871196475894672394946398659395793016448889132209996140404360604964024042534687125799321418380827643883980323089543876641222501401456511549018238760729826370878726390278826019389003201323382164854218938622568624347916317577889387568651819486501601234657980723924092362054027965772506886107398368754219362137016683536096436205127670959142700098053728705937708696385577721150441818479135175659297773243825322030485878678054994821360793569679396759324531102869353636307619422339793613601772199892221210088174163200693554493194373545670800140253436390282089480867686768598480754521409268656845113984387612015672478877730383096708854456042409313445239291155640876771435401111497964673166565213128941337704943222723667890829687030729173554537501543277054641840936338057372306946868105991856642316967088154945879020974103688714785034992230893273766723585519399359680035231297203483544151988863371632247272754322023828435869194801744697616106643400801397631180568217612203113443738973624754381102611932694702005729838112957850661303233668542540678154013257136226859663268176604578845550795150135279972995723611156725922054879596315197778359673470121972110089344713884441303300687387848498460192207810350198406948873686499933343055341095042158053060320644702974893064109382014274511042088420770132701280486107725517938778180335379579320133926040968421697690937915365287690587686172721647130384933323960492178301734787820087532551426955686445468735370874327857513649268568560385984968681352751048467601577835709591854918551166662859630026876435675350049639441123546884058594424348539196937421990522726578461059513647207333591898756587158252834005512214767434926592807867138920553796461504223905525441359019910333970036147051161219041528411338297207205615310861587157133313755319954353703865905438776005606910519555309975558870820868806649021544668975889386289833715813929081964336520876780832639778858245312947549377013074155125)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [265995560090341356329390134,261146278008532001342771257,309521021829217316310241347,2535562346144171509243148292167,1339494962966751908276563427338598570971307,2297877862733449157974850949293,261146278368855160199467297,2139341745502133229442694795619,139263620425228738948756315882762448470568348681245024711884097488557867070369097006338423,90472730179281954813089527259909481762666170498158613433875288736941163565496,7589447141050035350512331913340211986618302080060154202775159592715391380052655624650,521541392853286654889258570530743643815417758131721060353698613117217548325932901367806054896,493018412304112065477006066714757426616028056046432679243817476437628613216715905822496018932,748376172938894492314373082577734207498953960761119231]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1121478860642217078076965898653233979187864946559674808405838960407525238219267290570034092957088925338891238035208361665794534124697223090665068430737939379709711136680709021683995295293916505600432585779297095815580959366570348068239486650981208141330174251136222407099797955685570671435326410017903342327136334374551178265103587378293103646787812093987797966195830943008571108954520529863719712519080602160408989942163259997156125159021704508653892052162782402851633447428893009916176113182866159088566030997175110951490721762994267242415808663334908220553411284404756955042397090308102475218832221466117753671685944280452167731156877163214074846170865865970344112268639725460925946177041363934043449838946748978687679620722045405377134097828165914643479780432198625418488772893888024313344003378935854403927627210667741463768794155652408416539171108335217291137603538298477339142512153289703507897848842411090994672446236515797880250121980752006914323364818604058283122329094031404333934563119880545259141596552289590145204847911291406005142550194047661108214710820133037572020648414872444688384691155499292408316135784281583636277921001223546370778825005905167245662945241252300090472545969191463224114733263206381132622215670323658493479926816367419711170596116283042353281871530137839154904049845266987747968381951222214561201762460875225654309006409279231772082498033392785304529218617155864488042710424017503827283650663973907730254868334298291009141700940560525909993737275626081344156350875490519595500220785882036457290600837209016601106405925971354696673226282210887606734081231557650732695594604172653190864990595284691911123914013885958504954393661241474532073263355751691513348546516602054058866073383924677195875181594354882043504896770748325911613468181179968959204047482938376818066463955004090945727226323775167169048709044851965123851513763148895084755034553708239892226857461411878372736687573342531625272772977027964330726212742248359541647293821012711491292731560990217281367639499599640399408963222337571470595585935966490294218848490023231695486245572324585309950647356671384301359271433527008923271439105565041122298610065764287195159115828172235119574686938736104239554241714807706150647694831700215352796907473001710767706505068540466724261531329502879918755223887108057642409219197756161892368946979954273316073101151909045888827630466625862498894192071655367642300957646858963475997426975401562665031403468206756942719252875486966924166716978110016690894681334372848718266120128739881873373405590639403702503431627860864860685193873584012017795798461977510462349872965335127571722770906923899806933172433646618069311752246601920529726275493770737126060232581119969896641587999712784186658570889918741507423236722167440896345616793692278509921638925766316112070961508443281343139780371464221093654926714411214385)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [85080409565402373894641550811883786781,109469869819779143124769141987897341644843277357365268471598798613239411397307,9345456662968634369713385703543035632124573239940208416870780078832121001167614426174236362166973,933834261837108415719382526044037676913411407827202865759993599679048171294708457,170160981231625243708859417549986222835,830084549880473104619862923476253311476881501566788920380639604407958007137325974,1608207389555237937866259942734636052250855798519893510725794568941134238317695927,711509830783924827800395406793449564425186168281589994353376139115015783124718545,711509831446532946631774145239294903355850586386063463762977880921352777196786683,71514775602382752049794712426154397266198722258743534911378431]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 9333371704212414805082648826962818925440533535421836269482518381422942542436432300561818281129221506325918813530775223966854091206548413927021273401770956271601995209782855423067418992051134140907681799390188190098787149359323881452890737881061062812418237360763510107861677292657625395609557843673935491088744450679406549498023405368571950107193187030849053412906598338417524811107179408077960678986316798629091651756114657752318981343274755308309744180271838917176239188253047477429492975543569496108139978437690996558182790829015106462176609771976077821767478170786416540048576013515364881343854191787052746220613115627324046541275102349578611172923208863972687709570558293104991541227852799776049818024327549719601251445117468707393738601623499096853430927316929840540967490629203641644962510552954905027105520008081068776125309875719597824429976908857011296854203099513808795657295342425490789155779038307633841399419736856713295882708796952776598028533068620494457030989033825440275649574840087165598060027715157746981175093673875555997356748480553602803335098460515602133500560178029139396947486992421818619409999551197668682151455218455473787452565604672352433219845171245201228278120200244780263137960558090644045663876993969824802032704371917402695396420328728992557731915939620904182381900078064242643171678087751801146736098074991518776434561721211439483758251214303713533884846665255825990246461194590330648407976094686743007689208631680675927997553808124532801861933564719067583772657443486862309160358012813153492910596183511100166987078184063852995102528657413460435255712363743924547224947868764993669835774123115883910792750701741620399181808445423346335626516879422138609370307818331910028490094814714414821584735617325910730868625049188451076889408849851255999372656954052170972576045792751509229752648040260102097888714569062241324169496590311419124907795632722363259631724657627558420405043811687364940397995652897419410497670028905767928944401206104027711311904158013202722605229372381250518405074603282853088485986644609131349312427886114087192773051760080588254802166783743234505450726377862160659136382359772676922362577038613773700842975672411051435160135818365880536986662867274214932019748719856897080748295261428157941174552404413284780188891609321295502685663877485322673677341224292487083650987642097197814630313278900298029672910119641553183276200094237717992324852417275376780118190713957699767144978777935353751264901145049104665237014427676843700479001759169540510539043327060252231705492742346600225303529530643617878376139104009470405421999643907970295496789787253665048300126926110258223934231145591444790900304503923219518986974638573518708363396363997245465463816094523085537437838793678994317823062962332381729886121379719014246212579621166129125167514716102299901565696399048)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [86854227390615823706102933978387984642251483477357345807642239236693878264886,2816176698624138317975478111146559337830291285032756683975706274920560799539942525,10160462628677138424704201703667377662164008994705965173140017554114368751,102232864242446880910795964404685961029377072346630516406256788399539924129008,160137411960888871395925811100791968741406281392915289232384986150552754869489,160138074528538163290049404837354747335849716699376617589494281752878239601906,170984417227103372747059325680987728872393978786175359406701613571900180681974,160131117568220598401751670603445572094193645981532669839846677928460649911543,170987951069517575510958637921135620644324577656859129432764417633853475280123,20872121243542892181037515341649811201165077330291295270197772361996063996,4305953665045812477,956092577115890954692238193320434192320473047982228068051164522830414923385951486,2972677039846905087,31879288692395890234625,24296978093089754699210020116171548386048437438817810524541818167657387266,28927161102461859157251,14814599340933556737602585231606696622480608935414210763863485911201888699558528177412,31879504871771583698181,34241048387993196057862,24295994055036403700857514770120872169528849683046387793646257885883290887,14758908595999746708749,36012007788691680154894,1319242806864030670290943528363592656378157175855637640684656392017853837748622607,34682941583427567244560,37783183533699854128401,37782895303323702416658,17710892081741086610707,295006827147074182463673620,295010368921936332549575958,454573966370951908428535063,454574557099107831360836888,454574852319145377717310745,94502100782589881498301854908600225188363163298925679272686435340172829297424400338015518,411052636774753270959330591,127328105985257027906097334008573581258781233503368412176479798290322253158583219119084835,265981981647278481251652905,302267466641313578116732202,297431761831604795537118507,411049685295701477432808748,2535598631332936788424097879341,11171650526387201723671973047647769486584753825821376230776207221079322376830621734190,413471373767621662277948719,222464193916022786269402416,222465965307826231103477041,3723985993964926137249604326706,3723985993964836027870440346931,3525804364289945213765622584628,19427637593285187045914409872540365594538636183437083854675013560807393863398955570485,19427637593285187045914409872540365594538636183437083854675013560807393863398955570486,3723985993964836091648558126391,2535603467923406563660082730296,1257898213499540007081870251321,2371537789829935627147697552244999197866812378679513865095246906372482118986126650,3763488853161210035830299448635,2535598632217677814875058525500,2297844012811094458693144171837,3723878398533908750318340199742,3367459261470054914375728944448,19428000730848629434116869621421184686194588389042678934412167481387516718068638307649,23123214749892437849155330336511298,26043812374326155910078478030624067,28558890586300848794992708804433220,1524572014448781904819577396587118719554885,10385831803404314159293547470017862,17525824365341722594201208133277002,30911660032861337989466492813595979,20771386279225018552927245278467406,160129461149097368666442686262038625608085057715379348947073438922646938080591,35049202246809978369700637818115408,26043852017422370708912691553785169,10385792185695836846416494389253458,2047223800130499284337254066581254483793235,691530872677321210459296418401600739628372,85080734133484514815455886989712053589,249922448552422044208484159472370603350,696981373615817339213923635121848692036951,2047282288028295518681825068084712668157272,15879306736797751089067906475286580788673008985,11419310151569972006240404144317350303599646042,8385886066379031834405316965822379625117537627,14929438210473252244559763436262748,127324462799200770874308273361299986942750722997219265956679304750358531045492767284417917,14814243630348965509925196404743417954741271454844349080855448185561855540401933538720,3763488851832684163550658057633,1214211236355279984688613467899412481889705,80426488561496811899366571911590499755,873017064445356,3891376191272146349,1252541131954455245230244220598513803724356297580391303017011041485782775691892143,32468593693245193639345,32765308862096431928755,37780733498543997506997,261155133040171328833476023,900471864035287834851433691066954314568354910723710452746980029049012656585335306170749048249,2535582907033158461037272192443,1267796893830773849479407359421,17606389428134829904078548920489407,22798696191397717548096695399404993,85080734143388030406813929589204211138,80426731950412055719411659278605931971,252565327623696039121585752332205446596,7343290683398742782316898577633474203228282889084011898065517260260844418179365929368601445422534,10385792185696870026214208710006216,85080409377235487480055438725952230858,61151384498883296907039192653349934540,1203382021391119100291639982768276772771282,2535598632218290407786259174867,113992998305611807008502383589799213045361636133366853004390110488548518024687,926419949070991805337921893415419660331519677925492350620211156840039545808508406,122348316179792837163982594454300987019486077204799951213908766779316715885731972770846207]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 28465470183074819129449509623730993270105999314804768105501309731455198063985075864994777011995182372590590563519912764446211993128816909848087435645319294007354024571159425165250164699376417782489866741813991814273431384181980863168660685784803861754455736003206995752543064211389119200567220802563274080105244868231118653825792997565496036737923450485211133113524365352059550654080938844513960100647029269636662772967469137499109776934273638147603505124808849338060963533992261826189732534141392817608912062525690403793179919942529782928216076235479223100098781412048464514507677762907574844815152477249961881515724165392997846956150591413485275180394325425839624689438515372470642845494067228337698616273384597296845191082579809337728890761756187287449114290473174371439488933519067362568231974495773995615169530743007546006522082622764125260818448415616556438288689795435863048211121351434406673772228740798217670881730611214422642484676858779539685843423107345208939278570606838371488638258016335340884858157501956919013936868331622720447663392278276138156304992449712155205675727384519963487288142785192605290838734842019928199155114023596444313535175055672892067895870268870607633759982354661034863708350002262368169425189775862175781645344190191968402826986315520516754188435667522790938989674804640841353206923328023048321738493632829689545730416323316935753920674627975545905878234368983356878914844492431596155687444110354012918450889875723187478605206725360198275073895756888983666153602918004094801651017165873220424093801744624349789284243141384090130943191051801328542513378282028206719741458113054028915397085267629626901323336634233864539621052016501502474780745624167362570053424447660321267631882269376466236253441828412598030217662657369193873331686380462436889312720020791590414577407265420162038263152582318473197669208963136207056956214444231387312784833434428812214542406409061758699690570714244675513683909846722451796080263491245569542996723453747111041644881307464367732584568181434132659131089779530637271005768001082978651816673106526067860066358867716088332697648167765980111667642663486125326198681083674138056074990220122985262649734506817759676669221805906055862669470395195262370826414652047664281822842900033135754881584763273191262046038303931913692516619194701732671474612931326234662974836382312118007794897759152821767318565068729977687457164427016956357502580697239799852061257440831432670034544859474420644885923447932371730612277075981910697146104866976515640909441939756692682915439404453028155367190654795742909470843935385042957013136979544590998272870547012460255892594533556887526391820849231917583964560703897842546538931992615615329055677389042602220276450839731297414603940980181920620906464626181599658952071542464250679756338372522385273435650112494923018903104634303851961502221932593866041264618790481501887991548911168432069722293478948082178861977454564032107556954012275456496302723427120776848702621387933691852688351695341194743765284136018423588896884696170171638785697013668009565734385674646764060910144370621300026604830470476221341218896508304534663895496051143299045037474445170245908532299583914501175676063028300439787131765544)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [295005056259649692946290177,27666464563740175296339029747848706,10973219020360998240373470658198802275475707493,186099627597115102067025209761282545256,295005055827169988300134065,10160462628677138424695221872053752298994978126922778049051230759031035599,309521317301386068491065061,121354519861778427920016621159479307024162948562677643266497608454639418789048945976956646,155538499742175933069696183466681718524,295005647204031172940551952,15542759328842750744540446655759629073666177045068107037296198872295550877300796053301,6800052632621166997340103304483856504902851158098513513373923431940296912251136399311,1344958095141238919487567035523473047607252,691536856150918682754267800726697212172253,1043070346372104633149210473377144806738159403987190531009994282170925808810176843299097303032,2535596196657344460622344378364,573433714039570410243478725914069302535804485883049073674373611689763623862038084873168417007419747620863]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 79098339662422999053448399747526649354792109587748194313200887211142835658940722297331262225455021839568670578962399758245406777396146371159004713901147614796297662744427231476357890036785611762457228052556274947260529042787470892153743558046805601883932694675734345147870367849278614531928786989069509094708308697953610839134941254536855225871643858807362558830222266833446553394993470568003408732738966351044742309093449599694471040933531082344754939348438757901098305572997771345189638001151721541634234384071713350624051470890590095153068632627470272592441921159483166240002552880107370744626350229427230133032228156002206372827910481862417701068435109309403667957560049982467027977301723005730565621882177477658136240708682895304934736646095432708742236189920713019279721596070880915020583072016438213888918505422082708865594280515461716603054385827859188128073047284482576988347015086937071192742478298069384878523083213024051705041628122809238078469209511832088090242947817826591167096205542121282819179708701139437093584993019371243967323300919739604704741955094910393646647642080908574996324922771188820203123757024063585586346144670636204256197640850193463228766571669728461971638062283710509675053057905118905728318378713087115040423072969411479033206998219733305755033267640722684613042922553015201461030957866001078016854561863405350776778290059890187193653423944614631576229839188065931823030814951792398708156606364108933994469987102877392831208349694125824592786898441913810694581954994066384758289024314819622792434927513495280444037900705324480738917092705110850670264373689579588840269256776373301158238454055171907943440783469705639179690003558809452823598674160323658320554540332820158375898478139785912835866927698583412065890007479205900041251838089302655953166673622746178568652678234087455039925219543879533720960007825861144291288513105600727603579048934050107660457358733034725102281953525301138574804615712491480751945093022988375819760060205353067239993565188102759335342492347573655412820993855546845289536422730564644959791240143186837857888935091588311388074330189773038046182100504855237373964183540443765738732771880343008704872391244595488416392484055793256766548593732259265119531058514794258164395260978154876861372729921909106711792092136200192445017176709805894421738101757124586975316401478452329838807091267928961851354722768239656461526191521591451988940943830370277842527824862389713323300795796160869653876013814354621203196572262406373723142422816617582327355398073110966280522248135812668685096192001167742396384714523483887386097613267507709914443137920037692627058796994393919781380393735872677502854163146665577048387610430487169127831534230944048077035493209076311193402771287710797827764803776272518759981931711042553917348549300180494090441158778252395057033288969530041245753873092434344599525001446131364031606945381499718747446)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [9679220398865621272094622258020247856506263563,84416120135581172561644226556472383500,282920816586862700989274125,166464381141542869083641255422041656582783138095875048001933405452046312822812,121355855416980964535308781612563869939740195902648153650435444430942181052698615877884031,10142403245063245847317474758678764,15542284993780895114883821058203977654192421609857815830637519629894396643055918799088,84416120086069619604328332739973503219,33832327020620519832999479015528694,4239108581645579315894991947406654047307933736830554488664690720839005249051907844883192234531105,3451274701417064029909676328202791199650460298417719592734707683842414,101328238585725208264106905772866403528472367998327116766365294181234394683802,8385760840474081776024410575656510211606600113,309512755958428471849015737,38481971429601060940654778297212337766738895090244129165678723190977335605304869491009899314263815847941855402457,8544942279411081905650220102200440288219670215309433178265470526429921597328901269854165353519615]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1516976181847337351027947050742125318803060184517441878212013074242228270088479801625887722781367582920270030504856369661471971810201170133289705771727323513872953294173703827088118667303685790359472086715182903487831214478710619493153351150955161919376509792920478670797737435711213669150391585096498426439212052473259619081898693867046135682697621246151916880650815771538876943322574330542264605979225628380039899876072057204667767310386195049681817521693429355518281523818787216802535775010181099881711661940204844398584564550149793905745803800105108676427022988299660294879574924119829660173840995884192478334300146915016065906786202264336892319724890653175877819851726281583749452013929139562208879509542366611826123579465604968371410873430662595023590609484718758144828118152396018802822234383642790127957323423270140947524101771351329266880904991383749502450604330056620462859302500560622562759779522236470225379437473997078597432044598289291663675089416473912035654604661891854585779596753494112130515782055806611025607472078977496123002867598284803630656719226981525169845429705793719640503597918990629643895056783566970552554376111806641341218821816038625269037402553415901836475635807917161241182298919889615067412185301478751346218509366772086240321021362761718734036666480171121277954062625115103996383541445023944477877137074840626751414204571995738000069714859871390599898003977072431883038683891869043081283738252347749776921916352774235439449093597413570413850375312718760079903454769626930516051369938881412673250750080517184474561735030731763932430725502181296698364599650982028487586676972697002217524581222693722297132375540528586332570023718692459711986108949833513467278403547291499268502808809088055910303596213861352364036889860049741050201639785421001445856474301133238769563948941969519535336090156947321061529422357844024574661535502153058077169288621884839753837437086651912649325415390546704689814639604062222659071040501413853865380427998271300418474101778523510979561270200308384684634915504818022896340343818967243068653933247758361458535540616119660456463853041194117711213608554263145476619370818116969747469604786659128740606588298206135596818825052700116160075409704264103829123883668868411167787735845139575362409104717354066696405454563416128493315779461207115280217531007169297819628006764793572915823500289734070312228081497946709593910036460868447527376370196144141713160514604501854534423145615504751354263914287658613038747337827113768852977426734497631784611762584193584527531108928693077860584780510594655764960039485119601213844550810464756691281661126024097415861565891203589958648426815120840056377320420183174798142022628734449133269446240509712374215890066352123218585014994252845781796606218378345465330777175445222727008447669716911516196987648993916584165498674674421987757061927701628019651787768878900996806590120618758060)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [295010370146974807775402513,1830601478664486170243404047479590643288045369154169517443394813735822314644331027,35274372417458049735204,2069039089997242080972546746808106332084930,85080896402647935396644543494769072903,525619979148068,4129879201086446822857483115347,10160503073537268482293890264484156861131415891623231839908174310406249353,87538603841953677234680869660909371350822239808464693704799996705375794389095886568446860,1856687604563617845159831013440524493937550,315253630601477751646768179068640908451119524866646568255931008537772534676819258050058274984592452585243654297377686,288967807390610255246842812,63665024201072933729136178782851163940568876239347497302528167212320959136687599349029877,7710893612204630599554146135355082083816127893433271747862009871077451608597165399031,2348827064535954581686102071223040958283331690588052894125701078278919771803244310174119571347343112866520063]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 42557493064708376959626524888014636559989960290310918261314491021576487685008075599439939244822123790345616006073308139946306244243507290860858127150802766381370853483920305266433797261260208123545849093885375271665241404083006059055094684090522714836200622613969776313430532876213575450448610210911976250845155648585438922381494234031557329350610056516672647883466623807671093459478797421546727729948034236397730531025784850782376227750969042219539187346560165112628816584710125196512072198058969053077650651329304292733460825287178303128973773850747738390589299156609846818438696293373356457752420968401291313803405267821269173696302754058238638687939399213208583666855366808084501371738862188937107336144330162455656516180198017946557415829401838388223399997157151521416120903672722546443741976902575376306122459448846801884237959809703738970844205720473402008116057402976275153923483562752923870289008745836538144818994876336325938542057515965993186052439973020959020677362059898294293408057559206582305920227431944310459404621360312382559036739074993869773098704040892166315973039767545017713648407009969478929016269063516537435780858782642333180411063152058388832585624479201590026268213654661650050636640525425139120469756377065512200675170614769217030290621321566186366604060452046736026336146657738870977178828795009457289383544587636686956366034908100549611061327544699778837772078217342379067811188520528787680104064027785915553334714315570634338715296388873186380460258583839694219608539145357446586801112736127313748654324324791430486918767608394474377215358138909847393294600480480903893477909239177919829214050103092712753253876702457535258011960733731352314422950984210155364109680671130430670666314588971667352017423607711903712902105329847716699288442121812036992238538154802810837746272723751632149065989740810867344317484418897447159992272175686784540676336802335963483515887868322547403423112229508828665285519173275047611904560696102583577396200778677317659512983093726604801804341995508437156959064331231683879480516533191328029761124003743419140215058979185507068960584065689824624200242617963309696790907661737433178719612361349755643578456473920510704224988900150231462237678716546227217478810853281923163555930884695753621253465677764016156301931637723930711115828383639269046750352814494522435817794146875987212923602693583743266336133860187645852642674469990369865402889391375828469354205565509309941744064999036290706482251646600702104577131336479958907897071737605956840602159091430798554425940531288902230772429892895510069817933186337035053133841550074898928512750746811434574167423246759568452579777552366957931795551433702845935362131711794024159063894907871931386669510286353703689626807363510877287971693645960565064318450568551369913066746081740457547616927493829121795750256371105100737765799524380195714113843825569462873610136047379172659736141060)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [3763491271455138766296455207946,7650148129618660659255934678643785980578453393462249041373447979568284944393666976826,4129916686052077215054167694400,953434298514944860861855228842298157899134229044542126350683025940252248343467248045567138887,34726744219748793999495392910973181049339808832700519790271709683918655263567258081580208397909908570,23123214749892438353622262155467875,295010369642523277441129602,22717170333584605543291292696075465,309521022099574049157307595,92966733647762011999051480161528845897911950588151192459032158419906471719219844690756962652222807422,2535598614804131599459704200661,143572526677257799496838896751829081563,7771357429626475575393890151375728394963209400403537912367284200680018228360851381759]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 68166911644150573751459212221158650742797946072684540160837176267169297493616423958749853467161100940012929025417588237062058875133203228269159624426501764907702227230430074744005666906788581345134953603782332202831801730771481679361116864067740259495748411039714785796665630145943851786000645589365008150555173983302807435679186388124120397767746537427814280415684960210428247223661455367356373097025040266501716861580910023631140823802929536203317557214729037361843402822304515315338597745790189965153159628925498317393279311204833389749946046772342963629413581078207780029968009256486870004890014408481597461383569118511511683382004990213973159745931293532746952205785480572612223386051277492357843266355126836369065107752681020253077633944882587130452252322310072731713134656038427129387591432669690736836246894060269644492747419096346077759171344647276376037304170164229046577289183409517864197860992270743457712093793341611951195145237610134192880195679506072245396447864817498152247786985522482572591831583697309627199586696489405271433992658417327239496608103938151368944901192645044871430520639202424326793493766795921006007092676746116185997092890474380391131949077847792929360619681015779304059916555036897675230759045350553162351126523118026210477712453608843445671278385311725921886455439303123937333415075127263743741087305252975023213563048764014755973718819639204787665695123724503532300121156457873744589193917570943611070776246029704152211934681632671094789442007992788812841199806329029038709749788865779622771995577945064073728152017014025315358410116400086380806222423455240858114751037095031164123365680206242756654848195316013114666177001324830030277819873915824963527612666832343122996119231906466979015311013610860172993786396286488649172963162235264297032759792187400157403744526354824345965935029457864577274688327994723039145306035142162017970935700291955658116451682898162271876530696085655159849597380259674569217502249948277496683101857199459642486428956642433723445475737835025196295635270280594008291093232570983930296027185921769637048928040505571870891163556935843448671994571375468903614085144847760428192413323828308509824881099906408239282975942287597225284703643565814896533066905277001327499692741174729984413348901348769160349468747037836749925809218272885740028264753327534573195401177505220311009460976741361508908487173782801901175664846110110109670558279458986087044844956221953898201475861932922409657805660872615454611858118733493994884992164963516250836724097432587671639124056799590060268846364953488398529996178107811852850706220727433892642268513639490627660575693720336224407311956042690730442852296356852805231423213340101363219782390865989545459321734647484638705595709910996301714469600494338682044360589120582085386718815047324539545286825818411424600024808972170714265212399349026455086517162361344)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [10304612998245521277973546773831172,116381287497666087487308134153583152250034493407881484492509561708594839136045553003159073,994137718677464811648446554466419791498212781151125416133306532464762550522394257151752298056,10160462628677138424725153790961698523485519143218015704364539171494322056,948681883404797082937589623804698486433331573743090706136633232042843603302768523,13363021218234758682222795652641044749591425003287981363793509964690120588,926423568125920179213077501101386683271470180165380629142666842160904149449990096,1552329340395047409988301714337871714983529166278915088941863060126534829665339589096779177941,933860495982326245170711696943233740228202465664882434431482317146287382565380092,696981372074304683268359529258779196940287]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1144522611992410158117903756739766006348986213095343355184479326432106225600823857876369532139071539842506705917544394623744360940656201142706276772598182651065834175565771556597050102291435457111309324688137048023908851559927405513446057141941166819890789260923385676178366978053663451038173461657062934301361971150390297776461718056330147464350089554647856326944769369810675105078155840848516214008500174946100060734936341044094195741250215991232239188312694489208583833533876300376657508572124194978320351459610953630772326638798703809399364971734166039572027084780586398197430605777122880583646987635337422960636462714189033930460174425089295231439578405949458528282992853663080244179663192170815466890294773359590132644808085878364001782640483419138746064085631682678266933669713681255677411476697631844754151658983298243526901474294804351964196568889246808267500223052693447424066189301987672779833476345465408983651458352997507462075403872785957412507723041390935325331016363217471341584207192836587164470007952426282262839304076209873321749392013911682863544813735653795235245668247550689367262438531965705385854379348895214128682559628882897099446697046326827947978818027650119725548267292671238671352675617703670941050241460835510708783917426486530507018041126801338683810602190266378570974854358572346600326564461710178298704264186545320393205295948728834893775134831529873462752859693135135649336972688907704371982142358042680218432394623445471532809685085580334913325994082953821953748845429172029050123062702174243506285904730761841185104947691632762603743335708287331583944339574314331016687097223521452605477874745519744784674514945832936487502230567728973047481208555524632681970229376363180071718861642694254407779058126673152960533736361430547995548988419092584897776115299638989898040478397066502524424540964082628173477814919943026087879214344249862594200880801073465231768528273938571795170919115818920279419636867586112575134037043656339332743496481075444170530085462035298097610457982535176416009726810651407080897177240381056177122268544878072460863146454117818331172176618214664156935706055887558094724532557840697256017155343769199805746062874354331991968822812693845126316135908178015935412546944006791897692256603082435106307296182287711124204346100617949989962137558040306400960486663761521864193052650166420670693638194747590254129430050053732949378383429261292458107480336454388505600356746448944684205950661328448094582058186948886122355408004697010625318884864847819020039409177875831632936768242913184798570913981537359772005418938261699963053091723097634484837232449192347780472600701818366661883762830113276488430589966931374207157174258790875134286042502030614108137021386390454181437055074429250122385649505998763862081552119806234314508740665672806782034539976336454743047999221021740709940546077039745852)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1240290848227189749108303272723473646078033166112992998863067414683856,933834261837148860579512583642706069343815969963640630459238464716377093495218438,113088814468496115626596374646165366610286887227219315079858912819044648378836,227305209928726561501766102,93547077964642003823870119361052698744842958037480,749717273032666739456719644802165574282672519399840595892199667985744326771591988771933020650,1363677113170315347292491529243673446749597211622789700176106135140503812002963967]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1614929606434704185445554114020605052357262101957083705905016304192889807118226150501738783158692436042609196385042135793836992349606827609578643224630658021667837046096470662837795904405801854786326122609449506567270496398748064076834694405901374775391712606713892594846573699216629715977471652194192573887875377109230514768132949888489154860910999423851031142542354832360587449692429628397904569528714151522266974266933477478401516254504071237188631064939650249361811510798317471505111389227184708012890999049191682393324587388423127372634739140352346317330091423618173719199564921713256847119468533586102520712876693334525909295430732897771932231545648528419094306772231260953174271820774156340752982601734692381858672732742320456365265937785328492314152061875584471934058346759688696419931675308156246879245598907808242170244243846379789935775369998453628024721633549228728753800951443807111982699728704313208816441470613941836303050195264400719616287084321868428968981274129178150564077720729959229211459506518621429358550461679470184528980107984581709606056525569309520828383183260925803322872986834889378132895165457985958196879354814663916496638263100761092111205036915534288894215369545616774308352735592264594520728739098971832702984326004781576453868624902244557657998261068654163082752400744593645381802515117705210784259666117176288756682069178815969485692939171433620177504322760939720752282688201113513442947474953898745959938544845308652613359780189710042490764616578705350786092176814584435770109923919212861765848256136167327120460298873073671039922415606368057687985782707608253991225330356830335133847224080117389702966829099491465653447137968618727089780740994200023191752348181096935476251762303914485639485055879519510232153891102622670163479262055163028347575553135128409023175236336487138249096715663781009908032438018513892590942278734458456603124214698986463082864176003564425357938497743949752621787675667393938279576117867687114973922737092786829595771105535946296023983753267942365214416082194804192108065629122901452216353541355111286819146337108109713963849580418038913669020794080396200989493764782708746320023568130612150290096320646844854749325862144835355542465205323367738448024156396178210429470586996838956615855551970354197051456559178119951012383829800122533458628991256994286837092649093967766971105620494034799085803711984889572139386148473298435816841011174304489168937347781873504306006612300601510574392098580847676234588112063443586342537369154314758639013513385665901559211082989742967263231493896032689320172990383224045449308831839591997395903536399643979644844654735511093449087283551661104897586133852387114008292972439350807422201825551545994383001747265626750493255996713552800535891824400719780111816113790016413939815666923690968701887649608971675735967755813)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [10602322679518533265334598618581597327917827179701760076115936316982715042,28558900518836120690606541751968442,10142403245063246333712832389964501,295005056475738919154770739,227305210361142496621650773,13804732984429354862704325338678137137855141742788819437711347556825588667,113996200864201364628857996868890651700571539426008500141039240203795989423081,36012007784290412422123,10160503073537268580379595575335519620438261656905165174295610352218563570,4697497326703982221499476940549888688095806833457230075921660087433976289124396907077412038422174382541661183]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 122208395285870169432195131348385710344555847975641293501451671604611060463308056497892876956689864315039217107217399507906599305223334623039020600808625409041493255061944360129684138265842320114528065741363485750486202176898320664658139694590795536869496561980757251449376708354847437983110123676728997148830151742508410396018226128737122757763787969615457400747302222999557987286811336184078273499637783616656711679062269349305912772764336442783211593981158534917111882541220691761087211739159965942692089121593708051585704195947100635410365072182369630356298710572499824905685380699164419613909592213990995222470197511636867360057063519580363680562077211130002685713543801837065602759468644835905794216466535279876317286457653402813357747549984038073300436366258836302285363827101597774814002386604530330388050713876588890038411905615703152483742776778228796499417655525856145830189163081165129487463293009735912530146624814745507975564584459388041147061120055518966967903418544104186034035625846776131215795028529656174550462492595452780696084163258376589162209568494097058662876908266697184114205110905744203736271415115301291082201221291519602659811108771547551095158554614953409260393893424683276555120755195524261037034287377702021980206042766217990021265299192701950685495451146973218633089109518297275069773729675847539731632369715362650335015447444929576505615631814334339176283521696706726596772071711692476863984378610157609026924129148508046575527698121867180038246714465224625124372110879983835396975238579379720168855578652298547892018976357193871754492920396905169436160903602508523822215398274136778415467146960952412628743036725537874024471882268588902821558163834541910758141114234258166088319283590230493297508409213292917639344592369078122180056806014031996664079794479260656706397693059491039812531397214090675981907474614133444328003303412665100418055835297427855699338013541311427388465665306865281360458130977201167055505369122119447085928516546875280999966559534407644138148990350845817519305029482463644335834782513348409327026277201731945352000963932788995354688309634509704038120302621423481980342048569056681644491649259870649964774356843284635882180682377940338808571008324619650584390521548003905146610317131615515403038619105254889533840426219466484020847653887737973818849546617200289246149850538772835770526635081322719974632306071848237536810835349289035317566487743832632585339263803842414598566904855095053708873102976547244725150819709340181544568935011954054976110871335001136374500350283199042382303109566487992761032851967271568030549882744873421293660884313142658877931728033707751585983651700374826099975246640800350100272497354555811610996212522260485509234651424182171241348659876275966077192645281486211577112465858435405140975108747835228551556581794621383952074964669001424992867386782877609)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1240290848227287834813614124086232952923798448046327386299109226996759,295010368435477202705605712,7589447141954661128563644820870418669949480317037799432175874885667555267273717605519,2297877871588480788506247718059,2436534405707068896059181262000,44394753354860470548617393577527490331887385993534750361412790,27156273680172707112225,884136283803382853117512071160165843297377625348558811602353099984877364438276522341514241341,22728766788543378646412,20320372473127473837898622283403504465798973923567088662775356839715562966,294996200885657632695412183,2047261683371768061220233695491838727448031,286721506830156803395767626301587863797690676763651027714803028385334484963340140701235091946610733770239]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 98398994792201380599887222694601539211513137580233291691805746565027943352900069087015166531737875722752150344783274989335689972862197850876198807665328548952040274062568351464929705288871841662715657672745118664397560154815747159435105811553860883097726259384554190712344801606468034026820416441991451693767313648533485414732046608102475456833315742920308591565779107204585880685360903714470863432212762663677388036629027689217971191408249683571656165780495792139996804631802013195345148351713473461334897909612191044667748703519592569512840814379738155688972659608463690047757843026723647781179408979588418886936767953081913273576236405047405340440761949523367135449898682984228489129973577805854838951494589579587599628829062841911171932380830623436298190243749092369526268625855726360352394884021688241686485320700093392300011603626917336487426693766196518837946319340332799507213389604826335794228903760633156869098573638945360384196803828284163205562102593631061748832452627210316500604808589849156165643449153943504196085955075004348158201064068691465662003863655294155887198270307725561255960527251052354367263963483756256558287068610260014699599204719083952278966314651164079204582571635301479904529529569448541346843843084460371563967965033716506423780307896846160524839869413353749274459738660360103547519139303790588910373537371285858646088586837185902829427905001414001515059004451272733638860612165620414887949288073012935078334437388379116011195990030240874939083868729979319802607709222386666519538617753480415558424392492484743568664898624603214217168044744703841439072190719142205609132895656420193524580269101448245942900544171388034077473638599582349769681293482568937175557264754405771086123012885660355535900992679459822845110822513817425050931143890861717389212284253890316805643223596059227914476811824433839914547228391505210775017838292749326916208904061931263993685968442707321857129972265102044656395817541923643194177631550126290217020885084931582507556030273199622822585702742820868182016237261559950780963233287287228549533927042577995750493024010605624667894645362384215295236318708716583697369058638600048335036638568895397062349664160988954027861781131100059747248480845647785062499636953296143534803064754967103736614007169939452956168227846814850367125868789055490620204224880767907041919772208511777805745821482924564386737612155305769306746761195028451984503986490222378411064328463327417351728412304527001327297027997641436260879544608046859080173313711682088415771994306318617555640989946404355751215689131581916803871571072244525773131090087569515338166137043648663458521688703726201775725931492807385825737549307102546401307031354770623851807585798976522155181298095313124678140298857750631180763567264555640742537548254111839811443395424171236791407978821935226777059819705168421408496553771580194426501755103961846747526803890002801930007401303973)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [696982703574168036743981461126198185715308,994136226768286123997714591072641479567864660425656639819731192357447577533585001968262342435,2198842661361938574202359801796,20771544752475597644929734483830725,1631228176054047690701024859941533782909109497470644376885524850436092,509318678700679235174167966787843881379372166786466396371863082783517548801394819452297701375]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 29278279347489695115957521117064469169599266085613052536262679891869089447195754404553153196371207411213297648160499244553462994014352108513815417901275161262322276253263313722764170977084750401024578316786757355838809151514882720494466465684477879141764541432265424914372252579860457751238923334694379392941481998883501264217875440438281607664456637842010627548462273091135461037873754163294319408629862914597703779307251604055868220154903339436004579448800818984513225485492498941853701181925463705720219765788507216447638946349139318946629082282657918615085350314285083216313031641832608381742944597902093615539968946779550260184568064967981333579616336671858560735310633469688511958426152451704617130762850333586578278702179207137794764411194132700326854680554796776363683286067962270156609625912006588465816955339242585507986753854252630742779931895231442466484108626050076219488091832121517055353389077260374030987702359204421552261350363869550214728730902217593270345447669199929582355042330086133264803620891818063660245700364971312396574093476864735970444928979764617440150447410872714860891260110206837327976818218962350297119756187376458580317637060059329426087243066679729587171243507879018955677494715010204182742540963818501301743147644435949046875563310837012210612010648201217899115118863006387286430994098536982696263466816272873426137278607887255620671952991961202079907413749697950210508565803804731178044037778725662291840942136127073357713667855334052565400951628279949149135239730018928895744347522040311159682084708746377049286935679132375809776640377438889834178565908302276257083266962364044948199827132953858083411680420284551005019566887483843400540700028015821060792706132150984024168228235674055743321077797309920279122249231027487509400959471735530272312968662025804822518015283268697538494996607803164194730925353074222128477171641751620691789340597858971442927564426860027354981089036614781304137072130610180901604900726593459497317472183617660510073990617678581778156063682452593456310888478319071097300035800328381769806059772573614994070124815601528674027372640692538554282294808428486612546368968353320009784027580866124518943323325642681963713338982805015946862328703499262366763292479300644386560125907881267402554029493039895412939145094137089940524670282918980896341036614840949586474388280915043741976096869634530698661919932916552713399097544225179492701921195093414287459608965960660879528514690829030405987656492352223431554462133819921750952571112734814305543777946947267210301924577724480203590612660618970596176453490035543048121301916553321284202241920043648207589492677458533886390660318705796482115827334061717861362952365380122471994942842088322636296507849199705022830524219992422964112652782270875183683683621153276654458569167800971600742674612716)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [20771604043019327310904456864000147,6277832150430876276745770123600961868708724483912465279135,1294228842714664693267687171353788399488645192188887220871729722321392,3367308141019678125708656175601,1637960539005436906785775941073892401499824175852992748270377698208606217193023990,166465043439568008925462753660652175882490565735819893927846069566959031314939,401540075190724842124795076149786788028237175203948679047354018303]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 339571668067592858986893836096148013575735064176106230568373868703052245921878980228344789737337164975677482228960431138026417723075439770482012033119782383289981270643314462288061053967501170057572974961214700991681166490922472527253466625529665480310671428994556119556849391035050375112844243612765993763951890249899046859052739385253704936255362579214763023124691235516991289595588619011310525255196126018234490493299262616310823785901202251976301222304018750407586896902098575671453803662279086964755547234756783231788116605289198348888464376042604940753932822071154537411708212319555648567020303469132351197837779659408939433976868238460085179127598811303074621062756788251723679906675342716195562198416783663102771244592207342562023152189667067266807151546749424184519061801672543900104441032362019239528417239173658371992726174447560573073626332213639357843260973511221247725166861227619048217499655059911557195886975628783675934936209068588841934980464439255979696142278965547631392673369988622129837341030056661570750573597718379167149299451299370570142724374514389991615664377831219332205681941757699704726202662286337225015712787148501254529585608773933055621210333397515887021328349152996193756675744445848388240896323504171441952628891667003552093199172896807232281696449178323465970159534475656871349419096246914209556028462872767246805421397359297108009801528555655037110101285510030613587221245112369101997040354085390938115225065174745708159830962880671322716030276936297696626816566898698796025714053828420843091037648007739673293428600010095552502528961965628593535662319515790544801167488389545181799399467218776528391232929416225364354987863479379384258711259196366380712862596051797397241578233076420486770162269289856948274410928204084567519084400532281171908669382490863188249855303380305824957587946071310004013142107871967658749606789854224098039586674338189152316988957285668819380793408029183114356170963631246412393755717032659002109817762847403582802962278211648119711967953948088021570619909019532649641343908144523703578107238338141197904608132648729401747548304931555126242522344310408036741228424247739610360592023391444302454258740147080305709614076507387839906465492300891061549197085754699850522315436029414821157100247340505302327684896037315338285127350309090385025470554813956825258359097983247418617436835611935906719176528517129035302965601357218905349008230917130641086953174053969797612850955114748993253854343649209836928811257705617618011637761395570861245539302649561661813979261284080053044311716767305635010649357643523528663512556200736063914709115678964728686899208402755633644854742429747494084962155430272780664632994927162195983957596945265683245639905366138101176204193281146439526647674422274321730334299810965125018846583727973612663302863687867408597487709)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [151402691433983123670447176846127154062259906939741778756430359505]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 466 s45 27136 (Replay.Compact.unpack 466 27136 65837370882852254327039540444450953499697115744618578325025236901377129457282431931073505382115081997264583537273244067709236372753325666494521234996446049131471681786473411843711569295480969969537797462008964012555454473625751001040134540702011143422308139391798539462438476717431191399326746496293949967799601233519409139712370178010680997044441082419528495576653887520592240111715156426271216459202111114982582495059668764900458506240366209534196099343312752200484179020880847935338667378795396459804400071506798544145594798721381624179533752237563606536722550886391474557366992173627506523886577594911873919507529814289815196386756590497688015569538575510564017546999996066273065897714838975075464609015558685464943077084618940764055334861693043047719654832141624844841558695419164422170887028942182049683047305403934152916664997670431429420317719708146233889247606451489964428673546212739964030391942129092701180396870753225904254915835887059683482954956768763537288866927122696724393816626416273422141621257393753725418644405913098901713443124566052557424274552687532616163052278641974452604794955681894572830511511485677587437908844104355859835034692463035262616128525425172777463366534115280917924999446289351694960407752915420805829660376041990626867256490818674538506569211997304347506166701383710792146805883538778283651549595168607542504512556242788385708110821813221871815073143351336863651393353450954511114220577166088171002883029355806732175389598076416807339551882629076095488185852461073114831890450618156423611314268705940562617481923545193185351315810463267362490402320021489370574063631458337756819922085609114005707522126815350342873249063129750794456535116206378016145896668586442982275207930381711988388443642573141671339162177016260408439467482281727331593740510953521398144583430870345030203275428967634685580812438746935959241606088138432964458194984415903055288575867276394034434870193703247682494741469603351741434814797765535565197289813030326321649566107560626551015053520561361183226279324202278290222542956940820367507503169433925582577491230194274343411209264906475695722906125390343495358381335033370957912524358125629472524227693460316142263810281671407304221878464633624664109518810015242823832394527304174016307093051666268144522663268626283534801206114045642330414648411832178294397049711715330234804579788857855619737805153084753740216657393622591280297444102967690000342811097187854001911522770922322189045674985322186727242406537463831029153168326549642254733057626829538567544456598070896707776474801369077657634704262739526852)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 4954480241676878470879547408 := by
  have h := step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))) 27601
  rw [show get s46 27601 = 4954480241676878470879547408 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 39 = false := by
    have eq : assign z 39 = true ↔ Seen z 38 0 := cell (x:=38) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 7 = true := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 8 = true := by
    have eq : assign z 8 = true ↔ Seen z 7 0 := cell (x:=7) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 40 = true := by
    have eq : assign z 40 = true ↔ Seen z 39 0 := cell (x:=39) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have bit14 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h14.mpr trivial)
  have bit15 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h15.mp (eq.mp u))
  have choices : ∀ i : Nat, (4954480241676878470879547408 : Nat).testBit i → i=4 ∨ i=12 ∨ i=15 ∨ i=17 ∨ i=18 ∨ i=27 ∨ i=29 ∨ i=31 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=58 ∨ i=60 ∨ i=78 ∨ i=81 ∨ i=92 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (4954480241676878470879547408 : Nat) < 2^k := lt_of_lt_of_le (show (4954480241676878470879547408 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (4954480241676878470879547408 : Nat).testBit i.val → i.val=4 ∨ i.val=12 ∨ i.val=15 ∨ i.val=17 ∨ i.val=18 ∨ i.val=27 ∨ i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=58 ∨ i.val=60 ∨ i.val=78 ∨ i.val=81 ∨ i.val=92 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
