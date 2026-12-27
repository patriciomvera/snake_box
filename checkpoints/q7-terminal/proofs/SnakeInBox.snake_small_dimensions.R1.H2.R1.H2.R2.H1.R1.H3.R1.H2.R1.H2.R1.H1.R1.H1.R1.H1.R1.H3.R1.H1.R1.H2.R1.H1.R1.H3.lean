import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,151742536912904,310099059052553,327691245096970,362875617185803,433244361363468,327692318838797,362876690927630,433245435105295,362878838411280,433247582588945,433251877556242,332092513292307,340888606314516,393665164447765,464033908625430,340889143185431,393665701318680,464034445496345,464035519238170,2911758290802637288882579902491,46981746716,49129230365,62014132254,49129426975,62014328864,62014591009,278079800105610851337310242,406864673280035,406866820894756,512419937161253,406864672362534,512422084644903,389274098044968,389274097127465,525614076891178,420060423622699,384874976874540,525613539889197,420060422705198,525617834987567,525613538971696,138553229807665,406868431835186,420063108370483,406868430917684,543208410681397,420062571368502,402469310664759,3268289863133344099724308058168,55572860985,58794086458,63089053755,58794151996,63089119293,63089512510,282920816622902522117689407,178141555494976,239715280654401,239714206650434,486040249208899,521224621297732,486039175204933,521223547293766,450852653797447,521227842523208,486039173369929,521223545458762,178142092431435,208928955142220,208928418009165,459651433074766,490438295785551,525622667874384,459651431239761,490437758652498,525622130741331,455251237245012,525626425970773,490437756817494,525622128906327,208931637792856,490441517404249,486042933760090,552014168559707,486042931925084,244119770468445,512434434576478,525629111111775,543221297156192,512434433658977,525628574109794,508035313406051,525628573192292,543220759236709,525630184984678,521231601340519,521231599505512,525629647851625,525629646016618,516831405510763,31947657324,33021399149,31409672302,31408623727,33021464688,31947067505,31946543218,31945494643,33020809332,33020285045,33019236470,26577834103,26576785528,22281818233,67385397370,66311000187,66310475900,66309427325,67384742014,67384217727,67383169152,60941766785,60940718210,56645750915,302267762492004626020765828,274910391472261,266113224183942,266113223659655,266113222611080,274909317206153,274909316681866,274909315633291,257312835670156,257312834621581,257308539654286,279308438048911,266113761120400,266113760596113,266113759547538,279307900129427,261711419117716,560817778692245,547623101763734,547623101239447,547623100190872,560817241297049,560817240772762,560817239724187,543220759761052,543216463745181,279309511921822,274910928015519,274910927491232,560818852565153,556420268658850,556420268134563,556420267085988,560818315169957,560818314645670,560818313597095,552017925607592,3723878398533908750322635641002,398064284766384,398065358508214,19797929666750622442888318721102010,2505885651654878375035205488828,468440545136834,30506893365331175986269552153202886,2416735833167861125340178550984,454574999821002989960433866,468433028944080,3723878398533656513547049144529,3763492480381300689685440237778,36011917996005155180758,28883389355891336869634975299932375,345287726633181,111413072094,102286266591,36750057930947762262243,113023029476,102285611237,468434102685932,111950074093,102285480174,109798592751,111412809968,236619865813851644096680911161841193204,308312981921943310526550261,228510151053491476870238456,295005647095979992025796870,1938453072505124126963317885607733932200204,250568889313218673551303019961871634704,3723878398533872666546276143418,3723878398533872686337485443387,249909873983393047769216939650610630973,2416739461273719718727813075262,101210689866,16771488995229394045218368164736512012200972626,2828570663971066197,112486027617,101211738466,3733781915305948501027127824739,91354959443790588062777250682542507287217298018670,3477198968457204079,20284875877634163164006128634532213,3763492480381300689685441286518,110875087224,94768959865,3723986006510153318635075801467,26947289302976203109586958362213272832998341555502992738890216646164156871,295010370093037186571702728,30506011840789485334709264214954442,30506972598331164416485742591906255,3909597323735077328,3723985993964926163634930586066,3050483746679072898637832458707,3909592900726428121,111412285914,3773395996563080669823899800027,696981372966780231897218115857675073884636,696982703574168056091517481936670884893152,159525534553754731898718516881628860899,1911606726309908463647973577189,17850630093282789320695314797597173,9991899108699241870995848684698051231823696383]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 57282692247749825016625824046778168785942601493958353864350210871548563976794150112034547300303897427391624268525751966481963069356783165036888877967404885249888087852854959532996334753545821236525044758281975134806489136197274802055858071700781409883632094253839586821077277567972997831919763510865040262299686391128739856491127057388417151627799771257889282957503937761011473566202479099210540664497632239144339237635149261979497160136501532189519452646529577207630244313089775889381722745002830007983903373803690088082620011655918170494635786018969748782461542850303272356128229560057187040057300661422288552835691041334378267001841991853365905074411697480705110094102880709874917770262848734789031125719995098008055824804812056560233946595435317357313236236720328570074633720210386646209578631357438026738528076166164170084428804070731043027981822651970685662716960715005840303941951501916995221937962736414291512143645423255767625378323522568035751126832073994735974090061619587298898241771173699941529038058844212862391099695061368201614981473131033796402951048937760136093351728345123780434287389217136776249191460332996133027391937767306198428414526531600293907779100297334230453263374955403558875961420309317169262569744399595696606131238885512325490402932058226294043119323579809041566197793460962726545744877508335952084468092107781066501660767332891064813025369842810921036091023453197284512823338851386400269502850696470901070056077164651340562573111298077183829409266915031683354893567108454281610281558962871390122026294762681682493593474120470188817968855330650236950758512276939412758163815374998047076438811596647806763752647715003073379224066530108656710907632258041361391351073562728471886356778072347069804395166433432438741843901323560306343546906365949633206880626937318992605437363886665658675756921350317985414193146698043821358585160777972104022178531620609199525811752253561293989305885581312223213879711159231683518866099942111407135756923803210297182792369321955536104518568883951645761505602510323276434384459947596327281365003242771062349745705295379890129933024342771436584781411852236062110653114578624919035407939394626233482081953677216015680576278802440301870180125118637134611863311440979774899269184360816750064806126423166966785239088546652689699321574597896160033828652518044571143964751591705497015473243904761929140716173374642978181833721386662891849458236244386402452255516335947974345686665115751726228185169999135536208977559435826851414652718204984136911217537101095184532536619065893646639939223381784814120501281087029659131505874562820205295282382695067435000185433165981270498296231457830377511063111800122710228348597480989608941832004898940438192293064915232952457198002292885553391924131704848683508880605300040512182729106306684233184155998972015177638708886114880222380152445116681498713101202892641481348404303761725086120685866000682434511808021968594010206406266537537512859418474766513906434219898933552792812650316112866429834924157432105536603210674621442970515648772340366129743676731734948329736241962226831732490647206335501706088847769824122051598461005031990255021746795477683669547585191624613101020827683119219396165578450387351827784438752095224887807884281140767758823647425740629193714101324368021857943356342058832985094267792861514761601698586983662495125250893072808290996472606250891228111559408297730483973386250386281495713076522412001519329466930979444807821323207911826026850549824475948354776798800451965524190790740707603508934381025420720905766390925737506139971703956711647895925475455594388100087287617967333689313662034441053645216118050519477960299392839435960502444502523307221743322468389699331936642261949412869668866)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [10705577402895226992347561985749063910454366861,2416716486811801264502432109202,4110115687248704104596461589139,2228558062140731386156382589589,309521907741522755330183830,309521907741452369405121175,3763492480381354750475570647704,2972668251002507930,2468265072335000220,2466271569364440307728103641758,114097164959,2828570663970149024,2416686261009979831326678323883,2416686261009979831332317598401,2179001770663443881926211048131,295012731510465797989470916,2179001770368223919152820294342,3289464025237606212961319941912220685028981125119281776175249835496190,3603145811899355903,4107722697297138432,42188273048931796460717436612656698773150108845288326694396410921199211281,92450862637106878052407414097092766466642786456395,295011107962800129048351566,567352831906642,39195906902,319162319768746440194659159,319167042423459685991584600,24795162540335207420761,29517817253581004346202,29517817271173190390619,29517817271175069602652,30107896891158669955933,30108185121534821667678,30108185147923100734303,3711348761659151201,3711348765417247587,336089347386791491111818084,336094070185633119124132709,31584104822205959607142,31584104822205691007847,340930363831959589640278888,32173968282603196322665,32174472690159508329322,353014013965727887467352939,353021097515452191935173484,26566410312165588341613,33650104160455031427950,33649960036470056162159,33650104151658132018032,43388579648772437709682,4143711926126646132,4215751927441757046,4215778315720823672,4215778316257694586,120960507810683,411265941476220,398071264023421,411266478347134,402469310534527,411265403556736,27452034198080779260801,391706724319651455163306882,33650680691584670012291,33650536567599693697924,33650680691583862576005,48110946184425621394311,3855534333513405321,4143764709665117067,4143782303461774221,48701314078768254817167,4215848693592888209,191337842971538,200133935993747,472847183614868,481643276637077,468448598135702,481643813507991,472846644646808,481642737669017,226526510551962,235322603574171,508035851195292,516831944217501,516832481088414,4215875087778288544,20771713134087215073809799312282531,4486062474086585252,30992789678531565876379095108883365,109264081830,38223563444901229499304,8600633093964356975628342196835242,3763488852275532137509664199595,2069153403604909313644324564816465576989612,295012731618618168333964205,2416739460830457272853517996975,20284846161028590099909277398274997,2416732202847744546635873948599,899405343495096,27747505070471363116819277444060090,19797870205724148533510801257305023,111411237824,102284432321,104429884355,609134273762245,101557443197612856434627526,12488896484581893238355989401732141638922408903,162183666115897749538676589819950207952,2179000561737624267297036571602,4060585995976298829747195679699,19798018802064361204413032713819094,11151712096894279737106813166867458809428480995,15543159546112539667629727735554612731007812195681454743512827170469425056178021929983]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1346930013963987668402890426264228412471464902705430215402296662170477404240307867576901382460737317142330849738440037798173093418640555927492861455931163503533379275348748215030307653964218394837514168760382665198815280316215536658613948084706688964768646216396458523826252207509566154635804866657789080953952540464403721441434775052210692677457196049273756866774255528773375932477835753347978163374453930977448133219053408907662390209212210501034714689063646678624920306449542310379293875641963341145082282842015891528841956822686867918162702890930732278532344421444771576308442000424100481091859215254178891585994709785779619405542747935497796612366363007704736924905509084474601239261907227856995140665911387265340484395982390818050838634117561472597230736281229885412677942846700116279776423771252396411624631499717569807427656926837873992226145904965921229164243021805794778652516698470734288900751598935406853176634968420112266415351257169741334124299790565593408790946629134546768971822434118663622545159331334686835961209212071341565899768884835353195845751076380463909252340694970042559404234485503554278759495030666465503422789697642026983307331422985996882728139914531117237195491857783093718122180979107889771539222666001910085927543315449322476618610014129930769740375019408059525643601492202562896676419455450181728169755187469732115479932339338663077928013894834601903482048748302735667366454031031637496021652364188967952680687127665316737232425242953555043110907995845387681231402847396676582872080130135015830784369454123134580911382797525957444932457528689014018852918937625299568912065239854594901885478248874835024805865708181147125549689541897957105677849239397847903422707213132013756510988882819363756876596234689249335519188314701142585032182502509231486269626781309183471658996726992330029116714331392692589804687300283386623273595768649726044910964335385384739740503162293521239554237459563223113116972051717009718519311846175093101143989475260591837502370208960186866335045416391479785826338033300536971684609135325352044277049760063523900042054324203980282421261667526226613896656011625528309002443678312914725049388524794551805603988462386660971425558625824897732191129039378152504271319024318593209001326489416385541202410296364788473802317162537784191437626290736380579200610833049868567097918534594326797451015872892430179845022795723660385279076717203399799988240480502915284085196557551788395570354475257723860280471399385774775696291606942120122830580105082010879760093935274042728747913946472803093883698569645682705632242893175554366590910968537453254210545316395804337462776444017908505528647141532850555545593485502679980223091098231051953649524887248125862985954266612186820831129790529472807900589840565390378942838921614297396134613372969743539610104566237927962509551421947562347283206667955170357411339248265435634356276558258244562947757543745722530745741312200155149544309951244149423349529324700430391090130896872765631299498949485483174373095751851500652266528523350809918869049728260640636222213287308159987098425744593899319451216415177055668996802199162973748649469751015436812375082063523298421436515272420574986220906014986242961573550852)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [220752967127331576419980586725523113381175275763633896757274935237948417315841,123318403422882315544695813,37635699906033354150919,20203696715578226576055978371224601,1137511580746470614783996993217666788812770241674646557,32027385062549857801247,2416692306082340262381890442272,2466271571725911845520245134369,26947383682535592824680712201153569827246534745917430279729369817807393919,11419370059213399971428561235814539223342290054,4139811735620833014505708590219,4169522296563682141103287571596,301058098604371898172445837,233964330687431858985564340729951556753,1916635794394976446887844935023269713548436,28558900489821458297997672529564825,301058541002038669656855826,64283775097551189158428944815660226005085490065765390621873434,28558900489821458297997672529564956,3763492480381030438512956445982,459410703171527897864082720,3763492480381300654490598872353,2069121502376488532259658396730630276781346,1125515574950397651098009421534073988658370132133549474,3169357424292756897252252849571,8631972789051608322764595488724853165201670619470664570278,152215024104507052174380854883442562478,10385851615283155049269660640613812,393640733709750,249912470448704741061580530212209956280,1181601951116881242089172329829217628231102,1808427304730393481261223066905119307103977582278739958464989336187685768832554472,28272990844371381355062092701592353040045520093545589626410991813855614463]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 22416773377019896954799727899627393685116846191839281581988953491658140599479180133861167600858014893314842052097508920830269619121683360071878711244538750806798393391981412966051472825573305976490669011385106432483717336688752890402442961355016192446835567384910890973246755865455497719351457188075946247446487365489580289522842143218955072710402158327973528222319481484953231726379311991273417203407823839041457883089159552406263314250132178560424831883007318805601658547861628283874933188444108393354768668584675875686834244411037195052955990791104740073072546146272728061733753833867614877683300194405246046793731238838527454034485482298318418710340287764685102722207708132603066607487189231757675395001154622318120846669648904935397314080648438087200667114870880022090451801987750691884022180184066426480194500189106735497452441392931561187239713058347850933863177797711027922652983416129155605765466250672142044100526339233885089866792601755313474753103653557080171778423239609681693126654503353556917750575727709708614275095927376247917732339337982817106053841941786369477712461527233184833280507162688412078795952135591307072431807667784794002729887152430951366922240063040529447273326197322700804632099293043676173897220768966874624863308199052188658641468665648513766775082381817692458167055104680017029116081404857732889290996510263451450647776761737614033994804186559369622221301068545883849860590863375997809749299095136909858167129268822303480394916966759644387587690273777570852507572864986517806606932477772263163211199687612491472821306857573231395084514311277131923487110871910721111471889979275064289394737432905741089593273451561518810282296980546118561495860455460325895330860163385337903807496396343669487833144671425260897004757065024860593882687329504506479666486463801615599683347861362674995363616682576137267314528678851910633989359594910757273442255903938948582982927315612097677344622518815016585756345725293883772164146505856561581005451841326283570492570797362319505418948718860546159266495853912133250527011033649984714777817970508682224661213231714121652790209812066075398675152809813165799959185581331864532325193096081706468493599751172547649204295457333419999629370371698835883266740110526352512382280361091585235325902233518759405758130468421806076715835368430382179185613503404821938150893419908054214554257430495002160087532102625837606552161652041884503914941733713336456643936737500536139752343387330882837263817465100481992352859339175555898487493906647665711450650455380251718567994804338548795373360690122973780785218503314911277667724601986351673980049834322033041708926983580205503038189070250043997445744592962473530441594715274245320076954992855934319134565556429985933806720691256260985704033243377438448677175500452215774228511235721241102628080897796782354256798695297893004887407481023365080128144549626800)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416744296976998177242364417563,30506893365320402961618717065877037,547623098324549,3981650504696469226,275160580959274943604685319674409391852,295005647258146966304593720,2476113429001218344078231377722,251482546378110312668206907,2535609513437948295185249834812,272039746142385536235870015,113023686464,468448596137793,2416716486811801317281138251588,2416686261453242209024809801541,2386998669362771676685198956359,94766929736,696982703574227489305465317472948042209100,1388496958548881500465190639003944322733909,401545901518262477168129761365563530943477087074086576021234587528,2069121502376488532262019579972065099388810,13737890662200313272906749523541115590641063820,3723878398533872666537954482061,2047343430893508856516154993875841633621902,4219006047621419924979259283343,3405101791461775248,309522645683396082896181137,297427631472515647007332243,4233764126655846292,4630230433353635733,297428516934245611226208150,295010370129103360006690712,26947383682533985886636455770914547901576861583932530362757190040666314654,309521907705489559727773600,110339332001,20690533973234595540424794495195042,4110115682525797128192438310819,2535609509748563508814213519268,890609250473894,114634299303,309522350427347328759076776,20284846161032871924516318848423849,115168024490,101209380779,114632464300,309517775202462680950511533,2535609512109710710468713060271,37783526058004213340081,114095855538,85080409416844732296273599627350251446,26947383682533382990630712243274038824566936434479598257801124483097499581,1808427303846592471766461421771742201034725111296048627708707884590492600425322494,112486946815]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 417787944694000222201430477796782878447430609115092505858143964359310167227004408765697109489001995166073653815121904965063284766802113088324093604588775038404970354726121003093593970740160442282892903605601467872147715756226992342660608592889743043227894710965131916418823363183395783661911488838262301739764504283678790485613723769648717979083641262199704638747433353413545134082360291234054470810666648470820475761718383835253589610191406365327613161737234915798570646511146806996267335167217260818702599108418564779275762027151111757961632105040258890983270410066291327777705373774377037929647331407309475167991222550373482132174993259428667394302992181685172245763717039307021648918492932636853486682938810550045271578835666839157850315289437774967055139579916239043781957196396693160887510919395546601481174045647339812885332323990565382456183430823534243525987209866083074543175340704304498128231116876391508819089510553686382146070854478145046100640304419687855355818849580247645554880325559052465493557607296684253115607925484132206678688601750713412943639665650769922062065698151195561062766140985364303550525680657286818399964819594769038774172669087034417170166839518000962092614259386194008196222624347608939538326910996361317691478530327100675175569925749931954910464047506700925298397043122043723867064323599433475128320047461490780514824316003874998543948626120203504905030464270820760663970009838221644143147331932567679180008649346299912090592354340502296186434956943301058536982822034225509968008206271663276241244905239316947689593678076947171944810910381447096107395654420269692625051226030535206677539042692610881926007760966417825018638849891669126967096575646327438818044085674871387408455807622607327914847516562049218687395184724269801823251439677495595203900125183820066989659761897273511524034613201288119533067504296275471759484412663180578970232882149729936889400890561691764789606268922460200460389412254606033243683378432171190260127844374418804295800274578495540334360595416651260715403784705793297068652323678758232062601548425347187485170520788817178558656178523226094744368530399102123341292184882272648614838463174429520450472887859527987069972766608689807313845356528316382229212488525023850121751245133008075457141072003826816773079801593003657589247178589008273051949560652626757155917005678757085668935319069329615378141075272938595491592720590807918440350048172752728356169599684413944522794184894074588761972134738507429512285993149392158336750781239732358795555860236071808269597170116993014953732260267683647305990231559707126991727299140210131151449206315176991245861406469762412252095960501433930510393458625681764051741067744048023172596937678042242180832690822298577538699773206183345687278376106030913359938591726106047025921480785516360091244184633673193761403343770862885570307428069267796258690744757885689373597873305993142791502416173886677447177535336770971666045469662629760091195241002295240861286841743676312823446672751198277)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4149729772638447439435330885632,3733781919438559667069225146369,169494257635361510844028435956245076033,170161711675713076072135289223885756488,2069153403604909313643881680776333404280905,33588908374265346747397268000872524,170160981320800461591939052975033718873,231612120033319746233800554604677001557749420065652769939125489789960704301153,26612432974071876165585884099516520,20771693319789193640304440762833004,680641837260686655609687063741226869495984,113021458616,102284040377,309522350427347328489658560,3783299521305122741461758974145,2047375331797450693488095628601432407677196,2416724951801295813707712207119,111949289744,3289510102779954550780853679770477497528074344274836332790564644264295,696978713942792046971073328147257774086504,275167477691614204853775309866681637232,1808408306706951948247866770375179836945300945191668750874595795149528874439219589,66718490429193151650103380524054767111143811510290446774996112690422192740888253870101662256908016127]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 524558191827263881913057353879424777097489802857892139476362531056789799416026108221203908965347460926646385750436522018591394103795189982360459254353928444532982443809459306753434242000047217352112701896638156458523649449989493658140283242249198720752678043993247000195102625929143986120117937747089155448846983203530197240354329444500867681307391478878686076808957663867267688315087465588143094646034561432780524686422663631745510197927472885622489387051751129441112077911552726622401517426068067312850649904411509254480795907696983551461464062144156817212881709929497453513101735682040987354866625490270015397059395896406309895708006906752260310695540995104809785269495550689114576029425893326609343098532653080581714535742126165620801248900889024381562520965082781359558053361771435281602353081678450522105107066892839789020453249678366740932149605156983861196207183214265198341810426359239162262368213808642933939411767557345459288626367037322397348725773463682762488041047494005789124829556365539947363329297662153820971167488578869432705051393193436852451877488619520206760947715086355558180729065250889592081872507112225743216179067171865037204251912379072179931648024618070091532022382417832465830488598386865594684616926729878617039503448870337618729936720653404928334802810931211446544867096174949619369258352705604272301192069644369641452781046128180380655434115567642106973203623964270838774198353088097664052714611404635888945486284914273281951934225425103958331875721099675633755232318815400764578096804096437919545311408455708968461652771874465522656005923612711198219920093536216798016658628635677960255935589591236788092731179794314423667624137821503679267296565060751372520249137381955233638146780506469125908885336166861131370692445698148145161307190405561711882533284006679801473871468981417088876437559285871913791644329270178246453863844911531384515872589398719790061891716254853139659641869300247096892169911477284604020365098390407063539544661561842465698633230078685264904815772938026349583088490854734868404979350962809086822420621237925511296636728239527424043252445712543291097665039358274846495538975812735953788736417460052227949187458097870938259287769277327194921974652959696244834859955390018699233108208749624292255068352931007823157148999773636265093232169506068963758688646573673202620793423529223314913051166637867368338428690145148927414438834806182177807762199124847425183340531087652240240886998939760244413852255538931948646911801346202871812387380914915078452086440519930842735622945857300402901861714821946997867115863350323396526478564620381012160409210680882032743690677167891643661036219385734653866387830011393753397793154794749508493979909848905706446683626039094870296302176452542316965690579607374780281283075260883650958810243507803295845252639227651721645125041649801078436771218635489325)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2900663432448318054,233964330687431858985564340726730332818,401545901248459449604304061630227395857672932483390835514239687377,20203716526246518405137327590251229,298635670749404501880969951,206901280834733197167638618575764387737018830343987253731716920092676738575858531975109402,20771653708129330552812377542400795,268413411711560619584592678,1916613864160979947011366254238125171448619,302259202013680962824379182,1694935292598112108261979145450306992089326685389394877587885239921799343389074281541621324663,308312096280054001072413564,93181613401333134115239829275640202555552254434177,147559967137095173201442305608042388355,5983515176145553587961698303743831407216922363413180423053,1911588588438081488895001271183,1808415543712637166377908604767208368475995726481940712529450678805239603118283668,206901766672406732085883426528577907899169070619977565314754552090207389884935482435509194,2139403405146746744934171712460,66718757460173174557057299418468711321083550897062337593070301343760351753619326852098773075062496223,931802719288148266759576458855661536569327016668129504663792656190334835795209563746806310323416029797375]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 879412076890816450786103723921190219968575339348202959377811160050744685632677556402402829896283885059442116458178038426990094807180401819417225290393625017537833119613503061569460281489457686647539631844160933699952294773213358265760022257793097984680094503904608077289776405889483046792130983057427917056457852688568084562921421383584505386607917697752775820082174887215757767368265599522002309027146694005870371170567375394510014397884909968258671510168231696325128907240594735116299835092142200810533817063543128122438689538924090969007692542171050220175068792949568604052661536345960654929469483757630819829219373420350961575002111375215628128433261746398558003323733225973142454196113878600096837056966714756071931311062183152480932511556570620749181108817605517879382428877797164646118714162430909499500383782297970351054194162305151327179821974157340417937143958597769888328391566339073228653751282140983121013434442044847486423233909144061607306166176682978252411549337212184363750171834674284103710731030194451718642978528251164438797544290498850841364160907294079006581116249688419833884547487900250033244032232668598257115857652773550196372336685943125668277932365435589441374221576204895775575221974460441273090880244584392294266538264643475637486550133066934782287700061550619281820976879335845721151909332303743852285835778249751044674866260789318343243548761510419785371509277420357026465802733061991149559511418881729109500389739734940772388929042476076920979071911444210084964898478711425217913133302124534553146854801888164400430861256861441377680455778203239355803687644808307537072875690654803691248458300676207968361680620851864188814399295261174024520643602179326780338469660618857924662472659806048256155281194610581661056687979350450266921480650406789168151596968549207721289925526024893282531188194250726220350611700345906035517962489899716802282113935795040969066191305933141837566481613496096081853531909116479988342389360437771361347029065828494228843908318379609571225200619661770810489050031155460344616688571469269915811201066423646820665959543424549534875314008546400909615236604561803286642505590226750634632727055338126563392009484174247694408995816004067378998095831776236231167826377047434141459579930387699115159670804842055605841534641554958367165846024502649355745939268146531060071988050008614127256379762912480014413729135286649868202512818845088442008806239951012961071612211757035905471997379526469964284044456307976526184452276123959587271362181571879107218011276683463618868603228860338699447016581867391785617922836463730568120769828812486463888098273602990859697913830262522963772153275746032073067383259016944611353009921091519244710031632420945672914400839757353757083243852444519639846636951221197360004604721283271279513419332024503465438317974891563807616356084933158310429518691627018880043188706306593539387991794457655732931891016189872125)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [206901766672406732085883426528577343895910874797025688167183608109342708471333701234007060,36750112053307322604567,2179001774795568617424694123544,308312834257920928134241306,30506001942105612290022095569296411,3763488853161065929439659826206,127329866736474420084733464951019622452312179274439123641368402496455281698562747010718757,110876400678,82955901991,1911591006289756746950906420264,113022508073,91545836586,309522645737434884141358123,3909566521305734189,4149686241715012907255869086767,9679155041386680342756943057076984121366289458,3441099793833663539,3921946378407560121179207310388,3909566521306520629,94768897078,3333000191993846840,4558164037853518905,115169991740,91546623037,144237546115305531459219388994568199240,111948766281,101211348042,17607122367230811089945901224565850,309521021829358088429116507,2900667845796961372,2416720114327129981298092448866,111946931299,3060299007143878265344639769700,279293744178296237845060710,2505885650621626557101383457896,2505882025614262411804075498601,111947717738,116243078251,3441099793833466990,543216461880431,268413411711560621195205745,413470488450011326327757940,102283254903,696981374102783336583550101968687838141561,3367343204000553657863777164411,4053725690921360508,101210299517,696978715159825763332973810843096483241087,80426164181598482944800659010314968193,10036538682142428356381533619134124454213983371,2139419128709628192471013137550,3367337156567550485514051787920,2505885649293406934004113480849,2416720115655457686389712919701,2828601454055201950,2079929089491877701313812339872,2047364698541441415170121905175157940034722,3060334070716022501935069928614,112544993242351917377126909123236975873576147754151,278081423725371495029709994,393664624467115,3367337155829644656380692012204,833110269172743580856920751196601244327095,500952141814851964633178850178332608568504,372358007887384040822152378,61149356139072222536005628371969383614,411048357058066173695499456,2047372673909416101696358834950747172674755,370277297314254869353901166445502004183088129700049899965869858002,3477168178373074131,3477168178370845908,4630195248981482709,516220180421524912612187351,2525703573944166763373861182680,27585225974511820179247453560249561,115170385114,3981650504697388251,3723869932510838033847187840221,116241898718,4053699299419364575,3733781915305984538622387297504,10036511488801932605963576259385095294663400680,2386991418316611182935186611434,3367337155239348846021986360555,33588541916203553834712629387074799,9655298583894582734454872869575922,30505942512520507894589773817060595,658861771611115520670695318147372310732025,85078462236202976420017857306657692922,30505942512520507606339600282033403,4053730104537193728,2525703575124884535462131932418,36601799413621196594436,261159709220025824889740549,295009779743183624014011654,102285090056,3377255188124370147898277371145,696981374102595169701268721568162486295820,309521021829358072054553871,116241767696,37340551996459176795412,730408836872796285078865789583262126646692995545472294,3477198941342080295,4269795122701573417,308309292032646041167404331,393664624663852,20771713123204816301605542233120045,1393962083753946938481796895512651570552110,162183341597361016073694783592749636912,85075865770822368599975559560033869107,220752525442533550992006913880443608856411506678604422020079446961199115803973,696978714916476474264982386933970236349769,4110115690790947402684741459275,268405146561409287078223180,327668424645966,85080409288095339661941498308821917009,30507289520649676335466994892283220,4053730089504808277,10385792148216774822712206363860314,80425352865410923026498103261363051871,680625885388803456570208903583577982508384,309522350427347328490184033,1225160094902656701037130306925262658477415,295005647150023187557358952,220753519307508861961496705128084296073794021329452586870975646539062411140473,3763492480381246631094869958010,3763488851832684163550658043259,30505982130228542017157719531494782,18256308055154573659469040882064769,673538884848477163268113273809002971892617171060792712,5517630544678724921492382235320945639004166451518493040012,58492928645972421558100986090490568077,2535602259293131199588933606798,2228535087975149991943422385553,75532071616297486929004400630312786777411173078448612709244316,658861771611135318039917327314737299070369,309522350427347330101255586,3525793482629349026009961340323,116242685348,2466271568036058414288235175334,40379051142296740134158130926359129030515803940966548409818538,113020542379,162181475338343851142867970945365089723,27389149375209157440667147056333805469729091938341906090767402296716959175,20528274693979708235415436524559817,15659783230455424704019935429336529,3763492480381246611295070232020,4486009690011606499,8144330673963448923633396786896478042471905611886273114152259514480670328650131667380821805309426,1743826640946071497578971103648934762681719667943768194595921024449779453069865967002948607487]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 29620397900176813616632040357782607475254931093544461518796656348394075346389147061630077384656656178662134509689904274352166322101578932903320149089197553950637175381633154421773299460360166616519544508432061249299279494092884598963462163855776994122408032243744921171517631150878623886569383586853332313250313837151759187534933058019323251417849464085603638443858804524018192161496543111521866763322080533005858133856332723208952404043205129048081513256562801512917580777102448569841063354786592950461452186413059616589619621116478938901788979461697882285709813483254231851542735158996079802357147909381138983978362102041900672950475288817198125593377183538518672515868831432725588761719286650283546852071369239909390569574398263359506637472157098461773424057626163881493855205480629946735146346792828132981531266057970836719589364395344550139263604328186819792069279501831431120741456128712118902430436430717463102918340917713502958024652319410759884844047047164737464327747697347997993108359191778774342187841529913026986797741046252651457131728410436198693390350943003422495462589714073808344993988261790261956415666527414273711991641398426089745975094392655684951330774341904389722953990519324567410712641767982829377491426143703519509410059598156506650323380893315168919220622568205964852819379958374439883554214130884652824477075775312444090919779132697297574233054494788502159195099381732778231734340770182512627363586258576301847205628241698301686238033188438297825961531758065671752676760939745039182767688921992321408928052630913983216877153628696031297570806912930522842660173995466474255214337485863453240222501852662881104946183400589492550191048290084577207701480604878770180303645864530593241880773449002565266306533206452940398145603916545640136404571562413254796318436826995346816703288976761385437576826375109397834939656998879085296309972624300029754503243576471449609896481941524914222023991621777166928292299446807989339046370038665750769250175069418973973473891154582437783551436963192731185940034522271948648101797150511479976419121137419857956249687168535134503266624690037116370948016053060368967949138461252129689433657241814199768978518808220913635496924519481006651656368754132783643837918565224015318950046231211521372439862095707175987098438615487918026894461325642380148168060398005874293324889009488544586612889798305661048279123760235815347446724425027046231925984117905070344583023117610705800034849207907987392996073036971810420423111493397887119422899276411833709242784838044316549345359118206626225084578338641186754084046346659389640204699902101623688838871325330495490670951783932956070458269069813662945231413457325245409717532036203382300616290987125136939171382760957799268379812398173224812937204892602413985543050113206792648410971373408674138266766248930035823168290037430407831311408118221822976308604669305470152867511260408690656696391147347886239055342084196986199170871930641277792722511657529283116075125262448103962185827661764316469249298685913910632293576278531556757091662180002117928554663341696266872561805756287218414442145860751931294780537453483785492837933992867592215442457643378226008335720367466420719739012183403440670656703908460123380224195892732385323691952801011153801488588159135838371272281367981697548484585985789)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37430851992222044366192996366923597022086900300143954825110759879656464223731281863689275728135404097507552730631,528176061775805916302382170417901932781065,229719520333741153487625738,2505856629907692962595205684747,3496049064678757844438171131405,5149654997512760614201585455743982423928753953548259696143,1361294976366693219140592489274208818339355,308313424553731295431007773,2228553230422868340097043963433,696978715159706898119611463301403809291825,61149356139072222536005628371969383986,165506411576917374084186690055894605366,2505891698054791874441326796343,115168157240,3763492480381408740888366947899,2535602259293131225977212673596,2466273990020489103136084237885,1372170044585303708402339811307051012202047,15659604969511309119721916924141123,3733733552221550857218802982468,696978715159736631650144885105955707690565,121359862771928749388736033691189206479094925241667337958228400336748972887307053538090582,2783000438343953083767235944025,500954135007768895220402264462291083075162,220753519105274697523954878060173089299860523179403755921457461502697139740282,994180991202739965421645933763515829934432754773571981931473274195759481390074499307978432153,1838072792679080571425303353316559042242284566498503591531051860786652703457844916,295010370147111160102133429,37430851992222044366192996366984283188367232597530916930069487664418639236945379907241841109709660703580020612840,2505891698350282099383929151213,100364584167914002897106703180253241072,1026787492360400668346100658200340074162018058727619998563722169511459874339022264998614867704,35569466286038946717434,114094939901,4569195799831792492563542465563000555985959379391298639926697591356942887150890976191608541944983212683501326,4323598591941189401,4159633288820155353187686031130,696978715159825771800767841024046118477595,9858089164411217491131970223551321512183078687,649588160722421415963767033763022589027138886781509446,2756535063923334983,67600873842106962439953815369106470118463260237710,2505862676308218940559023153048,1667601507912658410398331359070365104475979743152346370597274625780543253163679676,5517630544680553598942186921351498706784890368539407032268,203564637007636642548915379098748553845299599514182061320795763311673896214485,2466248598445738116050577989591,4630248034129551320,3855518929074495451,1176158104351267937225403544191090550906847,3477185772706865120,11106778446367742500895771396593903706864754658,8609094984136937415366610049775691667467804651,140245480879952466342168472090707632109,4125695326173929454,3367302095947641991225313730543,2416730996874286876257057120240,4100212171067032228439365918705,75534474569311045943005545710839635770667947489785221576663033,75531605710719050693551520053895157885017813705514243602522111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 53734521608645658649030298660972939393248125679454563830082122816801008557079614733507277965687778982729753802342868034170915040206179450203120613596257986830778823988270321233573418419899910224373231588474904714277848084651656370065926302173254949286986914129151725276345966190432379613435714821654475271123627682784441836264163651855299974530594563849676553859550740193420724722042177397144301613037069215268596610229087592333208448902144364146124563320049709314048434797018975888277368537008442479922835131157060938497028330635284869989918405535920644080293263717749317390737386332144624316884160002052983422699419513436866618122876185953534362553374292496746289227848500064224429896162166591721865702038058346899715779233552442982480997683599342058023375233204817149850029027086190648268321705849224056846840503142211189431620221275278629847783017139688086415545758258413810370698163550069814979953275043742165534272752178427456717061497040287486510981418598904537022644519509228215896704763056934765108586451649106929295483725833122668509942438579310375915810455981177099226056860744197954475136716874394709867754013952423495442612467800326269592235506891596856129175722130958310199443248944337842051188796352580690054648433128788621615866714606834666747718402953137748579046849363447580054545630186650451022305218192619999353657622148489755489557291924658371082758132476496335855384344492973902729193634873853776792558835447560822793303851119678456721552919695157552631107495647777218824449320795327332033101998333530116199023137274065996030190893713349906268034462414898293022816399138742658794870539500747501209618404797750748538860229648102727467576636464439993056278020259639271009317788294201908705268598764604840257639926585805580494909993493383074393518132106024657902488882743997938743713149148655580814578378875775999521534804283338591541057345005491475457687247126890813663428255009226793881520291481900667446324982264610575539061416819155939609549332067592250039040893518926879966371136801748170756225347199594045960402133781643364947748890546475566096258963005801160069305666300970600258387433699304903073382437056761259867027782497793135004349944049830820374612135988176835501961680309217411689208987315303020038530226197329865050970152522662689035580965516740425226475793525257952117342919765591044671112432448478454102525812246182079549602221762428762262068068749522816633448929486974664351077090235409933944751250779167436302141006144673579102385440362519905072038962020304729171215468671324433565136497403857968965683896552701770659315565969534488730378943991168263979655486199476609655828984122221267605846598863272240490255719684774562620192529422236790568413959386785238350070656206281673004694753302416002820178079852957599096622486502836583955437078555153850181155071963306920736452135185629670617448151327786751705348055527190181443495571106200281277495668436585996541216705320280483140907475639197023315443337543693278849159976467631340920300)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5517630547238583139031002970725250388807165928548095107082,3723878398533872664338930376799,4017683700299800673,2139420337929748923379275767908,3260977809439727717,658865094681134689895133317838673648689256,455778612383807453159628905,54446333413431761883213225249211362285565753565295,2139420337929586730020476231792,309521760131561166825890044,1911591006289756746950906519805,20528264790463526527589667650871551,115708174592,170161387157154585189711884206973067521,2476164204180790063686679863554,2278068411781136887206225060101,1355828523638107132124878572594401634296073,2060181287704392399250813886732,220752525253787594641852031516904433149345638097811581586607876639622827385190,3763492480381354750471275684199,2535573240645719407059767665000,90989360912665683450164614080428293986180152631682,409780054101377398873062101692498722941035788912999527200149873032,229723652836803212342010249,2228553230421985696149980946830,696981374102783336584288512231770889920912,2228553230421949647557453881746,2416730996874286759706408624531,555523414717410855222966482492550427564220579749718542409879389378955487440695504107836856601038945559035,149555675657211356204858676689706525183]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 215406756402943418233821605378911645023521660645623974221593300019708827210256955656400082687649222886790976583840394895354706533752544810254234809185433687839900862334518179826885896615150528620335018017856467935136152864252259472985770098974507846055695620859189347183417982295372232045396089937342645983921743957094083053612340990056030503452753377861105983717027857642846426911281366307167316648743586385743233461748890834144987061270630028698364245814177540057243315036102914710880612211134485928348056397163609475368030581907360534433923469867841001745539126046209244377971136067550001804970429510667966089912950735351379871875162269792622466183562103781189501684917763421801642202879942021832334143622455102489350063042689561236941326688394806274094013014103995117612736432544609811285891604400494758520910725124225684836867075421092207319754424930272674885670582280258453920149936078925167659628444564468685913760150255898356776793202667867694882843955456016383981976281498768438167685663821583084483309563933756146270499201910146997887565909883441817679932882556816353760826715603718801030467477967138256946540974863984340217416360962667608139223517304287161908189273556276894641571842697700815266582850475593534236784057457071845716674574755239121836976517610813171356147294265191634952966200679027364329134915206739468766033824118686762547016850571129059122742638375456166423190118091857571863025519479248481547325715370318885872920757428863777649542617673026484707555251272776338757108305614848687070367637276190317858805268671693493930621049861598139595223782360043336498725334060511340436387976512950216137583132646215925033614368859341845474888799794480396862348368367946126610819356072659691885775250992323708715160515536168224686294849207223197710723934016440809489718749604152518147958541237832553818365393548171907997301176333968145363751418590172124609504831294135861934286029414096278785524960669420398207511991910582673809261799927167202297711046280810344977559727864256937427104213552456876053832889698247878926254378784110549023582475867174512575494938198011269783435583164116720744154655647510221157094264843145701044695846459054701726705785112580487174280976873132338105375533581458056121395307226926648044047361117283646137085119690835652354936340090255536133353730508875632471660144558362191424389545114170916799303162827457790335851123018501388357783396841916757827395699240629038210889649378207454643169058679188346195391830811426375923242364102004878504495295596990186327274293441651412102353301177119687485966863993674367747104903199247666030983872418517546900926012524317630354455304006558356887608228703667196841033953920032362521594995420263840062926110339170145048502934942136527039244828803060629063206436758305025183621863668723902569973954971234250830080814435337491142102906327058023697432676696055307028979657166751081925970998064714436)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [76513321615,2505848169197843091267099697809,25070296340731645169339422460748440,5149660986381184195346960131430062477798198746576023331509,64474616915991933142380636037341389499,4630261234711536316,3405119383649788605,3289468959539457721990301491180127069874117149119294021297740378710962,5517633535276182662814424235508970196286010665352745853886,15659604969511309263837104999998401,13175213148546815878924524301384939362462853764283630766141119379619268500128734454747,67812249307072680258369597563035880382595840508706923033789084431778132610691093530834643156877059069,4149686241715012907255869088767]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 124631780422034753766707270846300361245301854559425677948378656353450187646248178924344811806438189923937041571796527140363092919709278745122033973363624322539109386037203941030452334189086155487648794137255802956738625963418095196460159691575538973765359580426410521889007268509248997132142405377545433424299578158107751735977244720626025726135019040514507242161885913413749245703304090541728406996722494682938410981313576756172131679211561083084562535394173086790680279549869208239386131548536297802340888113088264920518013729805358463273773399379709065796805781963485326072668148718226315473170878308856519445578479643229790515406702862950308878234369996464284674946997152668260106153046232456998104061912289015685867236633355196761955374515098584706804426749101266971228471804763089078477488138648271209722122271942281777373610630261462642946459587765509732385248853437760054413606326793335453886604691423028453613320545001155722401455290878141855518777897440570141211002483479552138195834847789216110661080246605867889889707506929542312835645655452240633507982191731920631855293176525191428872876033387647500385238725996510290981603851020171554975547813947021166403383008625372335935534962606783101586186370868074720225166985840784088773863352762041200430857328380984847229053972947872417276297043501965449362608621051059090549596140716856056953661483778648431590605500118896004581983053373466597535722390912681425810982328844874497227943953044473821025031300231653131329875333471840805928901807347584072071805527017593513804737775595842840740926070582625194566128203773942248592761262857118284550587051018520337299617479680608803771338613383211609939772718547566466845847663325561629106462478614392433469564542095628241005047513369405447844492349157083459265043587525988543751253579181068514087724847694102825257134948988717066735167742168090680016507207931909239976002292953190685494049230555456747515560212560366425838865835396640519890704665982409913825114967307112720840276625495644087588851137238314517463665374805121945692947278793638816586581986081083038656750224379674161410854684377266730767512055626343706318239516201749631564271031960938714203854777813660307735917741653014562460219134962675091563436480811045287835239332548451877205674881587677916443174538109488746493394938311418620854043884870424791857262357670095704066996095211946548722142341849748331762033844772999744578678486340919234292664321355662333973412319471670395647406943185172584011666750543232142427313550190481897960900088103327608092599608018544459024405914667072097399354801990458901277826191485814901663586474936496549710846187953971063269072033600929035443174039338008617651903309048120813163120208862257823905638106200052676743860282419885954949871916739866473229909921788640020996448882571059324281459442125477024288814153337393207073324797)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [696978712888096815043700384670390925534257,4486062470865822847,551988664083585,3289444276971097903899669166642388709616542408081309517599790149576188,2535607095586705494856106386941,3387186512698874105117072893438,372375716833758993099400703]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 11812902145686984249130458879728716677425124655165546616796773247592461817891083549474220759521000844133216248937160859223352138148913522677494616352294080133350391585468656311218036546364961994185038156974771222416277661393952842075667524244039601605982063545829936344774902582817887986632015714071845881115871057949988613170826329061977129714230602499985610559572534773979198038946945426893750994827759821016654045616700035826704687638998082247660739921955259115831602868214179600727685976525874288010451390231136082575592221305236273032656361773796567640687619911540074730368459836516658359445531136143863310815992093115994462209054370723421994320035199984647131165888467699996322638322237521559291568736039469957962811792640359818231489581823068760542583365530049898630170860046901226514934632556372139380951356117617424244053786160471141622646661185218856142067600127919303204781354890176026274716817361768616911502109483139686926308359583962729131003767160506838878270580696725789605041981379509260674781974334475316378853241742196080775024602787373641611070827057434696422109386656748836914831404567766428789306433761565342354061175010661151079559212041640157562172825515043842662924205090748865964324739767003594135519730029387640191197761810649647712568493703385628200974756060811099945029175235516021049777809632737026120348556471404491983801244649710502689486670072929676916592940592360301298779395461306009016884134203727686263887624885325047586981687786868176480144931714428719179140081081282095700171409575873702159837500192970469166881912786959135748391441474543307616224285346301366948833809713500324665414382836940107387896418122461459816795953048277427701970664994089479465609125689202866823500922601443369494918987193474162786021322590892327672854537201931337786190809351081887224734984949793416559921576542962505015637960833225501305478989724021842949665323147584353307842411033779823730398292479369440606673906079335405954289967681361965763343948440848684187353359136421776809769585913589623606039384295705569364780513579605801064783316994935461584033822997472311463861062516089502831474618319392974004212822163380395094840476389516539230382523541359705969226498922922319012387123246614590885768614139264460152454929877891283065238039540915595689416616864185150539386859263931322678118422752546223330754819966398708736358098547612957763988653490714735228567932697180543180043419583766452727131675818967833677104664757478069113885442575636645752349047124728888173279053338906914366421191410519968803953053783522959235406983239608105271917591509616827465668267186785780862472109005450927760823139479899411953513132562430813710857109294378140624766332013833387923443069179711513166587532795969636184284556070829012771815392602507168697240642494231778072090935692861)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1393966072005841792354512108599409581008403,3405132584231773802,401540274684660810105989700843733504525046173581918839273689360070,34399838300349620723728113476445898,272040189260608449105831663,4630248025539618580,3367340786149004507199608334101,2047364698541441415170712255066095569479446,205376111140952779020607747143664019228,646589157578362776669498986528844907785104218799646519,35274390528624593086264,20771713126832922124148122482255675,85080409565408419409273415886410098492,3723878398533872664343494797117,137391190420599654524171460926016194129685206804290,3723869935315049426208776005444,3773395996563116707419159275338,295009778626020415356708688,14814451187675991609848295144834421964783335892557865423948376045867191689472947431260,19960169131705718057456368527976296,85080409585204574687299987454724548461,298640689741153570307319726,2416730996873115801805811001266,500940842727612975655387475453718418335670,994185467293807551377472858642034921359440392560845428972181059452656300807795076126346487802,464033369696251,10385792148216774912810595511838718,253900692985118360414824447]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1901374204497926303831589378158643996596057524703078707884958337526529810648138294874368445326629086209246615864916800364503433087760323445144797264849009283105028711125829212755029576761322066013544483128592318859200479066924598689079723583638592457292722911034734482391224853264393910667388973318603505213728521776555144209805091283657805641000312723154193136346091004002216161773302699346905473708573225118595903836589584789762202846507821305462226127501709622385541998453883693969233552618922587883686259422327487313887645033820168170072519798963634453167660248419492954787385329894637604590086473823230416726393411406165842591105947815385218587507637745095940106181993209356583689173278165020676453183215566763022623186108271248095333739692293684822986297582137669281104379595171115314678926011360668191244583032234402589982773114480818861074910536005725337479066843804861927325848988158530605063813697733727300176175323774131581773645354906888762162690786718363896214612341573451055907756018965630405909898902960385164265526318748215718385835417879711999607399368800283182480136677975588409747997035009522201872067587195310472908950197188879945028351785465780399222874528243963839599216051925691228719031654704928923140368176754795942311316683151539909982744241090858810914407740449620235548583404814388722822460670217968246079050464268971962284911247178520242324519432040842935109224275905853822705396199907675845269911556621781920857137431747378746069150414869945554140271638573619840058011717831894640911723097781212502923145105675381802762953658026876148383367520439737954059752049052686682700690043164547930011613980578262329367381802390845641897164206747357303950985064044950295072110328923528948309803339442676048576678326756973228535768076965016221315328985333200237343304223839848953379593907910069096235508271030907221926376603547482420799639932760549114279061618080322405258878255122639205185771474559205201869554361252207061353485274277857433326483571730959023594652465064701212803415500363377913494476259484104812034087183375032619067827518682339572113058167096662662284408338374428250691476189873996231752944395958442070568212355041872645227798279187161957733608730274375221249256243660129817891861448484099093093224744179221502351485870615959561545005492078087214638809835238758524895377000213833577684610360956972071220079676209643274463281079389531894499030087895337780903756855571052483125645091722877427927360042662768182321766796506389268307946822838645767728267653099874529159620472163671467545188380771198158121694830366376676017516324578158282364095757192870334697641978789175123099333724001798318544403508588442235084424985620693620990544195702875602106304211404226907157426709393130883093360042197751473739184682764528442942151125756015875971820274688774841342235043411638102141368147781715040347078843290299128983613377606191157911971052394997905142719187368)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3405119387944757303,4129922732009881355036944902200,295010370147080373776558137,3367343204000643734258934491195,3367308140872104142332653873231,33945288105427861022802,3525793482629348993020049107027,3060342538067312797524101572697,253902021312825652406757472,464033369761889,227301668694507496554768561,2505885649293406934004113483982,253902021276796855387793615,2178967920740494672309856381136,308309292032635029942905080,2505885651211994240328923130114,295009779797226819544525059,2047288275071379202564536148503400390863132,2828601454055205153,2416735829182355440764118411598,213350911158652800849216742856032135534,631625224633317973171051116414000811092385,1838072792899720709116023268826435786526077400121653778990624517064797605180123557,4630248007016655279,3377240671420984715371491240375,4485992089236023744,1355828522664323636982549404707485531646448,1845483486610908945623131811866991812628686679140254775089149802441304045477079551]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2347716480049964575600547848522606219541543656264497823007718455302702198940857330862979906065170392099713897311256783729991164857896941798260982460734147043413739829474955437305126735186811669318851924604811383281726234529445793954912859570324132083565775813217313976450561377238214770690464264550652482807065473043818964138449827837202222590887932690588260740636685741302650950968575069645952581325377511181105151747125251772100091659308961379897927807332682345389943350001879549676256770977344761159727149819036165998249395138853670139093327016186939147844077972037141889917370974041499034090590902815690610851932044580215133088595086415757289678167105853533323890078965924501913798246372005686358685196575250918372998395945468154376727928539543438311927326599542858639941550673430868222523307810530099108379508119583886107423430561598773329364709729279720412507358009440750433689898879911421213869930372085805765457713503006155869824464499450727295483740747639142164575333992734266949770884586337911486364489940658658286264603874650671831093861419503245373450407427093161080940965934625508678453103931453866420335553807356032092266131766330897189897607411859136526604220257369074580693653009526988143663793475436615614432811655943377702008864136398159904241149796298436295559668024747782952767748932896106613136908044555483299871631507589595754371536082665837872766345208685505138518481489777802120616967932991542264982048454302517782739922990896804365967575985948409065502279717135004486259182928614768196422645229595764336427103966206304960227264674759176574254355817862759564747938155152048736854311730641334857259301859720039200493699308467091852553044284968506439762958616043898420894933440584151489814350311567255142083915551557536102417259796781604308530463733966205145033433497223336589882145849905742404367748575193797902108276151181979619669392552073126919040578144041304722160014519109444686845733995605342131574607009309636306927258675200318379693482592828763915360101250574528714498661666780170309997679325891048422543677387003599521568829056165329492090550366561030818681036581128167521493837976815567720860602160256818511918071510928940188894292878079686505635396970321789338474222103819700472153598784185737540121653096594187302903068614123095233521669847188397735892798832528973060318526149739751611774467759706837257844269251123808453320885470571349175303498384366656578801442253873778233559190565472614374502605086072846903258455226371112779893936296219433706509100028971672236484039619929677180822106475958420364009164348905062624883084242582784676044392568610927177314837506913082844211017846370034236040147538088382835919613351736219565780028921990026319465617943537511402962950903357433954197947874940068444012946008204849421194797362155560354493786446108219518375419747935524951007019642417632814300104252591479755386565067719964871594469882677221008076771122707489133749151026911592928099099655217963722475396274430816992757612045347212888)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4120019211105230444888230472200,4630230441943575049,220752525038060301871953963338205499539505733908396776969299459779619153160722,1377625204962054981138424988636404317825561,3981527350535793179,1203342803647942690460396748613150670858789,268414002115584923433708070,696962762638974782829834699979537490389545,102823143978,168167706273830821572112055185643940400,508976661703661302822218290,253897593932113977211169331,85080734143377154207030551772196121142,277818063068330149456789276096889236025,305894244658814945802496571,3733767402735228284338795326013,4238846938763663436497638009406,5174273838200919420804549104320636114019166783,2416735832577565314980130695745,2069121502376488532259658396730630276262466,189425375231147869802389764286326647368,2900654636356610634,105505991243,253322142118313518659198267350954387372378809621082226222156916429945152121421,3723878398533908695342758242894,309522645521213707139394128,2535607095586705494855033203282,4594091676042865235,2069142770024421090913625362110526580730452,275160580959274943605189786606227827286,78562805465716443806727869477873541275274242337375,27586206572935639493346091229555301,85080734133502650473727616095751121512,27666474501114692461457323891501680,3169357424292756897252252854897,3369037809536084594,680645160006108070821134200514281959729781,9817686608908242480069699531582074,295011108088938316237154940,309518217924320462598318718,1393964742047530683512661645053355975387776,3909592909584804481,4125765703511386754,85080409446555291025315261403993483908,24989127030200700483504968248896134,295010370147117773818079879,3783433712218764044866279123592,20771693319789194306929554254899852,4486128434318420622,3763492480381300687475947514512,30830500685096632955806388292823697,295011108088938300935809687,4594096082679311000,10151968903661433959081599386980011846801421901807940610735,295011698474836061458311860,16771385549389606205713556529441638531110546103,500530266653338143456897721,16771488995229394045218368164736512003610028732,696981374021683408729886701797839614028485,41524195512651168301864240290077366217965372311259971308609440929055025916,10884026937243248534613395312752691284942170878,19960208737324494452344765805177601,9318321265368873911149021615724841558600435135439221631755,2387020436816935488611519834893,3289508459686490985666999633358025293895068266063671649963509648272153,401551325645323606648803660736881701144875459730974745224301587240,291385068013400438760287017,137386863580520859698360655193359660743264448588586,8519565311665265277163746358476585040310446906,2535609509748473419240485956412,3367337155829698741366789122877,2535609509748473419229479873343,37635573774458804382529,278080242971612398966582082,20203587728492718965585551045700420,281708053610262798514531142,251480184870609704674929481,37635663831053085715274,20771713134087215055784415351221069,4594166460012505934,302259497341747723753040719,419654487516129282895457420046982056326425536172037434495000259491,2900667843649481636,37340551996411657497512,6253339161641119056718735055787098534898868975873049963440,51227354442100716234129316004240109408812096731841920498445287,301058541002001273374518248,35274444571820121533428,37340191303813672119288,3367453216250228667713392880633,20690563672912549609784710261582845,419653684096155994558726777000385883437092413230402345938684652543]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6653760682033721055065785303903259611480443463513096678016113109140964147541600557104718453379754996240375006045563983759941258909732373455515158386489551362143583587065536124594954828899592129116539646320847340654848953318661693835227927170758847046442059872443104739642801453204683381769539174645524680659280008012357652402569856221647821835736076818151256746972832880144555351879370615722819321309321544093317671708645650877895925589817871808157518593694342354576963580333274388832152578214570779100052405415175572761773842480522563905682709556201789630314788162717407419603941935093636589120821450686569297298205428335611942124767889336125333423203933344613734855707493143236159729535571684963371234254998908827229632787776312780751618447782452708655939014852091640473587676226446660525190580974481221710265338717016308716554320005169562790669183322982794664883220981850172765545758661778912959424370392969007390392788745729080035963046292817545595988598463099398006370280033146395978419083192218431705590990117222279036451752006072113308482081048936771029151658389159697954852625291189207939240152599814635933511669919993938594992568845390968465571717427932706397024133203287305462777491934914689815715612196267691703553797340649188792733552321331305746051965528015783451141651697509521464972519443863611579347876068795686833322272331519216204799743793560974217396670283144393909984742399869411230131277376940865015952494084635779100679652077108775167105835460506865884604262142051334737703720776288076459697793450111789363921525817607897225981425281952347256417576054570383737548890084405430040822665262505053781254294372940356814977487133819741966950183189616147423457487346600764445823808171989142557218735943750926638856594837181921701182703774340787105675075334653776791659950898051713783502424982086163181207708337592678148748175770087274300795005200490919365400239104519073861660730159293120876356855807678187473260813845976420108126393750426377049796800058231786168028362753671838850358912983121329913548612065274680084821867750500386664560527911087944907378630861010716634097313425947324243187203274508707874893427043998698749144987956822629209206951133133642538595958961937434002878849758977652623511428323019915886742583362692550193450695553709796219696768950056079048931415933744768765214779732674400320871369570762759312381065784708968584249490347325223617322253480408506890828524091425543167295375365289405150496854514174642268760092228204861476192222136403675300414530587476197370112297996462170084602360638567919140973541251171749303665151733763105050593282181720606523809504035390219583792646550185564648965834712622754744386288008367822048970096758185905952397568186709562583557669962760251349512850778744842109850270939855496866268040193953994844112584385259327355676744170559141152387864446240653257872776474081400081164404591794637212238591203725432578936329120143135236842338159751083398322929344034413503375503648052577865834918390640558322029371233000546417906192093545682891690837500715289016244579854370642861798993698040318046407210808170276785069749375837972117)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3367345621852282965716307160090,3723869934872273547238477409308,3437809561732131073493810785098266730162218766781671856215199286963238,3477198972749949991,102822358071,128159419940173977735015482,1017765271191915199127388173732689169676581523040119870,3367308141019678125708655864895,114096778312,5174360963117194696409208404110017364249685066,2436534410725430145578361465933,25963376019805526596498709898275976,27941558715330571022049489871324906114466280427669293113069645395629845668,105503632552,864220971412649,582745994701994,27941558715330570874831132494904514654743471906947860662876860787542338749,3729330174547209411,302259497341747693687254271,27941558715330571046569418525179127848199832862074240050969471350567480633,472846642589074,1393962083591618358769424305634647139462549,225993748123297664182642430146966597018,4269801720039976348,1916598574063458242582298936233043015183776,4558164054496521633,4486062439458418084,15543226269498687329780909109733573866724009864918390774330641950748532346626218012091,15165900697084577683212991300057834766845226432,302259497341730127272029633,3477132993998302658,228897248995988036606616658350345256827482757229742636372839110778059590348265,127330109599733246605565207432561793836882923530445500508616139022543250603743060572286463]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 42463516134976355683929388138437612827639818349802237333361236268100457922812691920884250517588486617794143495433386388276387406650900744687829501726999311193176999127023161381075529105508776092757922565396202289964684985084418852888097390024488583432178401127508065937288459927448864845831580366115746148502877940601533913154402453044084447366755619255671130535432102421990961192667835416348099956077398811972115512882901834023749302664575864806137697046796303125209128798804961637407054470965777762080522093891980255577992142561613209668186682945308999774733841213811799799053063342818953680247725178514404677991775477468856470494863346935284323290118389113065822758854744220116962252473326972418862444248925006970352032391417615552672041257094787248271818157346934644753271253908548406034918190421782652070677256177845136766970203047776100010757842765981563793222875750681852627497247319421711856793661059818417859431731858958221329272566353227148218399630056345058227398028735638781278451976288124297292284702393992019550875077745488178510386885440381372659609825296794051671808459584145579684750526597046475538639567999436087488454621291746323544856907262895446521661761218380154145161007836105409060198147275049577392374198853078923976267882372534201212277957145685360792340343532979475549878376429872807692124860644781689830087016144194415459929602887786058869760056272107560299219452653586902036221125130759818553592395007548780482598948366964413499059207696869604033387022728694075006677096749880123843514461956741545494937564808313239671264707802292417539439380839835726877392115626633115273359512292511334711246449771706059170010774952562292458520788336996055969875778333058187681869091680010571643700326679671832686601425147171390347720800805703912814848683994104697875490166333752615251158916390210736235942427183944389192519055159624088480784167439060014903951828672984105979903477806547734435678436377187944598276088505464189167308843784936306858485138925205655171700808571791844830856111871699111483394802505119495691641275910366360192994690011917975144620437676117464776450094293961099465486230200653721384035672085686310643282026508670543907495031270710816391442257004624033064895246271540347001244651466044728505865573260731197685446163902153968248776535810450035591370138396342184034424645089591606459250923499900802351592330827135189522729302898420792750864539167894180345219009608192440788269512674617394625362743786127231886498624566084675218482251685631577904052408552693957444731164248511887861401438854100748704667844300079847647951861746018131634060153326827679931082687353230706644960577353403355517662359708117927848196976409225587833700795381459139367003950567968076130764262261022234013578774518590597483951760330605354306868567392462344466356625094218820599560083784718163712744228191588797800644069918664612124590585982079299142695188803778859295577553242621)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2476109802223759482598521220701,302259497341730101501996639,1020757329883428998073206974900524770460405942543068772,500954137036049498684588010755248139677291,11419337388782780924555013006094598384135024243,22717170354137377332263135310556788,186110175648617515027247293419416596088,3477198941342084730,4053664119340871291,1393964741804221002479084519859043618008702,696978715322035523773821349377396588555906,115706867331,3152895787706756741,112546777481662147083346864021991273999884108836489,691534195341860557127450378257168260017842,302259497341747719458074291,416361670424499673766361503263819273482852907748864874488980188952,58441194949686898077465,512428528086812,163513948826715592325604758328233832225,2535609513438380744113234325285,35274372424054317788966,1377623212498373719080254356883194757394222,28558900526089675608296530587430703,4594223630059450162,4269832506096922419,28272963881132700189385208440866880470106462630470606586331051902326157108,3387150244924393752633693908790,265991427100954327112658744,308311653612226236653711161,19797890041791246993900453969014588,16771489001211487547457920033072803054536634185,2228558057861086761056303722314,3723995678507222218809292894032,2079954478262363281442927652689,3723877190198438995841274097490,85080409416835059856608916077070036820,2535609513438380717723344645973,3477168185889271638,460609592719251970575707991,696981374102783347463882910898697907351386,2179007819424666690570567659355,5397411971243194900738650048891019547103506279,5397411969249352907061276239535308956682989416,4110191854149645906175587266409,811318243473650799548487119374744941145978,85080409446555289696609179166680166267,2864621454982066044,237277583079410889398664550437978124164,696981374102832885625458337764288428257157,696981374021653717518251031100181190553481,2535609509748563508813944893322,126951659389628234818737558537022484363,4594166460012507020,85080734133502651802055275002784919438,5709649635920062280552764076766525960737664915,120903798879048162997317527,151279871043618473493724145106590477321612292140958,85080409327713050205361769213288132513,2535609513438380735317409574821,20690563687422758624291841003958187,4341964877123039148,93182014901873615674186560072421797560477623693286,51428270755451887653489604934123194077045543907648228014632939,763347065094801533325734203940140058828088510918569983]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 386374292518792047929143524448725013210244662817125229308894623860541846396971604022210811617052232901185941538836526159777388958518335564432164560813125874321905218455088012996261715491702792072755014818847686585670172755006074670940915267225412394481650546325621528385097836718306899533917667825383268921705420851519779590674079812371925114427310815519312333548915416953971118186095644932023305020169243373165071810220621535286765278533950636242995705935464774041053381212520077160698852826121544504779456534029795787469912098798480153903588681686576311349541135028774908788184774677486627415062815750938403961384090640099439564722233448213294141615809466317489233439129590544465659434039555556164291334731340648078489977498679865947147702479461675038056879809896492967939541104311362986420755698817151749025444286052743987519887172793101247972596254127576005050063334707606016502845262288475237818717003548611607661631706654166800005120834617771841800498367747921241846773608649084362880400595044580037596751744239610974985629997380880682568262970375235335842118299896394011307066218776911738264116382169794304931158690910589653586527843180888330424470624120143612283677039884678612944092394169190470941964515004344623952870452640264508696106534244181391725402777907718421051212901663084343955178338847766036522320709349994096494692527307234097161081848094311467516845706937127859664050580820636854947633227504254249374959187093344653169006003243221327405969769567829990332006060174026427186506568931473999005306453089977775161242446411487744814772856904889047724775933705955154468601836269363899111169289145024591670650756747205609387543971686418139115253099240753626024788062942106328977157151195118008785369340851301097240583260995436020495151691414089616478702292635538957912444715781261397295460465020573194924120365918728900365685920069436434136042989773668911264892999636535454411321592990690337821174811906510446557302955123464217185647385829630498429805176177435738601890057907443008549722658636813532236104141649192911894514828331684140586265515299771913450659088255275847868132526907793002212665887309179509919900772402480080527891081563953435966228435077996107076456082112733582712567446425941433238449395516658028341128365433403096756891809901320173622949188459127235194157253447702386568359710933411456708706952626756481012772768200727938951420349095885508590302170713354936610714917506144332969628786413361416557394719052924862408018808331245226416604478736363863954345902204097592550510008727786828671067073607314222646215152037932864032100655932480291023573849960210194025350082015995201759886167341905041632857520475584243003896718254813088328881144358188569701901146993991255559661010850870389136216379051130540333589366139016372952355105119228189317305570079175581336448847176056920201066154883377717863525542230157107050775501043332773351922418573066317214482117015091472018155024283514186985129655837483023197968874220806420210119335963266092)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2416724952245188805322018009139,20771713134087215073818610707607695,295012731618618159744037025,3377255186353266526451082473675,20771713137714435362580267622248654,2505885650621626486725390545110,3603145814046978364,3723878398533872664346716025149,309520579431803472500273471,37635916048028336599362,51227354433116865446927921353360508683303763434986859032621379,3260969004756775236,37635663806857926160710,37635807867068273144135,20771713134083672740419935598293324,1393966071762383533127007692584784856625488,3763492480381300654496773189969,3405119383647629650,4594166460012507475,127330230972053135000018974457687419500128601725020416107555018695800439555658158342287708,83086567334034467470276515978724127071,20771713135295107641551540827730275,1529994602086104729265390968916284338385258,85080409327709419738482046385229803924,26947451087342189116587868080242540258892954426099469529550727894310400407,120583742864049633559964012174037150090784964030947,1128513115656149547521669260328633063972963357056578028,1043089252123059276492290800856677538032355645465284668670115188732490114689267117536403927537,275160580959274943604685319674408874483,2786652447747666137745473332717293196576667803508732049853788176272680693107601919]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 15999268988340007582790510545947264890816205308078848921605386669594382770047524239569205220709013155432024786063516978237841681226929194768411482444955097747084256053322519801110777063736770252806831578443051475400995726062344530913331054863837657413443965403076214835338638173552667890527671733035426843054282679843637733280747962926999471658597893393019929149590637731059241349823382112604548598530281184509100211863004037246002162853025283360996585076753604297824600028226063095293422128721692933732459521577444455791066861765428466012972798381621805401517522418516590651102698023342820695272987638029753320784552345986052236538680599314771441524100641095563003273963508219414944678557668941162516210901171168649501776613051345780348488710266957489913086416714232823366728435353218173369550422303717790345626640156184689906046887570411219406021910291340733636820964669994482595460774181307304983963947820774522783142575512464585699966364786755775265116635270071633693434108946543278391810546634657772709580434456023128194640324029353642338225275043949717882143065258066578615239417184366396488704281085733502218619297220233120506534782464823047892904520344204460376062945315551898475907710248089139752503101289500512079680758794965091029869573820426090291858026087436572114172963031237639481390994620979425079754683172500254430097974831906627337561549090990552986967788694689626893766992506909676057407285799823941504705494602142585341780893897947099604766747705841836430518199829528751462487051185965677968358779001721734914299570308949696244018775757285070656390975565881613342775936615074120982734581676767882269448310867192763937090045652712445224806626745705195061137662895278723820626860752596369652666543374814951821002935636643349064998025170895980544526600392403837681785055957004108868870691470510074566040876855670165915080627824615470707207345118381292873557372628499077567887878145524116290922449716989683851308144854424683067509780470131666744446394907470902952802877949542732463931203753409535662466471211276142761739719767936779561343746276801843739294082572340646710331971982531359297523459454253385101840199982108458590286707328324097812040233890880710834800155298794641026354721233663508555918527439555740662372645718993720853363903984836401380162610079570816223705206007994562321598007947183342585807733532559284708704917812857804293602727315610889471136844430147154220373411470041181912358055642793254183132004793665135043179648697653942223752186940407876056590207648859780381401412045947659584356721112599293469154264067191866412672039111890555923094347520592625415621487779951689549449104027211502349129800878074674318601965257989466664325280359950623278770938519706575074065100126348241713923881417857718454141485097721443842411313645649811058168049488080502011254706092575421517656062026139256403768510456900406486747256144525630055006395140575908549551330039968)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [340167535125447526580257975185216454660237767035838645610698246619138668179968,1043089252123059281015529337138980584842960484773782269479048535338729116809715168158792692241,1203318877138132679369183726364640592933400,20771713129248412454085742837117471,2525686645587860659281306333799,2525686645587860679074663117416,1393966071437825365387176421834016080835345,308311358410295443220345618,27585225991437814761618774327341844,170161873994446093104884662605880505113,35569538438201992590115,37635880019229707383589,5709671415985387214280922161650049456648631079,3333000207026238249,295011697790203145453450028,20771713126829232270789476226216753,20771713134085296324112199046673205,4594197233455870779,20771713134087657903736380098130749,309522645683371894986715980,3763492480381300654498920674125,696981371668616879535610481117577068819285,28272990831202523395654981102513518787013115468565468499244187641104970583,20771713129248412345909183505019739,11419370059213399892184681947863272733923816293,295011108016880720856888172,2535609509748563508812330251139,2476175089826243235139169104772,1043089252123059276492290800856671712219892166463865535818384237317064715015474984095802864530,127330231009123791775490107915331299941171689231358965694525543764854008866532953896137631,38483200959902344079431138167521584879621119306274815757695008085400343428659369114202538287171355704990185698303]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 53413374224301247335377337499006855059215330144111780223153598341021173271020292925103191980258245070785458294424326977114563749505241426548773846370405238755656356908758806739309131290260340415143875820905813707981688781090947016000730924492318966078475202173056407428421462834556270145845507138315708758314297120378622021168758060281319694901072642861457505837876702277776705488392621388023814584805408848521480359338611598902197165166825514875695688503980552201671696723616212243780921453666076258815157638981162612773268060217381778102425524257528271013962724599012093449193627080260844205431979876339828625068679603057363059918742104859346833048771523966344537452105938111792903489035726724357633545808505652028757312117997024520343914676696160126677975520702339010461434253299905457271341912648566539027050255065841071312544712462594213948165960944572878659491472275514978760967601631942844443772611166439071357412496734096196307816021102393945005666353060974771089604417539532967600010630792412215703603301441844145058399519829179469657763113614860349349818181659298585763852032488299929179661703026356160267542426302076765161925089652344833812116238920562705235212390672737441992130384614180506512193589943200145073490929178309306605652931654043467299896762529184818067224523278855589797272888134722231211536274552261075176491407963833775284167470626310957354354048901966448254744838481877725076503722138639574702349926898612469896221147757249706613515815212166687961272189700605650417794519962420698833007766534911741372436295215183574986868123535926405666704033756670371599495692282501483822347006535741605304280224502821453717553733437445299474814391842542407103821698801819548330332694371796636850901037696303900465036110293843725722947993117196384635988251966015625059792049273016295657555916933319215493145375300298570422459168592617771920513564279369396918997920901862862514723840226899489278732107793560934610798158030251811555996326685238860676723657639020482343178731687024444485255670920350072347590504535633028058593655659795364785628843571764478834541672882765903320541025512581875521005221258443319937183171771926807833623881756038441479798664264434890403511805184830159371530420035624108736416067160991257143274328770551244743975845104147032675323196881765715083807794606437830858556746263437443125155503586623727751919481622022188974009214924699001072092857336598070827524374599019755783954952541427982495917364554265075918058032537798846987851540182470191907272764251157137729783078379885544890313977086848234870177693230443449711740295702998572181167540581053383331880821162690593886039280933028841903316912301989819541587554588544075961233447982237672865966557806565822708219938574994204749630195685830231262636671724187417439663028227830272549015672104899124312963269601528567278776847768031783316808476017309342922144893850484822932690277405679353419032132622594973909524)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [295010370147117771401081877,2535609512847940792173610349592,250569863037253999955964889059222500459,3773381483992360453135567303858,1361274370817997264504687130654354963313889,309520136169443359844512995,308311358410288846150579434,3405132584229156084,1125515574459775812213600940895481980455807484165895460,3333061792829814053,231612340889211071657205605191789630855061149849928255621705999381060133467430,37635699906023689303336,4090336455013078189851198174506,3387244546008696476932430705963,120899075936034172304504110,28883300214535773545686455465162031,2254115479218380338013271559651699272365360,3367337157157936372267916506417,3525801946881099906468215403826,3289483775310325819895977492406293828513257115533576770761886192448824,1125515574459775812208570705239742712630967186751239484,3289508459686564581368998558020832982623501863468322730854851277305167,295012141214655439283828117,2416739460829880724130621470103,295012731618552189046371745,16949894967450083475840103564243658275897095588,26713858069393739003303,696981374021653712680776631060791145674159,275163582785617728869485053829187286466,2179001774795802811204803114437,15482451159515846705020751602860951840807462432838710648522372649511916904975404774892,18555445165272461705228487024661951207678359023,308309292032646025866491377,625363246778304122080033459058271160844999947994921668117040641535]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 226686233827536407696481173085030785658630492810393205996563280099431781568973248383472488864541765322648881311431892176283161921795542329997812973666262228182018463096346084662909493897353460039113019665455447548915590842480985222493672157160083991027871594803183517985555218711190365402916216928937635860510076306117502643235490286033730058722410113382008224395228010881693337903303183488033488518740456309459946603977464377818618606573005463210270837964451564627857111727516742219592696798357902993245088000576110360973553503109608591643084618484916325058279383005347089697884689247883524533600450611008388060187898354174750522365497211519475177354983276723249999069980259539132293108025013687042851852083305419295808805506325325024333144339552949969151022864491425762411744212381836584308076085927924935174871407488714983419801793445470600672009087734140579769393702814008181079573335861213376250884837768046899020519557187861177617414541328014279804215299481803119758524132051732642899438212453344540831496072169406175207585789956544672570103680405117159823621621368817350244959797042672914919687685764010605671621745471399886232839888078411305343639159572510907770025954439294594071327733304969012964919160815239119759375720361350959920362725358796350876541620365126634375476621816019585233652617445944154482068421677138555157385394441476297203229923163900619387745424908449198676658235715560945497374734152730075674639199235338018250264767822200313035556120608249142867503479957621182608379679010200629860749816373200216758531671102927912600982908330339756970102855852547441706482508883126193451373969876749384300871289534276141855030846352517889004085652843201892001441842417264783707640223592978397255585470359682505110100850938095498416303627330995637989450007052745822422490233304760481618509282228228125813461273057458551466435273817100422469061897959057202616991510451710217895952739891026174320771653784356693282772548697501967916416366018861643883260831825269489279196596361351452993546003876731243315724027325918692356225227120241208444366345891001725418634144308577733318520935345909418653700253501219178883411702851427466840383247772816851822650651952653811924583557258767276928508681191081166694294729559615620530034331913845988966322031327239193568554677263813058581337499844394262611161517732577644371926347337236950171611595994321006868863556077289749517209070283547265070800560215912795813484005721186064722947936401363184642694361456853146336587774873712702708188265804033541237532302417046978377201289091326846015912556460570617491295513300154692399866201484569439017842593544142979627532853085629586884191076827501431472644609748259703455618610312441656657984262617852693998385545108781175457822856755075458744453571058997631183135325452756369515775696502146415895406467504932554828230942202108638805414540743850261634460362706036850977826701298239831021327869)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [294999742732520198994540043,3621195402294605326,295011697790203138739156495,141579090559563139274870355720207611433,327668424521435,261151591571659518334744290,265991279761195515935078146,265991279527001735822718723,1889947651308086755983978467146112284674986925981298066279810391420929383466416020,3289508459686662670086830328321606774343558932412840643679100965828502,230706500228553196041299555337385173502585691707405580224270625354021066913693,126832239898747483496366041312256684271666218791237713792533914098116695357849775724967864,76335810420511957555970106660444129889218402785873544995485634,20690543876752105810274801710053316,49016514718799536788427373059909179814248674427612461844215774,4176298710413703076681780540328662492984592242463770258705810143105270520250556242795220694688627022392391132455431976959]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 86768680326763393434212055765521045654564819732222214561715135141067611788796987601675377606690022690097363159075774044360495863945454018109672089849447271781814418890518983251042770496742398961436699610515555509856399674169327903687204844403843520034900372800454391792988247868776428265768425769626203509545151164848330184965016330000101677685558252388124240050642734621452041911798347516913471360555596990033161651874706692286632397380457001391655477039679905980807403646329313028410912858283614941130172442701354304752047962241562078531293534362292365841275849131338331789809992769637980381873207419422655689181216042718988641799577796049528150603069639987914716356535312961707161592423401642003920737825934122236473737381830202604890706926979555566787174090850100852083884002980770721046639241601108123226744897702861480452216103774013392782807191116144112130606184329376430856656142433790915375929392652556271781925510232874385855968961085906284856809348049007732909887965173704468173565573620005205678661868868582527785462119236158619844627528394267971075982752418520146769804250898178326182809412681168893145447545131870279057937521282018200503731415284194886139072816160185401998158122793525992841985320705487915114939814795641976587923718199015280328366238921946606949207054930495921026186417793461371540377232563687521630169356475738253732462181033237661836412044459935560763653027183793154954682028522655606823221173405247106813144630526305123728873731183694873965398720302294904442162531455318639097702587055466642722456105694433786142952095021524995737866474004175941400416417483653931773579673907444895057576813183627512999650988126911809217942193050812213114353067958414104552823559231831767264047879426708024187814984967623883131462960767177412562945879484096395125401612619580107753037325244445850250017924030644666765121925772063847491377157896272687670493958784051461519986648533597270877112104442668079141309338623366755548966108672315675310907287115861317947201444686355759218296127431679149842180352464844713455861481691510445954316720902799856224472302693264995036598857835022542183711059018947915696820848601927133637506434174271939305755412514708391457224499368800565104063100851992398314488939711548269507193984330159412913160475193876718206827488359520206186015492416843707174063820425207131155406459528856519003952364862751731151948555649484062397514333568875037697296674591479460975079781834476629911801208480495584673445238122467827326393377227114931486621962232985015284314332417133010498302277644963548017243139108571285066376823369245983931085680251367144960085308945965806948663509775530288749618782574095740434107861908480540429905655537169670767576457345507774425253714697792492820225138870422081202971341968817592965124637436943143702531285427882522945658284)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [36602664210315654477897,299847991454552811915327563,265987294813891301225674828,16949894933550875004150487821561024488243279955,85080734133488141592878647091749599317,230706500403807663739780448970376450557418954678637403459492310958424092719259,297428516934256610372696220,162181069650508682632818692891719678114,3405101791461587154,3723965442225992714942181816562,332092512811251,2525692691250264705708864485624,230706500228559782880514684274830077645878568547471051033650421931933883054431,1889947649872307781970326447722441552892063853763759370516584861409114265231964598,512282600597844457573808019721434940985575819165002113428942725294562937085778838454862618444187434908910028367215103]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 663472565479728818321053695349552639730354220964381643780893527392161192441938310759582164431418430275565292306554318923165379300552712954772275576508991009636814835365805081862141931231417475182262026525957513766564497422470070063896219645528842003716929730128876348762881272526170466488989385392208866670039560917159105859200914342863805427517113060713102719661436179214761478801980877269881197474433143627046374591554461833736913199338514251192613168233112632980002506245411825098186004233788946159713114292736691747912027776947418325859252106853437020571898243760896333819562028065490120116116005679257161879845150442488357912917086291059761138218648637645428566611219724648680334177511044003370650217935872449409970070985951019649769774910408238695820068576450200437316039216046485345442357884454526860217493765855653625230397249585229571461741724116871713654421490992781109666125940159002005375909869986957996700579767516722447101713973334016179834356049182353985557586974546700908670246704265679747251787737111988383631418358246943465402532832182498843315610311188166135411217772035646514496892539826098801942223480732847881309545845167570315321046411936757479711017100604178703836762440044753299383096581819345867899268111129958151474412478853666295422570552774352392676226348294989949885215349841991771138442801225681065422783630662086357346434518862605725568327548157809303928480900600803673269466197659887205530114596709921176030693974426612066619710445586582791431994460887493502240963811001936241030337169041428760902103160835332338192110315152116494148646336554767216765445812399100635107869438049714099121123473631513853079423199015247406416426582579039062843169886018235973543889603875535475908075322559592302656248790503923749882871882891650050255671125398175215193375761587198525096169093579405500614062174790896017356347880499841051384372596616335646428505416126273891572226879115419296765258118552785800908808972001934048476948621514039045783533756826931246640514767782641204070457410067425745621166768555730726548383855567683159452581210269077784021463894523550992538844039809406857169044012894763237256621177265271419861050292213134839967306034673800910890000793429745075687260271782241919910479197341052678880344808561348877298287881381339286467382695476875715856210960644033978434364072786939609487036369299036510911479537106095839174841790187757949257822491388144925140388417223987134140078250390937419607363723976961949694203165027713961701039696291401131408317099721125166803331908510539473861796937937495338001074820796927686451813680666198865165129190873051655409804065681741831219193328873748271967806507972607800934794198494434348202904468314392485447664346015640776379036205394231389594002009767265535256486797604393220546261178088239946608826978199406956)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [10385792154261403776670171677899274,19797969280835569518417393873238541,28162414578680810063635174413815148521180518647127542790831365233874189012,295011698258590702987819733,3723878398533872701730648799969,2416724952245188607386301283060,295011108070930515603667785,35569466310229545761611,230706500228553200259511801791020516652669124857095915727148513819858338986951,4594096082679315400,2416695927988399339584482491337,30506893262560675186602127021325258,30506893262560675186564740404755404,1181545458683631829659652038791913268493261,464029343235022,464016995138511,36011575443127452580818,295006827147071980487457748,3909313615108520919,3909335605877947354,3909313611885722589,295010368921859365391842272,3909388382436473827,3909388382434507750,3909388385120893929,481642735680490,3909335605878340589,4017487970317319151,4017421996933463026,2720464469087763445,543190959209463,3909313615106948089,3909335605876374524,3549128999011892222,3693384937729833983]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 16823013457669123772930941551263925557512007739570219428164807471663258466750996453814055521960361780234467850034295715848337127048408151395023097820542207105912288088132780585134268406998438350130707098750200613765844835627685456939361242834454286366853069030810590676253815002005518389670160469538024853836280287513386126955639362476238520086876439289690214976334641131186898656034094163520582602398816309664534488182807615573052016912657559694349047930092378044925358722316647482826369917161131578109573774781870177583030362737153909616445763065104487649698997063337998001666282067966671543323540023226936814109726143136998291972038342689606536984388949726989950050481174536303763310057950897847399942164351663992578463607162413680384171062443116883572273957804802661219642863146262820807012775712058262290799018681476368249721462182424727321975275577269677312249714773554690776266849801911370672655337735097220473459341373811953630442958063682711420987837741625142323121707019525796615520977518254841989140697610244563709635360210241798652054634792761937785695339514979313136509004945832595463160809106115017680634228575099869068695331129055827336141721044808947996273051398724527448295717971317833560610941251385784494856628495799224482524185828021263029475695824502983772969005442091041206642154637269128850657611121655523498563409658785793693035634226812526672173463651917647041877455516144891057178978719269405805286951399866774641740898589140841350438906659432995315646062211473069156840121393377149579573670853251245802913923438803358464642251327321473230890140516676747143197787750952725524956206298379208457584230529631407870698774567784251216642774596561500736000475110313849414709047266982047630610042210409522358968135155271106427158260482317079465933159462413780870865698612464147557670705236949286728446419175345093916788749174194393117439923477340897398705335537117044472362035626802490017432591275336314210115157127167223874705622013085862222678274943350558487924894608368074977153660825069915946399026724469583083245717580583533757426238649798761406674985523204747178756938682021396111901603914536110515699604963315233894601882195515637217882889627776772546191500759567743934450105948927136499027617213330134858049292699899694830324943378823867417708708596126561407448237079159096564458709030061605677724783349347158031617979088678929559166841008237175103304882646458784771121932188099015220708865782887725054473023185862899840373264477500418880517642853942661583981914453823212030839907996319745845058550137169461511647180111570782901639937748121632094661024536101132242491977841323342601328903350822042267379988477077495095766307450091006870567819654032377319674088630779215542740875436550160365939895852108784388220691414756398949514439269932154555550988440847713614569755281121146675801401461992908713988304152761362245856172417603666714776887881426520605369288988326103781075089261860220)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3549129003306859521,30108635386924524420100,3549129003307252742,206901280834716006186641679951660865702794760778493978810952311437318879533528498521586697,3693384928871463947,327677014588429,401540275690073675385256007600221471233400014708651164854097886224,464029343169553,4197618765568031764,2416732202847744535641564789783,4197618765567114266,3332927621004278811,3333035391398329373,3909388381899209758,3909388382436080672,3909388378676411426,295010370038993982719671331,295010370147111172987042852,261158675986180504375540773,309521317409705596817259558,3549056431244459049,4269685152475921452,4269929250501573678,4269685155698981937,4197601170159844404,19797929617176841428231210399317047,4197618762345888826,253900693057180352771144763,3404994012745972798,3404994012746497089,551988125056067,309521021829217316309449798,309521021829358071515528263,393660598139976,2792522055609629770,2792522055609695309,3404848873453009999,3404862071351163986,3404848875600493653,3404994012746759255,26861179837989486640219,2792563859868564572,3296967015183105118,2720464469087960160,2720363298985622627,2416739456401941603479660674151,297428516934245598341315688,3188794843964259434,3404994014356585581,4629973125887442032,3404994014357372019,4629964329794419830,4629973128034925688,227298716170479831587110012,2900529283439934591,2900529283439541378,2900529283440000133,4630107279459368070,2900458905568951433,2900458905568558219,1584749446703605406305039694991,2900458905031949458,3332927624225504404,3332804475701968021,3404862067592543383,3188689285478366361,19960307789452598288942206801689755,3404862069740027038,3333066162691521696,2416674169685748197033971170467,3333066177724300453,3333066162690604199,3332927624226421930,3441027209422126251,4629977526081436846,3404862071350639793,3404994014357568692,2900529274313129143,2900384138241260730,2900458905568820412,2900529274312998079,4017487970315484354,2792522048093437125,4017551756753845446,2720464454055378121,3296967015181270219,2792359320372526286,1862040760768021310176846822610,3441027207811513555,3440890868369669334,4629977527156751577,4629977527157013723,4629977526083009758,4629977526082485473,4629977527155178724,4629977527156227303,4629977523933953257,4629977523935001835,4017487967631129837,543192569822446,543192570936559,551988661927153,543220756856050,3441027209423043829,309517479982482315373722870,309521907705524752689806583,309521907705524744099871992,309517775202462693835422969,309517775202445088764476666,309517775130387494726548731,37783219778036588035324,309521907741557939702283517,20771663611648759644268030440979711,309521907741557948292218112,309513052259431098070613249,3404994008987876612,4630186451814726917,3404994011135360263,3404994011135884553,3405128180814593290,3404835679313476877,3404848875601018127,265987294922175630145371408,265991427100947726281358609,212794558642941571084336402,265991427100947728428842259,251482546378114711788469524,268409573888082164520533269,268409573888073368427511062,262354761052225871796813083,295012731618552189046373660,19797929663126354065530604550765854,30108635455098540703008,267204780931709796950392099,267204780931648221076176166,30108635455098540309800,552017923554601,552013628587306,552013628652843,4630252431102328108,552017923620141,552017921391918,285334240503034159461449007,4269929250501967152,4269929250499738930,4269929247280348468,516831403195701,4305958048057802039,4233759698275679544,295012584026615990945004857,4269658764196855100,4630221644776750397,4269863279804300607,4269685155697147201,4269863276582681923,4269863279802072389,4269788524017237318,4269924866682535239,4630226047117835592,286549955228785299640728907,4269788517574786380,4269775323435253069,286549955228785302861954384,4305962459794521425,3188794838594633044,2540322667446680917,2540322671741648215,3188794843963342169,2179001769039697793960267758940,2468265085219913054,3765255598414249313,3765220414042160483,2900529274312736102,3765255604856700265,2139341748600321390945778548077,2900384138240998768,2900458905031687539,24794892168196845518198,24794892297952102759800,24794892297939217595770,24794892297952102497660,24795396701117885365630,24795396701117885103488,24795396701105000201602,24795396632935279279493,223678138114639618760293768,223678138114762767283830155,223678138114762767284747662,281713661005989285024939409,280502669871779273676963218,309520136601859309996359059,251482546053851139497541012,251482546378114710714727829,20284846138062690803795623184711062,280502669871783671723474327,2540322671742041496,3693261792425688473,3693261768534932891,30107626648762680130973,30107626648766975491487,3981536151189994912,2540126954376936867,30107626648766975098277,223678138114762764062604712,27303361114260523236780,280502669871783687829601709,280502669691635288582143406,280501489100014571170839983,268413411711666180753931696,297427631382417280946879921,297428516934219210062249394,297428516826132819005357491,481642737188276,3981663682461056438,3981663689977642424,3981663682459221434,3981663689977249212,3981663689975414206,3945494157615644096,481642735615425,3945494137751420355,4017692487531314629,4017692479478250951,4017692487533149641,4017692476793896395,268409573888082166668017100,302259497161586142177213901,285332469507516692287602126,281713661005971689616752081,281713661005989285024021972,4143764709392563669,4215875087505735126,34386910944130993798618,4143764709393022427,288967807336567047101922781,214005550966207418919861728,33945342142012089974242,288967807336567059718847971,3711403721937436133,269622632606972250365345256,309520136673969689182354921,309520136673916904034287082,302267762383909433500450283,3711348761386597868,2576369085911154157,2900659047018479086,3152834207538494960,3729294959841918449,4017542958513339890,2416686261009979831313793170932,3188924607005867509,2416695927988831702742238641654,1916593254474117787731016725012141701086712,267204780931709796948557307,270823144171043554538864127]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 5898415371960061655886098163543115767463564289902957746506876419273804080292850844095884219171200448804946475266230035939287804652255052140324884958192978118981735721808829733581352800525268007784447780843883948038552472529381569021089649556094068131743133680224072495238135567758855323496123906034707119458651496918041653259150831874102544145681165069124431597238610438691966261562250852508795766251242904083677579663188339552079162191441650126964731594364679233262869376594868809332437808095654782088025560620958173066376886306769926905012050655266109512938547349992206491023496965435813686930264735946977536312240576737364135866907208922177494718742952417517551232753130207143581436463890048388841221181919976902987643634898540734832803077100745489803627372166232082965797533568739586571856710703453158913949915821376928183491662333737990285586517941252848333120983293776334226224494237846083994390509140260191946647382944662735460371815347161529711698703992072279111803695015476407186278693346638139168115876471686370044127303949717858925274455438329622872754962346520802252156897755020918560795420557771965671926384829822430249209029549593076027717846493574043255395949334779049851356787692955861764669184543773888845721325623303495218175042726889165861949925116081153605211183503844650820162692521727431659330807352097134584918206323066109634053467534030122412599703609199752711486920128259048249924377874173558810950374228255487392994615475347902435056789844529889560763362898500396458347679156169813982023358572721955269178306587773164159549645338542211526539308558764657815030929542378928911908328301555179119655647411977195511360314806789708227377232452219272190123453459416652074765184494015957269139392010014642413766210241589055605957908080966640251917301163081842472475974230508731112946713914780575718151727724868184328778597901304711031740042355636222086117287504455962161929627770880401897658366279288624152812162164504819596921664674215151900490653997402783292733238107590551971176352255921519179528208959048021315958513422420394305751467300306968260448857053840333954263144244378860753793141669029129357850479304902460009113504421924363275453760458620116012731838003800205214687308797433883767275030424066229040346221837613986414221061286843225460740392776638400648503361111621007452014683357872356704749817324983122664500300696757425847846595377375129863746542221742409372081526822731743399929271318832541430813757454805809947804529603554719283414034857145165747011468209545255019514810674575372439432539853420495060652720811078401130874871380911776662197302863344168914114960927311666370430113622528941112361665875034664810520838533993187631858809257111880507541794906275319309429919647314673235495947585438638469311565994909493136092001623230937075715626352014863579047606347676175300629192944042153547604879895569214848729392194700524091855096683384456439870114796919487050532508105364105728399470457505772625432227812434713516342026547917977966591989722140758138251598724935973948179549104369109552227242186826069898495987857741027681720393389224557781025019741820156087088134135314985970300024349808268740193429148413392307220601536361848531755899819930494750295457330662840417208994819583080503218926663791727713009575842103959910226562763178030568152856368906363861207366195904924211117186714057612031242554164915493051353333973513609956870594735392574997090074261196489674695099166959775410052370865837944625502098647023758993522501644796489187644712787760556818370701173142636003833089503740026404881743820858790726931312918218222659466835730215201837399910141732453552770899305388337230177758744224157443558855022367543137086543268255299445710934341638067250735373456155790229572623986732408720721759650581267559447702135679790217299756030)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [194651372802356177241947648,228505427822291087000518149,19797870205722967851824703669190151,262354761052225875018038796,3981454772028718606,3981632903649836560,4629973128036498963,3981454775249944084,3981454775251779095,262354761052225875019611676,262354761052221473750302241,262354760872077488655482406,327677015375400,327677014457898,327661982072364,393665163968045,464033908145710,3981632903651671600,3981393199377563186,267204779508510738827099702,3981632892912418360,3981646117386993209,3981659301863243322,4630186457182518843,4630186459330002492,3981632903652064830,3981632896133643840,4017696910007615041,4630190858450255426,4017696894975229507,3981632896135478853,3981659311526526534,4630186444297616967,3981659315284622920,3909309213839212107,30506893262559937262784987995094605,3909584115639270990,3909335605341077073,3909562118963478098,3909388385120829013,3909388385120435800,3909388381897637467,464035518758492,233961733657485314798940380381366468190,3981659314748145247,4629946733313408610,4629973121592475236,4629977519638986343,4629964329795468906,4629964325499453037,4629973125888491120,4629973128035974769,3909335605339504243,3909335602118278773,3909388385118862968,4630177648204594809,4630177661089496698,3765255604858535549,3765464512067812991,3765460114021301889,4017688098882207362,3765460118317055620,3765460114019466886,4197726519855431304,4197862859297275530,4197862857149398668,4197862859296882318,4197726517707554448,4197726514485411474,4197854075283455635,4197832090420264596,4197792495115189909,4197862857148481175,4197862859295964825,4630212839019921050,4269924875272470171,4305962474826907292,4305953663701499549,4450068853925101214,543207871757983,543207871954592,4450033669553012385,543220755545762,4630243625345498787,310712679785004512639499944,310712679712929322119511725,310712679785004508343484082,310712679784986916157439671,3909531332636327608,4630177654647832249,3909531339078778554,3332995813542215355,249909873458461736281574923807824297661,3333017807532867262,3333035391397412544,3333066177723907778,3333035376365027012,3333035391398723270,3333035376365944520,3405128181887942345,4630116081994841802,3909531336394424011,4630107283754335948,4630120480041352909,265991427100934532141825742,265991426992848141084933839,285334240503047353600982736,285334240394947768404557521,2476107382894164710101504376533,2900529273776127702,2900529283439804119,3333052994590621400,2900379739120746203,2900384137167257310,3441156977833557727,2468265085220175584,2468130931916422883,3333066177722990309,3693384924576104167,393660597944040,402469310054121,3333057393710481130,402469307629291,309520136673969680592420588,287759176700890805498822381,309519841453954130643533550,4089701713528897263,508035310173936,302267467199971058545213169,309521022117658833593450226,3188911412866334451,2972668238117617396,3080825021809442549,3044796200899722998,2972668251002781432,3044796222643257081,3044796213784887035,2972595670350184189,4215751927169203966,288967807336567059718389503,3333066159469379329,3333035373143801602,252695900208876782455668485,3044734633616621319,3188920201175383817,3188920188289826571,3765464505623527181,3765442532841111310,3765464516363566864,3765464512065978130,3765464516360945428,4630226039601643285,4305953672291434262,4017688111767109399,4305962468384456472,4017666091199184666,4017666091201019676,4017688109082427165,4017630921591045918,4017666099254083360,4017666099254411042,4017666088514830116,4017666099252248358,4630226043360198439,3585298547746291496,144901349133823219849134191889670356780,3441156982128525101,3188933382428442415,3188924613448318768,3188933382429359922,3441152570391805748,3441152553747693366,3441152552137080632,3729418120178450234,4161763684406017852,4161781306925727549,35274102256442300448574,3441134978205761344,3441134978204647234,3441134961561648964,3441134978205564742,3441134961562566472,3441134959951036234,4233768524702367563,4305949251964780365,4305958076243525454,4305958061211139919,4305826106662469456,3729365358919302993,4305896488559984466,4305896475406647124,2436561007091750084027724611416,33945288105411482238810,34979170574622059413340,278081128469113808173678431,288960574339203587943448419,309521021829217316309974886,309521021829217317921046377,2139411874859382312565744090987,295005646843743224226004845,279293744088092273029693295,34388009956585591947121,162180825934747042491677398462119952243,20284826289905448847676945359847285,12982267460147251430062648569315191,3332927624226422650,15416216021622506637667300021321602,253896560878381844193492868,220752525037954970898796952090604347034903283498594992773583078008239587245958,253896560878381844193492873,253896560878381844193558412,295012731402221048802197391,309521022027578026697703313,2436561009454662734114180317076,19960169120815644304629995424497560,1393958755003714060537512396598761583067036,3332927624226422686,3332804475701968801,3332927624225505188,1176138826650601287772380999688698064322472,3332927624225505195,166828499292906827820227497280958906284,2139339328387931393361793925041,2792522055609630643,170160981231656687144048347234068348854,261158971134057100184600503,2416614925974042500290858336186,2416720115655295504017710268349,1328608592659095868902732495505557891366848,2139414284445511014554293714884,2139414284445529079530338074565,2416724939404651450613618491335,2416720106505422160305064263627,295009779490876487470038989,9857588241515988626917533604753585257411657679,33945288105393228627921,20771604161509406837566469771640788,1393962747637560196879402538445858148466647,295009779653006064391700441,49016907208268219100540295455208075800871386580891705794772956,19797820713518136852483526035652575,401550722945393458425514767907887729006456998304651816530874875873,90258610072162339000617069796946516682148348084196,2416720102963449177155841966055,295010370147111142921224169,295010370038774063212281836,1393958758574121378102185306403631326183407,28041321078955369512947,287757109908769475543449590,20771623968550035493797628031811576,2535598631334360073257549316090,2535603468218824695829374124027,20771663611648611601989458031820797,401548312047832716989311311569857787359393247929387415413140832255]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 10649819789850763775695412142510993351007609431864930798871488602654016499853059968925738004023516854284839058758047116669249861269971168094997647510041564347554648611908280230675938234648091954196338137001249676835304561379097113920805333751712460184762373571686087428773382894911958313967167450063080324875803711428855179225754955758372626607330735536967418181287480471672999390659552531355872722364097525774301053899688841644646001493203946230946265207687146478182028002766103581424132419435918703215266459475244221448787474930778507729361049548132027779533544435041167700657455143686221062424766724559569057983020642300546764170352360174858476559585884395779960422345613695503249583983149562743824733419253794195450833961381084321693620881038647059576415640955038608334955513852191963787211425315697225264711858813142541797674132552896598793832240927490198961268922681466266965458355785185174053634036626077089760520776947051345494262324178258790484738897723947776393393792560485475759836723516501087489320067521904779515469381858957220253121102922604878664755389356033626469781970847447531958849260196533328398220624598682281772922522079184841581175154201296622055313116650117055171306044137863472022108141211543115692701962982752492110226434443649466713157650294018502860152751346814476730828174683226067768539246640743600866293065074486265726484185635115954520204971441295554653655283062322762919529388571213330564774529088055475781198992829869470001310382409279142875548620321372821037231567070999084485912926108712295576436897712445888147102634083990619820861481606187969292490602901878886245323017984381422356687958507413069249852268925036443513179995071276612595911612519696753837507837187346858662922098912921304528673911432891082361101698633437841096135377195164851418811835590959703147050563690801916895037792513873432913445425304952139613836066865124866082032575038214654342834842713996077160716082667888752283084724747007877199294878774691577969111587087935590049954627908306799193731953800325296063601548165687774046584875776124758271642302765321929144244881319020974618334448399532297002272291734742324207116425485197016160276417131227280983580423914002616011934926974117980346116255006835705401990577773971976983000079531030330437856316173888741628270573003956380746804271627302558280010164875571731742247573951059868296061701112666565004365466516259536537165660438623256544494765169735893702614347498951206040151259416151720801006722574438127512689459526749553934042280580021627788522294924580416391906133273318590357829509769878336216438259113854845075523702140219390963937741482639167858113389355021432829166735556867249460840826643742627865632511081838116918077631751358373789697905889286529486415214572991627207649907437405889029671319661064457060221003511907141183439952128103153105999517859845724658325183076696854107174646526668401449770893507487770481263219157752555037617144686754608739168795378975775319018364513388489123105728631666099134055383018987647893101830539258379067060940107130021259987489418071833103365406728442406584855362491175952246967572977112275963462250592714271277872551569367729189658314067505474398892259911304764372500404633676678819406423101321561908315703506067466516397495751641856242176229854318538754943421681819902099787709209426694747279894664900373776474753020509826309143475145137567045711090228638238592327766655965228079279651652914338131572914548300264678576091697350880672601411658184529354475691213905393561456528102784931310058583526126514820808083335094504035446585521569474875235739298639208916005883731179018474149775718347943722006139313753826552520721174859314023203773300816298064250610335719335692797396455372893750604075972161937546972429266921282946691125835208396026363519993151491812)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [401528625193180180577661620926860556473647560186124085716880801794,3332804475701968901,295010368723722972020097032,295010368057190227169263628,170161468177813165923924059079623655440,288967954964510066754928657,1393954106114065040293544507804626042175509,15165900695090572202071140444275536405828616216,2367204931050850553443844571161,35273904049691459272730,3441027209423044636,295010370146974803480035358,20771544684763355480449786313719846,3723985993964836054261940633640,3441027207811514410,2476109802223452991498623008813,309517774391616823043768368,2079954477524385385892320919603,28272923431335051363454388256546940477569763338951425849475831604225392693,20771663609228546569633141534507063,34536322565486465269817,34536232504485276041275,11419342826653051267887532238575831983011676228,2436561009454662738513300832327,709457110850014017378176800633736704932205871294464087,2347304792507642404501835006045,34977260795473318559839,1290433157317732867077861960576318361452641,2178967919116730649118830903397,3050356800613450082207563694185,4522067079435599978,34684058707055683256430,3441134961562566767,2535552680641041085551484878963,2535552680641041085551486451831,309520136169463166354866296,4017487970315485306,265991427100947724402311291,106348949735820329192693754849093501058,2436527156282906741717714354311,2900529283440001161,1916577303738099044098046678018667691589770,2178953410826303723212551110798,4449939106989621391,2416724946783781379477882945684,16771488997880953274722662273822327665559748758,20771663582629964478425108410548376,3440890868369670297,2535603467923100116571523137692,2198842661361722366229431206048,163513948826649093879038051512514003107,4017487970315485349,295012729672812405223932076,284125609867331494414270639,309517479982480116350468272,11419310151569971976482688010827401681598791859,4269801719767417012,3440890868369670325,35273453658931121897655,3333035391397413049,231611125804348944915170021870009866334415427687344817907692903368505436815548,3289468959539555897495388151282735416400752519923718460062988094750911,1125515574057992114925753635762238080371704463663841473,24351954225629182443714,281707020430324315832631493,16949894911616990451206012632790385927225229510,162181069323673166053659118329983287496,19797969277208054009418049148829899,26947329716554068028051852634050627875458356063689828777735352679177535694,2416724952243531265129094725839,295010222572907864593678546,33945288105411483812052,3441027209423044822,26947329716554068028051859576183405197247217531192784180079696044857114879,401545499513753807104071049131166306600915452639171908587569627392,2337443590205144230533671567708,8144424393534889733357058488085312772265846981075954730173382764374206059886911649832982855172503,83085188219319142924822189584050438561,287123064924724094276169424281807765924,13738544065495779731172526133031236386482176423,297428516934113639766049192,14814577194800810320689043302770661733893671433274577954249353139584376799019449860606,28558900509164714133691707377107455]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 796409772363716074189565639064846690968563430325965879488714017541994758860974980426663473605305052335367451790016448740975269075493993281957719059901143340072106018276469342228614488354135962946359170862756968562255513707712616448039125654576146119540885809649847927931574286401859562354891700910208099440539476036906682656082618050467314645908665844369100798172094744810009858882184671076211209053042582596117045293270120920251285480691283513914405842212247276471751928205079960492174855975144322969314275720784736150316155673857226755429264176270570098572265507187674148826440087708282592938470254668340844885445385549340284239502451085583640753978510063101051603379042686434410437020501993128322842438245649122497863417777548437222691869669005942486897854901048588666284698510051213277880613735770127813059153747126225654452812806562033425267074005460384795461943984515674422946900395987141590451831210321660238864753230413239581098994796484743437540265787113994294966171632501527843738937923522762789818909985048900290899139460486356946396324663412964144580835534969220905752284423122190714841775684979256598721285743324432213475372163810972564624677989004514457995189429215865940560491904441059120458360845042638027773290792935002093611840447050156333365179742361489175560648238613936888222211137441529363257374372186499097901089837065379211821327948654818006887137813346680606855383674895755659682748067439611381257645590735315305546106841005067643235222141334529372429839448903145990937329158536083459851510541650506108410880630196440783829077416582646441074113757939497982771195091400544201577313497500900247413621210445793611507133411962690675692196177010012141444089179827750474093835080295721941185013176889992078717473846185124837604604243348958743821097113054718369897902302749935329946395246197258139607070604368843850892405825994681094131409558639373242360988321961585844615370912903816252308046162241641422289478382229779849288538350363203277900029147903647230956466510876661813188847345318131606496636632425777442491277536859159822047615791783355406138679866309515137182884967422199128434956685913261854238926903738499958538013946025653568610141691116813527943718443197230441194311706539939067633705507743233091894779211845728176820448107809746996790803287231134549295115300273771405296256456231042009161594956235440716939721601800653502651144091428916357045342099004487001945104762706880008904470150036492965045131077308811591943630939145549279528880336479279863057369051917024623144699420983906189742791677412731683645698501829063663052564940073996467949196352642234468739278912573174363227059959450313659923556464041827551972203288597128534362364554632978367817335289615631803463858911605659322932504767261170945161822930208003391103105204550971165962543103858127180894343392189261637202537043828911772308192632254460356669220804248418240494796664165499556785057929199274706690507113273615783467321275802920574961536252980530026082428941619095506601348529279933822273786965555700973492919090687750331863157950888598790701935905923013629)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [233958488471912458624851263858265833985,1808420067724708291099736731280280286081885885291851657123139876027559756930892482,2535598631332954802822607356653,1808420067724708291099736731292253638334938624455669482643426293047665644246811518,696981374021534866810227271243581487498119,85080734133488141592428278340436247439,14814577194800810320690695437320627294588693586175950438305315877010249242062811972533,28272869511444731174512361165152744933757691492354266890085877365252834241,170160332115287353573304142090535879624,2416744296533735573023362302922,103902954377679811603184550005486919243779222812575883030227146230776387163986548886387995496434910167,31486341422470687767171477701418536941457123943728631787689955166093190204205729570174859102234783799757880003356365848724479]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1307105354896017396396537552307810693504342304856541070931339229657563652967538353714688742343323611133029601874774824996189601591153052316322382622867061555338352025238581030114455782199213722328263487979458310483015518088179644260265397516669682642782794471928683096167251758798735604211840676201030120464894548725805123680848989721034888152629674513052515601816649198701327084730169459865645695439173186338614844821360920772800445101262885062384979672765513103865131708469941621186134864479463944671472388789828595818384442640346402419393782157044791781281953929383643587857843226776309155695612020072057770454241641823164166813333748937605943590125139548606191660860968429137286589275291107852215798662066635904034150894541301039243628311251480261347054056720447229576234474151774922824582119703602205148366983798108327004933545188649346664440089148175002437363024007700101078475017189930610216783244732600148353108544571117270170028852327409879580045048666750474039541526278173538318877831575065394695335882522284390327352536851586833098210020804848602348355642202506655484971549887255910619579376748341022567146781378801853806211619932347281354120370682299669967996338292311986167511891372058561078807140738718685310426076635077057525200266801543218967951238959570990011366204539347924304569569210868297884878232036858570713902665904340105555014457982136733560765254895882339759474798780639865274556467700300089261855592756500403508509267151974357303752201769297384702163884595780617740828531778486000506876184478148995817444040972664519406966750299927205267851898292517684845496271486134223271579272968829729090545442185409572846292599185970899680612261661465258441090765715817909579097890511691639670861611769643243015033522774906505257048998325146701791607329792728506490623251916686959245252139572912925201178792822782664867571350226177163551771333868040213217068370545283850279888319928997913003153623845423074229255736607204248084391384085490572791115673569226326914728066393040531578539693368771255740246111702874886905021126748742801891725164119420624633351325880240435201204079988824868763108833057859324340960772060511448487031670293217072021072686379916698437971414231099945043110410725634697355450437437961215758787530041704138904630454111452815127342021258432008437661733544868105028326678069631250313393827499213515904840810286161774751855161424610938800253937852523174065441403075946655367220615870901852965729665183837857924624994423015009041402662852091486903434092527857507575173222168992691889244156642806490328772259688513925352982529608985032082758766198252058371099368098751208733644251408569017502765126854485351864287214455392815279977122278273560814422511631466743905284263289158312825095865385552493898083950262839199740510555683112829726191177313204450594086676434677089762913827700995569768457237093)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3723878399419406515654096602178,2297877871589615669211180844189,2079954476638653215677201794206,1862244444553102835293899584075640397415615,28558900509164714133691718383453377,121360287760384455311335310975367549847439177336175145077403564847285132520155150159332681,3367337155829680722555200914763,766334739058591863637252520679912258530940036696655193,36454964027177931064667,36011737594704270476637,27747831922914379166236754385323360,1916587937562055419904715625452750540653922,19796830226070043692989594957923690,28558900489821163078004112812983659,3723878398829110705291095983468,2535530924107241687664913040750,1317245581612326044448651625841,1257898213499792208667982185847,26946911690923991320126096382407950989137077567629146170565830097880303075,1862040760769246302469631133157,187505674347854357129499216061991393142294017787323448497957862896406295606523359685658089,83086648750906405624236197271744300523,309521022117588448206276076,295012730825764712262682093,1386570223812307339843002582512,76335834895522817545884864991429680258954283066256039495353845,20771663611646397596335467165926902,15254135008158655689436319657641466,227304325025605711818475004,223669134824562133837694461,215211524946524076824806911]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 53790686600780514740561466182959321166515588075964353469084640277390784303784782678863515493205305377005574384922116345148272286603134269000985203329348761847099046367711897333203191115783920760122296876478828847990626315134379969340706049567103475003506065629617084368421926617749952659218538159691473150209919408316650469843698401107449058794455520474475787627238395868957828671073551776331326078887596932031228220848304030364740839633133625656953849820936897437619843673358555465631960711595497988481691739963643287757842210540865590609106905638732196074856769466939239640597098267596707729240299464255819009386781262238145390614225113253525503941419087686987565164085265929768966498187986203161843219412569367806833757416262175009784017715187846517379908180606419514975822436948567309374456150668725376768001378289185763687824598280731013896836646532264552404480620955296629602228334219937427981356492668082339058891169340630590351907988857014634832155196480903232986084815451925930664923944425682726627791560103209610373075932724584807171527168217308694114999508374453458834209587755306391906803528909618651783781475123892933494068508109616360936626344254670179166927826142218394459587184373865496316911845274849076769976131763056842529556212354004278117318984361492522584287655065118247230328590541476150440791992330470982972505499329019995775589565193620223069533220643485745889807459396489058315879490739213582576385867480282506700287371019561373880265885131471120809602006480687273270712643772829437819517409697029396351483754085265590992393948190838933875259916313287019724624625380587951763558760894138883994535770865000148093940101130173818457971959238501797689676424107701376422557110333397915497080049147879258757557651852299206476344674166747452612383431524886220746030498907308737672615895184259680088401638189579877090990861401260734314479956027702419163778421831297459195769876616097938519434935936084355998768434177261614578733506831253290740262657939515822646268236091771498280500110374582908447394904937083682815774404349045425016445881875802337387884022194578761817824380734488914098515327478928708464641954703236297100842485603235082157040241113602054824148374981019741600271037736357503951003014313336581894445268964789572133604685795570944350104322097697127987074150653620184024647255447110568792460421857993395660886872520775830677422568746055382138944009137721410429109065202793792621482237437190356130167618102305076987378195849091471309091085452577814191830023181746597536071971107144510063574048457450650808035140735938129131974164247893711402452200744286364500818421334536609346160828938733426583566195826691826020014932791947308280455138741750790114386978619475625226107945235588591782644351628540374797857254155043391485030894416986347162313154318020726962604155723388737484683210666006674128337079473381098710657268579178682479827651507136079001816)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2535528504486444589916928034312,2535528504485831964019036931593,2179001769039679858728206485080,3289417930216839442089924815767949477015379499914047488135922696406621,267203747914057069894878815,2265004514635143648297930482963120938239646,5709671417315020788933268424736654777213142710,178940502614072778361292484,215211524946524076824610560,62868275123024976572204804,2416686261009979758746025740068,4305947072536495909,1808393829603316120201270289701229750246304425189028014024797646998697915202488159,295000774993570393043650492,20771663611646398244932978344478653,2149291208982562845188321855423,26946911738643623384355369947849422007425749596834988299195853994243540948,223676071773181737152858069,309521022117588447667243001,1047157850120160717487323326788666752046914022314067843854755111175455206551911759224953686015]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1459448370984307983636561586532719008563281955143655547440616624950022346493605474729998049891694070380759603108736178012386435909259431390178448908670559356477990001495506729431043191441024412481771171685612156310534453172575164967268585393429501151301893661672446182794260810400948543144722872028934934593188659608663335535172096639800556935968101886971985631645946015157060239220172129066412819123858501873081262518251248427540123731360774105536608678833961712619042449171382294869734471493370703132401465641114885784861977274038166255096878809395730676156959914299381084467860332588965064734068237754447518182679666190803897751175018178621353678108899848351156862971302839937561742805448879905474668089528969531823405436276424181028082317048794024220073745394332955714967924606171698390083305919182623146435130797012559259988944920839880076748528334690962092490664660014859966070204623028752603710533649160409339527469907136253481344115790413832151275835331802989519955506474927958359184790396901505986487767978992779245283628858316678095941587107206244294119015212747189649074837292924807136924806352489486709026248740637630548530877758202194275544027952692898236028763348299327754600191309767022927324137473791082552424684778441405443452266960403872889674504787642729279490008406305491338948034010879800559266084685607350246347625683341875437101371231412106219789074420588719613046724771722756137934617916574864724675766389096173425304713244792089154396030329187250420378790090133098093579944249369249926968047835370417450522752799671610303051156256278570864274511492741904942781156705134952105942093413070518365280278955377102392184353441226110298200743322759029223028701935239794667950625818021429020857538635316186514393111575525443160747043101179865329834424147310171299650638711418110065192559951705258394619572391809056517781906561376102903137093171541769550601471491498321714651880636168820582060765235542569947384522736333375109482144883261321102439512693929808027973560293396047019751538085518251640858136678814670562440652529232262051913762679224492077033476693790664644370871677924269666215600634529379165189297039796824748911957914507272117150834305827200609202109139486535108748832922703532769847584283891698821072147600855936577695690754928286144681279422557265117829332232729898565529981091966647506138580743142455416581696469207412778898898360455534157657065161210741710408706328152278706231934797716761464044475666655686587619159938943964037333104866371426553331099981346783124183050996281314425208996964012150085527847483333047629088576079290082955907721419526385676883390590158145019519930727680040006943619064649616239233727667345485263178226714508491806240523291357139571076167530849446488572614008719083410284454842020577688252899619219866551104372149595197375437775136198893372753729640711666157602902040363440469491806279265950308)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [696978714916476474264982386881187235285008,93547078084425386124579238983620977641053162784879,85080896402660028639841881043818793083,3525789856442185996880531572861,114633656446,297427631382437072156182656,1214212565989171578701367990889923564488834,3289417930216741356388267763132673602522764206416072744343781949982851,85080409446566175342656931329540638852,696978713942881193163225410263440180168838,1176138828435552370517083667885555387746440,2476107376105762890976389384346,166173459780890634394043350048433981600,303463109778391991545776328,3733781915305984538622388881625,278081128271184132114958554,20365975771641299059039754670262577,2535598632218290407782499502392,2416744297862549735053052791121,220753077177715376717535448346559567031948200311329954134884964850163903777275,250273620558495683493513725,2535603467922793871793639016958,213998909291628974264699391]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 5953523326059086439680188562218142868110966121465803688695203469703639340498493818250715460557350562986090973468781811963533736162504554210884358027398976081722528258286227253762496777338162693411028731597025373069139476794751872275092019113306218078452299749042881886815437394909453985716386207342244880713049830423074787753050597411943802138856764724153212829416928985216372548200529447514513412855942569601308859470023380706135229096902653762004637246189464054443740076708886874245742019612154074043626347714329826080909998149383341751528799636028489468256048051999143893760590595846196766834007267649042967206849433125924493289366917343871106168005709288484674448749536450775246965546229873033452456322079628835130750782416147431983088901089286724859987363662542484587807587067657637723778061181061313472590877158395435479915472253147648344097715663696008686876636589562470680339084395330373730412651209449488906999241528496081467798417426343422104813630607198843408747109639607934150263790144784287402733945693361952635743857858798073570508713836474315368058804552601139027735388407550000563608743339736720392889444260116233737957220062639716585994260134241325349333572355582659787298273860238360328548372997178327496277164871726078894414402681466617870897648036046025185455868655630919374061061806369552125890939479190381211120372528918389115054644284387132959433706564131255669559223734374758664915030002198866412889187963291949661807683984639689993786550767445466019037438544081538174256058878534197711279635856143379195562670199088853379111759326249043460006734043900051681116067479615814166612980136086740875508100691713140833755912047326516959790002084824041713170334358609764345640854189799558209754379637940885868666264429461710790973993211866995972085365918188652477967520962732424274736885090998335726001028078871527255647576596978470002308277920029205828006402985261684990628891987238342980210003458026063273211065034246227221420762089680435211162959856014461125370581910535285407240533917424802790405289713761255411397239702156474040466776811823648926022005787683492914836341595985291642134462745978883471894580923728572842500882937978232551427160520227077498897772193543715933627148379565030314011005027154685239759517987175365495933957053082468541595805095555608245880500101533555412086220928577781561372876324044891636836814258203756342052839792064654351780399292378275270474869466213099128097427704050781105607816230953283429971234050724163487057896988155064936404644844653819743810240339319246336747292912474115121114195225559443421707986962251640707796642812228510692404822541266236234267241823091724876937075295930537281716215847050176199780055672162139197702390631892553310094326457302202668939792150355252854735661968268442215135852965444365077754311634792731236726170475583611862896522386182166355196190684176214842047472784264309664400280320984)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [26122913731888301885952,2416724941175538743136236751374,227297536119247087384545808,1624356273226471383263620123155,220749101434835107380361920293265539504834729270417485257406283314872447486490,1465880602580131108274844879389,2535530924109241540995827780126,77379812537285981045017126,15416493375809273989673173392968231,58656377540509838751708906903139019266515485117403731002018358,137392037848875990591483040489621365951628989712955,220749100976494617457874407960305179268955988148371223955335958877266388601543,3289417930216741356388267629311867528174226741800560427213644913593064,220749101016942769802201106459487303371284497934839661835083966846617052924652,57850827002560726190829,233955243335930953367348563517127805681,33913100087572523981766689873873651,85080733846266708632088552369308715772,1808376635420367190824378115527998002941273675695300437478534755373353915356957440,1881862310573683169057360005890,81488440516912331826547758967668107009205654571783,282921554708838226303339272,294996200885613648472328970,80427056746302973590760540080161868561,3882326258720210507138879212308,298640688443747394200161046,8251972706159904779941908111781124901233642264,2367161405736433252528250473282,5983416360360925131413394654344909535783265338821486103390,30506011840789780536712614140758880,20771505126306263556753721259871075,18012364437589522808855196717828981,309521317247553995839916919,1290506929471498934744806764433229389155209,309521907597321788165475211,5983224798418316895306099860966515746692591138662183914397,1677034467512700373543152785162905922915231,27586226269962689858565979925826478,49016146913872821088111305519078528687819285933059251580226527,1393958759547865181777098548338891479763943,3451274723113768358987390961052063898643573165636375013401274968853486,3105389169298150280282555144586874226683823591136859937922960814877553459854986239]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 18588970775511468467927074107153598617512301092885780165115547232575460478892220357387374078865248205490411296959492043677780972366065037044198748173880857610844488142144492467509408164862099906555863751675316634919378458203838835263132229022542007945714767153906717286918354257280832942819403999777147589213140345364443999372128859747038693201026331581126502532960631308209538962300259439410821540296301945537817089191168074424017570782519161201063376087215362231972385178761505358350242400446408902490662871955644846301559984801466724216707027795523136484521475252679344655010258761921490070146617418594543527840456310105360587692027581369163794386375467144314273350638976022088882819310746315024797615449923105938159928536923786588403886669733045538651218900542042742173428630885022857222940964609513978511898583750452777572551458136797035854014781375266288005465272251485015773392701863472904024187949398046148645872947703546727363789505050608265057486773567715052440674994928821124884811937368644966200799714193201655387899828990418455471284580623799860595916502650239002373269729065135602940974833823055564408242679852233708240341493709755484190135378200246297126329996213647739224885155730290073880189682246564410848020475238336285567010867101053522385908614642829371208000530034298727939681643452400475296740405062382750011491837248500627427219650231138257176980228677627558833934310645122794475717593837891202510553056981650137623299877902960535531741252454552145192327039891712001267260569475537735356814957184514020489890950724295498219583730698111985617364010313980805788945996339581650790602513281219009613364311865275274260939574051462647563854357497198008753001983812533276255874148393810671945075324526923205909132155174798469161246128113965934801231265106978729168281833601046533589603134416752654543239402903246122240597445331613350421494489056274364110148626211975544749841023815066052285255972818364935215068692900902060488779605885379867176334711978702957082263710458490914950473382291133962615154483239978344261288814325065335979221224740938608655713658045947323427037786944948439571087540090484537791494931254931726333530276656860238722784204427670494020190062808139269892612305368858911661868312853256441648921393624934711455062158552485987266167946425680787180160728661369377208403537260799958185722987428544494337734295441302192656014070376322669769940080026517038240635833434707813633019421942911640555799984807575930914293240576521345099887649461123109679688700201380591206191499846726022324691465217224561407697014755637716160661411334577147540131393162430890427126166515974695191614102683568540816885408399632507671743667715097089618336070249574982675374589121140989648773544693493103302631273432905950777120648267199344980551204687148246638151865327303458168621122677212934008035024846671772568483106412473011734950339375281947941895064825465264302333255509571700371541480192127871402801614683677507479123743746323819936095738062227659882762860)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3289495287613233253367613889609910201108846538088017292197788595932173,10393154581407842615727195367982233233156131874,8251972704830270848738650541472343243308715050,421298182894879011970676180102199503248163786669180078321847127109,3451284598550832845493095677503519581625772753456668656180403867372617,275159607076763946997125635692680596559,83086567383558113670699728135531580498,2198774960039219646396269218914,620406644737811344711961513149245213867711760967746925110200159357,20771663609223527397759881367964850,20771663597138697861373962836724933,34536322565486463110346,309521907597427358463642827,20771663597139435731136911218789591,170159196122080137613480484889288035546,3763492480676610742041685413083,74901998821,103975590020780489202355431,178940502614059584221760745,20771663611641675229852597520715059,2535598632220308038011507199354,309512756606876443808943484,36454765969963087646078,866419994676607,309521317301526822622416256,19797969284462346526698982211898753,34388009956583444467075,10142403245063541571758180453600645,15543174389211310167763952170094546193538574607296532945899382873443958259995871104396,28558900489821162807697973338230157,19482031696802539785614,17526081796417994928203347501469073,2416724948111604731999782227347,26947383641395767071267809924209505651750982466280263191196103242525789589,253901430926938898808393111,26946911684336348709600664090637221310300254323723719446944238927511702942,2535586541190810320817108831647,1257898213499503969488221261217,2535569614457565370476894113186,455783925712684010339978659,26946911732062409408823181475422560489091496681268471583534706861034458538,1808376635089029444639591680211832614428176823754429434677304164732361417360297395,994165569325109050124755136361170058534407061157918690472736766791909763424031535730103045599,1584742191379025358923307437537,546554591785103952557646320356611237692947312775776467345065707499356468604202977829003854595939304361465,3237013751871297319635360964585600485726404646868448333311]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 78104351241058918122603392459900452620340401325355087823707186945343804672741776568303759489294066808602724849302462792244760521558157263778760096441989559277222246472252990557433379764574400223742980000042731410540505942311234932130785458642847621819218710100494721143648764204254065488978685654527114458331959129155025274852010499053842543321788837784166765371953896644727987462802655039512827167646327305253584476968637912914022070452711639213816581621440068514256275492759439294111413033631910459205652456421444727696402601884135528626817796113231446813379875146713732124255962699263622885558400359937224545226727906849463675372521872512364452469176107562954607737036504675718568684117420270467979431576512410362068771229378144771453523617778481055984884586410346525193080020254114393233570699467292043722354700358681116808581115413943771995838763259053032264527702781409357865023401905947273656774092165600327825246901924064555191721896380350791495624603922498841595959534536567489743608376625945482197208953066321770365710906563728239033898593204150319784010397094894497819973342874121407461271064002774905256793961388492228828402413308683757669980346732807693673829250842659672390547314687351560576872257247510911222772947233787971681776314007280123101933584889766925817380232178661937588273080874600080734418852561143249526621296547092333017841497034471996827757300721516795351934988815657784936724822193524563127478838064323717946613425462409199856344608490248541229217289401172515708954643903465872568326314081156023931891480597302441899134480134496137051204848022052860305364625401123820005196846533299938647939803785350289894128856181405533459767375867171034385811912617410596435575442407627720075079344773710842054837739208867240499072134706277540318405980874942415528350899398079599969911539813039242728144810414541971856682555605114909519933204340996928045611688037512284149102210921001504905042082187984716274114288173313455569837066465300319648446198144551660931345410768720551554696442162487897729503959568503947109158184409261058080363610457494462087660539075218492581202784601759347823179753899327149218774411642151891050406215976487619353685122101576811619429809548537847188744858774345132758493693319245176890945160356154378457277062314614858813509587634594808082223951335575169108284609802731805686952828013918384829291209028421981981604898954329410092410347276727470622022443665426071981445857181906737431977039936290801099446241494862180642588827801346158211090364251199246391863037971323504874863384022901905173681458621950543263775560388553336452245837994771767753716124494850851585808036750204659859149299150982023926966172533454894055450630622663610747274717206610589017213136404039353626123870980791672497021400672645568030421980330647967405579929697522811544907256806239510248858981125568296190201168813023473905356983171456017013161383616147513221911828340508215177447700591744966756918865942143745581580997746060723656935921717234259400534989)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [26946911732061605866154463782637707560861709956912774947531420669928033859,2060145019929353439854069304936,303471227354577568151391855,26946911732061605866229293397309109550138744210602757877841316200411844287,2416744292106210750558408724168,3289417935841907330503785358459634138263151909618984494602032501051100,15543174389211309911583575163542583520642197420855419577662149632280077234567675203343,2535598632220019807639113584431,163514841252623290139991638827531554610,30830520495764186554687263879352195,26946911738643623482441071604902040947752706844142698657048061022709370765,170159196300359219305725800727160967116,15543159563301421684387947328377925762783084727653167709648567725692544337341189771230,37782931523471180517344,14814458591126512878547070245084845379058041077415140529366316555230203781571336884210,19960169128078940508553665413697523,1339510256959229231974047556741453926682612,230923870838344153306189813,70000167548182236897153178429393131257933391171710765885326819545601390755319761682206418529384026111]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 72371099273780209843157271591879594397949733179791908087995008076439636871734086366704748085038029883814589935055844939074921877573020216497215001344876300005504325516983194867827192154605037977410787318855337644600743668981931023146525257758122642143880024670663593934838398228644791759144516856520718431515774862584410474834584028874056399556038429665836603600791673973317038415464134896796338128008768563304022403466989337124439034029997781746724513562656465521634678831155903735460904373222994829746498585996358875585649578723419357980001762182505767830926408173817654751679130996251411348603597257604807089769814771623031490283154924935414528623760714486511547940667876439553840211485527193797501204047328070071254688032747192436031122743948519179645861638585040919174899002388984251502081750379532826208352595043877421462968271108650691649641502816785841126420712053715549804105616479034111635437391051373013761913140656453032413142684786967096799312328397103168167040115365681710461799631567714129020712588472208011480138414355686040510315449594909674703720485968131134084243239286903712430946490128148204073185429887781506098665527349799009141209961794867246303483331018547301644002270935428205261132518754619334617561195671479860020646170743291297288607105593315586585469231976579954869602104184592779426039791981107886874485425079544364503469251532232525659518144078386654597723667152701107009863942659896543731356574233846094275939940891508817273588172665108622721742103380898321670617880106525383666517795003559564406675315758100767216530835445759362969500191790040661337021319679370845369816425109473945271697686394773377043326516957522915983264300151617741444664376556970824264733597594069221131356215242747996701976422129303842306598521366267380587815435796698618101822376786097970129393555014201983741882371656906345143388777723625272235018930679849451604752754811534103877444931164875889717003373120791854295336237864668737050201059071139749944728022556599467631856968338813679678063099475670069784726045609762322201397317692599447161686232760184873338557208216327541489836554193723299429584079325696628181771896368804128760735784993194033897243257552450985709864923371695770084627613790863860641909409942446724095874574754248496865358725860507719825859535067398696404177718939922855333959830873006317454129511229577554873493570606064688221733741486426498110744078942467468225567497196245991802664778638069879568685030998330532116720237765592548493205678044292277712635575108983566627341972694779388399434070593028822737815866013821671485950385682620124680374395708006223607787997058238302439161950807243021269797704628429116688617590705381506396641341299176771850472763052081072055798929224456373216983843073941048142852934287665672416530166548459546274797453268460063458838866299110204450742770894149454415910949115155257949239228107516356004332756572802587695176067922865082139161041368453)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [220749101016942770003068358998705734560340582996387977020684890897117622980643,1072658424582349537143467203701044407619657,37783219707650662977623,696981374021416008849682349984063517511769,3921945176271007095977030373473,5709671416650406979207696902906889940396298459,46773628239736340025296322227651976395709397487841,220752635465950833451945439844383642833921896826021772089737163580421295198459,18824235340775347997534425465770242,265995558306801545015480593,2297877869816926798284115693903,220749100963016289628856406275858473440939553680960624350256856044229397729662,696981374021416008845697781199944704381314,11151712112845340789462122867077162191831749009,49016907037657998455871652998849796524757605047919412864012704,1548269698344587679296173413910374451017636408904009774873383591343124142228960561094826807728,85080409327713050205361769213288436186,553780513980172233989037405746609256470256469055787484,220749100963016288824921505501940105457017570014125629097335262459689165017569,2416720115655295451241153581538,4477393133861375490371972604561941132254597304460162365070024356889611527557910428124125717264310948386460159]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 55153290894304849547723304085631449570649851779035569059812248773479830113304390426278842004514464474272309190095913925744865017686015934670615084648215231455461978534251688376321802688132186386399928204708423152250903837309289798501934242167258764784770527106978585143093006544025360594812987653601171449074408916132146732139426787999187737026826905809849366851355512973288412898664814876438391660917516096878139157665863624435577374556459394265959327213655172113195571664090467284272684843308635548124471314878643091643461966658792785840069381582559741390994101726474962153616812903989622827530443177712285141298316025030365652030546352138967611130151862823480613119716780492132895664336021883104347125564507576407780596789129346246748717196228002342365926448670942866534210622601213565108685836570766505074293000037817012818263419270548758787164476662146394775760766675296239193592539258852072580076618030280530223340819787023260954752256871147679213669968458002553751211131532893779423274760719190078580271947213515974436919780772047628013272837346028686740089594407030884049861233785235918744777150989733972914462029262104839376320133643231625735262352373257458145842260672514176429553031730444970066912801320013368313529164666845358694796730847194980007460188523878198875479082489517965697195833338285532830582610512702116956284785753983611645707496845166122498145506939884001061389632633555534016744035653711334505623435250821967603227014170663554701955413182888468838330312539294085754197317420134493000762005030038716790040578735072150490459206225427577551896201298517472306467445342506921277005848020214523495129605241585976881193105435636311702757395600083491661612204126859767113548451973941652998432644170225505982443692810280534740119032584170022003924071966655964218776301642663929040344898749539761807964746207404768181328571401099630750803284454082665769038899023911089989676649115945692163335401790489474115873752874699123135695874370839157833153830965610068093360902106057774680659915597853030503683720256323229017493539174415764865672271223966739716564499202331866736137268212790895863938511100991947650438768089913496936498772576994396532211643609433638711280350318346010602013224560789460060778208673316747783587752432535805298266984751724745560275446371475340064633343252232252094903362803470093029322716218464531892905946438797549638101514918076137146460451668684901890074316093458937611012737478109996930133515726860997421690956124786402566803485639770379649355502766950936499582861877104390435948458422669070546295583948637914322518995854947617641599169873513986666349333385934836742143152057669639551579776509761674567919375006296589717182073951769885187647941577629757393928284876674934643922296295433276960014162982854247077915571449264260018597712130863069058588519052111080325016541565789629404199614035407632134920)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [170160981271161950171347030370392265299,1951196625802976387225718542940,83085918346450797260202215567088702159,84416119897896688413538573676711006932,309521022045592426819375843,3763491271455481050865130689310,3763488851832612105955277460262,691536854203569667852945535539870905553710,3289417936846145444633919873645268670379969097185388019656985697211191,34977260815278487687993,295010368525626155699360570,18699996464307289234306376601356321286318900711007057154359172887717201135968140546881,220752966749721170315840612239783722483483434842049121664666983248521834419011,295012729708867590521967428,309519841453951931620283205,294996496537965968166376265,144231623334843022827551643220410389324,2535603466890064579184571405136,28272842511995706960351547834250827627109948713021760537594022369845203793,5174322840856977451371709639765039052998988628,288967807336604443114197845,85080409585220295445897991634620666713,46408074380889206479417902145121236027346931766132,2179001756642134696539237929847,93547256452272025230042140412008119280048630715257,421298182821136631839303099482892435480762704096868558624510071674,34536232504480978457491,3733749273570877078898041574293,10571228424747354662625285058721382733783389081,4103816282623949518489261861678327824063550363,2535567194687464722361937253277,14814458591125629064047729122471529793053498664150596288439853492297860390804336825327,170160981271255051037323932540065174518,3289475546581722571697835125683251776676289597990787645125843410244607]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 58079088739643564321213543734433661014040973973561561673292620787770239250620061758662830763868385385595939229263124376054858726997288175465142330021613729980719935895057660387187625339049399637776708794952981699791616015986487886733356786273524453165584394249075960434932779584769087248718517065946170903541211483088950853079557865265675830947194224367315663524757509028468849687423524863621307889118998420342178586245665411782602808635302161716811143437093965373069781950451238603728883193970921507799679577855794193851815235979082870404755979025854148334150981232716129885025710142290309363267539351125821434557975833712238484369098116720213817783758808158382445030648985385603959799342515703549930318944573936451445894117152945248271976736592034997446433674156346315723094337353096526441387692502880162799157568929705082479951682406004473267274579586515435516081304562919902463751574852230920127376035387835439289079481696313807874268055185782216388739287908760306604845047939839551467996418307009491656554310702511451973255983061150595987717509183250556415724257849406507970259843682525382869134905062614668765455849859734855055070046797019244970175943442177232965358827169803006577406317543005114834820668799133346670790583785869721836592252736899254814138030626742874404540481760383668013763984878794663908068820890260798365494168773857123173176962033832861672457703092670107669065265670635211553497773804214123422899003340375250870353656095937167759190931644113594859746477683870744085376121176065712241209547438169927056006312035727283753205729152128507228411495797462470660834387764471846847580492674373360906707178937543317802760831909256022263746588269489066584963632364910679457334312343837894050737484436903363412474580183713878832410899328726821786953817010637288253290027044931556012288847187548005939192233420282397646884521927993222148575086755440214654131238859952104564101469344085850440802549690284561126005401644192783939417973686255722913556600133987440808679967913850787876056931010836894685073800983806980272348686898610588114058479445764814774093981439234039275864530593164409392084983972665953932694928587664830097552353374007748665272361389406456203138782220522756697932512591760874017094162400496619072807528517163122644255794811743470926807499233626321839743822792672035587443397171640676869688083745231610260200485984319537948394972217140430754676195053549899215713487528485360316597968718902063366201412656309525328795943647237358736157967439376051827970029394561671974341494386213924900956659092368648810924973013886041584900441557442206029978827277095940905805459883399638650332552376744639620458947864615659785988945344213966114279157414688363446710265682230991403453501972659153356091469569817542072719007851136197217535749951256347707853894707393684857015640262253884053966730809283929951921101445299237080603872707017512173184518093282365631530025880004)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [85080409535697858171204295729114797078,295010368525626155699164223,20771663601974991489778396503757895,1393962747394131663924301275388825364812874,309520136421534974927131723,401545298720225693105494982762541699229489731441594317650619487325,19797493838104496564069657558308076,19481311094466365248749,220752635465944245607879174605715102850853520230003448656349877671299071235320,27747505077725803496247982564267295,2060145022143449258196996740390,37045277922313553991070,691534195747578101651667040046919189452206,220752635465944245607879174605715102834517972694625559348418721060587546498489,287123064924724095604334960205500667328,26946911684340366152797013223512515961267799017109892888146142739369973202,220752635465944245608099865936952043904638145191033713011468680105200057734640,1808405589737082707612474774117193290912085730770270418680254085925729544484312566,1624356272636175504723382130167,20642754343671144715163235120179445203282450602805031188234819233976355407835345475071]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 15776584355474854243571077748221894413020521042914935789704991822345599787856846432026478999836123488221521963117929356177515412349638571671992347798022852577097115769508065064724669378634928261329963834855258210312933434696547595856326161387667922126683954911247734282023754608887199218715507761978659653177604456050707515263279499628081692480670424745957250845767692669772471516826894445043185214398054460615971256993074542634424220277135509541632543454946774979552824691434626680015478636886972023141736112591635743805302490345742509520733795217742970572906284438037553207617510656491931925745943474830004335312495894101975095684526174729588247214305032429978168367266383405256674816363326134008776500552598160742370186797792276925301717406970382994776143718952452077218769971386145877947032877420044322761555304239761065336141715717810683377292836825886150202943933242934789231676271151539653093387495173713818936667402866529166932787316499265565483873394691384655297371867485417178853888849916551073528611383175357601622392346988443196035870471230022169592654256244019570096346709999217593650617049214509725723769260833765630187973353445051158365676701880005111791218204479186410721308871450230783834292770402697525772561446422713196172239499213773065430403882267615095464684649035579322811944677586604512979924618193567451289456961517172416174962270387719478676176938406573793929006457052346464061199167468599771254083123080239056089780379525952719536653257675018962974231792964747937866305857519217135111864472257469548911304640310305988811597455750858481898626604485447211672280157651381528383526833994625292832585755975741255416348639415706222762747375652732399528728997926049595602664949542831823941758288224412229538108591976075299427754521280771333018023748497244764764432273858476529298443490403576662749137911351613292112521640435565852680989104142837463141055926099773140635299933559001513748131478001032575167350026061261386663133088935253534446581796095664588484241269023770966534954014056690386418467867080624656847467966865195477223602484116312086255504046351630205113442818863572077620591680918717525591410413211137490552420799955047284672358439601968148579193202641216463042550529893142336909752871589047280947532422471187809827432052949906887378436522548830023799601130797576989605199272241533670354994860137587115993525406754893557454498536369179131510048664811559307551756970733866319595230169661184837037257603812904521658862113817667700781380587295228904425794287173780916391745400128222245674908885455337018277940736848953786585183247309233979523356423771174873301006736903216031721970243148212059679279910967515518339610626006569345585482489145623113185658575095608836793340899242534941198275630436175950944469379450817987274007909936057747157813707784493473804143783545367159378129585983007667473126007886623920069388183156708357909985923356294983806313839539788)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2476162995254988474420257281651,5983572038788865088123161797606243761160524830465726404222,26947343196526397168930563306361706888979244713699409100148765260253648609,1198462580962195445604309554915,2416720115655601801582084773604,2416720112407803767952223393581,766339125169239204992751858704702354905232522202601349,19797969265108021131307258585831305,20771534832029731627527569276622733,170161468306633891232992272972762732486,26946911740294953876742692146977132804004786725407232378607855664921729021,3289424530916410061400515560086714592340708547045373007347385356408830,2535596206102581855915159148543]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 27415947017918424730069974296111070799177149216616497010820318850795796246496587527165664946390163025281879449420804620879570513457981361209591770295152682424683475048279077547323796679403090883143871077124608259526378560959302871815857856605144130754428305194348954686520310558308320578178596465269582868653007229401845720442098690159726103391175864398150290200350911721091174459172785644267520438757772251208803390917189451984900581739445522515338928321900270503398331589139021370977242706517896083809158906711598615705033085460373493286201770535741527384310106639528621698168144487046626475857094355850358748540639980960945325300766743154154295076970102816711265188216697511534472170695478347039948835031320279339306251451162752619575989012339504680886255312027038038632506707204216218199277284434608110853287797404553739765266007740828492860691982670121781228444898905056931793890768520381700599244810135534029359715827806841488096589016478287702955495068765504048254977285437272499386295497911971648271767142062106826185271149689981733524577972857972241348894924367947177862749357734558964264811231318163682980063942492733664547829022389536757476117515113303673458969640940586287181966285646512550142821552732564011786561145208149272748981407206107652793860491355334696247151237581739978873340731163338067995914618246981618921629181153285966344152989476408214587866284759581995557929845663453658491718059373017472751066100016002438152376590030216916939113678613138267025230701654781236427205454817320864272404868727308713370293914198906481968455335060915825325779193842061076997321745908738194517991095450273366544732084549300625256603743144844650484888068080754742396834061125531947188508360796090582277506372867217764802725692387407523681000405514543471215095456258969413481608684850840202262089384068080641231058969706364507904350439409374914636473710262197877348832367322173824944126655224054850504043096587747899086181214090193399053936403470405636732012536451817549416535751789708841320431591434063857479081154787000139385053178207711579297742924438486955993511800153829921596152116383203988285712455459391300971357594254269160044610814264786351295394038811252213732995406745391607973273692561186204192443524854420313500026175631752231942768557975625998197527889783486272495382332382388924330650963627250689185299137806956809072608892183592227067699719119710189281772515698203568412364490825400472834995351815863229059602460252766431885610900111184971200077107526836347971415803999206421851262346533858226685417795542822356128582326915920455293042334551935377489635942000085479176908360292980510889700947404788205274421458961535721368933183884418943268525953099400760719881733952764363971002030481591754203645473812748920374927440476440740723590921130831627712621169811114235019592)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [309521021829408666232444936,2416697142818636353835506489353,20771534851374907582130056791611442,11419310148911515955226479741719239709822769210,3733738388515125134889763362901,14814221396458580833988380416251832812890865679004740998968820729025067539341553064093,2535528504486444453575875582121,309521022099644417903319313,3289468959540242455497696069491279955868915858437979655189726348532117,20284588605422479766244762825152927,170160981271278016495393566037111691746,303476393019532904718555619,2060182498991701489093278456292,33503214829785167583718,20771663611645807696890254180506087,113022130664,401540274684672783458242775360304434750977968033011545229079501294,34536322565478410050031,79292039670351588735838439290981634215997428521471]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 14858243171215541253231234899279456069137052449792836794446604858842960816870937067154906038098628565512642495116718158490953091679144718711073254231384988260217520484037774780113794522800407253144615528937962690040491826110626211919873018400887657131543709354503409560625138169316764864982828756103491818357028268989900172156562142436490255433796380592591976704993914307622705756802144616550928164131557181938074941004195702394250671599645323973169722555944624666590374783564351682151100220427382385276283191734090332499936312708491482206966369455437306817654211810794275521023370890912274019320497259281303883262795222260077405931474072996229064100515286704975388913399518041994257202932303048719297059568036457549986244382779891499358684041566950049985434221161923610362512795707088592240660653435090215665977752781081430041206892822791272745135349640822913860590561333050895255515963175244942019370996244405350027887117380422733033999336205686534500358838830771181873495751447646787269320324529030677141841303381753071474781581091508732813979431803982788534666664978544369030028003470061232778741027253620847523513017362213036249921484363683993161605245956022321171889575336755249406404938067172743907687630118454063817769348054743301547742584872778862103593785523844286577616769626468560172723675553032803838943656213413367031675471090449594701365529458688871207328684844582493890897881046672553375401834533277393312226087420780157694228044634178098544640323065006602067787798623957748157573919641474317941651751194799318599923600057800543065367398409917520309935475193046651549829341624940113870722298705371129079178103276756492022255431949642490854355864243836916609297258821408090774962925777785167243932456424808192211367090002186816204317607763715292956392717094826334494479199588825578997776680315233185676169339642043723208421308577789700344345984737624761481477253850659963570379269699597363669211583513904093443304087162079402002656572602836609549815602302962228976431133037016540292399951094171906298186149413854336888680745959347440810837736874137260722105344317451037637355601146303771958391022797479974193108439452280649300694528409477709466607561070466159384586344769763249871842046133624690759871320195354759756825810449536294504812861786004364714174958277399920717048590804816622398698876850629040563263537363357189494323983415968642669457631650983151061111261800702501779582031707333189946263549342639787640707412841193942607077377747797834529527811179234548558412360002630806845203928438071798096449368734383175208828317484475481434719716930346533691807203949665904262596549301491221156728817902891577914926575950783832018562324750624530169461522985936188137980133861137512023534831338477502396983509005294026805707185110829897603042984346102740657910849365682181860543300526368974730938260321815200524893912279053722924114700877512128241310851602961099454864)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [268409573888073338362649092,454574999820965605759801889,27303649491976601786942,213351479155282400882202658588556286534,9244779440161534910760419624682398889352559214151657871947,309521022117447692461955821,401540274684660810105989700843733910252468827424114885622510279414,215210639214477000028674807,215210639214476992512383736,2416739458616847929026079775532,28041284905011002596159,45677323447882231404124240600723750203671578041251,309521022117658816411425700,613532320291775,1808405589737015273189406940094572925624521560096370691152960798475227257222093812,680625885469952922577183084812462685838327,85080896432364544363243069945636609018,51428000928437790948527736394007511186176701798697896490982399]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 60199052492398756293158841091321009137000251565666029976969546170636050232835947644076468839988371341457045540998983351160451640543403628777117247872528763790008554306772471183152737512593179280090423326224864300394338434284626976190869945164645168497631608803394032893604288214837016400103447586272428680002384814377032783942591188906105760963083062503300731769460922020252528480829574480300196022531954139642197479506433874301026606854130629778565806426952132456422509620836789473586228811242249410915917645087035177550862934682767699831260219243911818245858584842968768895479233458997038909805206651607215869032723079332422767112546137944578800022023590071680654805088283035017988343982521241988640798202782194991811510053510943681419401006114974589548602774691431403989966384510358522691282039236023540665710054901193127807739253956197849103687515490006467432577259078127691906954903648602326759320151755491204481021982131127751337945962768243132662821807927075827093738309441021277352901067176476681324231736205349928079522334701698154527862379777104730763917448194647826972780165146920678741334171900932908084661561090435240877816426284052578441196022599963642974663462279031869598057137183342065477485646701113991777281553491660412471418358613699272633968800190072598326964040171274597490435007961783438337386102351076726433007889575243072656102615961448354384721843520354684075081722074166897978607324364167021183809677605614673419813690778923065286551341842207894597969847150491212661961075373762093902113580155287976404843634084021993576356067539048575370880752341524633389967826060651938619154014156794876722072154776972148085266142558072101410176160626869112259466573707105140797739221162699772608753971817427490870945717900720458288111062503068139065152368207913539096807095354939330865088361549877169325176093626828756902888711942407581325628672466079320185202006247905058108924632657277468402102066821589076970109876266713160639657960652036353039306115481059486453617117313178625321837195031310120146704354316249697003618896338840414266499617569144267687661531738117158282457749281357405324889163448131275826118796642082313343848614167326177014593100219091509774375389269896227779631455817451001661593053360239251629875033886515155673996590378391377239610355541705808464530561587153698171425757454067427294905231261375833379324552260864902742763247388163839483591391212808681046920957756637747161497489869168128906399101359515099903854159401556545896753637395913153374564908301196817534053294202659160624103224068463222883782163313339802045899918989482446948574723206604993017812895104248218441334128211807906105287241903319030726641650476186886728085950289641931965771766230505915557381996657060279549957729593356982211150225354545197098252137104455513020051513106156537232159316918352285237069054583655029547973384756506194045269919615046032468942104360472511244709101763530)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2367165032070413620733193903108,233961733647573330970902385238375160919,28041825482103433354330,2535603468216824822681478061167,121360044778504774445805706210765734626178246920483866631373709688827510795587917864918147,295009778193780417133304999,2416724952245152637959419878661,2416720102963070828604433259784,309521021829217316310244624,20771604154241683289124838149250323,406488642565435413517753748374674155184054856090291872822654197078,10973295243604291867513019125582894642930572645,19797929651026763782930492106104167,51428148134854339147242769866568931951029703061974373897362871,19797771112487695916704019478535634,2139341745502133229442694798811,220749100625969230429641516686393615298990052589398007432203508075073425006079]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 77589011735426351763277210450654172884439488542068412784840115944666325413650992421210160520961997755040908876381906940695541020863770569385949409722461745604044771410960064835555583445028995672155959505802399360528018162952011467945296210815315540568767274464257317366923549811799146923174950500176625630311216289652742011209455985926141342290597891214579079362594951932982320547315058296789995518682364040717699209913120784223675550624117137731429264127862015858549743286080575694609455475788679079591245185795618487026814247821475978162475004982624255410547809808942881996871144638127400427708605726444985130027883654405421517237914419765110665362237615335630473451537803439386405540966558917770056112347685518802306423005693917956480000369986382200551730632207045872265012798026908073527662289066856659131331824738886694924397661615702440706238471475224833220563210048686752151519656079359814212159664445609366645692203364239845540546747613486245639771455661145679759830410014398783046412902860410695629652848465517644294539451037354373951314261172164209589944896001076586421537163406610287498143548027086050449952838024891008441362724342339701169613902210913876812252004435690320646285962858949936033677544526217903257311235751880430106006488252093644526488009235415573379279074364114296679879548967121665029745334468091506027033775296844102217459350888156955779315427449296005007992120078113465394584067206941918139233374356259390139510571078645523027084195835415091706557846953786486375391239629378620115624406183871293573986786437373766876650370842596083189179565954578904273650896236111333375841856321333562275682975262660750721540243864258439593045609183333781673009051390509454230575473066628472282586341774242500634782515861621076142485477334721519102180638025472516044874767160425002920521557219530846910468150032521317137921786232880977694591467443902614976192574492183417957942340550843790964928415489865786900081962678277592834626276034745313392374348815089833696016503507666157531691891449775641875459219756208822249677007952922881129291082182477162048599647950681094316615133454877993416173171056466936189073929098932892326582010514738594068813441180434840033320110295312663554804631252709746888332553281941011814147971249153854517763059345105191845335647357978275923598455372248394556670106710083320272918940499522352028530874276682044995362577725100953354451514946003880601027411426727522057078711591150589776865759699811565252943963857151695718238596457041793468596732263762989420915585183984274151920411821444389450563771221347769981214456239068267359922313625491202398637552858883582165603912765731713988894005479580455420682055873196135216859830374128233493538303504847850586479514421623181617475902462631239664556687280300716236245032347997148909388292859436118119448991493284890204606989323430688076012977530746220174181253249962892910518161439144)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [26946911697506009451325218893841371638082252432694434230065085592331771392,766334735400812271697976843035359838875975578985389692,85080409565402373894641550811883789950,26946911732061605155070545779095724471786613037331887408370262722652561233,27586226269960476249261733025832890,236630168396481928782963299904695984083,26946911690923991222040394725221494907852850412763490767530766138937335765,14814221395554396835099840374276372524084347429226975424990649160591058449970271510501,3387128480717757740762035609579,121360044778505678188011932260159653277332633235331917800220792871980731327302889288130559]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 60392693183459263635972592018682729708198901664546665331741008693914034081926406906648338062757606777502160680788185134238929396807405689268830763610045545178101807204239090301244154199230852233472843030571872191612498049325335492043880972088646014321080488611556403099265429063208869494371360862957953660486832087499225188622383649725174721213693709348409108667511019953913443583630482960344041463031114257062965197569795608042954874130723336142074196992411509969200375003235741182020275353350709659051086105840214830415704124498816927878631692033040499981012694001070334308227571183993961246812174860172238665723797991943247697169158156942187832879021927915276042746602646412870379093684113409073171407920511713631001000508139844103736024069671830055129830746962951797407738206280452981498861258912782916853159020141479518476967913542409493265963568791426890487798640610407162856075609662544477441777498791720673559670613071329502338494769799855874188079438020567023616699830828284034374136028143088463433929046508405423870625885601977590255362235604504947524358030527883248328525088842848597069169418760815864931435189428341076857475507321732148384473590085738677401425969717629934559791350020878987075790472472220056593456058673847606663176754645106765948486788336958899224617740555904599616442728571456477084383515147305344857779060199761290911850488558137687271231647396967725185230825620026888747976108052394753815957749584808339291678789322875193044908687362700646575543182412344445336684410679954207225410564639661681590955674071415680669425022242435608794672309214780865806191714605577606226834781598093621158869764066653724763064881951262073320999870641564363109167430974564258661299039659424965070689383125796254326553567075716667544354526835529710619080224471254504523646767417643659468996974590495273773359775969793636968826393190829601657908314713659544483961661270516417502574324244814568641055587902271210614133938818543757105061526190967253717192026898314286505988388629431183391968848079268733148289193786930601027170711857879917520039890729729849976468915371566207621700030075685775024947108835647779386820962652236600249264053359066572294855558563580269071712306879889137849707653148956257092170228437708386759509072818205875834001748836184218551185101693839102280469934735628349161454933356838976240499636580876545157714705039352238084416093773297795055688967483199642471019054645210751136855962402502174645343400609326674502852155991422465522590142269859528443956822558291672961754853066725070111696677376432168116244924038918649475987785320808370997520348529854482768707579627871649616501945608303172145882227356998631960306795510060106937126396356405774586343440266794284461971186526172567969842564946785700958521226879314602151139361711329119327521479030073277033830943596374992303865950761108601728613215987641)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [401540274684660810105989700843733910252468827424114885622510280841,401540275199675093539072535065650507976529136262387040078514249866,3289417947293130850633514921696022080930628589552566097498660797833355,3289417947293277970205438047026424482245235019234193496454390423642252,3289424530916410061400515560086714592340659019772099851285379622002829,3289417930216839442089924815767949477015339876161088615113914715627662,3289417930216839442089924815751613929074284091472736118578838564659343,3289424530916410061400515560086716586426101043183316691187541985353875,3289417947291733214700245231057199268441867507577105807419229352648852,3289424530917194782927250377136696392814262900406026133432934834004120,3289417947291242732317356664668022270597476486306434305148943136612505,401541080434132087573305122080897777385334352999523905426170470554,26946911745232271017731432923933065021899489918666830751455658999919567003,29156265986773558179480797029887467376022553476701696773689649708642132124,29156265986773558473725927917907680994950978057778760900587589029335457949,26947599316020740221007801246744297283578831047551360265584535539550675102,295009779490841290212008095,295012141034357511824367776,294992658894565518375018661,36012007788691680157862,26947383636440572548320387236301723935972098930215051148800354646405570727,295006827147074182463676584,295010368921936332549578922,3723874771755891354516119675051,454574852319145377717313708,19797464103362676085409838679089325,1808381164843933274074483497452876233090734846720590093184713389272443722307887282,411052636774753270959333555,1897358343031383293717919443268955424622931861967043025316856661039285333024727223,2416724938666709575084342141116,302267466641313578116735165,297431761831604795537121470,411049685295701477432811711,261150114426746624975331520,253896560373899528607064257,231611125386454962033221050673499463512198149356432771407679169916898399117506,27610274805100507365972383985472846295305614325528665263133251818890879171,268403669200385184256385220,309521315283707463119888581,3723985993964926137249604329670,3723985993964836027870440349895,3367348036162075268630511247560,401540275199675093539072535065650507976529136262387040078514249929,401540275199675093539072535065650507976529136262387040078514249930,2416732202847041974098887893195,3723985993964836091648558129356,3387146615047755792576671965389,19960030464274294592935707227742414,3763488853161210035830299451599,3723878398533908750318340202704,3367459261470054914375728947410,1897360154933021229435729910706680049485177397428434888901529923161490354738913491,3367459261469784698387616653524,25256504008144043723955280786694512845196278369633172456839634270059151152896744710357,28884102429907475285752259675840727,28559781940611000341638938524410072,146889511131710429369713317867240186073,23123214749892437849155330336514266,28558890586300848794992708804436187,1916577303656969405683439996322878686453980,20771604146999492466574563649806557,2608784935439923236923914691892470247922336433282613400510149948914735392418586846,26043852017422370708912691553788127,10385792185695836846416494389256416,85080409565396324542186070927821398241,1203318877138152492454736826637942705250530,16770857370669050137290785313487732704216408291,148219307371725046228104183661603021028,236627572248052661368698637317915697381,80427462394501091991190860925938229478,249922448552422044208484159472370606311,16771488995224119875918707318928756670702837992,11419310151569972006240404144317350303599649001,3289417931020995094062571784005306806426143128542894070848067662864618,1897358339165623369403613797656904842051866286521662311083488675987546270683521281,26946952277301331133859540763548281179752363939767532483338934649388163365,3763488851832684163550658060582,855424878403880,873017064448297,36011935808072316903722,295010368579662763821949227,2416727370096323444484454768940,26947167956869043442824782229481814447924609575193367052289240397024682286,309521019667412536605335856,294999742732605970833006898,220752525375107350022685214808081140016497215076236106362688853937730706039094,303472260372298475667939640,2416744295796136129417184698681,27610274862703812836757811271472233183674642202166130155142358038626066747,19797374945082298770737110750388541,1238086335987229891461845377343,1808409210449225529730082159984133660082677675029424991551508709481270280322441537,2535582907033158461037272195395,1267796893830773849479407362373,186766919199930102154062224684907028806,658855788137775564083296878710604113174856,2069078968703216179617081740057383867670857,85080409377235487480055438725952233803,61151384498883296907039192653349937485,2535598632218290407786259177806,26946911740289127941676575989870570384573365562245566736538162039395606869,34805872744225563285568462200529238,89161993031765821239191173218023734636789495259505,27666464563740175296339029747851695,26946911684340968656477908687679404451315735166205970928125332440020836814,1808376635088908118295964236917971796778426797357963098114069280484615358222066173,2060145022143088970226807103998,19960169120824499948868823400374783]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 786707471528861664141934714242638274859585546420809203809796985515739448990863502981498876000053312509261081023875962301034390262363216225798330139033878148873137716836072259941726748441113685344692736540805036482211318076454296314127237975416564569632982912421847888569834903424040839528281203496526324026035080454846405681380022705766403496384534798846801213183233092596933359075254447758467054773618846211493414013418531495980713621460116315936086751395471540295340754938958373819371286465409595697666400783606117489340806492273086412452486822839068549395711743185222110971901548376338277398183849630426567469307437405873191390126906186845340772268037452797760041669926681949998750078302194087744650270777684077301131219662980402979701657309715063738102546089931689552530561242443577753587115052562802573929017872033905863210430594976512473946112956122072250571788650588436513765989233725769153298126653291413914300674776188435153538801253684275364099168714655166573088646855348996338233450794153769712707225047626621618346469208248241280059910778169053419009865638304030435441873649131080322383802262885205857745639824637387398634033183479900417921779177118011013619655877788224223696016258467579030388279295243868524490405317653638178071835286525986599793477375400721745339367650261551979439640592469582306497500934934075208194662105897343300995029188396473262112080420852294203449329830596253777781942859387541494402214612692852241285253914049877387452461803735478300850992203733685596730360567174815196280990602531703595304200141172988522345486995244553725100245493288070980119786685165296212877723078530363618800117570286911894413625558079196466717722029655213293846030457203993815490091980140835698851931817651936557955016706634332064544599063227298793087989578319682709259714536717903856618106212451318004111317195840182888309061811124971541424025233338213218828814672068401938624557729535359370395715774159940483755545132334364024985890661293154913166915660109612982404209696306395597294340136269924697058539544187148890394983764744652442160395361068488760164770919120379095102939444740651759784700250234461145289804894766948847112554682140226430362280780970394623144470048247871378100735693588011309019456368717195837755357687346691331959341224893222897562666801287718316430382542643934607819870178585952037301899394763494635824070618602451944908173449864293304837370477544654180047346560377173297171265185216091182368256975730853444197009102137439685435398469223227991009683354843862097111155943662392519308362294466684660954377704694099737435250470566226216644531573866708031120786688086474319035332817055978797784483747705165129471283836363490909349192261406628977396695252869489375852700624717781926106039331762441141835774155583761740348534330900386408011490680696154689737223105840945499018205063385948932318260180481450309080946098439374429623047182095610005333588729445217896751302504957739638018181083886801319017948962811811098957383409018357320076763481209928532968456019875122194983866211096826965386843167512192079758750396629878544244874766237556207530889272877936589530195011906970918086967856434369591687922040655947576316155501203166107141233708575805841958182099286210)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2436544082131896858645331501568,7847215299504239781779727933638156974327260859991584825863,28558900509164714133658722028544556,3289417930216741356388267629311868192788224634258644453071963753439789,220749100976501202689979778309298996975921225751609446293215747547757726294575,231611125453869648287143756591509187122049527688579201574280690362815749710384,2535528504485291532071268737585,2535528504485832034396907987509,223678138060719571755393595,696981371668339543485387276937086194049622,1328585323866472088541804831348486021374561,14814221396459022653586132550599133323345070093488609993563927941243843271875075924579,282920816586862700989276774,10883972486082852686502793218097122847910486642,19797771180192264253652718877041314,294999743326995349807456932,2476167837747515523350016713416,166172404917324255171428442548179722955,1328605932093060196829098350827722410615511,83086567383558109981278849196071117654,2535524870329567509818879337304,84416120086069619604328332739973505883,33832327020620519832999479015531358,994165568960858611121414190106757231065227684579576613598075426662429388608931607521733796756,19797127383665200780981899996652437,421298182821136631839124682630938977601279301943520797545938183103,33945450215193973842880,26946911717252064727663966133971876249177793240043417614904024714778665960,49016220539518797602840351786334990237672444576643519497004019,89157175727796318764043559093806093937462377604091,1393963412819445728221101689413028403635199]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 28148891676556492986476657442718006584874545081275016716945010479578726431684401427996326036067035753938553337238158579187284053392094395856229978968479452506263862737592244977488538795752821995122275548455593463775822162302731105452955285058184853655071949976930244034141757514541310092683697670422685902082921838457338746258249193600312919115121435969517323738400446651609481552032275639742816703183858079532952759552331495352693676485270985842656428132702874179736297804035640115264067551962566471551671941178054078015064595684075700380872036664420170571496238386573801629300226008247161156037188280509151990533896380713882751879678221657124027253775685267811985030666720255614022167407679142010083061440657122240109637767046812952380741368073761683954354693529069842016267041517746042685828245218140435572303479757428948305867274781393217741134838138781290618447420503637529556868511752401004431835170887171175117631892471460562425522929763847052611571344000231939518810651983537968257659326317004790279781808638806505718605019957483150446704944211656833166599476866060283590416528103712792080700991447845721614443796233297940859609588463531941728306345846226178220117439396204991829693755192452347518812907245195667163016089390230227842459335513765204528430311555035006976804786308550801790119325619788463610565973340895606342322548152321416855958843334252302397702361575608530469891066746095346809706338129146228233759322618835509287358655727958342661565921887975405446849143421856734494020854028836126045738531563623543065792380902966063854698638701268918975127202677081980794766910245387162245005897027420058681292914348646415446122799226880858262895140909621783824296635753113517754484407791449216861310689486902558466171829045035730685853085308044847574980584184087301142582814265749351390018474603743347345666225294312326658557310150926140816143479652951041613966826530672129309082759067186514107403667153546096209866215161285192675054582610377227471983394813493510266358941985701186012211782682106969205552467980448638818956337319907994443370034516891098474999597007324053093420259370117116980552698073057419817296079216129001093393956765472079666651467721937584635058410800890975403358008974498513341313608585249230703370180998023910619212358156087675663597774889831139160351627595913079420601483494941946788802032435681212302790308473855154075457337034577152074302188971845473120115553258524053715592295499841320011423110954289463572941900491398473249341724789240042087786198158689930434324145189927642942301313263033984502438844278810055078463934752417097601670919345283911458209517913228424211329355923952608612549275970399917518891862301286425220315379010516420580107216913678367447732499127933014190843944888098210789658830471515016719152551392913729143662708478665082136399601830667783565470177999681388351026962166203373133543173613696860072215710821906192643015959962415589902570713378034797083954521524949738938167616143560931456797649204933)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [26946911697506009451325218893841371637417638484321995864241559511408895049,295010370146974807775405135,27278990980463600017316284643783635657223644000764520275008322601308546129,84416120086069619604310258960319702112,66718390190692011609739175365139985903837223985009203152473765337077425382181084776275725791057568877,3882333513455899959616433579216,26946911684340366152797013223512515961267393289687239341242125556218488089,1832367668261582994059498644920,14814221383790618272380121472268603900395707589937021276507422124433513266894009165311]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1283539765011160240404973892819889179637985825925384570169280271210900819653470859625866948720065857920760013498067005754602400911047192976204130184234675414437246014164848436035057542539845168020795993476848743179225798672804549601199179223182534833857323944708398780547018246572713961861032612992723096024035631816245409761976113483365243436564686180609637916877714046707808599430487052075738301436441716168041291237195795425849932550233485236570950643171270873940531627225676599104831167486201748234319222957591422443343325682779341254057425767879431980366447227208761704355433654762812363169708578500093175596805775431576655585803488133043130819986545772848009545016102825641557979559942537071306175434556958789032894560858160869930005247449800666629016125063444645607118094578503456427088890027712413091699098917765066339910373540141329307596890437578538223931204529976865205239683842227031306574849112290578927972293043617001143548858440005443973585858743756546742123839455487523470089694867028053398934440147468829000503965852732748321317466771877776177579407016958618131861167843633040704653641662635851866526836523551367044977910041311267046251547039639904667305659319483500748026916892226471372829987034099189875878836135822837661428898043885805731241090892052394290899222928982866417962261059809114063667245523570483594565366527634784761794344212656690550366799333385931688102374460859901255313288360919108426781415315315643599162253879238442443202545616886287910542040441733336760428986639658809162573171216029373775270837506245362711667074956425074682748831970673025647397509217546171616007278808046344369501817646464250876781120920091999895874936925105666124653530074924896409368956854078522713387390694788637838983399829409587186805519765351505161404896424109442997676153866034761192219199692263836611952681362770988817738133478096291268451507081657238832671853638987955414435263039426617974004338180519091288483387832835002930569160789898031812335824449626668824734211327638638090407389415856743765120352814101763433478982686813894975954792070934283275587638696903339962568807525278633146696834214854081840352756693194038430367062725200374180118149046672124717684966278480118534148596971688194629411089764927112278542087081015049626396858808316991351769264106303505095147346898220870950679064265298629082085270313167826692179723946803315155711822121789259552272567871722494536656727910524214625438390626042679828071268429492148308798891182277870417752065264817098071902369212381880041959988219325686835925017634630245552496785918137981287269324880768810124719140288142530222943665573072057917111130048988061143936462545440295942250918550541259812878890027494910925362058661014542726478835968134961399295225542661629357681264834497533801335683330831322762943440847194769829120808974336241686679279835443343436235191427712704129)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [525619979150931,20771663611648759716404789316118116,4129879201086446822857483118279,2075214988233224344853540931817097482156771520015851207982810879565255641844311790,3289417930217329840663001900186288600122972190411641689052726017025828,220749100989982823335917707230686466398804381392524900803988535773414279243626,10571250204810975675878742802990241647868667760,220749101003408483568883218279358175895325029887614491950984217538098914289529,28640030157249989430477396732700541,14814584590113675302943448844838578749359837406915081429306089185774479543774227097472,1339510257932844314071214300037444623132547,302259497341694917129955207,220749101003462790843557972985215254275216745648348031062260603913364341942188,3921922203876150990060539537365,14814221397363206301987138195349410515507707827198987627907021922406916122987863631844,2582557742939214220796611210075566361236177002321990963929171290024240757957010632110010406172650306805365536503932282879]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 61526674134531385422576844249363053311487284129213784323303034509696447177069577142524898707689473146669911006450961360488612583174000838646934154360694829298442182198613912010397882437441925083271987746386473233636666659141072394689150424109064076334956336502446917527102697316733225249658318968934546138100863898085825957831721550851869927976601376068473265448583233222374161527896460567744014878675136180318796757161017525919621420182740251879951868868443447505615916318122898493434530012716055334471089641989951963387285264305992901541835543518297593651492546715344737835432203092596475588086979468905122623031720693496004976480506529858858143199248405133097033490164180571350657387211264656445407259198610923439811157301172981135461458741662466532382517908994799585861956633895678727669796491212568025759788550468409580507835442113458816299455317129020256134558130693285287731666535229692023949700265632611661795263027090427068046078315682973139070483295171348796402690620645684609347771410399792302081412564661427878788791241376702298719410234822827222786802463488778225758928362176316844176300016828826184721759644080400991135550372071503863734859777295180496085272611519576336713727806475838274917086846051135566784978813712284066945758698766248082250785736026771800382845008834967955906900954088922492759199920731955569039543305277359908387757334428202475792645926788782976031624070746160128456874543551457137307666271791644437006225528021222147101929180506963351142898313970300810152410041314327602687741080970784038341521587680286296535202155992588752628060177521770671785505334470952807586367814650353195340110028735814731318108800024494298596095605145645197682059300580002494045296454871147497182584817927240657287083330510213089046963691624907548850867375547418080938276196063587687506976569684565994829221751888980902416211509616235020281813465816353509241778343769549370392554782833320907496723208304298186191493542446995817371935850900979353799249446035504003056778939515683778301583988267367923167210651672399921364087563997771367217575410655615293243262506579839591194580146525824651070305187227245168373953611136291976691043755629180433022891087120179003927617790024609864664150293206045707474855776057396730734052474540398956258557375942261059067297178813045805559229406713134641854229145223129387563801707472936885758769334353937302563596317341360085583827553486680853044620900465658715965863846327911080060470219235245836071272449572032257694697980483055934119917919489276836425305934188428266321302797729425471430418669871361785757342548373681318471340883941330161270677940606151183145024544938509393187437955565717256731938545045796029054168781202187900302733951831899482546783173753574208326680187337893408916648414760251210088134543984041828664725342196809082085970386396855065050427092167166584822395724348766525032628)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [309521022099574049157310481,2535596207283173485420073085125,3289417937448747199257688973898987884077679141337058359682933276961141,2535569610030743232707168856438,220749100962975151210792303948303144379067196901799889331035441712866215225756,1808376635530781691892807444445137573104263333508779367751950288622805407978908062,3289417930216741356388267763132673602198166422177132522022387803646424,1808376635530795130727522063887246323644080491972241955762400438503707991752468991]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1767866574444355653364452890948367360476284059509209531820653891304016220886672963072428118810037513683858681239449685416800513388354363207953505030404779645318590354084701306087142786748836844226812425808337663026313775691064962213131775737722062954672321914397426287673953703308475224155438854546857204367920540170313820722785736858424497732218795391560622191738508901725482721039970998990715332285255367509559024951639595779196052692841705357087283262666200778655075915864762392964530205409987976938830195823849480511777450587394488193568013689689093107227235991153522629232065420128368955330907114415280805782880284689322032822057432066546798269383215077366357269206915310479806638131158018799560737501195251459843568433073901849007956367877664513802193235234205615296363157569511254028689355889742571969460824929252446518501891683303135448098290276811759055259751340365880768665766738690572793455531772800530229701681613577200095523647877164796939699173525580400592689489284981130950480765762301662860256174617152263082609597491156545677329045093763324440475441551406923402399966779338961618083476994903166305645796600394107437402226746972406836349414358557583709053116711558315755014662705112817501336958259598854072599454860857542415307309496871812799506485510766043200305950775666401949432737696193470385000225994725025836694020729776231589667544949683054141012568964066213887985864729560366799920161498429031855688968233537618059470329803015699126132744462022914404337069141813992930810379428790620067971135828150433022205888881945129987926762696782385759752655448237693015957770051029502579960751749704198258924664952944326741454803490643836097393080969904564459493677798111405789478681102295669974068057108106777731374429504365456026294033255841524732542718942753420130637934792697089084085633486816842128247118089538162646434875796055251401192735381137049371688988761617834940036308874177726833901424194943999057676915532801935566917761418357314041385659330202564036583780465562280215521629425043393415633330292468179793269792114414948313135088658149808894035796802703670530831194217567243023104657247985520262905309237861457421556476407620299504707246166520695025036962620183944941225469562040578588115216341150307706856828848209351278210722227887444309617109171742032864884120002422775611354128507736852616865735311613463488970059874388726888298542547973392411163501397386311219530153764867668667827904198138663381197029820457511038380222643017445446367167597343376445996829647240732952210737643987998890394220992220084230523582049452875616964638020938935549663671277219636052800607098626125816150435772408159851149211148144416897720804736460431434493750412402491076303756645954308424466044780348136294628596074150897172619902422124547197239064463325448238564889740863308676395046338985326219217141145)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [401540274684660810105989700843733504525046173877228902629346011677,4129919104789538490809800616478,26946911740289932195414245909431137955995843473495136173563308432958056992,2198811229291168968606778944298,10304702164988674459927425531800366,36012007784290412424090,1176154114070726064132913324680281995111350,401540274684672783458242775360304434701450694759873497621854579681,14814221394649329223967513199346829512395792270994052093024426592944216060151483231220,2297877871588480788506247719926,261158969836807070031834104,2436534405707068896059181263866,295012731402225464567688188,236627573525630962051709494415062658047]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 100913380903819612413914189465807330540550976508575473380616795831585040504719225801407381493848287352569931723113407166065134656025310804634884563841081274788766369069346988634788665821998600042677761334631452694727294357240087240914226707976348323603997538090809443304792040596564054230962942420136570532927208650405469954672368255132777188813155280034270949547686223803613166210561952906708286215666965841863150497360438967393274960200103168616728979036963317560322141742651248260777776441339922559419378947717657667415723028428785498132556960412265627572755516888431477666944861153056284632486836810447697698209897826852716030546330483487038239672231700901350286586202096919082847439175691844175482228815144191968886494270291843636504517239992857785234883445584402894890158746690726819193132424835499431387468492691569074053724280862431157540156877414201083876790138913412595132551734950961611042453972111369142339275118815302754861506641177318280428284782218018064771205649510344157375289589924045973650769466565581794894368643755014289212948379086292581025316926268069000831817283488902526699058526508776690880644004584321252843719306153556132493844739288211217044077786948743345817410836781090493535228442708226090807176058554587187640533711683873534521613439819924654745650594454633260623211349225456681154552102879496996044112232042089958725949083897959374701756919309267552729057378962312499926011125664451750297097964312850420748591358257418535084771294165523958189319079973426457229757793138988266568533341886078169675755986882836702442348111294511215041809034674886170352061931399268921471033831909085369027833175633187035642798066249448085413518453704137363228018389961284800688410212646433412459940203342818144449120155731153012521424219965185565028901952680911419774337424035476885846122321627615332356154005272305464695473325191221760929167999764633890843340539593412494337915931895489154793469028701640354881907650435870693390226207105320178112280370592535627817496684538494853873421830529984543474986797778516086066615789373688533702551392350826614039130504150794885926098677901277730215183478212598264629909076498866684815805873368267759486534065880275837158477115549040149870736530430154896237546124845278496939210243550735082740795858381196072601195420315583302555627153660857451435155898296644591035542089936850791308242336657952758972183872440330426645247279918699978938498835257286302770577360505689081844306002833804992425202949781295051283831098136123649246726301004979230788299762301471657045777364003558442470621652036565426906417635932151190550934075959624009175839666616971378576494083553228584599898898356699600666136266323556003882609068930906428224864762272469031949943668906741420822874345432275868309672754540365459930940117912713116908668760472892284834241785039486644066785493510569737487082143999904455088383445)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2270526135761755632660531070170253995207682,253896265442083553451731971,5983527152421077431695738203586905014200836805138796276744,51427363371383963800421232875479525411967465950562290834041865,43794064148685757727886219450136389620883598299103539628043274,2198847497065253061516075756555,65286421910163812320963599,121360044778505679181917334324482871758511956214346513254158691506604556463110253359557674,14814221397363869260595150480255756005479195468933856315070367785075456251495778249778,1248264169649083602389382559600372702324977192302439480,19797097659811681816377978034023544,178940502578043981342207204,2198811232538048215144958815464,1802643815333760995982570384661,220749101003456208825647453220588375029365993035411198625195279133430807686480,18823541949264540235793133170355542,148226447592084869775325148184008682870,294996200885657632695414135,220749101003456209629582353994506743013287976702246193878116872717971040398773,17039175239502735727575826860633526,220749101003462796669493027128019973958649744670399257703463762608652045151734,137392037680082643750594525000140093831878730870269,89161234822798517211637628230422918333502895713791]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1209431935695257027704235696020698204162724636431809697655335734811123291470421922320747377679367538353708356275997210019896728010575367858337678828468461021690359835610916964282690037868436455757002514003564959460041285271344243596779872345832463829587040210673018650414522685731718994770107477151563063886261113344280472602055826855365520805018579651727633792207741662566989717563545861618834275659399666403040574534967708686758989180091959205143148769501086766229952585428408184346080379892112353800401329716934305745103245150533758605587999415049603402247756604623697703913338681951192859565245421299739848845864113482189797906102788762532790848740794057652267961089581280813150789921764369810283815509862862514858330556253155719731147630441572315772248564049624042028376433471466559854586877137208893517279753466306456785790314231055104083563115965700297968866272753204985965561308782781451331249995832957192822953654250884781933979724505906326575060613406785463987453894281163791206529086629075798624794986295275983432907791090831516264488588715013142447968065100022343933493762922502077966719702236541493240219474545847380173840246462471724874828019513174625520796669162789638992905776183640164677960927911184654621402158247248592030792517418906245672115726144613649016574803632143440829390309888592309050367871214022389998584333750487298883278035841941155363383577736398490520924623614206001377955255147029451825188706107632579135434641981451473594706144606431779915375259437803449678279756165134203055066821037547071016240626725773454687108942062140551312539432084438788093021510243076377708990475926987162836832240574647816083084752884971438820291032358115782927798961436454938908810833137698997062998693465236119389064896295169746290239117208432139584049668142359054844413144629929071806435630370544374601331386854060453979576120786445008747014354277107412028069237858869460152045081530532433915820176502067205524824883056579387442753109084221143413268097452390472174894181460674483115094981855138376302152392228470102767181540868132023238650328482988324745745180548560992584872219837580940405949354991724520655692379810225638689445450930728353739387822110951997006213702978053135248313650626246247022799955313753550802295780116693600686570614678436303903132843984803529562783411821069848777893253411378137488003619700186699072974373250603817502586418884628851222982222112039096779106490250659932912944234569657857320508714565772600237939977059203560896004863098586494218626247180542887810160867206382462807331038051538795150145848950205826420127211828976150147244747771283350892459180500222885416641448004474750061062072041987289254401794335453497309647483475925082892772247229614614392283730444368178369322648360768593467414387119575885376793097802497925425448157792781612309874531886074687486932966742076430898647117809)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2198842661361938574202359803756,15254858587497750125999069780969236939250692003,401540275395834522769906308935518927402241438492447600110790406097,401540274684660810105989717179281445580830862082169497315306794963,220752966749754082818080732587879471536922359979435748605833566331522630709230,1214271058674002740981753396306890189205488,152875986842733642463559714347994869748,3387273555357868333020803198965,14814406727132227201641216086548238457549808075999616907327874118476834599403818217471]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1617808573527107168783072150429622089605651758946370295451851251804074471272974705081949343795586623839778195160661887787063881754399522679223694507848342282877305896886182577126528490102522692857522549754771533963635769751631520912064653840461478777589198136835917785194799985317787229750704804573101774824338990006076606461862485182702654037341078959567752075776436609910321131122800344418184140066007744245947445073998166569725265551971725846030263695548919202172489682909665533272307442760322372651273677682078001781690622629230360198470813868490721076612131160917067828623654710375111698824183259936277717186760736971139961794597116004534482260545801915103984411779508438968448887624277539757093235505164296224192884240516130871507035255418502635811256272164608476156628728734567523759616846449247690367896127495803197012683333698051923801290881404899093498218162145174965622801516344465834687537341494706002302643840104394798101250145462506715972603869351259132696784397638834398646692180959634077990675336116435116100646852176525534660828308680193678142773112352223172696870908793655147736692923253932982420080965715145872190075226621650232720158378489704944383251470859033593259358172584580933506565707549579282611772596346343580629126276637115706030160546705205804319807669756364543383842395101629323745515018208916177339849952230479391056028451310032496498569719249414466049200865928956052580634928048614087304979819195328000113353361490589155979075879328893542041349324194313597864780290758304825069473406780922230261571345766057067048622424993176220756567010806980877467334429950635908481953409306677325929516713703166807004829927246475918867745576115685652906360474068138227471091369805791136117965950263096800098271271235197299687054626522782575028177660879496420969309487551293162700109854324581729177356916113537361651866655231190252928668253691449933636358605462544486451322219067590529725297117597981209183602028570572821740858381925493400368155789354392901818654076994332321702899167881933012597857250802726602695962042811412380496128349918220460836385539825010933570568024685321338434123970129062183090823838873920322569740448295756787238851811119645481853599780277520457974080515307612137943468801685536463317581148863912968376524437221580917122585124826305986002039721218880666210992525419515910657461889199639551544889722262661151448365316805579551781523258245627129291861693826458652805705643863030685768741777143190145375575777911820254936996087476172364397057275258853649406418386725413384739618810750198643325099022533563618335489988509724164550174689141266975988132037144643395663237653597036621714441052538769736109158459348232380500255092014655814903899030537949206677623000026716071873081222540510856579372949014701203584803968250928247929153675848459360283805678456)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2476095290095274576570725331112,631625224633337783838457141342286721216687,6277832150430876276745770123600961868708724483912465281253,401540274782836306423550765592180116542117765044951951237349536115,25714074046472888911916175302904481678032023113797716765405572,70000167397424661408122901747968085351756308120440528928079523114767625008046938733910571011486937599]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 25803989244249094850685540583838489142398269656584137678169745657984704613629468586798493192488882847497394819296926941748232004935361395520210206757283783799830270063348815416153355222871334773695426424493147348476790133673795182832008460332967495746977047488541827456280267418968123699127945117692222061798905519464712949935391147595450540494182120260444264043282202819095030831179998004327287677792320151048514036623596093978979676187785691838115238263867477909075406532716661347077939672090052461607546139985452667795087843196974048019187960480726189919567019465093759421419195397993952903229071067761923017082015680893507601238312440262366048704654230739395879063244286824373667662911751037955371901893080335776995110429450729316504885131219095772425300001308478926696379784922094345301566138438584284091402563344904027494248094892384024198550014714525599729850113204539775423133007238897247250952826027233837835788917438465041784861350201932496634515361013847085777492618721687963900694927655860102879002639581990198414060170579880691320117685567893559631242608325146242764331190453868316250747598136699419238351077439998616203395471986357111311226015533969325182646294599311842931343237680374544530658320949964320186714124704847131471657978770915274833009130608042544720101666154347860050949992499400152849725709966034568376207127722549249946373698229383869931788253545655756070837698165327718315411996836102717399788812795887892284382639278844679223824907400119462406420925268099288834780492866683357906446804392889185751761657215493728342269045098965627964598473693104936323943397046276258942969641105512357394879261090440903281602200744203637543111430130725831057872360625847322562237391334490283100436929639659301638906441227864536741217787815451361211235149614273210071941517048033485270294241885618110112388776917726792309589177724581358103369260302595255930375018785670449896838860350097708214444022720858881700418303364833472129681126449459719055761393368713633486459673513538660130934969614817305981640056775022598017666246733171652765698160170983369783873149480829032455887949233291766452534815204084957169043958479213106669290518637291862041069966871436716138990437282142170197239678103489183876811906172112610203777572572602021888877669810808547213510982328904950057711796598190754788987634437567452268007976210051817489367710870283633568408435870375701915595946648110731070693099422222282361702574212312486336623177982262617507460810317139789363505234919173730575271877445784258048172681295006559518541147989653329886242515826590147105671720608829561451578684632581993461711108074583895991221034885223705782007655623409105709646154268683488974912819428573905414652297467350957617149936330596923814151846119947440978318408954815110943366252368426603051975196735290)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [220749101637039646308585676241077029295448703930517036511900755462428956193346,401540274684741626031367610211363501071810962555231370668358922952,401540274684732646565307849143834057632198753712340590220305396723,34156489002816344026854056889480182,26946911751807659842925018285089175467884634766335289830946188690037568508,23131709874694031213152801042390325163029326168237349308434895438080316966128583078911]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 305265003675360376087843495351440728792987302263017995474450215520510153812279208892077185074822886984865252796338222256175427573792371676628455469955124560139309588682637213920642286697097729262037845523032325948790034881285898239016929995113789186742067048412756371431016690885678756474853540334804415733004107017204346436334872683331219283296195875640780845578618929827801107722368852380664490140856996905768110621244963658755426595092610356881464759442811006899300453126306249694673082883084888412883988462400868030993603561697653780082803889684487365711855656307835341729931495200694170263085295513622381535678130324086238933392518997542068199035962808509913945770618916586361819515342990827020261368402578680963831371627588022335689790604860445993073852875580694890339590381891267665312185963645459709479883880463707722486484979770661469332929165572395688549322168682135529023373918125096721625618569142716896944724835470985264708444524448603998940851825079808439739711802662635556137744618597983809992295497198039484247704302521488766859755728827378061111978729619572136393658133426180379407032075255211899572786392770067524758662797216321155730901075481959088613831870766768877980668916368165294223909830183284631902709317788587617050738724400884096465798846572756513852840532038583266394122698719994950813172865007368096128133961188501541154656112568777449309657479271103400556920187681820423626690088415576502160174004320857519505743932608300675714944808302973045380298580775170975222161323663398127811782930878725106657574713445330077432011895129415149909435293914566777307367121861644138277388313488075541464671310313015795738696596799324019519506704659583178951117010081121828471268894838877092259137264272691696854188674701769775611807024400798502134090653186661852891680646330451863919425398085391236415464536653061026845029946451040307101538383300008768972629974776115023651182576384837522527976708387277376748497320324827664253368370087364603721739875769995465458950449911949597735301901570456939171855909480584401076684959807605778001930167404152296232517574992707653659267809078622656075365285163038028582948929572238630766329104923927979034183396629519978906232732766748061908248801838941650389392821892111908768088181485321008238952533965230264525065054866570807541858777701209505640609996232911499219936925477109652795904562776659326223008736119938803192537727490849967982015413023486164248259514586716244430386069980464694036114444404763703761973403755487567453990559139437224632683420328392861105850639333581605983128556616726819027004203514939079711368520613730122146108803389721033089327463709226054434337007316323530146786095440817368940664372715220665395720391502508389019818740806375463974601109334254218672492120398431386616794737777464800532080141783746673361471489777048410337949534607283496489122708)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [2416724943979443842336330511480,3289417930216863962018578669973347662626718496419674018406992525555014,3289417936846145432660567620570752099449743165391084663061796287313355,231611125426909701419125861264468387592284635472296731836464743658863035053517,220749100989963072460415719981209780142727416162977300406844377514085913621977,232515751083540859261508537485622242388227355269998095592805333882848435140062,8544942333626904151110741516045409726758505831736669006217920213748972411859173810484243461469675,4697631723420427987240073536285978936552522774449243946309432265238306947049639258764744403194221872409900543]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 42593115599377040882460067795062697519307210386324618106208790883957605198709708815728502387874591988729428221722163876930061154803712453059814468893569576437104714964880305649354811912533892045840755987052856659880593306704903960250838914437834663863634571807168911369639490875058158966485952537752801611118898397713350445025454459013349172117878352063667404912402521211387821861091243644007348864214344392382651513581274412120031804259674171119575960328313682383987984225709531812658896297651615942572128825538761487954658983884432198225539921327387313504095264108964594595813119072964441204887747841097482432670275203341090680936057193168775206965126553274061732202526944313450487472619626866838918332986291222345516933578709937907447396437503664586575638649417597477962373113466431434585914812360897210481827471590153746255819354741839044094767600408231514225884012769457086655738783164425190478899921182039352590051293524580675036590472377437846312351196657051481398345339217582042044675870795129148276686563167547434746013657754793650273417493354670727608811830579274897371357484435850942285029243902685002460872200716529627016498232853295040941249429294808726583562908785603346552623652707662725869209083280854347244108538940723070398469683260193711427855261101777927174823610212362751854800770616073381515662704004798410156809586047753725202498127840815896513630104419672490889099679884176074348562863615932825269560759345208662058112973222915102221420142316591054885659089727368148790884025808302241749592702209233251470342063839722248112218217833831890905462924590675830139728718646973060500187034294184811561859449809203331249860417538045509437477428920184939582574055427930961525955850071310678032475528069219101669527409762481365777864793109926063346538432240769408234925794344589379398545124917672520498655871995639977051219691987090639467520256456362542240243367537066643513061208289716973013823719485391898535907066282690280836697580896793708828013729483749677311695655353057308375502957065839056821369943224978080356422643394386407131991385389576934885044816296735209850369590183359192301947478554213119937804989607864389352587434590772729004652058532126200900378698925157077062830887963378153445301998755333022082287018863329946082320514277465813699030698992025626741894120433980980906073643202184416546282419866463495576414794750458430073798963163371149439846407498091725827489985818447605540111608776219979205952413784128447289252613957915322949643401536983043864629009904027722570740484199715970707704754681355976681306318876952303456157977853689146890405785606837495200026861330187559616311641654793974177901288125720672592740223275415764864087674792449719150738075746833313487415638210715615940023687756860724736329445269982081084442657137802000603585962528446285921633652247099922827916340876837552621834899754202431573113)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [49016146812092384046141320903776062564092550504108268389300170,49016146812092384046141320903776062564092550486089471833307083,49016146812093845636992526289099662439141930512675469852571596,49016146898905581392810828727480337817656425597218206972803021,49016146824076697561468599315451674382582734990834460772431822,3451274713670800327892916958412642264288848893887694771472058173257694,49016146910878202805825585433404923967268216094239606364862447,49016146812102249271407178980879333626930049140038491464693744,2616195629150248704126028629501236634514358080273222583683999772478012225732638719]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1998351310377098519309511284914613740520932211945653495657058150169747041760798164278081359248207796508701827282840792820279217768409532978393431724477999493169527715478149494820742607917727026869860006032942335527050265994299739360305614880495052567486748259353878012703268029531135169034066582808663865955188461483034380736256051166310913484785474691502129882844570955457301160301677295715566654485482007395744886969364527995503608436491937546038236148535090185111235363796824816292207792618410754266637931058398040953781232217395017187867873175299045546243276864005541245693638557221858161289327632523758500570842543487317766319768136383646491614833281764435822986843287391421365394069570290070541863493009913390049009673185131496712546492427210460638792678747447922093169236318711939287719653652492467062384493440442961548093727781171178838869624946932951907962007345739106990286869055623194864082214159936361764078749256476419685779802413250056474984877407329342057449528493258494441263071955195855140534774803669515409847242758450649037216949148398487749182004784318598117643045545039445107572778211765357575260261993448302973881819556768206804132757946003161487709813819206611228728976086457342397597603348848054373621178278495509889643472320112001526719824297493034798926707834490161433811066562403481807000806131503061530052383957698445238569181027038984273926707627759204828079758710534181702431285941933599315047308500695271340489135342118594126720509070780729987953124838022508401755553600179103484058065099776130720403417776281750374505700858465974049034089097893696540900200216441680120601607965277684636571429940324866860729063330874896675051672390195083764092272937750144245124059496393759911759927647808046486044429755979892644190239898408555406995962135718732655251898967781302905426894622252213401759783264290963012842443547943166072553496434811732502204367657157430132848030555380171571598110400412241164986814334223435117596873460132472465907638098555410571593148183789137328216519201267689207787981777253434652196509516499634777236030410619496995188318234371090188694724448918481422610320530229641506757801735355487151108176730529788872259910177156523234170024342235204806530173848416082501228661018811217369623921725124138409807795973363724466872718789439014489145571910813473440037913541692584451575554410057527721074420321522810298284786446862087798701681440340494423049714815487965542065850670544343427236772401528805734834961706411236009213883481874729823432821938529217619370821414722160842957517910252330694120061243645103683004999916968189593440475340505003258910874794168912892732693838081375679109384434074300195787641616534764627397078020016992252640023925488405623663433010359034773868098489950763170139323854345375401001509476813276185832738533173702481388641520469193729696135248)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [5983416358897996099382485461886726387218328916757089515648]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 129 s52 30720 (Replay.Compact.unpack 129 30720 1936502110432838335437013728944381386577065551815174722964475506422575131294569914502774439743371196846571680350786475490463503155764193218886759570091038304409740986561402685568145056136612216927015087938454237139193391286678551040447783916664230858367926067432555992127277325598124392915135366486496740959343753691896983289343000687948297455692699749740027807406771513758312646000553116527328013815778558910941616727525453937056452673757409930018628907149347916607249850365177792950837551325194145760072776948653526604311683355076871391157541871996651022532643050425031928682150118777057649557876848432203598574102625507018999764816489336490144554913461894960551137380550920522084365213258951443065593657)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 28269553036454149322372617319595139720706847223771557364400716128662589440 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30848
  rw [show get s53 30848 = 28269553036454149322372617319595139720706847223771557364400716128662589440 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 24 = true := by
    have eq : assign z 24 = true ↔ Seen z 23 0 := cell (x:=23) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 92 = true := by
    have eq : assign z 92 = true ↔ Seen z 27 1 := cell (x:=27) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (28269553036454149322372617319595139720706847223771557364400716128662589440 : Nat).testBit i → i=12 ∨ i=18 ∨ i=27 ∨ i=30 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=58 ∨ i=60 ∨ i=92 ∨ i=185 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553036454149322372617319595139720706847223771557364400716128662589440 : Nat) < 2^k := lt_of_lt_of_le (show (28269553036454149322372617319595139720706847223771557364400716128662589440 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553036454149322372617319595139720706847223771557364400716128662589440 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=27 ∨ i.val=30 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=58 ∨ i.val=60 ∨ i.val=92 ∨ i.val=185 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
