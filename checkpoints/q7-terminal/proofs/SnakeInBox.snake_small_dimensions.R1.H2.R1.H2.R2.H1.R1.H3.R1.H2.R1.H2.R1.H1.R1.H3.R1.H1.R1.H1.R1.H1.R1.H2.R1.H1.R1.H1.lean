import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def a0 : List Nat := [39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,464033908625423,340889143185424,393665701318673,464034445496338,393666775060499,464035519238164,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,107763146592284,90169885888541,230908448903198,230912744001567,230908447985696,389272487235617,406864673280034,371679226531875,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,406868431835188,420063108370485,406868430917686,543208410681399,420062570451000,3268289863133344099724308058169,55572860986,58794086459,63089053756,58794151997,63089512510,178141555494976,239715280654401,204529834561602,239714206650435,169343313154116,239714204815429,459650896138310,486040249208903,521224621297736,459650894303305,486039175204938,521223547293771,450852653797452,521227842523213,486039173369934,521223545458767,459651433074768,490438295785553,525622667874386,459651431239763,490437758652500,525622130741333,455251237245014,525626425970775,490437756817496,525622128906329,490441517404250,552014168559707,486042931925084,490440980271197,552014705430622,490440978436191,244119232548960,512434434576481,525629111111778,543221297156195,512434433658980,525628573192293,244120844341350,244120305373287,525630184984680,521231601340521,521231599505514,525629647851627,525629646016620,31947657325,33021399150,31409672303,31408623728,33021464689,31946543218,31945494643,33020285044,33019236469,22281818230,3664450022650534889795930886263,66311590008,67385331833,65774129274,65773604987,65772556412,67385397373,66311000190,66310475903,66309427328,67384742017,67384217730,67383169155,60941766788,60940718213,56645750918,302267762492004626020765831,274910391472264,266113223659657,266113222611082,274909316681867,274909315633292,257308539654285,556419732115598,547622564827279,547622564302992,547622563254417,556418657849490,556418657325203,556418656276628,538822176313493,538822175264918,538817880297623,279308438048920,266113760596121,279307900129434,560817778692251,547623101763740,547623101239453,547623100190878,560817241297055,560817240772768,560817239724193,279309511921826,274910928015523,274910927491236,274910926442661,279308974526630,279308974002343,279308972953768,270508584964265,270504289996970,560818852565163,556420268658860,556420268134573,556420267085998,560818315169967,560818314645680,560818313597105,552017925607602,295011697808224143180173499,398064284766401,398065358508231,305892473645230301950415050,468440545136848,30506893365331175986269552153202900,454574999821002989960433878,468433028944092,27585315141255268490995351576252637,36011917996005155180769,345287726633191,111413072104,102286266601,36750057930947762262254,112484978927,86176993520,696956778759917285346620280948422588240114,113558720755,468434102685945,111950074106,102285480187,3496097431895766654288593293564,109798592765,32470161148251430588671,295005647095979992025796864,297431763849446150641553665,3723878398533872666546276143362,3723878398533872686337485443331,30506576413988409151515739703447814,2416739461273719718727813075207,101210689800,2828570663971066121,112486027530,101211738379,28558900489821458297997672529563916,110875087117,5709633288407771148861822819547954363815989521,27747505066844585657975377033466130,3763492480381300689674971222291,32470107067667943395605,3909597323735077143,3050483746679072898637832458520,111412285721,696982703574168056091517517974264265314588,162183665868291610893845926274540933406,309521907741522755330183455,696980042846328713859728990309549167382817,2466237714718169757560147808546,2972668251002507556,2468265072334999846,2828570663970148647,3109858921857390249244942471467,295012731510465797989470508,2179001770368223919152820293934,2505885652982989905125017030961,295005647204097169408266546,2505882022072919871016880181595,33207976830610420044126,3783299521305122734864689205607,567352831906155,39195906415,24795162540335207420272,29517817253581004345713,29517817271173190390130,324003336069786156507730291,30107896891158669955444,30108185121534821667189,30108185147923100733814,3134852824983638392,3711348765417247098,26861305980577678692731,31584104822205959606652,31584104822205691007357,32173968282603196322174,32174472690159777059199,32174472690159508328832,26566410312165588341121,33649960036470056161666,4143711926126645636,43978947499132458471814,3351060798986621320,4215751927441756554,4215778316257694092,129756600832397,402469848453518,411265941475727,398071264022928,402469310534033,411265403556242,391706724319651455163306387,31289353326164871090580,33650536567599693697429,3855534333513404823,4143764709665116569,4143782301851160987,4143782303461773725,48701314078768254816671,4215848693592887713,191337842971042,472847183614371,481643276636580,468448598135205,481643813507494,472846644646311,481642737668520,32174977212080062009769,52243088967314674127275,508035851194796,516831944217005,516832481087918,4215875087778288048,4486062474086584753,1328622549715390134855266910639450203394517,2436561010782828160068721873371,10884075929263697330817573369148548057574838783]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1964451167847056659062601063728489773005533349241805757810153537979389348386067711888882757220793767044304157271125280247129459071287751749107927468080401064295891798888368681172962327690589446109417489880267220149014244587927813258664717352071329246326513886289292790842334968499471648035792724261276722961452584635111957679862031856613232599566914736927088858877969739394173913326918443034039693476927063611012472306277760744282386371911557660463953272497108892984832389468603043248961758691429270743197204881264749529385771978634779503264091299583215900086922235273284152897430664882218649125127908934068226905539663121543697209423399285646493045322397137940990618385623586838788394148677740938387712630263315004513617594211506879432128424744164989658526540964562803391752534559100101258866978888531624778332364596300105391745598700716653237507045243863892223341639312689992211705238298599205557255450493046182925778561045655035203330341350555721071528147774100368715646424816369679429324659139900100421483114513095719940781407137507199977360916066861827868035721931716689422462165830863931506267119362469235536726062461932823679753319990163427443145500134114824180373918871268206449561300184698124677791385029535137200079276130087154003986755716372087582624043580756279489708300539218926782903799387201000339490302424412540501355530130616523306038609913497361628920298753044100347026037239896051596194271188792982912580521221275688041678897987672191917593728762673171203129490200304603772874392241994367261942870714209739432585097206222291818656118656403217475596814486814499570142157883225919143980099022939585848646422070082664399135270500439137055440091318464152334956495849352418105612510884764904209596814217886433803603950855559704531373487557603420194455578105770280731535626104253429905729770679706439139046006375456838602367752368874546607421630458711867185002516168728385581258150107018882466965057448097074056008278710068321895921569416897217933727882930539881070948443228836253384207116770566901271323663964234407628070253212885014654068995171897637486289362593967078414072066770020801981522094182369933466363522495212929761017053859856722883384425071005127046681845529731156143757904343268903842402654509169605984912872285065428033829094097566188815459213466937177718301381406202101766511072733141050025612539187766510745953581440185849431650778851378262105523039974820659764234046826372774619165977737399280858458937166634139908664723807743018945458658367366158941458781535626179712531716621808872152673347477251868744458057502878570745889497108194595192260455279592002728871598239735756235540920066878933243358711393888490359004333529781955645148298099169160925001484295003264892784380309666858511252139172010408813117418371848416083758226980135243343999693815658052214169761983059083729310374702248803710334570693995767302581690612889120806520900989726241026626763461701691420395397128943274902045120360131121169756925666508945966535793773020802730090533217650801424696627481700713597290398906414542338415523791114309683024443775291931936435597113379373951831783043799986229599190040607613720813872475006379689703395565563795352076644624539196337556162224051281150888784562193982979664817108512767879767800454645900536893920831196159056592124447896172822420248439348367779512493483158033303578146357207006434275349758929699571642665791425066260467344429183761226085015265584226924801401494994377423819047578518435760293567284248097732572858363996703588158727909798779291729840279307234367626661191679844308123298068721435840256845346017554628285985249869624510489130098384702227947166934208893868339299942789389015768940225302756734400318842872918976055177669052306362300392055803687199600661418455783621659880621252636657356547090501243954059549044172140276991133372089407423610692174031213441832468500313494039266918535769642636839542322043515965065299376676146915038799820760678568010495453329998638478002225154)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [38223563444901229498882,295012731618618168333963788,2535609505025602480425011155474,2386981745581888718978416480791,89161101061869510963810200876097772724213511393944,899405343494821,2416732202847186065095292228267,101211411151,111411237607,102284432104,5709469936918560072515004448829761915332367082,5709469946223156062821293514314445933764678381,609134273762032,101557443197612856434627313,25962752021863400093065536457970466,4060585995976298829747195679523,19798018802064361204413032713818918,37635699906033354150696,92082574122,3289464025236919622027726335987194486756606694368795003767921666298756,2466271571725857736330663039879,1137511580746470614783996993217667969980851711389373324,2416692306082340262381890442125,3289475547184520524669162427793512002598460097279939076716380008092610,4139811735620833014505708590019,3050424501049752422387882791876,2466271564641623431916009690053,301058541002038669656855529,2466271562427293443953771582446,459410703171527897864082416,3763492480381300654490598872049,2069121502376488532259658396730630276781042,27499846955718998240897835578393345585180204666234551171325197822902539252,151276526563479868619968160923197160958364661584895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 127907350045906065342701139873420981149632002531215082097777958322030067667283504514655333660361105830400067726008363512074447550189446745639079946435108700475582524219900586129839435991929992241573812260307521004727768204637839762386201748500736939525468564304619389641703128290266335950912154672625398688029395353215313371553032499973396721420620607855163109014365721413233848327739939075470777012292113772564842510038015998064658165264290985767926300802010200711147081765693318963095893982645250573198469966911729497449102557086771744631508395502050263780298740000190885327767097776734442589247004527214215095107614891964791779575100230211832136932409256736198303624056445824562729924242954579714848280743736386120399559186851162022009997272358008026006650450312329607280707610973119285571699550929345763731082162379769024116830902503408566123827323420430756469307244566532336687788983931225942322678486095965561949181200615782839466808308172358428885902305002704969793376978013051244296215670783503992506233629443899110992700487841069629655732779321062236335287144248169079425256252597781617471080061909029796630118438806310388701807621449153585987317913787178288966352229531656484682798443440817516254096816887134205612345201201707954824934893399885336027362016309132059327127515988031124094165365665507728374945185775739142393640613133182966204958406620353629556499691707813691895554019534622430091540117015323473471997659814700709503245054279399953809004952056113883022127384780348089359882101294522364074639718854694617968345420998935091607705113168258596377203773456606125744600505898808082488509131795865741965892686105132081463491853643106979375372852925271446266363230425131468506042018050819257013141936568794098200462618009212143669392989545651258161172095921164051069366583892315151282579137462570018539177037259886958388439447326434445527406788023896764901151500426580461641684681150393320864004906451290723324399694608221335767857240031251140376641975287576440909304651720087472854558461098065484893287591408922145929278022097475305248687406683928292451313332466842054281647204963739257680655060810569252864347271805025400798893691141165402806750937870717814274985206998200830105430836866375279826993030645538052351241664906452839651130442931067185399380195710834991207730937418074884400184904542076827706613878370516347448493425885056451157262679687334123112467152358147422471977984777030654719249612229686328587269541561755176718678158380756702948569951190616413921046354606317469428739273666909086692170638389648864892538884843756819053039762968601768342639090248323867392236564108020450313309387982982935412837817509267209819318844393739044420229387346952578323559118111795776906987422549113040531322713517577789848616993692644284470562939204876303556429722581233871484806352534489414005731045530477454381603530809278262091414471202047221181452935190199065130700862)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [10385851615283155049269660640613417,393640733709355,3224852227480261677,547623098324099,4060598090105047969224826229892,3981650504696468628,275160580959274943604685319674409391254,295005647258146966304593079,251482546378110312668206264,2535609513437948295185249834169,272039746142385536235869372,113023685821,3496097431305398786334775841982,696978715322273219143025261026268733772991,2416716486811801317281138250947,2416686261453242209024809800917,94766929110,102821303512,3793203032468739777818262508761,696982703330798930958641621352487905662170,9087618921352024811394728581338334,1709724840527343379986451813412339563959525,23762234893601007637737,27894593875670116111604,696982703574227489305465317472948042208545,101553901350693110162789699,3723878398533872666537954481476,4248716608564269051576838264134,3405101791461774663,4233764126655845704,4630230433353635145,297428516934245611226207564,295010370129103360006690126,3733781915305984529824146789711,309521907705489559727773009,110339331410,110874170707,20690533973234595540424794495194452,4110115682525797128192438310229,2535609509748563508814213518679,696979375635865440794415236090391373354328,102284236121,2337513710559841927693408277852,114634298717,309522350427347328759076190,112487011679,115168023904,101209380193,114632463714,4228957926297193634582754235747,309517775202462680950510948,2535609512109710710468713059686,37783526058004213339496,85080409446555293239122726224929232236,112486946157,3733781919438559667069225145711,169494257635361510844028435956245075312,26612432974071876165585884099515767,20771693319789193640304440762832250,2535592584787088904005767173499,261155133526665655663465852,2535592583753909079911220319613,113021457790,102284039551,309522350427347328489657728,3783299521305122734864689206657,2416724951801295813707712206212,2900663432448316806,3486301506421700763510507574663,5223214782011929421687205111562888335578367474873533601162,302259202013680962824377739,308312096280054001072412046,1911588588438081488895001269648,2139403405146746744934171710866,301051014243997462827767187,461828554846755158853522837,31732021037371931006359,28640030164507824100883262134850978,36750112053307322602916,295011697808224134318658981,2179001774795568617424694121894,2534542728206279016461426911871776012101755197249533101535636979062189,308312834257920928134239663,301051014243997454774670768,110876399025,82955900338,92084540852,113022506421,91545834934,110338545079,3909566521305732536,3909566521306518969,94768895418,309522350517476503427225019,3333000191993845181,4558164037853517246,86177912255,91546621377,111948764610,101211346371,309521021829358088429114820,111946929605,20528264756611389824956225522439627,2505885650621626557101383456205,111947716046,116243076559,543216461878736,268413411711560621195204050,305890702523649436389348819,413470488450011326327756246,4169536812676609585301170165208,3783299521305050677269577536985,538817878431194,2139414284149948771611616122334,309522645665377284733539807,538809288496608,102283253218,2822658050524519784743469716963,3367343204000553657863777162725,4053725690921358822,101210297831,2139419128709628192471013135850,3733769825604958437173826885099,2466237717226872897385677886961,2828601454055200242,2079929089491877701312470160885,3060342529211794655077980968438,393664624465399,3367337155829644656380692010488,372358007887384040822150650,411048357058066173695497724,2047372673909416101696358834950747172673023]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 277319982600227825901259531489194560888462716191203237845722370667677050897670866936841577797837819723341383034496197014771955212494826558336168158804115383638861373703245826420379883489411137350653517239114056102417131877331340386135003817445553765691258901531570099008473069708026352891816463863862111059282209449310367313224340399097066031216031351782458428499211769110430687138164453527158622084007429758143659356232116253094237185921935055357513378987207307534135404499682324721268654302673354552326948011238739300579142416280058143993284254717596048695629823450925633386188053986785746086283895596904747542309150044696273977241309522519401245544759149522363820628569505442793590908668287423654198421425959463621060304434604743866245284183593142742559697116183838273652786415882066772379753202185993151488359078340445220083886581562858368052736450372154471164243348264822337946108935111094047894995045817605743153802777595873081263022612410058106288292346555925796225075460899545925478946667062562324803363701424046792569796915624897470605147283599850558779427226657487001262951566810850392181208633668279311404003622010095309149013388784907606896217452181985883875426158958216415610171750297928927151369074906932026416601108253245707608067947625694629796337108243507593301248830712599988836635952008910619454025386755989498009856550994946110980324379274227969809540101473345900525460812784830125513743260959210620904735666129582753368466934516311625842842053061134885655101973284847676206287985196258005168661321136734623564194861861908739738622671613414070314011762360176880083530250239528484074959385974586611229638651540209513305088686916949884623913534406703081945932140717312162631400035820323275715062243774469532084508754588956621513467459832327400514599618001112064701563885757872658068994521750296505359419905680995948766675044276762170107028398452259130696166770713732787803271732625018938515308681665272814932202256225364366024683444135804470705532948484757863868891109279216511774455166934428050597063559445242495652737248870215322978907560123763759099338905051243779259947678651749831092633420316849084630918894239696260418674361498364977882508969070641416804833519516211558839464559606401964570911411450389682217335132066686384062905641360332981755400260722715880086882507563617019350056871033097349979172950381735563297626504605282206776649333050506843612274433603855515481837473328758650761445199444593947656983336109098756143400486866382852401250188730835209331341140905800413376341982006940112210588072508296707003911480499273236725920591306818027323880008169156254324388264744176542824213667424188971584225277732312473515748935049346016251531897493224491291346265125164949294733300784945427385347334816068938443772299772476359936143451559478334044695215373426046928434923569807407495865832001174442012669802574589904427872772279340254095699077926382454447798192978377845247273669710338245228194828578450196635060581102494586887500833603752881517981581225986412630671298770373199147625452077449810511208816134428226839370327527678835214591622160872023823617390434354706449010393721177061708685820775637144158183638656658885253207227312372060217782225772529782550792025605396235021062096587644774763764379587660755354303333340168306883660154243269682)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3477168178373072384,3477168178370844161,4630195248981480962,308313424607778891958720005,94767060486,115170383367,3981650504697386504,3723878398533530390767251133961,84567299597,3060335275214119078536250463758,116241896975,4053699299419362832,110873253393,305885389230775280165590547,18554916981897254793004451798469615983517799957,309521760131528172884661782,547622561388056,305894982708713084797326873,85078462236202976420017857306657691162,4053730104537191963,36601799413621196592670,295009779743183624014009887,3377255188124370147898277369377,85080734143383198393100473984323556901,309521021829358072054552104,116241765929,4269795122701571627,308309292032646041167402541,393664624662062,20771713123204816301605542233118256,516230216621349077870450225,4110115690790947402684741457459,327668424644149,2047309543449904335352114860845068901455416,111409927737,309522350427347328490182202,305885979526554850129712699,2535602258555117275268959966780,3723878398533872664341346293311,3783299521305176830838654834240,2535602259293131199588933604929,309522350427347330101253698,116242683459,113020540484,301058836167914263832041029,301051014117890070554482246,301051013685478532941747784,25962752021863695295038100595447371,115168155212,3763492480381408725489834432079,2466273990020489103136084235857,696978715159736631650144885105955707688531,295010370147111160102131284,35569466286038946715223,2188929472002876404135522211417,3050430546416612128104173409883,15254194488525728526929091183089246,37783417958417406105184,146890079326416481350818090228814714467,301054408534926234663261797,20771544739177414800245473228101224,2505862676308218940559023150698,4125695326173927027,18256308055159443653868521228506743,3723878398533872664338930374264,22717170371062338806881139238246009,3260977809439725178,309521760131561166825887356,115708171906,2060181287704392399250813884037,25962752021863695295038106232690310,25962752021863695295038106232690311,2535573240645719407059767662217,305894982168248144163706506,696959437215928667055878524734971201328779,696981374102783336584288512231770889918093,3724005336778040008708385937038,76513318543,2505848169197843091267099694737,538817876072082,4630261234711533203,3405119383649785492,14686049306118177408229581032953494,3050435380791725033106872866455,85080409288097755299539031581388314266,3387150241382492785279350118043,4486062470865819292,551988664080030,305886717450398385488664224,20771713137713254212412011548120744,3405132584231769769,4630248025539614378,2047364698541441415170712255066095569475244,205376111140952779020607747143664015026,35274390528624593082038,85080409565408419409273415886410094263,3723878398533872664343494792888,3723869935315049426208776001210,2525669720331436369244125238971,3763604910925408868345191470780,3773395996563116707419159271101,11062394778565036960462012813493161023825811142,19960169131705718057456368527972042,272040188053505202720511695,261158970233148043407824592,464033369691857,3405119387944752850,32470161110855148246739,3367343204000643734258934486741,3783299521305050677263940032214,461828554846755164491028183,305894982708768070848747224,3763492480380868238557358757595,464033369757404,227301668694507496554763997,301058098532389076026005215,252578308395567444243251493329087108833,459410703171492704633394914,305890112173789270858405603,253902021276796855387789028,276877220307995825177269996,2228553227175755047148752344814,261159413819881673613481712,213351479115662274995972410047766075129,92083492603,631625224633317973171051116414000811087613,4630248007016650494,4485992089236018943,301058098586432271553435393,165507141783267514213567019254441711366,165506411458017094789034281427580098313,29517763210385475901194,36749247195020614604557,301050276302176912354678543,3179184782133857213492353767184,696981373615767782922593417160451519026974,4630230441943570218,4119922483903759815498524792619,3763492480381300654496773183276,15745023091536398202709564798879574753651922739,2525669720921750189614031705908,3981527350535788343,17930917886525449203481005000496958,268414002115584923433703231,94768240448,696962762638974782829834699979537490384706,5709649634588562268607797672161985380414723911,102823139144,168167706273830821572112055185643935566,508976661703661302822213456,80757600544266084901756893431337685036722810918744,90989360890887612697430911022711485025384006817634,85080734143377154207030551772196116325,277818063068330149456789276096889231208,4228943418449380394298445010794,276875892503018377040205676,2069121502376488532259658396730630276257645,189425375231147869802389764286326642547,2900654636356605813,3723878398533908695342758238070,308313424697861878548535159,309522645521213707139389305,2535607095586705494855033198459,309521317409670403855226748,2069142770024421090913625362110526580725629,275160580959274943605189786606227822463,3367456857047807555323187468166,85080734133502650473727616095751116681,27666474501114692461457323891496849,3369037809536079762,2179001774795568617424693630867,20528274693987530789730627412203415,295011108088938316237150105,20528235079903912113953252200716189,309518217924320462598313887,170161711527160271948743985524848072610,3909592909584799651,4125765703511381924,85080409446555291025315261403993479078,3050430545678742395942117087145,32470161148255189768107,37783490024808610928557,4053593749522487214,4486128434318415792,3763492480381300687475947509682,30830530399284500837729454481381299,295011108088938300935804857,208709485307637860243042913880676046780,33798488866542830000066,33798524890939925075907,10385831803406527768505412305590217,2387020436816935488611519829963,291385068013400438760282060,2047223800130499298846135365848633000630222,85080896432399607344244718279998707664,763324407492544707267443334475450266181569129094977510,69792412853967264750987281008353694860465140471795,2535609509748473419240485951477,3367337155829698741366789117942,2535609509748473419229479868408,37635573774458804377594,162184477164676966329528653120705009660,7700179592930818284975712998420560121403154125110058293247]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1104222043878110255308249677370165325804302552522550336262013794826693432046025910415563831590892601096875153009114745393607245172730074585469531160960301894491082086520046006874613224836981883078201071626802212743088688555827082432078731797142675013127650757209254083483312651012065929112345720650376251737227094525749004459128448668555491089199144382286482275324948384156683035584384380099071796138371266798212780368196875935919583965542143351824762109211923463003847102398527492200396636643651361478237475795338081622074921923125094416731525778206821181436442030285475533650781822755669954112651076504930075311825407107521244102795705830183940647891432986305854632831973601368820016730330410318506900715632193750867755883107044418527079506108217868325539375709218462178641926597048052505436029038938351546558392575534611009758414380156998873759272407058864246840380069867386293728194192337591560112336644513669688982904848215928327066401607624574328885420431380389903335309472372157220526043320355495884754761445012263531895387439108863356175376530464770267603135833286524451076157094218397864016430056904231523050868854918135437444141063043171918782993515672630181532820854251697705719823413600701795660582928897663630118108769739158768857185733284858551514619848512030626213564038979000450302981570261134974654810159805247790991132847485304658644959131832939493902411053221891115324916336343210022024061971058807640762476760409888415909117490473591535962955746106075718455349425630309897442439917506818844097303556115364237411459135168146467320444221404755197468697584208404854184381623984960877087252532341056272431822796121101387821775872553604737099102231831391376224050681512415333561216249059109569472504778929949093871519471343863662740801094880213944761648263822814292623651895358904407385413363442900724660720386477915764794149778316162882238819763234983778856837360263872202915997802670184196946966734828372373582582317865236593958867722931531956010181223336270101954377370925057179651009973495358303160216295600800171591545873457287130262917514763282733109059996830330180538326220802960161678511561144452953529581340755423615811693556234757210966853917635096422992572813570805348456830417310508382464479133812949607994840341815678199430771433755163105368128326711565812343100117147764764961325067177500041717638844951575445441834093747892972719219873086209063934364347930847887148280637066082805471065834553117888279260305658050973638245333851466629322709398801115040851810586017862830437540734207454549383507412154071992798563951478353250048530107952165576012242609537914994326225965028001207315547170565878900876825369628727061247301180373894778619422404722293495372046381060836387402814196136988312107127502092726587896994636339057351256147773831871779278561303170247107973340351469992408920232056323121388567555095079827755473219270634794323959680760431043821788690814153323051534847707822462508747459115384171902694240794543750012066904703000506394033475805096000061630972829284005689974420566699606660859895477097377559131103290520656387968347940828264144613889413743585353020593926930658445934810630201179050743700634236602819331211057810533170986950558448421914817690743593371925816994901747358810450914146415676517821316167948503455774447895128356042508602069140405174912793807496476406112660764013828993687954263625461941284124337805696712858875438665812035874820176015517313089438360320631395507631250128455024279887272422364178678024057142674854785979310098494437842250083829977206103466485450723106648044500178142211931018735174655934776715765823895105591689487849470)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [251480184870609704674924566,37635663831053085710359,20771713134087215055784415351216154,27747505066844585657975377033467931,302259497341747723753035804,4558172851126016029,3050424500902124420003460683806,301058541002001273374513183,3179184777706134175467579643936,35274444571820121528353,37340191303813672114213,82955769894,170161143768255052534732516515558234155,3367345621852282965716307154988,696975387951878086046353748768245974439981,8609127665863885164719243376446236039901222963,102822352948,696982703330798934589699265315005591984182,128159419940173977735010359,3367308141019678125708655859768,2436534410725430145578361460793,28558900518836120726646333886994490,4558164021478561851,105503627324,472846642583613,225993748123297664182642430146966591552,4269801720039970882,4558164054496516163,23041728506159402222755218484402244,4486062439458412613,15165900697084577683212991300057834766845220938,23041728497696921485452814261459019,20771653708129330787032541903132750,22717170354137377332263135310551119,22717170371062338806881139238246481,1393964741804221002479084519859043618003029,115706861658,1524523496896422342922441930696009271875675,27747594198527414205355169770412124,3152895787706751070,696982703249411790135531167983658806679649,302259497341747719458068578,58441194949686898071651,512428528080998,5709682301696273456530777796160423771595479151,472846644156528,163513948826715592325604758328233826420,2535609513438380744113234319480,35274372424054317783161,4558172851126016123,18466410986466946747482953167751821452758358147,85080409446566175637804836508893452420,4594223630059444358,4269832506096916615,4288379048182891878979671693448,2535607095586705378276464007305,3486306342124979222029353883786,27747218134252147841164,3387150244924393752633693902990,265991427100954327112652944,308311653612226236653705361,3723995678507222218809292888215,3723878399419406515649801623704,261155133526670056931203225,2139353838155034741221621405851,2535609513438380717723344640156,3109852876785534289533020739741,3477168185889265822,3773392363734387113647961413791,538817877645472,2179007819424666690570567653537,69794999756745841757470422771724658937715128866979,3050428136091370625695794993316,10385792148212051807656014795905190,2535609509748563508813944887463,1388501613280131897311634493564652417063081,538817877645482,120903798879048162997311662,151279871043618473493724145106590477321612292135093,85080409327713050205361769213288126648,2535609513438380735317409568960,631625222767078766673821750665190008559812,11374757678449827597996462686392367093831604514,265995560126508718927518026,20690563683795981453724519863490900,10036386238300503480278954014842997435781781856,15209739850620408682285936955627833637412149699,308313424697795897379822021,5397281291516832871669747691206351211077638600,295012731618618159744031177,309513495017317664118577657,93182014782075605455420796788118659635141315205627,2535607095586705459666366142973,5709649635920062280537047598425715604206918143]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 18234624777727391377867979145857482604883516224512610018288985837468887591456948221145825656434352078827024799866371319996875622475766472588000260542174470727400277992167688502062949785521895863381929836037870307977469298408428111065917325305174691809005201204843676635455166732810305595195285858284394423288422294518671087120895752472493119084841401588361475106365339600573768424045603401090065925630825197544593503091960659664409973098247123870712928366295251032739776292864523865052765972951528238954621374973801960177325776726534514658378040476467997615762250660038149734032473421066637670335628474693490226490571745364883298160769503181622768974222557898015226738072547139405422840631914720142939167956628324617377914866516832117168004500644520631756504230858463094886884092126461834190540958309402003854436864162410972104395640267219867299692429224038424762640402136964106443695123889568435155802503394521030082199455158130501532435467373757877943637530002474625045919246008101815068352147356119037951285880536937489381595088682519165943463836803634598886594952218462076723466882018142899736053456672915938408273212923083427970217845206898485633390140639042648713930945485389078614992614445393280924542293474341362986001087557958018708989376788415783832897599102608025967168485985784061179469091070564906907389165522735275729773442453620849904810900108196529200700993902372143285165549053268579814771351317964674660024745087010040163495820266948024475645756441242308820906072658851325980174528209628765952912150083069849252279919181618181723111648724416835544979158544270710527052982919772150712694413244585928614245019965332995982280540709089752246912884155364872636842444576142443306280201574658731056908381469387264312618196056682312023578527282344809421436988705390611006571237522355405586320770129673492094359914225231991701433953007838767339956461940323440603748768018428899081321599989584777036018618283864046976872821380864585719007222105040107156973869065303558248807166998892841407326366226473144220028664606715614371606985494692075490404342330015710935468695163283913215686675822522820596677349833178856082086093322046517911178503497581572209134835073852260737304365058919124543345315849532319142430058931506417401174824507240856480140940046347104000757152191229066438880950110694677573138452585292450703820228992040117274163050846345282631323079168922859992640387596634833594970738060183076829164089629362646276340511930184511602964784771302687291966653439732834875792817041050603380665913400316980743500276497160628071060975212689894975522664263968523023775962207493077607311035593434644091040200498052180727923121377817260077593275928993369503640216846681941113855096895511792963862909072942915840540147938641688505219215427906899066939170542134029239555778631350679950670490037354000237364445749743668257495229330317274850370246501030677786050212792166962038269604554483735352829781560501221995684718236039404984787859602060789336091753656506027779941011766076809537723854063868955694837316755949881437394261654910139537382379427851129364716393054156426542722062710323826057455213053264499168634144294637531315276508978806)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [20771713134086034446171294494169601,19473341764272217500552294321592834,278086736225526344729139715,2505862679702257599573681904143,631625224633337783838457141342288332069543,3723878398533872664346716019372,309520579431803472500267694,37635916076618324089530,37635916048028336593629,143573987109859426783292477270082624331,763347065094763359890807167326955014628724453420112856,3260969004756769753,295005056854177621121866721,6253339157256301754607542356305273759021812656500412062716,37635663806857926155262,37635807867068273138687]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 319663315906704345044527650188450706548607498647121844897712427500609204331912926632034176093754601307595016033906596413519809001428314582330367391802059206724433001994590908620275298255598966661090185797298803489599252450852696218765297359093936332346236465848580375619125951711863638708630485110776267029108782520387862330634344187493380063584004256370214597959741905909165035682379738321265197156955267033796599998168361054691766050391105858383765301251842461687724371707814653266798057198214711453667152296943959983133092366651336847024521227921026099601455063057661533460640083662448972614364140328139398383254867965389508126567828323919929180974915913647726069747041357666156294197095156719840499390722165713072112001615687261770185803563162496157624276154461869752334059581730238459719150556353481589379652010475923684236117035411750332873033281162100625523596852581607414976883862122693267829006178301990365765204611309587982635202255524523646666374675117230063518531508979698830257884984049572889335652443076574918650456029171981354920836902928163332583957160970389318361920081482269436992163927655579755804591095546367192835134462481868688585119619297874275741583268612424966948089359420154093481281579678568863475326839977550148601311427857514722968737147460370599867542692416682178721174578604634318459541410461531366483691608842378090554789313253338673610927213913449443365858143391378699162261057284145842116823374271175947508182770986741046770109517234182128436581924766635616870013541045821300284318689031324524895495136085496193936225056321467694901368947126511046242050474211707890053185257701396712126261782302978242509352524753412157522904557790645622664061601471575948442333190310685483019113701269462772273244838091601476639466267534719940012485524719401605497910865180502031094681298341254493051062410794697704274241588715734659574433625400058600486078884667374954087772948554923226662218640421765211142051276999540195444696867513768866002920852936971869251904844234215570193162727651905109384990628454949563186361086823894141491159077870380509635482714350487236585332635223379430254947014186573325503640045009403133320056088488888726661260571342806479306092968722966412324198345012331526790942887653758506529639029954060190534625427482809976745616025609862333302897309906383441902524967629658873448302989005713087503424027382489179356333485994770562998104895132199180287763341284159191878368973695139176031519266916250618425131604459064140137667619565675600012462649512673782070469477284931376190096950699362391685445202150143335150494037394964306694491036981966819513015707186521161739029744723157373728520272176050284027336641026948322773288450368168899307663351513263188975840265103310374905324745429891705045857712740152566715594943521661631091726208812001651492016277759635775477795650593865891132998198)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6277865081356184566142751337950961747344009166211897367583,1393966071762452872272037522319671197080660,1393966071762383533127007692584784856620122,93182014782075605455420796792841188247597545757836,36011359356102146694293,2228553225847157128276899798166,6423311598550435232545209456174082343740185752,295005647204103766479608985,261158970827684766871887004,8544987153392101593004036647118900000935931386537708805742720004805517489944691159509187545931015,261154690570570116933524745,33751197377366225412162839523400971,252570844993723508733944868938359676174,11374605215990840502853081248421217295131254036,3367452008653097039534465260821,625343159317123090241419388088446441648611484038312455329545002274,3451243456518506763625577174555974064504962091684715486239399000972585,16772022499487229543104469770582475816322145580,25962752021863695313028309848726829,2535592584787088904004961869102,93180765929396965399372434329674339281044310203697,28162158444377729219403135605186260191243337113136589301103077670683188535,85080734133473633745173519588387331386,20771713135295107641551540827725118,1529994602086104729265390968916284338380101,3289483775310325736084340828555799495829407733971134739284001940446536,127330230972053134336264932820345743830942438946517482200947553905864599461076056599043442,33208102968782306286963,1267796894125921754658760236427,3733781910583041524623104548238,1043089252123059276492290800762883778755550247000555735187453383513883991045638301052584467862,15543241085455704875124490093451887572465260065153601697752844090304378327036994919905,275160580959274943604685319674408869347,137392573279148135108542838493700581355850187939312,28162158452605452333805312428565960317240536029312680216882896483537001974,5709671415982871809216505190243152128845159932,10385792183276952099447111194189311]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 56024065968892682448025279311858061671748607538742933917817138415717288769054552537347874410630861622409571313736108418578857890623623508629124703465116331740140855478514287535158570944770464351964341567184650968736490158291646627722481886406784647769518807229607533882997741647418513204221587700744768951038784553009786589899630556903919301637319933791358384230706592936435587059097685796319244238832622524795951868454783058760342095716690300475257093324307454028309845973437199190515445051980225109882770450156155230493444687380464623744209873113640941208889221242588911330890666788245576598479969368507035959557800980487272652233418342973633862596278500914159027536271229569035449579322356426945161470881028200059668821178838206314997098487836274004978536883858493358484660006325882161249380940059193996789155684030510031805687024207341241569969430308263864061454401342467712675467701229057622266312404245760920099755970831883625342289304858198808099754891112417451738503002953136929477828134891695425151508753094172240487023991407911919529617050954616174141830389882670495348275369461786049146371232869611856621631482533168336362464518007230811145339942450279441679265088565634461075613587298393628828033768415660295917541653300376962074505110784475208646246787860821195023179010918021208849140483534066645787308415276489847935486071231951296082319210130538897021550318097003409848086513272882541258965959335870582487045153697136308954516895282894882447135974627065511955212873213257886603942752459473078564665379274559843865086219559612234297641545183776114560987341824463927334805341151486055067245210180500114036034170006156060073068253966238701217271138690611117044276477471546527581337595435348020350776130176686584609111196745697131451146275555040672054523086824139241912128331858953452166591947520878358919584326137969417021829415993603440702252357335564005643964599998806663388160199595526563607137164411360593727790010387144808788137129986786123929620922421799415828856118324728714298185594432858665831951175562483326885382260848179019414190647542902016055880623495087602387223640621249243836958639877796717682567635073685335493875330722241375119561028574485477335452179510129828617249215584514368270046152796827579998399756282753365536002701614530147624837814882630148191907969690151665873241325928056507057626042469299971235612027775874367510405732669670706425180762787646533743286860488590949536036009578785580047242993875252006624035857553074076155315038837910703558764652444938090857128663134546106195372538974063813810896342389057251380940659052598167407390646442885068614988322306875374114174548253158483120922469618074605408480468124480321993186576923948354837832723838231318251819750973487452812253392977543007887825667661694536069654365939737980835633661611910255307700981647042553056296750775235684670437412017691258183912901143669723721503896)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1388501613280131897320932769589265196326401,1897368296564417099015828293318984596222326825559082056371620427697363050586840775,696981374021346656398499168730853531360969,10036212008412296260522420662589495425253777100,20771713103860527412232169717472977,20771713129248412454085742837112531,2525686645587860659281306328902,2525686645587860679074663112519,1889930460990196558611244635931464944673751909622300122338739448541342930316336980,3693384937730350933,1393966071437825365387176421834016080830443,2466273990020489103136080011244,308311358410295443220340717,170161873994446093104884662605880500210,696981374102783336584288512229571866664949,15543241085455704942577025763059474502922833912994806266094290617140311994446100176892,35569538438201992585213,1372103583915681232519409558769605563916287]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3288574744755701545258811606479492225554097645792879815851930943380220724872091538590917527727186123105080118344478013216930055813705855788794039138648553745849218069353221013851743154006687931362134260722255306555093726892392032914414975871274966067443785421515686194795622016114548891913679693528112324214402376027678008577805573366464661655004006534555949902366896703733925773256859001531449001540942762211689012546973292917045165356339287859024858208080566172668839342259493322756235825207612190663928754070729222773640372957093395393477158297693468802227478976368700619661177237596422579274961653134044433576585674934075114344039807743383165903627373511211749597130103124982980647105678368033185252963638750620271281430136872636928273593495053835201623204946971060050582340239422829208220158425425586219871570616112942468065877953417450777341685025391541769587897268657305135956370804972137417330348757086704539886280967974962107865007623976428438572442639919384977664215905357943166011015990339115645070815308160921670381279853624488194829357486717595717382622369736734040764236822063450876646338584966378311763803052866152059702203439789468498259866578425906194051244856984728080969199439957186486825575723511764587985203161371073250082882523203899932857212540940228081615583068724339292486988922152839564374736649741272947862363604769151791148656223575496196564651225025522775883402715972963404645410865704506496441624750961823598312475931546314261865123743379671306977191826802874196758603174400029052421565015059788474820976858504749177643988975702416912595913646897544212798510294378764874468577301707007384058002414592732931904534756525897395959122695883016766401728511065411182209706274769916951439144592006555900581414152048084164808947715820901282016683844208918369668686930795184618212920703356587880451344745038057428579929433722336433785589780787047958877736960609547059669471597836417599804049904186687488633113269457017952138354054753924645815699401226543810607910551192095138795340064780760064482616270266299833384163618530520663787028213910234149721780885713243980094590769856034271442341337470871069175123993080625796579385968990824574371837853325998459656423424743423650189925620680372650430759740662459041317238770791099229410689993092648307925112256484648124735444036976679821911789149944412105362000708211915701691190463352525984001715269970137503065301367507429477734806481412355253356199645802266678065377885329472147464115634219191307042535448578418934949723179568333880652696581765152146743291933839776090701365875994523307770360441177075511719628635222030960426063307854946339193236516380027857759316264702003833953842304549926168192880028743613972853368713931894289420720651103610504315487871856301037338998485256730615945158306517375369290176793597)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3333000207026233437,2535609513290770745133011083397,295011697790203145453445256,3763492480381300689676313403541,4100212171066924124448875192470,20771713134085296324112199046668452,4594197233455866037,20771713134087657903736380098126027,309522645683371894986711427,58441194852920746942852,1897368296564417099015826920155085109961280773904488681204479249254714496019210654,11419370059213399892184681947863272733923811752,295011108016880720856883630,33208102968782306288059,2476175089826243235139169100220,295010370147117771401077214,2535609512847940792173610344929,15543241085455704875137664575400099682758163583998954035215013282595355271005223395826,3451292826677594453883780644502622409834749018018984313187811130483199]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11162294823956354481874021190818936695992378969155491832706865879314272021119759179635043795568954525468201841699755781566240049730755967018785312952488923779782119751655486795758297029738517824576462453209270578715476836987921489178784899049668619871325832746040576960531853916270277234337672324437222289958540868291456824726073373343254046161626557293001486386461238961969400353291155827122009086653540541423376689177029617217973998544432866973058822426985479982096500162859181308560722530136831441569065918715190144148379195361114567537465558731496907293601398232049269584251217737738917966138601354415126006356037763944051102659107772323145515850755280260655086943928336092370839744890290676587277526988186708397631744644665955270458041430390090362648445914108906548391041496503937193575960594761940792110673367045953031737100390316937638270634185062513238282692799162179027564939549422912057583193272555067425675212934837445749653222179827207604682880470654403006096346302483897355734088254279728741360896708398967334870934749972230106148983569183267965920091111644329350595617267738226943750209968848893016209179898000387588320405463882978077574659928517917048942573962099308681532598489569634562786607144694926494423834332533631637622579899636048988964038777396830245123780070174874698406846528221773976919588445306707243472913690618403356072081048934647518624356428072811951622266446841434535988737539373297354494027960494328765692560692996293658679174011113430949246259133334264127261351018273263631960385970937114495601619755429824075283538708301426433165420967081300417290637820502247004234623520152005439939783654508746537168120067504842486714675628279318638029248181545014920655924751846175217483293919792041159742432968773034734545115673635295026847927071968373523573422469711182843789070048102310499874495756673522842098338896762964233363840574743299154451288169419254783872872050462553112598083143756342791733450752201371948487791681742207083664825503477166356546262938050270194301468917604531267964100846053104510948943357751809056612213383017927416702131415444154069210973236256644744219523721382056340007777686331434648535775840068659332196654214238829243657714196221164088073305506527017617247911297573266537657149524675569599933570285982669018437701917898108202122528795782475422232423403931974294833759973279545180887644231890989297435938807461261194692968974086967370262389587912768119656724032504183512619655466132936646695041243644970969050050584268584688540958690058190485532508797221509103013129952335004555636192921125127560425230216952358890765403009981595113092968375779054254879988416651235436520840921596380557080547230194580390904140420552290879246719832087834338838995822785445918827288741200219241685206701899291741837054908007038262778819122859440800665770229987119959147424455486585497158406164133902217146928)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3773381483992360453135567299093,1361274370817997264504687130654354963309132,309520136169443359844508242,170161873717110042143558576968635261629,170161873717110042143486514976281895623,3405132584229151432,3333061792829809431,37635699906023689298766,4090336455013078189851198169936,22717160465124173262914251028997014,4053699314453062551,149556000185673378618320566381085598629,2525669720331399946787579732905,45200429436972793903413826118833330526968388003697432142685099,19797929666752393258261807511511984,295012141214655439283823537,295012731618552189046367154,130939343416618824950044408346765566904,308309292032646025866486714,21842746550680366228415,3621195402294600640,327668424516546,261151591571659518334739395,538787542868935,20690543876752105810274801710048201,3050424501049752422387882271691,265987294813891301225669580,85080734133488141592878647091749594062,2047343430893508856515712272018072604025810,34831632655246777525204,3405101791461581781,332092512805846,433248119989207,2525669720921750205012561241052,37192617700917553013726,272040188702045547884979167,10385792154261403776670171677893601,3437763481979139249638618464845287752223612042888914520970342713926627,295011698258590702987813860,3723878398533872701730648794086,308309292032646041974285288,1039000259076938047284999190697280821973567397813689878989463875024375713365041004528774816767]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 26513473357128781950672813025586887340551290108508998629157799656606254177484864462806342641713131378361198092278998431816492975528430383696037192006808435579694103079713967824696601580774668895796371237505637508392155491161691667490072257885753095405471857770725844133834897623907430360812253705026102977075930197354909532322649890738280960476506573866064346626504601788897442002603485152661102114002975531379716527387706290260255825415797897160380127246851684624530331698453808189165421724077723102166175241731564268780027822970008796424308845467817351508500307464307592500378964363768844449346870220369015610238323071178617298819035873187581141250624571775209239012123112298966252949226090222919042333542077906327234835306236364818534596828445387801907407549559078774313362550332741979984093299397540309607182736712912469768973763146969673832191832885846160633181665090113218801788050936375973236354714107241727646208047816033237312638919374111079755037208619969608260727437871179519139809195383167021380575846704073337493839753837395517860701856683328788753689669654513893750218726959781935796683859410368875247678475020629972732684929802578180081421996296287566515555904346165858036335044259117899917349109363813635684400828671712850819769844246185842374575387333449907412498617473148327677455590592571933582724913670813793427290551158345147309843718822338374119016739614225201100213692383545003984010180596096357582549428424263373767227812621284724837299490057210858106247007862101612686574139820187848467616444325277106957739955136456063327045169689379795837783438307424837300831089948613075947072288749301964703395678273936219158281505381751925638240433285732314230187765544867774229316826232168116595499737444890582930413867939732362385713134052611801533893290720633891439966494913818290116015272294183554539753581087498076963280803770633776281944540726198408336437953242665549476368721230696061353458910886203452141950851132535916908384693592313547085271956289064573970805662863616475201212573289522859399520267734323137872140076096838218850658340002615119589686015282482229150617433792528474395737948873420571704544212708382266752772054276332901793105052406969717672134324424227255076505147279066107418080645319581938548462317805305823592958336649074031513310258219225886932877054685416098071669082668868919371564567138538453826544534898518488449883501018342072601955174812639586235315831340476604832831384980184272085424095383633497137549502758440521868550588272679321906948483549531329938835254771842264924339288279350647922654589306859204632890673593923083332571176302918483822657024811284515510367526301491013960994322410363095692292877457232319504626272356854605898129595436714876387436815001076508939841731857821431175362229063210820058977829051949441159174434329378058079590936693851250964295411373753258325490067923574899743138786263192140579319060573716376042373628969409946346721210617256235500328)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [208709485307637860243042913879870743555,28162158444377326945405742313485894916709848089078793164662524480854303775,33208084960996975354926,35569466310229545755726,696981371668339547112164735780973986850007,28162158444377326945432685096437786177309137352832734675213316739265865023,1388480343036021127503721462058791622812998,30506893262560675186564740404749640,2416732202847023942105776170314,464029343229259,464016995132748,3801475731665134925,36011575443127452575056,295006827147071980487451986,3909313615108515157,3909335605877941592,3909313611885716827,295010368921859365391836510,3909388382436468065,3909388382434501988,3909388385120888167,481642735674728,3909335605878334827,4017487970317313389,2720464469087757680,543190959203698,3909313615106942324,3909335605876368759,4017688096197518712,3549128999011886458,3693384937729828219,3549129003306853757,30108635455094245336447,3549129003307246977,3693384928871458179,327677014582661,3261533675774334468946653648504407664812655311855175214472,538792912627082,538787543917964,464029343163789,309521022117658833593443726,538793987548559,4197618765568026002,4197618765567108501,3332927621004273046,3333035391398323608,3909388381899203993,3909388382436074907,3909388378676405661,32469800785501563266462,295010370038993982719665567,295010370147111172987037088,261158675986180504375535009,2436561007091605847881825428898,309521317409705596817253795,538793986893221,3549056431244453288,4269685152475915691,538792913151405,4269929250501567919,4269685155698976178,4197601170159838645,4197618762345883064,253900693057180352771139001,3404994012745967036,3404994012746491327,551988125050305,309521021829217316309444036,309521021829358071515522501,393660598134214,2792522055609624008,3404848873453004234,3404862071351158221,3404848875600487888,3404994012746753490,26861179837989486831061,340889142699478,393665700832727,3296967015183099353,280499716879306876570183133,297428516934245598341309918,3188794843964253664,1822441184408178196353467164131,3404994014356579814,4629973125887436265,3404994014357366252,4629964329794414063,4629973128034919921,227298716170479831587104245,2900529283439928824,2900529283439535611,4630107279459362300,1584749446705064616569068201471]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 27271018442894872881289464422407664293550004025046980541856119411597637035152923827489958115684262571945744779115900759068945112405402844043724491301854546954442796151405744793057177659886667967829569847023582772955380561356062189414404010479098657450428017543847418035986532996989662494549671135741499019850274845799525405503283209029978351613016733720321965764052420941763306387685484613169299109277946333454033386385410126849842682150494207711295285556601599590999249525747897342292027519400243365682296905703086529495843131293589348441900892587609715480751893655323127652463838197476828339576807796462777150484666767603979989489553118760525804742561858183417191247149929855503278162432484098439435246848735029030735695777395023024073521140343431945499339598412234524442709357688159984254049380903103063338000250782575675495831221304897903805440308459441731532180711820957056607477826603794923110337321066072006900068695633106886519302833596747800327622750873799840082277196929777052067677580176509338572241919952027562630813345318880585775029747434043587691559816440742566220436891763692052063294756559501420360286575972354144101927106688683672737643863084830622696524150093473145947836990192689632696220118488785359660773762630323371830996016586955336172557400919148275360515256171412222191645229725314363845642187074419773900329706815028861762072216125354337960091414923646443117141305182599484398815460614555191871597030341648494600551913335783240101156419780099883287658091130844593856447406986661185886981222656583859410949530381770672801347872403796661661258766358922233987584228285448235198923430684705473138906706716118981462199754245402871826599230541435585846633043424787941794200294776979059828788093400913170122448877257781500760344954712366516899118680595215803279106317078113894838526354705558539589004031481655340159496433779361766635196257306068148772447481788596384893306449692403276480680285401788482919936191990199529971940948563861099487016770271679949003328417007620522727104131241146629396369627403610024191885393986871127181698002869107332208406005453295944059180447264211319435978281651621064964622728940489627408574838775062659711421206731412221698995431825601532488385905571000619982695002672934924019383377639384156856488178870509145365555234846936508938252731581895609703664564487854855400227088989712495281745181475335559302256971807019234562445032988730472809132719750103913544929597416089126344439256624198157484790930965038771649177052024736702884381526621960364336118051197607934436157586016010825104150474869931831597474378248022003452607278858658013841446904563921043376540242748047754072049702160799842049535667578527788090340924505995523878341229799446725896823147827248927837880633858089791292394508164267341037161955639814661250973606392494901983091069444370465289664030141121435373167303584272414036687622810453596800341814394189222740303381288715721309683000765424269236320988208172848407823055606356246347625890656794507906654551273126728774247664278018368667097051427308614598835121891929035862277069869365158158829736614420662153630387764528127559308)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1584749446703605406305039689216,2900458905031943683,3332927624225498629,3332804475701962246,3404862067592537608,3188689285478360586,3404862069740021261,3333066162691515919,2416674169685748197033971164690,3333066177724294676,3333066162690598422,3332927624226416153,26612115992504192394536138495108635,4629977526081431070,3404862071350634017,3404994014357562916,3404862071351420455,4629977527156745770,4629977527157007916,4629977526083003951,4629977526082479666,4629977527155172917,4629977527156221496,4629977523933947450,4629977523934996028,543192569816637,543192570930750,551988661921344,543220756850241,3441027209423038020,222465965343991384744142405,261155133346521670568650310,261155133526670053709981255,295005647204031185825703496,295005647204097173703239241,27747218096864454387274,295005056800169633320150603,37783111678449780794956,309521317409705588227319373,229723652944902799149246030,20771604159083880686265386021037649,309517479982482315373717074,309521907705524752689800787,309521907705524744099866196,309517775202462693835417173,309517775202445088764470870,309517775130387494726542935,37783219778036588029528,309521317301597208548681305,309521907741557939702277722,309521907741557948292212315,309513052187373504032679516,309513052259448690256651869,309513052259448694551619166,309513052259431098070607455,309512757039468324679853664,3404994008987870819,4269898481625081444,3981597723841144421,3981597729209853542,4630186451814721127,3404994011135354473,3404994011135878763,4630116075552384620,3405128185109554797,3405128180814587502,3441165773926573679,3404835679313471090,3404848875601012340,3441165776610731637,3405075402644661878,27893656907024627017336,3441165772315764345,265987294922175630145365626,265991427100947726281352827,212794558642941571084330620,265991427100947728428836477,251482546378114711788463742,262354761052225871796807299,34831632582670418060932,19797929663126354065530604550760070,267204780931709796950386313,267204780931648221076170380,552017923548813,552013628581518,552013628647055,552017923614352,552017921386129,4522104459341276818,4522139643713365651,285334240503034159461443220,4269929250501961365,4269929247278507671,4269929250499733145,4269929247280342683,516831403189916,4305958048057796254,4233759698275673759,295012584026615990944999072,4269658764196849315,4630221644776744612,4269863279804294822,4269685155697141416,4269845698623710889,4269924872050845354,4269863276582676140,4269863279802066606,4269863276580841136,4269911669321377457,4269924866682529458,4305962459794515635,3188794838594627254,2540322667446675127,3693261792425289400,3188794843963336378,2179001769039697793960267753149,2468265085219907263,3765255598414243522,3765220414042154692,2900529273775859398,3765255604856694473,2139341748600321390945778542285,3693261764239566543,2900458905031681746,24794892297952102754004,24794892297939217589974,24794892297952102491864,24795396701105000195802,223678138114639618760287965,223678138114762767283824352,223678138114762767284741859,280502669871779273676957412,309520136601859309996353253,251482546053851139497535206,251482546378114710714722023,280502669871783671723468520,2540322671742035689,3693261792425682666,3693261792426206955,3693261768534927085,20810305314711457539825,30107626648766975485683,3981522957050455796,3981509762910922485,2540126954376931064,30107626648766975092474,223678138114762764062598909,26861179736819384493824,27303361114260523230980,280502669871783687829595909,280501489100014571170834182,297427631382417280946874119,481642737182472,3981663682461050634,3981663689977636620,3981663682459215630,3981663689977243408,3981663679237990162,3981663689975408404,3945494157615572758,481642735609623,3945494137751349017,3945494157616555803,4017692479480080157,4017692487533471519,4017692487533143841,2535564777426914143719394912034,302259497161586142177208099,285334240503047360043427620,227304030166014491901699877,4143749286164997927,4143764709392557864,4143764709393016617,214005550966101865803589420,33945342142012089968430,3134881389465741104,230931693140413786476226355,3711348761387050804,288967807336567059718842165,4215751927169656630,3711403721937430328,269622632606906276981483323,269622632606972250363504446,269622632606972247679149889,309520136673969689182349122,309520136673916904034281283,302267762383909433500444484,3134819809297475398,1709724839472539217797954163102001209878344,2416686261009979831313793165130,2416695927988831702742238635851,23761586234516103374668,32173914188796843173711,267204780931709796948551506,228505427822304281140045655,228496573277049315358844764,228505427714204695943620449,2416732202846951884514156226403,262354761052225875018033000,262351219097215336421566317,538793986369390,3981454772028712816,3981632903649830770,4629973128036493173,3981454775249938294,3981454775251773305,538793985320826,262354761052225875019605887,262354761052221473750296452,262354760872077488655476617,538792911579019,538783247902604,4414004872534042509,327677015369615,327677014452113,327661982066579,340888605829012,3981659298641618837,464033908139926,3981632903651665816,3981393199377557402,3981632892912412572,3981659301863237533,4630186457182513054,3981641709677193119,3981632903652059041,3981632896133638051,4017696910007609252,3981632896135473062,3981659311526520743,4630186444297611176,3909584125302155177,3909309213839206316,3909335605341071279,3909388385120823218,3909388385120430005,3909388381897631672,3981659314748139449,4629946733313402812,4629973121592469438,4629977519638980545,4629964329795463108,4629964325499447239,4629973125888485322,4629973128035968971,3909335605339498445,3909335602118272975,3909388385118857170,3765255604858529749,3765464512067807191,3765460114021296089,4017688098882201562,3765460118317049820,32173914188804359432159,4197726519855425505,4197862859297269731,4197862857149392869,4197726517707548647,4197832090420258792,4197832096861136873,4197832094176782314,4197792495115184107,4197814485347739628,4197862857148475374,4630212839019915247,4269924875272464368,4197788104585783281,4197814501453866994,4305953663701493747,4450068853925095412,543207871752181,543207871948790,4450033669553006583,543220756654072,194651372802360576362457085,232137519618993777610893311]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 238483043701988079933871797308774909094958567424346120338247278366622489724998424505347636475334799793025828650285339439421882974700871695008037272063078300857750779558499005000281464710499564163314199015475064382725527198156040868789590752976348636064202252937057942248324184997506989928544980743921383216669637296100064992820440879497602224636589632825312660461819525344730991235180651080803982781658918506184079979303728923567500465782089387511318442581323299106938771923155932804483154110131534132550219702665252820735016156699011346179893708859298760401272241320542698244898804401568410673613998950007018067491093492482596629973409877551311536196471364076921443161137254073863524764099571082000345567912475411995714953453597327996292300374690583684076730882391876163820830282044376487802173692037267062693618674934662920743997816348278164787685828748283430800890793512052421375365328490518568774527264424962631689331510184922267860964460525890632039363331653127431954797861691554452553753777007464365057164382058914607877334987407276582614094042979524091794549192859290251277518666643771229505267002128330042281614839659525034056395251963285282389438684018218440739650293746291721610515961695681525065987532243972657612930771436807269396644282290956635557265313397964206979727162045036030701091630298077785296480516106355502614620699136699732069495069500693607675482704783351412498771702532855453676082383172099357523271078373253700266851223728861105651000208827955170251537660967760127651179830575231255856912050502861737298055891560250641585728117686599607754490806915443476385215042822112331962479155745812535341243553165401939036726969089085591209064924502439274840806153239322198897783457501599039655668206335814774756602635394735043235662470792466231312174786174027736124719034225015412437274219005723127533809120552584715868073622720779081780502387653792925114942032259716568843806378636708736423620934697257917464011414701303302710593888240066443019788627573802253226070127635979051442509104145414854436977520962163269700500906968594085113777261959724779775725923570589437683810710829442897660624556584933513723903919732557436314213854154492999175928605438107382912570075084856047749636871920047119029775256919889009778660709997432326297947203518213830151470912650274221786910863324442861677077799853637962604932076695258011342735936282519421847172675047556417016736463233331851083826110109791220879752091896722511014769477248045016942967807904336290132372372200583383682322715301941996073829048560085543142856671331238578387669260041525602486712669806443002413213322192589659054284415865405626132864117554933477981113271916987538007814243704487843288180046044511620884621106871744149279818168494421840128798835484825774651378643314127725142415841225099472044018040569527850592534796923943168875361271215751381816795456609535776346276144533451127252076298640403855212017503898497404077001301881899896512834948514759990080150380830174157378676342674190047292657853238895741445664041860722961071506503530157155659535585710617045455369584391778900843340139943936871630119865384630185380956948859037503524728813983898068241992688568418175727752619750549116386879979675579837204594763248270963975846981423610548872035395605294725520186930649389618967765389978221693089892158741466510055025868090445020414766949425715015215166948384489117119738732051772492669578120524635307054587661809039367358048038662430218234904654146380117371623624999443783592605255584152695010374474196049093413906946542072606338774552302016764345181415869000012139373778809163360745320262465678361032290126077625972109134682376855672874533331766847301169050518111008086565439400406741649789173464762804861214502211359592286860637874632259443216067965154686419192798192418869304494646240151359125439225718553417556535688756432190462534596436647462956367280184653102314206550300413)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [194651372802360576362194946,393666774575107,3981536154948085764,3909531332636321797,4630177654647826438,3909531339078772743,3332995813542209544,30506576349909879917184437866735626,3333017807532861451,3441165780369025036,3333035391397406734,3333066177723901968,3333035376365021202,3333035391398717460,3333035376365938710,3405128181887936535,4630107283754330136,265991427100934532141819929,265991426992848141084928026,285334240503047353600976923,285334240394947768404551708,3333017803774765085,3405110588628543518,2900529273776121887,2900529283439798304,3333052994590615585,2900379739120740388,2900529272702117927,2900458903957940266,194651372802360575288453167,3441156977833551920,3909478559836284977,3044734649991178290,3296967015181068340,3296967002833037366,2468265085220169783,2468130931916417082,3333066177722984508,3909456565845633085,3693384924576098367,393660597938240,402469310048321,402469307426882,309520136673969680592414787,287759176700890805498816580,309519841453954130643527749,4089701713528891462,508035310168135,3765460118314428489,302267467199971058545207370,37783183744840985618507,2972668238117611596,3044796222642989133,3044796200899717198,2972668251002775632,3044796222643251281,3044796222644824146,3044796213784881236,2972595670350178390,2337513710559445538330243377240,4215751927169198169,3333066159469373531,3333035373143795804,252695900208841591641122911,3044734633616615521,3188920201175378019,3044734620731451493,3188920201173805159,3188920201174722665,3188920188288903275,3188920188289820781,3765464516362774639,3765464516363561073,3765319387536959602,4305900887143360627,3765464516360939637,4269872090124396662,4017688111767103607,4305962468384450680,4017666091201013882,4017648513778919547,4017666099254077565,4017666099254405247,4522139652303300736,4450082058265372801,3585298547746285698,144901349133823219849134191889670350982,3188933395314911368,3188933395314256010,3441156982128519307,3188933382428436621,3188924613448312974,3188933382429354128,3441165778221541521,3441152570391603347,3441152570391799957,3441152553748605079,3729418120178444441,4161763684406012059,35274102256442300442780,3441134978205755550,4305931677227493535,4450082049675438240,3441126189897164961,3441134978205558947,3441134961562560677,4233768524702361766,4305949251964774568,4305958076243519657,4305958061211134122,4305826106662463659,3729365358919297196,4305896475406641326,4305949273708046511,2139414284150363155545570814129,2079920626715704056644019038387,2436561007091750084027724605623,33945288105411482233017,297427630913880183925647547,288960574339203587943442623,261158970269240612908378306,309521021829217316309969093,309521021829217317921040584,2535586537648440792181857593547,2188929472002606168336065112269,227302258882196275537258704,34388009956585591941330,222468621639056402794031317,227299897410698060177746137,227304324917506126621845724,253896560878381844193487071,261153657138559822728276195,309521022027578026697697509,297429992673582371053250792,19960169120815644304629995424491756,20770930606057578788956996522092784,178940503226575527728785652,215210638998255837792577784,222468621639056406016043259,2139341748600753815682359765247,261155132806010540784625923,261148049256180663871875335,1584749446704686358186202900747,27303343091059478243597,280502668286327467560151313,89161457982718273548535276255307956977545301993748,166828499292906827820227497280958900501,143567333845580147722294597092966443292,24352170440183073253662,17931472532025100451799034669967652,2060181287704068120257170516262,17526062023222714032383129681832232,261158970233207414619777323,227305210361248067991775534,261149820359863701973772594,261156904197888751336827189,2179035627817570763241108285752,1393962747637560196879402538445858148460859,538787543918908,538787543918909,2535562341126368820440664418628,295009779653006064391694662,78926798092731254358383791774968731321350868511049,19960307770096206695849335431407947,4269685155698977100,267204928253599367701539151,11017771451604375563183123152392434434984028498,6277724370165843471061116714369653680199899152738939447661,2139310312545325496947902654832,1214212565989171554516357263764506278504818,571739446144317657457565755479403463681073711860558195,32470161141624292911477,295010370038774063212276088,261158969818808070590867833,1393942805972002060325963785051956774316417,170159033932141251440337205470414121348,28041321078955369507208,287757109908769475543443851,20771623968550035493797628031805837,2535598631334360073257549310351,2535603468218824695829374118288,20771663611648611601989458031815058,309391819490290830336110397315809118064885170992631110842032728473,261146573588835516111661470,20771623995127216659456479262943652,295010368723722972020091303,32468071220708540950955,170161468177813165923924059079623649711,1393954106114065040293544507804626042169779,15165900695090572202071140444275536405828610486,2367204931050850553443844565431,295005056259511152869812664,7181498804399222298555642543334888899311741370,208704292347160039917607896424129571260,295010370146974803480029630,2535588950776776772254004554179,3723985993964836054261940627909,75534719933221490721030298039034859814420884270266329258928601,18466410983133816078737676939245760165234485723,2535603467922793871796862069212,2535603468218752640433017268701,6277850110828690433699075037393116337434977442547296250338,34536322565486465264100,34536232504485276035558,297429992673586770173766121,4269685155698977259,4269685155698977261,4269685155698977263,2178967919116730649118830897651,261147459050506075830659573,1214212565989171578701220453029909023631863,4522067079435594232,34684058707055683250684,8519837540881466072062855913547922577394641405,2535573240498019248105660885503]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 28400196386378589060408553633399065579965735256799171226560423680177493578522160080465942866302268825571530939917042196776549923482424683534647999017057019945961941034145946104377111617152158011128173038370112715161006743783120204733769881993640004102997037331756804122718429311958751757781539024716534822676736934742537320730519506721321551532489245644793957806506089823406907777007243554255021233566068008156456031186057747827158225013595964768828191125584434619810253483944134830207268903544034188731191594639121710429610338171127872845830228036437374304598229383548860038216565865150657773085650283517996210173947554230255706738297751786239389465108883243062598168067520634369828908896195794298849079922461065034817944296991670828605727321962692965867203338322017017373312971167417691103864352418669750384677083986346979680974970458304974801450454413257103602688508415850244818841013529144651356119454822372438845998457105707042539782414415805188629838366685609087704555973164917153879696945277330299619954938504944213954675205040854058146181765718059113708049132865907309573109808326140732948933703870452418849600118177708048789557024382166296157314392384433737045346332365716479433276073794243668461782716709594131572194040687593578933718315123536174213407209251107444299617643026728622745979878384859047364441906430256109197622977466662119051519699946767420258567201601118860186543917377070182122801931009233456723065925653925931491307593455617445034329080516320485202289569088662744855664377425310023077013490364327230646103381398774114755765487418375372888289083512052843863302194516776350158234418074459631234714011499606428362188019234352858060051489069525261676413789120181484086528107259142284698626517329894197800258920975972763001711638068618982172096929404213166126668152881825746763856472149409698124760833848745284787458775557458774195382541200258082674580609232724077184872199164373146826392262888273924615110303132023689637847767652607806687208585367190971326547267912449166283589057795798437093900079535304284156165764941522017881688012363287258481685234038605791807303380035201079250538843832598103962317467668463236069110232512169268067860113093412232373038021564102597611710868562895325296561033656320428288492087816625986095197074331520041706920018788224194810215530441974687866178114096257141006312383030296277535053641365974225054797747444570814906115952481564747170540991690578575626609460087741263849943233084616232747203609245637284798844672784043722536739789965971304341234618754203144824759743660276520839076977257305686163073828439824641001542975919475736296318984591189006594770111451521334826996608044961316973536128719835163519133649710454302399360765455438052974180749675278983529548552024578770295330984944407026732749156185202217787807607949213506458981452696563706857135766499231493083057311473078568210671394209271938036289701151870382443389078397025436208763390028969277635317479586018480116567913517853087825172204141574875407340751598158487467838149429116677917789779526710159302743369667704255009579669190487734493639449340342474353295411228700941100381378923197615562268675460069137255925101258520679120253693395452341682563785072702438598235153687199610091707812428568999932441249435502187769914187081346016873881630340995092897943555045225195506504483133125392784302749169572544215835916311478814031294386607952214835609569343585619019131967862280135212659888251540920202916729704369391878773890295122634951161259767809567660132731583264479583860564616559675656337477303534796167316170104535675528082307370808120821781296301692531886199414032)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2535552680641041085551484873217,2535552680641041085551486446085,309520136169463166354860550,2139382852079341359376980781577,9946829340583293572720397951166971528392518155,265991427100947724402305548,1465838286044301806773513759255,2535567196014765604528758204955,17670196290081110186833450633748111525152973299173683113506894090097273375,1393962748205616195613820747478534190672419,4449939106989615652,265990098719082874792454697,20771623995146403237001125813037612,309521021757291681923476013,2535603467923100116571523131952,35124870803259837327924,2198842661361722366229431200312,81484425958058340947725492758567557959920558680637,15542766720535788989120450418814003849072225552457066943510450805060713694783850293846,2535523666421370264075031685722,295012729672812405223926369,309521907543375366842165858,309517479982480116350462563,4269801719767411300,35273453658931121891942,2535588959633141468272687065707,3765255604858530413,43390466081130372167616273358399781865798546969986029626468976,32617572777710674946675,261155133094205713235585654,2911884889947626940636377535703240806629744393498775576952081060342393,208704292347160039917607896423324265083,32322586938345965365886,33945288105411483806336,1039986664815961096132271329015916470610562,2911884889947626940636377535735916553836127087944433414011422630882014,5174088110774963764177870738387993525968841736340310731487,332092513102560,340888605993697,2337443590205144230533671561954,13738544073474069125600190647202798552849459958,281706577618392367849548569,10385831768338971542009828029901596,2535598631332954807236491750230,16877005108871725987103547402496855,295012731510465780807543695,3723878399419406515654096595878,2297877871589615669211180837810,48701656424907702414264,199944919295826933116156833089224537444794235851664089786403971664347159210945,3367337155829680722555200908227,17850550866327872476104103329409992,1393940811561922637386066330777558029446092,2535588955499953958034035715022,2060125674460034647933258836943,2535588955500602562142285212624,2535530923371389792445954534353,127328288036357836306482488359810462545999487827404596682849350630026176421645751798606844,2060145021258005555851467172861,4110126560348875939305952259071]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 544821700336463147911258166632236000941098140233074437309647351905940785370764437357389934955408631669527333133268211890413690862803388676804464842998470322780164219819697993599463889338891881547119371000534490009357105769583773485827796229705774061775916455029504547899187644446950128359587001386163625540990009328521595206244946897110616448550116051630615135693196162858535429272423695934920633321501857130573601802920443394253405330812461540860766006128672592689661172942087672981577119037247851463748462897983105804200455799409202880555352247416640478951647706923162141160369945456729913581777858257391741312367858802480202640380539464795979717956108256539234323235165627582656543201442246631273244369728610163610750676880739858348242308622126349738653232655750613755439936585402434909352340504991183935891991233153453939704090004231200782857294855939834062170785599445351216193221883770186005825443050711011596423011734290537938274545044603183875885818706473616541359012318435917527813956445141174891293165117657596896893728490461618337478368944254992803751514311347738227537827354844926604890605101164047290504337070766624206793220235849754431575016907013350391427458407323547619439890178998366746320385658392973631408577867928918120153178731573612433303241025620697121696118261729036186913183853992367930830857865596910149076837574460679476699336627667818056295838339094218113072691281949615734958513802755742162193508996374853168248713453797477825653176373872374150069040222610087676128486492497338551152896807844544364068768222091904321597319340805215984724356990149635150909323200769295019494291422251142682983345381692310615167253136093165637354056531654973484818087345430059171179229668850023532704520877388202673056590777747249475215885771155627482616131230205060481305317389557088749546263021822673485163490887878545530250464709171750682126829667227021991720284885800611841458343313693669775482023941021483773828936524214001117300317632138628468109491030578397871873446272458932830383205859431345120185819347331731317263581361336474785552781480389345009879154758350165012031692063251149663504021838966854558918295110234211693999565836126738726677127388753128912853554756247434443952099428430852657813295968631816440143402454769037062381253465470135174031368251147882878945004288968073793583107548052958652148680258618590735762305236382796028584170487790845607693583419829728689723296819339274330970054469614882874202532220247102780683375992572528438098313486709227528391000487607633078017223418031613627758290908861427227576692140748821181964962950461447515974240199348266941391547197272571439766669354874492948772728561623350692626278859389799266296165481794589535959213867023951424376385010928441993123569973376545869432168763204172893259967919853347042144410143601353016813471036108698140221341706606882749331035461132438510383203750895886553052355665671862512515286720969526195954798212160439375719210166444116390198687914870264601022525334819625169908826219506500507316919293)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [36454964027177931058193,11419114137624941900703133083550569778146454690,620380932184156111808087413424096856886257643287283264137043127520,127328105911149186610687960103488038674507719634304995773667338861748687374586451614379413,261158232363391692902641046,30254461931863394758040,3783433712218764044866278075801,3783299521305122794240196160922,1916587937562055419904715625452750540647837,28558900489821163078004112812977566,4090301387899555467252321824160,15254115192653627510328088735526318,4745264941953670174241997159748884346281935454313322867636003460885975,16771184057027984265585503294620349766921760219,41524357209793760974041274018095673330049116027629107723472678347013107167,127328834411964777653170148863135499291245037742329772470559553361680132492934708246588927]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 664146874150494031024742577737540560677621907887584270850250813675473059411048474604497838885089149104006054663348892978566983406192856667860503522690295373613556882052715890248474341962156635532219740275552997733209260700623643221696742902794697889135664589752390984979508252669959066600003395356610787334517724279656074585054996215950924029628218583017470578820720927926346759524294128128049032048572176892724130649981778747365167551274406324494342292005899347752244958351393933943999952807160598979969004061495478687392458123819137269238790658234747859310338232489269360866126030608745780709653221486770052382948227857976438622695498678627870272764672928442085583893039991833022866962143447947319474281710328964835372388365205383089619354422687205337854504267432874583536804426439540025528658460969136650647702032775643568321666826505486049285524674328441393042852562249781651326866914498570816569039755370993780299970029946956881941940039197727049328987039507665894830733745833036097772439351090006157388068187877477560032086828099637010348961981588033974501943153699727463573477761543752488516597918604987589031861668553064618280545372730813657684767897054580897094563257550808815655418288079148160946717672299784749939486038637657811400546942108467852089831925151994278202104029371099242074651719550575834934671235789078218263598501555166422665320658710506962769997432639103768426032399307425199828919919038618590298425857327962195948530699224883207656159428274780886918874602348173173988813014546488527696361999840474851411343715676362569569715017248863617739291079331838913414329685230210050546680987912540258523049513413992100627151584660863639081406454563351083669745453892118150524549272270543733663382887896002708842497636482268499775887704929830806053067445886257698376896558309577433355138048983419303842400724658608105784522158545080270162499579762805359141859267575973603070247844222437897760675150052071366865429963015660587856692254686806322963591303276356214082904105283069081505046661539387901871782788801512796853442406680919787388090338264713922500527500088485899802542949536841032494191041370038845564346937451755076918076414415076949008877579444906214900150319316881390244585373598637450964900160308416635133015475035271912040707603668663249465648184534524663360647962356145867668509480796434580151068351674637919321589747084614842840606907105623844545794179295029241454100680294418235913084234372636952386033091320862669234542232946422605263690689784624019290526893631565431944836724688585569131752793626935548432253460901380443501975512287570887419595368350686938563260806778758357542538631183933689597165206578281180514582469841684832331494185252897574832865126501270979922321850284506128432873448565016664490227388696248366371258370433791618937094967911821122859604245)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [314317084546943696916216875559965548675720200780985166311713484368,28558900489821163078004112812977745,1203363411144443282389293368076417704144471,227302996751809671010332249,397755486299115418749251174,3723878398829110705291095977577,5709671415985387253901048933450120917836377713,2535530924107241687664913034888,3397021115976288838954561253072,1393962748367885433997987246779476648931030,25713755239502960174616506826814992728850551337930321712787159,3783299521305050677263940300504,295012730825764712262676186,1862077027363117149589393518303,227304325025605711818469089,1307410975825811763841018506984,114634501865,5709682307679990254751434010861310572780891886,267203747914057069894872816,9087321781888836123760673639509747,85080734153315734698410127704976273147,11419184925000570179506708031067646754269441821,285334240286808576361901854,18743006656268116523824427928137505,122302606976210525231227183333777125161,215211524946524076824604459,62868275123024976572198703,3763492480381300654491941318449,227304324917462142935248691,4305947072536489780,309521022045592425207639861,345590870478627390864385851077348670916885902064646419130784461478882479058742,696982703330590957036026642619962600992615,113022578536,102822031209,297427631382437072156176235,2079918205322091903617055207277,3138886137634638693189161516636288689536387026881695854459,3723878398829110705291095977852,2476175091301586310109243387773,309521907561303985727090558,2535598632218290407782499495811,4149729768505872302190252535719,20771049441046023515519247469785002,261155131941134673973358537,696982703249649489134464017534816590245838,5709682305021128614989529231645237304041156559,250273620558495683493507027,18986494603093320319665847245746132,2535528504485741876639500742615,309521906696472113339314151,696962762638974782829834699970739249885161,363682221217501102179878666992878578034665125061402168393862361085,302263924560206647998689279]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 91736508974270147331252805551894509895300544395421597706372421088496098625153568168886637952847236518960270428521487787179915034492242111718849940956558533099807962475445857655603020777183315794136447054854971084333753925491378084947945699649062490651059567382450094442366994162523976694789970118790990192172839388299754182716622393055394076880168764899269714758390950518696066308924634541719065518471823731913350763056379997714783819743778006599536788457960537873589940578692862485041744657986463418389981945298062212487509218959178028813677972477081747875378111090979737090195900682228866465766531665317334194201929670901576966727204602743199260543695626068663080386479273185836863480327893873506334311009807289286900534539606499182435702210768808598060308030253271080560107396860586692697527080200708734959427774242080910657740970638791400158433452468081318731347547378233834837598531019565289170414335468876981317351794812661402986781791321988405618048151912155174878399907786662441141983171723551967547073501224713200365742235776088737673302901500462805007460538427125671745524287629455253427987298866118661423470642934844664667111353993658031368358298150915691681027747090826381110130670442868418946459375631919465272785077993551330806644976705166449920003387512810439269603042409963535058452870431513321807576948514780110698247021224156967055186750145657645013771892944813631729977897858119815066447732909441696757247510188088218076203048702751560249598609010470227850610121743769296383123398014838913361938817695290963034375128757633837966911476442061895418637931746480682378430904551254839093090617355441406352162372648047291971418594949560083470867867260470403819954830056576924602862952064360453050192318290226097934660278939905868647835338026272959073883199401513647042077652407190631373042305084162942714175904839559561066168943420098124723030624001355796885252335286875000411687144973352377330369461279406673251542222810638264924880205869371485951545033896236699858836028124952484210052968182529260784966043937984030159770276913618981340996687367228721612900088879191091595198379888195269166659123295173816127393627058142243081543534703055640828942765887868236874723465927526914747802788343487590155983960482652892057785457275785056801506450305806055344014764642762032816789117923330630041971632311629446708104818691805253865974117526236451029936133210685267120228874384655859360174811172078240014136011272467962260226832379022833386317553314909935798333869938760874383565826258729095469415006248007170519148856226887134126791368599258411874136297706544456032372098650744785450101400123612105459594341125184035626810241844171851683434301053905344097779285351535641063874933800269903318065009197202086458640601886803731303786314129890028323234248386261300527664578675074216153586783733996879896009824702615480106964361261348286307514931708488206361284146974821849818660620106842239683536654705579907397494129899669214552096716474893317617695938133187431175995004297449032847270545867608508210150)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1995246702862991391830162016427886892454393324984569509340776950280193,1725640651762333670284270714815461974607837694143204250143505478987795,19482031767178800017433,227297536119247087384539163,282921259344760264836657180,843988009397500809115655253593214241550370,1624356273226471383263620116525,1465890275757773586184419422254,3773388737842498116878146023472,85080734133473633745173506402570383620,14136286439809774239381548308587575648067669471802983900320558586701951266,280499716663134092308689187,76734724053586189474165317796604243563971236081965,7771602015088893448002117055048807058721783559400801331276768789430838463579730096438,2282629371036892203556312078166844902382591653566825710294268460417588901412221243,25713755239503691639167919623303968350749801272317414543077744,14136407779317036701009053695334853286870737772700399645881809184632222166,14136475192350151590418037598449994735884927971685227522456748845258912215,8656241268170730002842992905748379470870127874240307802591,28558900489821163023960917284532704,2188925842863928054217504731618,1548211006977909623085433527854324444562995416260767961117399665340919516593703056519937012208,115804458514921673582365755735094739585734579283220643500075640841292052836858,295009779274655323624321531,18600150101506551709843085623544792253422514687]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5326056293260067694277605961555706381917100314275223750445853996329947836778683641228633996061422240951663921244256120546437782744460153794221520346579539510108051357218812382886006048263263543683013841556918761870183683198927099196070242944891868494053654137918587427653323942564634153402569507171913888380214863804831513389129772578226426282936447670436172093613287699393511658701067973451770370485036072275573556999394325387295394572425861158923596183167744423249542435536961262586156428337587637183552274647861226228481729197955594762966008407354647857368525364130354907828469272020807107311784364840247688562231435437482835552335668196199020374839516723535352753520170897334951629241880856290555447340594670448910956964811446647668269820715895831285136977046919540267784272714685093057514111094244882498480948067636549586668214057401288635662978510355061149439358194681878669958166518526737666992470362217104822761241706365841093965563687022775484825928549240589346216802411448678568618778665234028511269398842263929726506210700903132127038494973589145799330929412538070655387434424090359523833850518606088634588342035436665935138015746175172316879710895529637441809305213418590478331458730184969964595941549919808799635993789962143724337329131992333763699997909067067236457219170600639941147730263596986497232790338997225951099527372222369811562883322933337448731694562800318362838775170493646644157622998035101728031204804653960135681586466945302307252359616113545782180382379245214229613803783679031365044690343929866989625390906865401360850214208834528709329972934335776534666153543758798320221655136419673278099030639579882272216678505638999291544283551541462456550112032521604576981479085942732362678596461210162948879037353368549959404563508169419515603925904493443311821952646676756651242350962378460762934892108553419298478108447377365260025175569154627289697829633811094172368905827615712330967245033982753096025316565097324682660613940162729363079010673057308609823201288316893202698434993582585792496434382421631196170220769536229073057092203650796624322851950570527806652949663612688229536350065342755792051753180521551251062032629088971687078055860777845030802042237915699621891737259757783744693880557441282148889878632455389358271543630343207332277476959519622455702316020148182223673686936321464834551667982126625230397194855105350633130408201099454015607835779672426325598047551998395742461889354180790789188975674556910234637761003393255949175404088537309685368942561524452849908048831750630527665080064633114077918554550448074011523434813034486034362330651343290247351049766526178071112398240564462197631641704146572936285841332444431050787784612378953547969797325857913502498638683680197727770140791873715218019583469697258698698057876663662467909303625165990919800195731361299879231355055826102572124789002179796975030)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [14318407023388672066668227715196306844274274816,309516889110017677432467969,1862074615857860480610784916105,170158709047117440191325819968521384588,3783299521305122734864689214104,28558900489821458297997686756881160,27155877354625513435917,696981373615767788967665741560503438684991,1725620903297091581955023944309728958224327700926872912643436927136616,33913100087572523981766689873867626,85080733846266708632088552369308709747,1862084287411306759111644623733,115804458514926610297248322736630294696542739562432260937924415316565826876300,17850540996659252407963183596745614,146231631844632595875175642670782002064,19229903306032594525466783772095378,82421223248635317820916872275483472803,227316080436576925349198844478668714921,227316080436576925349198844478668714932,3195089388700799581204332540736548353059319088402711263654886582563836,27747218061667197400061,27155408857102856107007]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 972711889339219942186674209068679175581206143000939541762758276987739476151879981343411249007535262358920552664247421186573956185022515228185224161222743711682435855508236279464709674372195587833410628704198537781130314419596610707846639953276775127376135097816864136282853657291625671386098035112231013785306702455627068578744028890250345241461092709481355389576676361336658520638220903022174786976451822871848481197807116229355130496999754669979981604840159114252113158805442347180355883116953617442686437769173668353259994855548302823639228901931598936373810324605812602833234564808284232244933419753334969593183499699048856692272647489993085938444452774874205271291764716951325057334554502306341879682661087517048862905874085100420867418536330132516496325124375283076932137063175410126166286421033488332746790979283851918052748054649974649790257653488020685333354303452818698012795869191909532821126060933463331577976807463143957938911436639316503847749163299563969362835157413852504584548730893477402631539371417664520323501562177830287564489660427897471945674476673427958918503963979546902082283496637321523563847798920247274449166503312178996478320096846051403291056635436428257969112674373884832396795416358308405987566212304271229588635415748399266093431378361825902111494543719706658008141279717126891910494710618771621226515608541138739897710752176123735112825773406788721019203773840476919415317639983795263165625132841147980681950320142939802746177132634863912986184569156893285774002562316608211765498637042469977853227206288601667744260653571562612207076473169446752589678464124902142066544870221227849692794502022094614415770283933304723909556244338681291928778509195720193895815821320849186375117275011152435536578877755436092927102112747405724496273513065917762338555479648590524112103031057457445485956346596850392775387000803865353445488440953946623321873202753829900470510209800204134681250147023671439316303603758863778438556588661225217294265134107352232180136902636628768073797861165183077686149867807342394712581102010542477536589067920655243062367539505525655700233814785271257743040577253970069106300341957015639953869733011131704560260687747330265667803537381692309629566096042434214173928993219197755426931752072762138113086936793744987615367607960143428069597846227184138123537432499292075704193250971003644840014959911827880655735065225290630399722205208652674608956162997357401324649466285579072742030233122805175514882946978954764190914074256722752157031303006271979565885633312905151406942872128537640484779171507426795771625337985761084358363391349060278046566341472543871283957322467175711991727632635443881554776613145523815163260239722831452201130955167808539283816665602972598754113278431300136252273147960034726286562784866348933392719102520145112436911125468607067812764703548580981604010359185065546120577882449005317925896925)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2535494646298489207807038862367,27155408857102856107041,93546631851719430762876011671654853833792820360235,93547078051767582522187787124387058048439151375410,51427412423214623895754581127880338337897336591490148226446394,25713755239503691639211480418730300996215064174351985651790960,696982703574217554348947491577921621243000,18012364437589522808855196717823105,658863765047480833564429114803056401855636,2070073923553399467178153260201,2476148492572930182307738694827,421299389349075267984132935474863579123764506285719335492242912440,309521907597321788165469441,469077976774987722344510778,7771572364171092231333879592177330313159020073824430296074978202254828645344816018826,204716121522546432317279392719275898253,27586226269962689858565979925820868,8251945478917522665645625362517447894324884938,7771609417639648172516415134892533093289533120219523301055470828681711177546300798440,29075095441968912053737,162184964378315542895138662998074635754,1393950782881340830642710631274303458817519,28272680745730271893215175821994684628566549486827860606993158086989592055,9679214953018360034402856942373931139780621823]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 13857512042265791041542346137717042052401076728525942999547162961534165222200091701463934992826166656166963606899797444069574973992683119353096264518486537552734927927639322351083392236653469877220835248025458541591568562128826413702392329082971739953326118561291647265514592049434128334613687070879848182320591225165800166564605412162485778934750596779468713395801306777003183938794768791457666781463439847191388717549168453759743415811223773909945312446417200825486882521115439033181526030379444683229002422312718988689618692612551498788675870754292495569624194477861126917641880877711289038426977275644609306164528023752577967940890786781106055501963478961269980166327831226237015494144045275133664017875303784663747653695500514066125107560473615721143413050294582384910091898583450985684230008961767551559291135002778274768338581271776396255371904953143140172120804068451072095242109013809903803400677664731157455542582565307999255845156114325994418718406715874216643945489871675925879649323239402720719153305427806510586314243515546283000143614072735537280076772046323720637752557261229799334614874574370181466818387501999371258679823891217936402328758441587546672880149506886389853891132304492717486663498971298307293136904799704510085999547574173384791756003657082506539516082814594902644227010565723117865757654015218078484775188924794961580955259901744918624735913704064523640270090185481712004062529536528645675779936162287494452488698975503385649330438953608766871970029367638064394804838935041695194276709574349555017869070589562427771504799244813331426592133993167965891220962626736952439064904956304869208815783146338226277753646539622694369717025510171814000018157573984924378808522861582404272684533683228429409810842477889564200533319654052802259471685813491049205874481952186311407753959931283935350757952992644769707517949354146508214923566820234565757080385162765858864069481492084747746313558107163172727691281603987482826755477888390838449729133920321372602877343188187546924814633534797896790775007021728159634443995655777024513651207972083130787459946057893542207480111628168274434607586368997239053431456116253095755734979090118106703114006900657860883118801874428017492336377128712349334991211268626247860745204689304228954490779704554675216694161192187239971457543496933923833057047249165682328304264415109548527952830967725983003137432167561404446816801115320155872707861339619921026718091451151101058262779762446470427374245853125936713252544391001334036182585767204673506349948532443602705600853033028570859688360913813857508858479282247109713151797169748063124543209574388828726409799878799407599242893588005460382706193109627793778566818006831454362152159985997952383101029273312206682009310659713055895943628293428706956946005125083703180493000984198056133667138900269097339461289549794726125982960247858800537850429172488718745589674695542)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [46605739850488088163911457632454597060362032727090378486822409,227305210901653616742774325,309521317193286483294434893,5689006617256674869731608087574795541781505175795784234587,1007320886820101421965167302425823148815979,5689174235052806355339772103938530130765704239896356238959,2535596206102581891103826196088,85080896432399607344208680686349727399,309521906696472116562376420,20771663597138697861373962836719346,170161468227340440968850270882579363572,30830530401702795198805484865238776,70910604332839820396127423229596484400710901300789267429504816,38873129430841062361678300125980405078303214032462091749269187444905391930,27746569437756197058485,115804458514921673381670187595976552839439501533941823068000588393095381530573,3050424500902124420003460167631,115804458514926610297076662278850586632477696670747421906148237578383636182997,2535598632220308038011507193814,1143432118660357444349727765742275932859284320897415127,7771616838285567218803258503954702103859994745936587063755390706543729363278641641437,948680980987820528450761950315353696844279110719334944556499431751103959925929954,27747594198527414205361766840186851,1043071840709560174055664503029532368131821563383461588976673436482583583159553775325663868927]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 487572877006375665371596882260447121387678725110024790220462064338532536561359588463837439931751473100066848694481703042827376733531485638647079496616255631913821803969712117084263357321618213689749997440665250447194328489511010532673508662040374621770838077886528136753993761631504946879899617363598416039718857489108229691389830538696074942809305189339357594605987006870955698701849051663730698544203522934410671375930665904602953596373602190335282479379837603568985426663743613991661174973104719904540661271111224825291547547460232484024997197188670378422044596742731487568216746926744568410637903142088367038502858931933832302934680398946185879744184452690261019500258925253528416862533394839985768664950062735407420783232106222123847170258957051774089615883809135745869048470168722336311785091909980562583400149705871495436903773936583759351040339315856407142444754081719561912324852478959746786280748484952152641869610817103668961598143086155730784834166237390425237719422774142644709028211874010742424748047608737167762764315293458385114322440782378338909334213093918399975686527247311499418803595440155970498210757200917921533630657818592168161351677473624825263594259092418437385208341558869432042624928099841110186139379331186219695040723614776539442105643326602240596952976342636612427669165879504242105980788812709793967808890003418303155133296938335815521768676707134791001674479921995448616803029318433911839314540141932775672791119876592038400830876899432348977684528420831808251344070334836695035599737682011264848724388958633983939259301347504621296212827970766375735094063634527842832243614004326929268894049356307517765128874280682131050094796158600669189892389393589369288546580257094268470538674220020627083445341450194077199449310236603156752577494095819491313534468416534585817237690319482259111903698414832618094073315245021278717376810280219895256775844682376591954273139380565918504960498354446400312778604204940789895107071778393924421380789889881054244117531880087192690959526334026694979133031233495907342950667388328151624799485157434598579364863465150817734725851825303949141532639403623397991127622238979167477428473908218280384363423751504870935464781209727576308923867776442970136483567878186674621195417860624188805612257128032533281045435404765856367934800763809690835166791526449772783188631718198013943864063477400733876281244346617396275294909012718209175251571920820825454291437228820992577693261263983697949146159347306459949674634705397654367464745207147570974533033032821005847432693601479053931681767511560883749442696644078126652763582261090468975631835798615486462755348749810715518024622606009941854525961921068780299238831875246510755729277439278648056608914798632563502303409493575548257868123661096360719293493035290981587332952533736001131386986732047675674752537960539435255542180516520466243352936536297789222881060342395232696571925)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [9679214949693342913800686883401104016296949815,1181544793663738148657310788875993163020349,93545918293216596827508197420268712624887538694259,766326696874148998053924830660098722570906605198293116,265987294922151439010511000,36454765969963087640730,170160332115212391907878313500628924580,2179035620733156281831045216422,4060590835221856577763650648231,309519841453954113461598376,3050430553942991833956418369706,29074789135630457387179,30507051718885703751330304679917743,29074608980639240206512,3549146580727150769,17850105160760309445463618707536051,948683694864912028049092190260314837431901536969865590110361867994668469246376148,1393962748367875472442148667154574142257369,866419994671322,948680980987820528450761950315353696309061225954599989159642193207543283782400225,309521317301526822622411010,14389284809268967834882273128931028899104288390111666009827574445177607292249960495445,11535989873812428261969313453283985504973253345253836087988974968373591623354810513841,79291638120817755065834043360287882895715547527610,14510701615033075901814739498107498830769438817552424729905812720786288810075286026727,118374344393941171145510963720349809581564978939671386474476586087286295226651181580433919]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1260043862966588811458307056372516335354549296113850690561828319034784755188923867269660658841596201112350332937331753837102546405976270405400823717496051392159465033339019515088460256983526640283340641312643751722496446158688868805275751108410007604883668157944321194379913061562309164614892494184116149377897076062186196059707063804166737630619479739349654187658778594816793146385726522341605687804899229770226947214709020434101372293293614907953107024459273009208259444607420489310497825733244387002805429524635107165422520801091731278697715183895778843052080175205633920195158438212936952059442575493505606824046365775593838589448625220019133852975799106360140565760778146307255048758170380428175244445036626452724956571742965151945962915422380757754232034554998907012639679555469715749466175875999891298532797981915535523879648698697975783265100814072401571462725205570952453682148651951506654644332456427214989788037599830950967935943037480456746012155212258730531991745003073547803707089312401688548166788648755839500790625095750613201718731310266839623274617690665947564575555448614643245277246459094432782173645149670348532383210851299353901106206908092387439218834911462357789734734004443436043097266716856250411019455661901623607053637447703445363482676006085126635073075384586829888721675600159786467415128482266135003356318862631714377001165671963620791605264579279379811766628915647180825307006254432061406292212970368167470132151626706312273860136657791365023865226228434027964651955723589856275488149783832790873330466657593158763107619634696462466151977060042387717045029041140706251859686433176202548605794192545580424350914550146531685442088886326189815801551347832995934517614076852325064725958847197802136579319376244476084683479472135862971021600900863637066972926526616334084304005659653414203927890555754531806580938642818249889001616253806817878848471856446316560243329822633963858556187429951681426728848150405226260644346563982360997623736939049701115854594020201175439561828258093757338256338073673862802874972684197387665950747207810917345489391699904195379214850276188821732115392239749656305741937164372828755660347448390317548327422113874479687750722334569315882350454034613828900512308897392837372609808882204323463943657905971082641455015240494793231382258011449684340593401688730865963107054801923389642287616581571508233404378316977024414273357698978192248248499909668154278198952467601137052946753128493859418109878892019483966161330876358579238216416480145291531523420073063052845355652096161990656258136158897367350813559984823279632537702587645185997561050455346840498171406739777557226947092445949456624457810528525047054964058186970612890206106944622871990000356027683618634194290523460843436133254857842263556206459755425605908834996532220259357956434071624769253738460875371815957860721754482176317159905000)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [79291861237167410569023158509475629259849877469795,284130922385447976535472770,34388009956583444462236,5395033893104598703617467942593711546035294537277879630524,81484336727851632778955808289993254564726821403358,115804458514921671975427717463876672193926260693289816031898064219173057346338,85080734133479679407415410038395648812,5709671416650001142851156340091677618335431470,2535598628086219735279078095664,265995560072326957819902772,28558900489821162807697973338225461,261155132914114519732599621,19482031696802539780934,302798552302341414716956631264341905048863718697085572775883717447,17525824290380499710075414828858273,2535596210234580506016970193845,128621778704017954123473305531164143236642937551801,195413286874410889551515418750469432083485684663475270215898879202258319457269,521543382692726498312465145169222728063106247749780993334195224491564301971899032864628554751]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 43562919338992283367369412975534996180604919869088129276219034515813085392923066574776110962494229769141305176238368961003216199174404006793494804210285914417000560724699917049579788832046605754648713963202229883774083151654749513208779404962999889891196826147366948770806241759718095309200167331151968238366144860789010423624926184434501489301828318712795649339075493688132221812988389396500578299787113030805855114252700538789788525854156842818151490915838140356798938063314018252124382823770934817499961518024392424749465646068108002459676065994887084057097643463075903244840027230207100740583691006519493816409284661099393545317029313363984969424346660858550596049354625372980592724354378045589471248252370662345393956549443888440775092993638528970942718872578070174436138077462115763094811663376211502150236524783538569900221856613203027004730737557126874636881110826188123077402751314238916941920137405344373346200997218774341478309352213084319559031325082619346162609225055231888342915194773230416636049148792104220690811400135465089493782551761594284518392543593908766034182458535225319718053432096053226685485116671705485085644064584913917721901655624950574583931167383550037371546228923439596697088977491810763332470762861251302166165897067065245055775053127803144788066258510509156679113366308673085347486925069506391929024024868889179282701471038790241906165435146792475818719497442179047331164828084754314315236877731283790970594506762476697495853686673326706471669224912557197917648501293009181810771811661588495449896965957193667006873099113785644664329064039616028026826248598488937230110190755374747516205802710012726825968243804263068350090988152672930934567301620893198869323989706510375680819254653495467244317052626450448306729496602047202270154733133265335097402633302430856345419451003543189344693853515591498702072509923127408207681530069276116104177608591450172905947681310028874803378773233256698497190642967098790829454645545925679048160342375720389774419949909427485946239811059924081624409390304305359920929864573884405901526264755886370017036215539127228667452250547454894724690935474472203545034340577574312859435279967732219288256298613788052226206178461371794894874360438127755858954600384752285899738137915305050651350964855078045298705020304240035355329764117332720255315706083838157134784765798454586292807522726172192581988479545183510233853531002034515011113502298721994832570288564652110478468881834886889600433186728041206498729964532117553340221918388229654774344919192263228067206033615206448178156466461596510962448088281145542986845651167609770099336498212673094164416335724297580909209457036384237145884278137780582655209334544552349285785840356575768556041067704563764962110636631278713843330599477767725902169732157800003586435804212576470225251600811025285993345905953546842693978071655192097207693077702556)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [884137278692874569655631462112586286927295525579266229401030309565696708268257255746873474060,46773628212517074228457896424602584938600830123102,20771604173594680392864454817102946,2535586541190810320817108827252,23070378921980217128880748962834594400548536636456822223207222395440327073854038097101,2254111490804156874202529509173364601470186,14136286439809774239381548308587581092585540206818399314206188904913190256,33071222862076897507689238645229030831451605110397493811422926960937100885072295662113228847256629315240951168392,9367750238351931961673881515684724932446988650798666104204,10385851615283154761030480879697293,495019681930737041248762364467183469692598146174240081520071342081933775090008949725322237910587698986417,2535569614457565370476894109106,5395006938627091488660001431296624598710370755571721682371,144754689760571965025271457490215745506090456688596684773525967825765596151244,1197886988231629916573116303757631017205209,2219374670061591165145415539039335868330626928245061191776329134665595877922371870254281493424099365686073913273932201451,1419753792503800852507448144261813417036966692445113925057541680646222750582806436205655555584365428022035907254933271577200599121395,95278200506812314692927484197857237419074296600285732046205475224514310580235884422962002338672351099125695192221507374971483429054154161663]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 290006176454603876411029164185285152407052884679847970175700195624630409296581110157117971458630289909375523125812608038749058434034860980067448258279223896576411157432984786500690667034252580040687265596972654022369026547484163033681257812647417124503679872565771699927849233471108429747214875885733430250405081258041938473286418796744856138578913832912866789092051441389575274124496562548383180364754058269932743384982073132230261852067213042326046490775657000122649201901488519007863011812073636128327426798696571476218388496914055762253983956367396187714276226252295845874864970300558094850566640091200235304237925921874212336584680694388932805309188335936520454364356391840752859957892457371337770034813199724247412636552415241738339024776549083831850264371066068260811762000727434978571886002173079755186410090630818516632262376674906868684524316299423149651730442406457278456006109914821239189095976613771461463817292201691304794589758452571633856576056348366735286755134775416631811670599004920134360542070971785902559028055798380198357550536272627142279525263213522223613180507197222780515548018011712445912280971687740023153880025759087171119666902293571042746050253662673892673959374952722238606495293501413113415803407235816480604732774371180060452627064082808770898258824594473303519219889594638915213776107814003636506359770273683873042826120438667846857121225680475168881043503904604095872046044351223406806277315673588707825250260969329625861329130865176799390091638861011405211963404717627846010462885001132568129808552302198975933257786648918474979023676655530074839478361901797718444470721082449912784324415907356711839909482630440448189659959517392237226511442828496447911349468182267918101288399867936982078857810502024116586997792202680582700755699435274125329048835272128442584453975366704058612108154739757981800944064907336716994036683834210923086059029388810331356280217087141985743977354560755287945396942274187348699538418867806833823024745720184379854933858188630075923839326109323886154366478923511103356306923444122322138546237161275169773596464533066694436156823230160348291042614419881894678604144631150603978868646667606296491572299383121881003243097341241206783446161984298046317803246931541760799139521607186334962093697473019915830165058351217736900385709396134955835354096374536898707938133513725180672581882416211772574303952835749691314706798328950560223687071311870756821403285488817837065263176954100501901969019148232401384226821559603660968239033887876961618604328167231408383407979187555535485329994782882400044748301551612985001271954010902260872333374448064423734424099991945708394044556592726518740526607360059532942853528933479237194544653418312908154489345625016484901288318991245270495090173689783989912396132052234686453670447859323858294313246067432248326335546329306578)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1584742191379025358923307433601,2816208364499538223740325801127269824285628361557163906711367309150218018606956162,25713975954780902201704047927911188148786867544407997587537574,7771602015088893447997177326961250634773408798302590229836834092652805456945960075041,1725635715248661706670164093143324953600156111172354259875602372902690,20771524916418241695876078283931429,156864157677276160919544403385244991273,2060145019929353439854069301076,1393934830117289168279579051821067371822946,115805894239931359250748569688715373751530411976997654814843384679776439648184,222456519205638648858427321,1725635715248661706670164405429982314150977633003016351331395393699770,34830984026923499438012,170158709324451071824948981446293864385,114737691729584465452782662911929695439584364412867,25713951434852248302880820474227517998478810839767668937080772,3783443383625230885502639357894,2318209799402935121323196560865014041987204282662073222279395101611013895340663589179029226339246794828137185797841818114636386549759]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 497439420719358086773500991581928704120811495246004887705218713863583741083682539544457081348170212910138748509644694277534929296919100484233485980295331848513732195964442998803087356955962754633422372300015914510477729186995593234427991519081742657379019083860005749498256725955863145437121044604522549073184445414251701010255631564182269233544078026333269886835289061908165087340454603671305347551492015770281089823334568477447821976384070222242173538967157575263581009383209820367330226738306899941289159342961336760392003550268699372124791500584732407458228050219863199496286630501599008454181104602577731086340872294934401563053118648237097650095029739910187871508538576975595620314513101264313682701271493675184031194796755981781242146676549887839997549904794349746435395837102652594252697034261400310148725325742070939211680851258919226459050417026542276323833092874915579536738433111523523755700087231701012069413747293931210460192552168070808153210014631136375926193242637782491546603482744003714729120560621232298168090756281844761361444199485885304830116488215401364573431467543912609604885703173901481366131210351967911221952103061324806800876719921680776757654602665165202617056164207417971581729631654591942985015873255429691685912876441568721033205761657252710461682283025635386541116791728410518316514745590803996262530501576563650457588793481086256042033520564857180340165477319413983384046561614915094365913981885176475999290791168740731303345155564752350177679593236217981392970046342021499851105717871287972964629839620136623973177794614497838959568708999505866966851459300691981380497529278687758347914200776854501859242425134962863085531843598752637083524104394003003624932256261360222558391922071819485580003726865971153736203474276151633456911382165631492032210533938422751418597305715193312318804420739908631607931359853877846022151766613487886957149280429130947855872576209424491571872969210962031545047018841771135943264651029153654934802633067855653156730787161046531090795194201474041254097902122942483277471557455555397936469288396942543723187665196674750996181083943737279531189240160231619410094914642455219152833158773965927751069146485167233377876066575294694360405686175134845279412159834782575451600940672999648516786119694297804407996038477222975127162277430874416704478669879525264642380838819942046186183426770341486525166015540230439198607177840686543031274746707271016713737074251456477958905899628898098468379165251864909371236419150984372242837094438666047265409036218676207900332775687750578965230806765832738265940396572069906149384940114133372365144959420840709068102664793164087583877824244525457915641839959933966666891532817138288403284911088573673452177385371638376295526922909453745361241464034193318787680070453777947247467252414636783161634602866764348911806901311896680039846003232)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [19960030355466986186761991059456113,2535528504486714880661361868914,1247988647228101380632052515103,1871978128940227150820040261931,34388009956585592340889,14136461699210371002288643760829480729631451727614345490749162889289023999]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 954707836993364108711759499284853989222304344642111289769757031612445212587909381851411962641051054793632922556169704515829055683719920640155104260638252675474329083469598632860298613887361481565660090421702188988492871517901078189947261347809965621640215653832274226313404811040315015058375803102973784141755182870046435249463213496020492862579703500166731475825717704789924529280814950743390969277522743253997997606076457798009685096159500095791861847738573355347889895716747156935326630832930075234008884139647492944538254811089289449305454497892416779793580950513056853839483794952756232969443201182277146707533909997880578047326208466502957409938182347402790834873767967634604621704804808347460598411269669407654256755895327037482083418824282351647128469052655791083870990194367530554218120517668089317095053669308588845082977000999668567203229495304282790065564741658732117522278718547843705794587088123086992619165482565661895550996981188752293543046027199162437257526080729382499210554996237508890344264845327590452306616334419021284333598795380090588373753479010969102116971543355993526040855009099871871761993116168339077495424390322027828565515463039630537656883214395361837921134759818413059346551962310148025111858357639327267152989208499810649239349832285593202579299346830250965900316273172641231214314496275964707049032958688321245382636650556023339644044755660780560212511951813353184537235300183656010741455768221536347494995337463402640073678312131298738067780688012427934217492162653086939061861287931522901098442516758322851617782185685795257063579726272730776323533053679844316149870825162385013117017622657325250908213733878291353471199127037425092130417730611154415935001074373119789494513450651675699108299645412293730701348575403680281083016654844362422447031944957144909335799647803583995477997208783119442122944385752706281265817030849723674852499268140582191422263863371899244880091327200752064367309258879876244461315865398958557099504757689257672801600521939436147526011639370376965746858454847232958628494798278783751215416997933279547292078718316755793866761845650017448614256281442845365653196153780074515506322578771550184146341901481179482739223964553845900958527875138807472078072779752586585066687624296020429396515496626244903784244589989366299383135514430510723795317924506389059695539353454314325533155909277117229645553744275167047597583699586400286832342822119717261000356277969372483887613315473634557856164074273154138419898528053466508272571764190557447038135646508557878037818866980650950130078894147447117289874113165050949370358945883957928026629260765057403235798417105583703894452356538800128551676108905716014493808229424691633865605799317658198116253585526342144996057472605740007063405530412638491736841910232089318797925159276010129633876353)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1043053938044621010952905633829746984440848992459505679032884197333679715087284840045555630595,170159196122078928687156436324649288200,2416681425307079708164027466289,208704292347160042721549028824925946429,571738715348848478348411919590113496237515107640066633,20771326824241697713866615808115280,521543382692726498312354717221093869133488652164855241631016013499639695894476145832197505645,5340489133184967932485866620141101380375894794543796780109235035569048954147495761131244867437239,19797929626853561205993386574234340,1548238858475501134736779797465774557422016841368352356245628278112130321034362287422355686122,252580093247612569870560013510664700656,573424965036671279190670660914600042394643574376068001875237533602746680315274521126668606081160880210688,1267796893830737765706001859369,4120019207563023184390914065208,5709671416650406979207696902906889940396295008,46773628239739663582093355789062899774199843046245,196317912746851634876595098876690978708993687216007448316082512689242652689330,2139311518371659726433461126070,18824235340775347997534425465766845,143565711104263889972254783546767983554,265995558306801545015477203,2416724952245134518003498763220,7771602015088893448000471550442428031324411002368763747828619302776352577195759256571,2060125672098058715791563441148,4272483391018815474174809843475199330436981717328451984472100625238543409658608111983564022760447]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 81156926812147636913219534925037959850661573053002743178527900609490983224695348809838830694982445055326650177708792999522760912393399946556397099782246162601204225082178488201298082908129734666763279904894352498468437894963830259848491876335007367096808221746796039757616937523914390169427402120965333209804959122419163298921807584598967914398514985610495826700709006296012839310496352348263927836092930346514978288885523035690443609750295619493935094013970979259898461411933991911001703389892369675466433507901542917534717376028152807490351530710834173083643618652217584730757296731233326769624063516196450488860355404303993691814991238582107495559983248388178748583698809066561130133462578021573891517907731376754678089906601052643839158972162728258879241070678527939874256158517017365428254219543397043140454810898121514136076433254721145343060638221237466128603595947927785756127380790640923996754843875610132548966120794200212959904034265956329908502135743914293211985417310222137080474964617738092586458666794951303303522753055857134861419682019555035483313394260391759541366005655403783143791050274727942802616530350629500244362591844365221272462129277559626181077301900183119720614033844328552219638541874601046345173803878040811935828642463482875117065072767065241418786850727384948790818251527915715739706242773859119661073094059438371440289689468115287215663995438795047293167006007215964030295292387107839864561996625138012599244097129676014143935493827688659319504278431604364452745587712970376405715970741905606221239761108498082677645648123074746184472392124655851221206017084661447000770517062245850895091265624312134718458959612795014149414204753377755933144576109016708326241418987451535261352842397625999279152494152177443029424054965211383460295867939734506237369949368038395252591532215619717867758138726558014979549466522173533417214103548342337979688436233957091329389911917351794913411908026790659428250142656864528489676112776598316338515446227805465454217647152656355764601756175733388532670602234234806352357743875261566091851875535257945735666930633829522796567218585506897291134763320379430201820217780556767429549850478172775113812804878046845448074760189739095428621025496555532628090845716643914761607352644457325346984853814300462638730840150541449484137791543670245136245116198715619749451867248103970751120829057198097055510372370688424626070518235211226770871131832038068512714143542613909445749109315816113780787192820260847113805040068062915785493444371004397184330342132495077462617602549059320907652989978561333118744399365864922581773812230914559965059892197110778857969884311712237540877659813414212356530148308116591926069642512504383826960189280781199082693429666921361390121961892596306679987789964227295619742142410737642524590821548105249594778504875275082554273794040253263515300877059522394807507218)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [19797771156016109621097509833819147,696981374021534855929305049270319038743621,2139398573428091102713608946891,571739446144317656790598720774353133534810723167388908,2139382853850444941256790131951,143571552982918521759669971539892651257,115805894361270866513259284947742023385984833126647922414914576348591450899795,85080734133473633892297085828121544024,11151712112845340789462122867077162191831745883,646568329931036603777595108219196333709425089753040236,19797771156017880778713777266509165,1053669613641259913170790741251963410240296709643847038,4536569970525570968064772033683838467809172318325591426434,261155132445660990427252101,295005647204031174551422350,295005056259517751550952847,261158970233154638063093145,115805894361270866513210215158880782405625601210313738491562534143183095481825,1363683448752996788174485129659503636198002745831863161025514866047444773945624061,3486291835015143842081210910206,4120019207563023184390914065919]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2313212796140862766324355534442911339994562538879887601205763567254210767048758384330028007292760433179741684631322969875341711204859578577456791479759245182091219880464370552976995392907724208980173502043572407345558098966093475981308785528610216529510405990374846930075187109952065187829187054565679791931398442511156685487541867804693281177564196735493496941470577999902337710138653703072542479228579598346660269660026546821526618497277341344178036447414508047415837355314432317363056452584986011987193708532862030015666811012232776729949632186202525521311207460733286260219184413124100559044173275877142192464218218852732246595230591376280135648950626881783668665337416785679360558293262292877980690566239559529332434887254862239692099180931315135963609114370680294781412644572261907901894391709891718596558787363220363917043306545233689133731322585724951372208736460616742975352672070190710429301556863675617571267524740634741633250304809956826126128482905787858422522791050727818676176668157412521390907238380082609606667305676915045986505676272336056880874242911150312830430668111713154048508889631864869523510355105093491978885895328057216762675916960690249370740302313837924715607835495369522452203461239576483279894169678099053023327417075647552802420517911126625407162743046653426331314469389204506419858868810492969421678450902682365103799627150950700213091106107980998873422464791578272605570102283383541203202877535426899515459769442049277124444502956156261553680429183171848166044407470665108891847333393263748270365011579421144269848631809084833172318746128932014372354479524342544545774136917050823045437903285560195469181796690926747848772162770780495074232754480788950029993809916229910836082354387876568119475853254559841534598437633631150734334570657121960164884174031870647787677314668161886297913446283900767825741298233501301383841943288576048159344782464215688591694981276072670483083995475744593991418668188141872414362586315527798189898678463790010454901288450708037538289496731517656020569881297922911544995868445586259228789297964763366415566248039666232222677508477719061001225023572397123046328451607732218490878458363668495341172802186736392228624663848216980157914245491166303095903324862770084556113519507036561165316135057469389565633905134645764414021449731255313585241709121761922141204712383276933018544525371364987443278948604574246622542601920982981368819963724266275538995632370855301975617258235792996336045657073445547599712625667917387702778937475417698857012070287719374420474265059694191648452231471128459145131400977372936141974662133464514627981824484050520225341056476863226925047948945614532425167922086064507239687759800141466165886318231967396036788354242384246495154023089962728571673819508039831498651877380274317895815517817188816776656854220772739349611251450525760777276274789257962599766429337597)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [20771366353693719840076122569885227,162184720830924629315169826704799188573,309521021180690184077526639,2535523660517943841100699322006,2535598632220019807642335725348,295012141034357510748784422,261145687928841642823141168,3763492480676610742041685411644,252563461552855428174528744739916138302,1725642297266890991490312959085629971878839322218547997492325893949308,80392269273597861670736139957817515166623918245778,309521021829358086281643923,2535567191292615268062612572055,79292173474833414392570765583151447259096890001316,3549230175824267173,5983569022246630793257125902166912463904168416462330546107,107930313595732266400604763606055200677311489607858335734445888237090435886694671648442354,2178996933336257329013024507892,2178926812096728680776285046776,199031789851816394588840256988824143189934197026066419129828751652792425400313,128159419940173977735022586,115806004667872907900137027443570590438048511382323993647337092457194682730491,4159632074728634835793351624701,2535586541190774208454253365247]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 16725749720333204984286389572076821180559716968272511140433833127916445788520278566076346524371185725718213035020277523845094311001348090506919066112617690478185002325044327680342446122471128346506717932772087426048627919643879824834428780728968949958035173218015611120572374355037739326695624904210301470402239740246826305469426068206678028877259113797078121184086074896877258211758372210927188444625846944436894831693749468033658353645893752951094703508882588532266305283105486542057326091971432162985254205350092978777472637526709176978039265934561306445844974426404213034207097225555946560774881035380387293171811978890012792828009808925377972906601751505849548181458093004461580968414471117773066358698178383068643338877854123981064490112796688886226793133246055571359735160007380801836326438591257435160225625763642445430720698172476201778521553454562650786510618012940085800100798214667152092592819034009530160161491879313668519185347258703994738831238678127434673953719748504371874845076045003937098380404514193574538899733337892899333926543262830853463894861436026073232604170587555642509490895924672394977031038340463972215313721357370535906434982473858708788650983813284440360975120178074164680025077605494297516178975246540210446880929726013822310968462847638000738553173396641706982512420040066400928213285151883668916063451876321663736628225294268594954710319443603511180831602717375961098838410928233901919065060232421244970999028656648451176909632000070577126189356384740111257554682702408727952021637483739139278429118793295801228738996954345224945054660105293425831823629395418678033993400473823230508938112596702108784080634000280995985331679672298387395009559664320220418795754720878112129188360258735368951254326103368646389350566486603472714775776726623220827627023104877694582253910335776983303011845644046137657393051201396968157821305060264364660330638510141747445493742271169479345804202438955670739570193715454246528344647568629320122362812431720444615826110489850445338707642125333974800987002164572407526522558973435734201670117709376404702121594413248245816216955265383023167045599405158720805131463875222100459506054235400109408221958757325926500345778070002776443584615097647962071725191026651775564781537574937718638093354322942389992543861057957313263877625218713613246333625274948691637536815544233934278174034955902672780909750471106446702016496606340478830262117281390958956363747491224882220809126766153099590177229302102054784172766551195862088922982365429262627224615066271181660521330153856308841352277832332718910594347116265801691359006851922005158342006568254603160439277261631184595657066078578664339496224871631243093546469032239791771447708656085031625647323438545497823505017490796131302539524371718907277009033526236891302628529022285195456762187813966554503379898735770138314998496901833591222249316287052238841724783555194502392623336901354454654844)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [70711110351969757193464474875387740658866302364107623065471028,170161468227340441263691931287271000118,113198168959019516751171759989487743726481997428229738867446120980172933576598012822393870403755984962,18596551996449538066503,2535528505667036179848013301832,2535603466890064579184571402391,571738714947331618935316737749576668665710993759619236,3194964327140272823917791746235747515643578641454606098452062698359011,166172729059495779901203433767468189926,84415795032681129080420462588437776658,231608474347393996928765322313766439664599934213297257860754167301804994480404,691494980519578966802372150090267045021977,528639914690377599168885843671089884069400986314539323056183500980107937701326628066181854599529365653810,573424966104677018372094313663774275474435696849303938790669493393844085823696644388129505540665726093635,5709518950208928758036117229259115807277369670,51427804646292114303763977550032507428362800890279576252270928,139583219716643022757180117654748524502697732753783,1608287000592533743390511924100665368401033401286036281698965725477538683267729791,8544697836588016478166713606407417094830977351662670365807575401342657700310921084086186544351675,1608287000592533743390511924118626127397602199973570915529424306576845352271497692,59335317394011350777511902286476472021861341540967086558412777460650298291101724176933741100538153448,896403759900769614748639206739889612029121828427526567141033880577574830715995528376464067068,2239566963918158311659209828750848065056071575522197938578399192297914695997630306190797775164219530996317149643420092927]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 54523349039212489064994755970602471886640309436189678558896179106258216814826446343386796043650324871833145990487847424095126152783856306163122321382745616670473467511124540746716301398377930261168391748314192756373681369416538746368249434663767492090105405836607766986004062397978456313897022406571554939158009097457237195455986246475778596606534521008269362490608381170987785701589203570871086161764606787447652888160170161168220635792496442350323686098076175526806848490132102006619024233939138269238498706500956404641420563043532458004547442009466102955847806542410476019383041778808677980071041690475494751234410584028649456282499136309728329045326685768422725468752459896099802924535873364877065934356224139274615729732085669984357351167161630870846511011128995996999008620054007624228745444418058518586670176529691141146360743690414053331105479638735104469683335350815319812581370685814827789861042845832176720206729657581676128819073975502603824231756028549445680786612045602528074937847996303073419495970099479240672165106515032273177777001419211864835757503120713170281553619121612092672907024952022266842397293371672764398344452544520753183742723899925590577453200160782446592387853336961826556323237015733697906729054832807935563455239652100245561866545234202355940963161771565525878984141996769530592804896955385949083008760533778316638089393972492298567660388481316650975851874191379365796672936227798968762160613038146178415466274347085217726128025569177934211518654444654012932611929385743156660957918409655752504703367456324192370664432318114040558393106617531877579821231611543094848989311590407909583338216614588719248836689584196684595094296979399693945339182453859774608722747491826543603512873283298385789969952782847567383411698890763870825748879994834468325937036766845652677497437025481103180785425379915246605226766488129722449337196040988582761714428406902354749951426083377795508586477445852807527085480561534330609049878213636703991914192753368442949652766971725307582261735509767328311449633239161053267242996649118930005522543249839906180069347879229791886415054150759436845265962749866154882353228217781733515613174691833162772157695759413322493655669264757677413965353723568250010950929069634523937718530685512560173019549598274162034979783916742791625492619695664678210670722041436310190103641090552878051615310968241725314359644863867509936527482572240130178650926566626051595760779313867816996918274992744933829578858332182556161725043635576427536552329530819823008510525553138372368708921666437225285874869999256926513518018036736216162856490833169224638457522116538953926084906521015648562872508260786250404005875761093872671105092038051682363619604344411264342675491845672009163021510477113581124864195877048884032252769014313841656056401159753992442837993860094609015179886681168314381948201887912122889273962826533134545056769302297331054196255160904406702953)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [77653742691018632297556802532546769375407042147823266728009807135768738191146944051598091849073576493,1546350085606965687228981647318056264419886,199031789663077021060628883860106575669405856003530472451349880551886762953295,2535596196657632726184479246951,696982703006072403377599915781830193728131,5709682305019587122141836173440147251558009477,170156112542091316681658199807118723743,1862084285050087471287615638197,196324096752018279222474600109944101554328529420102229616246797032602592234170,278081128415299336834927298,4103816282623949518504978340127244362323643091,32468539656637070854968,5709649621961383353908069061060736727443622721,658540951299449866098044284057557154825653210554321809,3194964327140272823917791746235747515643578641454606098452062698359718,196317912692916929590723694576968018121854913145937765724596769441424146058173,649561485239688810532626471133468716993221919700339651,1125519956778724709700121685324317683093903344702081993,13174672108196958490277610050476217457418662542351107773834892690822773996783564639215,144231623394273810511311982128478342134,6277664516193252866262243222122151172502199128796156677119]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 424192917177648238098931536886415660397893127139718977600813768019506524035480083565401882542077162474804681730398053832288640466620551615564654793317615933104793907439408310293406545834575918957360665480686745730299461586479993438680073219863652155929457838071369167928043035715197212658725530836539836765389966906832187562304397532891314503588396151437367171922939935496192132820014455466447974188768005816909092081097106652119196457603362652446906081470130462961021311097073361171422705997014804270014306751209295701785754483104167903540789768080845635152016959580133711662177970318098393871618640275986314157214594299787756605542872419139635509859074282586548023382633397622637109961556617489263875789347538792116899296713487786834170045537270265128345805938941503536973694629293100844946335889933541238247561936741867587090865997102973294724974737214960568167707824609167365004305370207353526721102902468803064771906689570616531985470518302261844508795561237702278659648221248280591833606725339745302731711399194477157950363076710866710800634342993615189705511612282136540592830085784386407057378142738786423831572384994569521578883804898134701886180206982958984468706267085886528503410378247653705094972860310629426770502931957979292681461453269812175764227608429964751857371664392569250022074759715354243743311786881785024720113359651116115923610668995007771406262290823169427091748816245407931604031787456907588061597645744212314513293242684599077490288657671353834891657626344858558861434174209207811065943870937865500863107647595702675249022013560678309918302882022783390724728942373032878893641108589351508557786651636803906278937306359843050216586144228170015722225157068416909862918679229430519520862732993899252562916654324735463514649887618351159737830167083143741667867110229958081665399656618970984356717228881230917500655024977080594776216969269050106874473202678853206215144135715507599783980399908670949534942013876879962970021269112288140210157410752283916481288429791628901416493633079091059517063053734549370279911725909578126402868787942575160602872048773258645379735902703250378381855735528193185450641748842997980353633201519676256781176554599408706731133239838520331999212146162038176849106324763668217528062145111036476244627461072220184109742569372633614087791012017076130737495525067800727554620207447769784794907810242042748758530110819036210686044026685708349116214481865169284185010687348337699265843758663826368122444727632757694178577863784361504393043384748804297232305316279635261878715089385619951411632107710180338841241406045029336469766891265047273193343657062629213555647236875766527657343537727589899114398374313375668702772205767127820286143307962458460994458248453714716499782283628607025142586429294930342405649668267789044580457209750408367645577323461010948005963270086014272576236516478800830421637153143775032186019472)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [37045277922313553988667,20771604178434959040322799882226751,85080409377230651776776980209253403752,23964588951772086131680138498165041270652727170766857204987456977530670204,261155132878006552507337860,265995558522983128591256762,19797969265108021131307258585828542,1862084279737208899713297304767,20771534832029731627527569276619971,14136475193995656147733251483267470006731674357251804209863541379230223833,2139382853850444941243904970204,11474836822975323054146924720621289999659470499557161467072377807015518015907554282982,93504540017404059817443196530190134471608392593545182444894544840719080040517791700372984,309521021829408666232442362,28272842505414292706140911828525409923405487659290830002249602846298000895]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 78266804397825141979978139368237938923543824210946383980402521831624386615372041161168125302669600646189939041900179585758731399997279672324292064160376500189621994069377507002030940770849103252620449851838156133039169559908775418149726881855145671499652651649917314481807365148660803121816092149929462242429614475305414992679824219622271874670464610342749266606292973485408781343901802784861968627657540829089246707620900063162065053180694720049393587720057778537340970433757480323513534470636587396864557755380211458868512850197808331626309806623323863859052172198494613225275837120889267440826409584570975651212948957570883483437259174779230382577264839314492806346169180533131998964248535482490217044788686802865512795636769760896644573944731390703983830575651407775164883628213788018832043676485830032702199993063078909803674222480164003223001963497042467438285486047087972463047999323003448132117635571706444966532976396720603658798399432990713579972277561000160476590527925322677637256986693452706462356690303238026449360341815463907568515928420533785189521310990302615856319749855793341326473947567380377418954354749034568846167192878885989840515922813564865383160161711663202672858975117839150051501829138336167278386791053124757030073428755298814674752356266464276015933492919328556311874184636561992989673498636694925114321050522478184502775575199773148564613821523585626413953067274843451180562699281188792521267184856041506518700401402190595845500774086475466654295303979559503264792380299442561469758905456060939297670266709033609273719035025226120415020661483779194878021415407271867558635591924264103003746805678889466591027432742115566513201824375365984504272072968729413560705777059040229357216356617728452122793138220632559819667427633426962195873929318654890354669727571175217198433855282265856821343937145616159393658521432466762604413200477053751328030650989655681649321996302820910847836277671371140817103610552769999815369591276244592727176578501783366728653421277631382981735334710432827247995878704752601619316308898411275872382816143472859169710295782525618087322284583168177766732437077923111115987958651900681561725805483334905045677971236719614322329287654059679890607724182576584999901799264967758355020021559468910325376913636650560940606838038497848346432785783178465633917520438930421630681742248629171335719622297576162539473210610152396675112226519900867319816820406257031361979937323231924655886447344382770663985158267388526636559714798551747722477095885611105193319380342713046477237846817253386460884967903331323730353313347142371999855880456040944661849898824538527453491367525023210753225089275013988384382711514755797704525079275735410275002102553974668867687915869588482144439136087496772424465408153644041667359025653748280415320702936378011223126866714021961923575620)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [11419310148911515955226479741719239709822766680,170160413363811540364402269794306051701,9244539956310989255098935606337935201023947088269918359189,15254885853956009137859212679921256947897880287,261151591103100416586174227,309521022099644417903316799,3109858921414632362678894284608,14136407779317036701009054426799306690370104453325500557178153271744942073,14136407779317036750096807335504829936566114238022554011640141841063628798,355458715874121356309221215252375982330650926064897392831847616511]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 824511132908556445089866987735326052246698797228418209017551408944859520747290884830638413161489629136281854494849641599095531612441004991287832902674745030582966229201866031859392024512136021448449864801564960210501586095442312941816902035934010858753055631056728686532915605591787914362531041478203581384604562771986052160803506100001313021449299478637286254361356619280725661182426142512098115260135291641118833376489462600330740048110885436055055203508755853683228263614901327010079884146710226393790667684700808446111978390088265391904655539797565564847032054725212457873048591795345911179691795644657985362181720671233649085486106947251724880879851711302514089634805217955110086494493687319518711673260013512227822903909871044426436260155947660626539620064130889747788154341380591988826529237944174895230049190677122957224294770775125430406280077250046552104835037975698831118662837482280790294159813767272097686610320828038469082751025341576221231906242351071189258911373745695872035064974175090096001836494582763508023410955091310449235899298087611138780581105290201008896999598167170833484453577645425369958921286402599105459276724279302960801862950561027490916910380242583556422947053722895996868983133026146506321548066206961486841811555944078865101983435073291978911393674371608930060732386137737639155524640391448819236744175771091999674946656057012868003629785772202142556107554202444879750123155281726293165844808081789149647215274846870059123971095322647048005465705317726829430186001134543748196621174432623857845069492799334851477102941877807992944037073769029547814504124381319854910684135208705035341989490579594192219335152045736918905803347725906220963360165054849082414522432051352169671343885388583261743485463525547803326667125565220287124291151246336976039054000630013826154469418587379141181901742677958744252976660828799887063477525669493119595925392874762888485491947597932793183504981143234525763389481683885834319387902746898732594992361980623182036856851935628835101946389805119497353928945541586037205248362186073490657704195328594380052311357978241808890749922376526269222492724102270619482421282957930337996884917282870359446113938104377576577670936418805667875705722525925357591732285836037284582658745219794526805132265631047037945541673517294868075226532712067427203696107085706518122002528501176605463473591554061727900931567496272460098714563134202249057953938957349745330169612704718881606174530995434736166060294688119903692709451643702415863498528039312194753721359892642202214979427513554955509201932753118687928120898341979825683863492810390006709074739634773993872765555753431638806881845407760127114252774186030789938419160718038054968636372976820675463993471387862782418442379834872288688855661876705089854786818999590402855147323928229080781174436193094959791021789589595798294928824)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [43390466117052621089978497773173136501417813491296087648129045,309521022099644417903710293,2060182498991701489093278453871,33503214829785167581344,94768058617,261145687928903215474299130,46773717312050034802692597759863117974975927865771,210647082922008249750458423921280817577027383548259441284883829226,9679220397536311899045802645725688110479364603,6155067845252758240668748789578966922758882073634124157439]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 23834499555559102590263277321466166985994494647878785490634617697545407702603201737334125740112929306697839676903304577866729706598499823761406260261842052830938194154598246294897426977063719248921444439590108745744485180405497196418330155013276790711615863868087058673794545573659757906294669006524936468420985824071158831722416029394872195805564699115932606018114061599115737290265437177341309557553664111061659136835467058219270660706851314890695903650026216866151592813280977428064176765592210473629891508125499635909124366978580631754030972553006727486715147512907104605545755781041988323780041608066290214311675166510260438363341334390927864265174004703954156709909173855672522888497738515531757974927334376554069454555535550622514663144557325275729673185531898099717457244568690411160959312240785030850737112726651413090411441726780388244851066373934157811851766654390174438290643302922794502632503020185175070785120006360648491166437644544349265194182280591855468347995064240876192172680810684553055816722581557511005515330901696898836741802182583071263120430799089729387910117610522596960079817548274249739843181587316575059321656905899045931616633996310490884995890858693987015810640902682697078253397680563059707878534465188375972632873571764812967060547153517167130294488760427980717331053942943755146107947219593507210054740857267597732991041361071437861344212134433957427256422264094978273069927345511540198461492270187759310332423421954200713684261569978127155859159741700215067619784618356672198661536371856755880616456584968575849582974510491409336850613761640920258341064617225990535348953843754009882253620654388876027000283008523033668201745342918991651139020724851034439516674010563838847114545730423978082768262912164999408945345883777332564768850604647584041166580331822137825023008600383522145031402477383462224128355971281678358222427642317660108912699576478422814793700651832600699294330563762615041330714439173832875499453993979853556482020753237826154825905279338863261424097901233350627289852107655852777968729697121852950025558956697953872820554230502649797295729835903861045784901064429150407314643588410492479384228278252363966146161823007291328336701594566433208156515962854544995227380871879389018665124458246197980519315329499328468477355892197891813312592343450913702371691459265389333438284628729115961938715810592430841837728902441807284811648488200861350495318101955666227450588040540170050751728681131437104982572940057063627837131512211904464372894377486022803457853823624025336727772856824368026088708012488230458263111738619662425449050931594155501515431106174648755138601249152411697621312873505247690625374533996079705607382428187573044275786147065236906970292724785587317895195706943062989639706011889957305427104128225068073930402725706225201383131120520202800331170855446034209839777717222)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [454574999820965605759799839,213351479155282400882130539420792574531,309521022117447692461953611,696982701302320283691474797989647942177382,280501931785632422989288125,10385792148212051807656015869825729,127329563120331349206192288548163511567831461683386585195692062777758337946111336710820549,3451236855616548470602403443835860235808262874818270084789811975049950,696978713618273499355357021874203723977439,196317912692916929590723694576236553641228159486976485747128648545535835394815,85080896432359708217188662077546976019,6277814192599699987127914411590542843603758337094482678608,696982703006042657753380574843540115313530,14317775380219136732754224898269296107404809099,196317912571577422328262061080885345762883746160873301443697131235098377737156,196317912571577422730388938898233988348468087078968241754206972530812988314598,107926913902937885615468783432138228235249542294194519595848961343469164826542203136529391,1043083781081843425162121337395282448365113841432595231299557480842610346901449606315545089023]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 929998473442713778675661924004477345116280229050002457306948317836582996764567238393378507638721319983586188373673447547639371895604757093918324448429987031438040095622214285990239295022759457739671027238144770269357855911875274929594701452082400195966861592773193971126125110191233693064988261405428386897629366884844556080050839472390087465415177707128626169880326157933722144068200778960528765147815465147345234630258661716347612419606810362316887262898023586145735512017784901974867179047028809971474556297608632279790303429652374088552100333621602221206090665577957882737941329794688860266876721384385730520444043356733218892745867682302494677623538340120549683703494713832858818629762747303526962204669961120237524480144500017328257837542881298950499308545369396684414585517616731210154083746926464462778531804451997418787228396825547531327306470402656629942059834875607358524999369993831692401167831392592705864456865356206815075021389873654158366196356346511040285886894951884552658314983220471386039882939881117520414335459488429460193240950940972717343038854471495512846696123336240751640173707894258331733224420843521979010633049372932960079274825202680003890443468555033713544567436412486591998101221468598972358038680239394124760812719565031088138956490113094128995974365196072816066075389847965341002300244412040015644201595076752732317288925675795391991138382396588030514642235936081090778804363285565280020741069889990291445711006565927880289071990050959479784580497141693610818402798119029627562387944265781663101880002247997846826273178974023944967178212689133674436899658417893309669089262172455501360259544216164138839598604667451432072929814702773569509315892434814679667721669414266166737535193264091236662652174803892346839146344468395703746804379865788545691916133403890992535153818554685102004743768500537143321576441460492958669444637977099794179565199514066210961445754172297950602985119349563049503704426797153926401407841338802401364214193960700489968161773597744983300637290283580083847186711086699532340209375006404920328493807288332758739789608068528071772061941147111104517275775835793475306445546806479751457549543234003263461879457239916130855318923455763113586133826338267882453967583114693914534154176020167355417825030097165084500056481283623376534119116503091102120482371236197765706565957419170332738686758743618212616978321332968987820019096298090015343136405873244966384498086267023378233195196014429086968483093533233149336635430966351864845830118955139530758066717469867335581150751333102015051377295102230268778329261376597417710062640393300861546313738830072302317069636202801676307195520278065564976870988533135143698711205162969237086548585491476475198185050531378487205795286773733195749020556839687640947640327516663409901604189184466321634066079497391847690450291033590591647090716273274531346143658089552205)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1535988791119917531575073235044726490285476650888506971427699781769957694963211112132343125041,261146278386880553826669618,265995560090341356329391239,261146278008532001342772362,1339494962966751908276563427338598570972356,2297877862733449157974850950342,261146278368855160199468320,2139339323665582931502223381794,1725620903297091581955023944315173476095062717551212743991372902716750,22717170371062338806881139238262095,85080409565402373894641550811883787601,20771604154251128382402736617575765,288960574339203587943060823,16714448743360997212434284463805784,1725620903297091581955024613342976609070660200539989522180973061625177,1725620903297091581955024613413756006328820979948784134113068274832730,1725620903297091581955024613381088899104410887456300171799618526532956,1725620903297091581955024078125091844335704803682308112645140789744989,2386233396026774145152115199609596333180414540677621097625329422456158,2386243269054118072388368129424691677283444437092814899104509514110303,2547925607128657468845783384147276379151679488763008543270229090915680,1725620903297091581955755408795800229429416310978057049251914251916641,1725620903297091581955755408763129798404840103317043766338649667556706,2547925607128657468845783384147280367241404168475857752022545898558822,291280020401092972421604161819477367567121169705501686566704272743,2547925609539358792342893798624248219680951813781272058846157373330795,2386165927125753630077781293625158595109856622227469816358841954227564,2547925607128657468845783384147284354925391523223476463443726739592557,2972677039846905198,37783165745836175873391,265994672646913230212191600,28927161102461859157361,220754732828483423877193180004412810925188733090365184001901644219324033029490,27156814112127991043443,32469494366986883978612,34241048387993196057973,14759124775379198203257,14758908595999746708863,170988393226173905176118821194920683797186950541746818054482134602166193771904,36012007788691680155009,34682941583427567244674,37783183533699854128515,37782895303323702416772,17710892081741086610821,295006827147074182463673734,295010368921936332549576072,261158970233192013135500681,3723878398533530390769667069322,3723878399124258546692599371147,3723878399419478584238955845004,411052636684676875802006925,1408191036918662534554936217319283340939851332645610939316740029208542545870738834,411052636774753270959330707,343771901384988249963683826533836941564439760845316951782978922471532334830996,297431761831604795537118613,309521317301383885305697686,261150114426746624975328663,1363726871117812019426830919978741189865906417801271494521184951789695561761969560,261149819783396355015103897,3387157494937410473054398371226,166465264726861267958810259696416189476292759885599127812200976012201106232731,222465965307826231103477148,3723985993964836027870440347037,28558900489821458207910286819382686,25962752021863695295031503525565855,10385851615283154797068074528691616,35338666916470983683247905039427111802761687351429847272543033119773709729,25475914770254169506596976461698466,30830530399284500927801447028807075,23041728512206097356164621438440868,2535598632217677814875058525605,2535598628087192530390775518630,1267801729533547841065360971175,2139310312397661472357356459432,28559781940609966855596449542985129,23123214749892437849155330336511402,26043881727983313558032690988078507,148219307371725043276661224443210323372,1040019230171691080839106987120461500536237,1524572014448781904819577396587118719554990,17525824365341722594201208133277106,20771386279225018552927245278467509,291280020401092972421604161819477367567121169705501686566704272822,10385831803402543199727897004529079,80425758533430589018134332803845346744,85080733846231645060448782714455872953,249922448552422044208484159472370603450,69792323650963870831602246492302092579593207469499,5709682289068607763996931078269480923042731452,5709671412660775662653551661583467309410604477,186099059679739055532524649743165216190,1176138825676867330785133067982715604194759,9679046146374939158731400520604048405415122376,128621779008942860494481291656733814726587713344969,1725642297266890991490313003687130338231183630573638003037790013642188,25713755239503691639167919624115472719702948037697731517633997,166468798474932112031570115415309255809863849350058702664225674930366982542813,1897282344312210370247771108809900468823035029249854630457247366637627318221297149,23855266471713420580681717867061874469455999710457198891241865455763346943]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 418962924652975344186476703383582067530432047599759714691237381080267557219031346712370948603339269924072533123476205148004459085369183145408479384095966558378301932866412946485542539663917955169726061145115872983539962188035323051354104007790776384848875477925245949203109184706769878132696307358111705911841051111454974732621315196500453255749312698157110768020465547504504286043621491610826765067562190230914326552015244474507523265965221283161392283580590468658725629734559313298291418476852712260230309635256560665912719532010950234940273363075082966355129663315301009448947990574926016325269324426112745400000381914458150429577303405857953593340600394179489472037871677183854723473450796820104685733508480068097718487147909788146240888616717916982590654170918348162465189612238755325247065640695778538706762573080163735334287499860101690681932744866247308166043342894891621670597349254374896003077038808201561318602818799851907860063481240566102474221545979834591543843611249896755518385473375017881702720902559578864007378546278042960439163123522663363013570397279168877085734447814644656274209295496012586392797778854910378071111422693432457088074397190334859566908702407565390544568632720438054116309786341161470811246182643608550604468092349270075639881178563650075721418416280727010478733793966813727526982577509172573838402079665836475571534778983932926332004878611486127503752345251395744066710147090737542500135389536013997566221132213503091431661256759328722328147434498046219369723458531605436004949311364055176111422811994980573594021872729057147106111465713376376545353726149490386792851668982682251914753891364441740544245123617549135155289061026496337047967778467568200083034351524330869990120499990976040151447919874988466850085958727597880718600579093360557517669891812980536419601788234016608283907034984617970185119157435633808331115574074169674586634864509375760583082431575960002583136881536881066628216694384854865234156394252834468034327308001217171740031847533169048481590772258459690184652338836890726858066501800500115266220787969169585818922444364000462800564662818458847293736367452436109167386089625613652137616886113717011149401053602069664143586067138717810995173885354319869337660628265999239200816914895348874723798897480068105397907103315089884762326000027377070321828816947045163153951722184385556237636987323939043638804722434594785089071011411849010516305510950593971317550520851242371896767795909978175070869754858665333504550404952072737655005383821771882884529571209367308458843820830116302083562226222104808442228943871168052645301415812869886247987592547718864448698061098961156902307941468949982946575057849451730756381375670396586641314135240411913480033028664272690102217281926329741430872079714587087256685064870920152434940560255337229471564216030521815741616991700698719738663196133308919967879487350673678599283759966302039436898746806556628207005317731723683404868347269323523396576257220494650746418304500319985653353614538720398300507664901023315374836623723995142081059405901770160684255935121556848100774368934539876483201288139060591366782557518675740486611813293146257605237300289556020520602591339647125543091895477128340848420)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2911977045233583226585608077735564676988014069610578317625049143727617,855424878401027,667519686474473463439274221264978117152452820452136473,4090301396164705704361229637146,111947929115,873017064445468,31878153758902320125469,18664317368422136550576634961171940201366230503456539021175625423041746463,139328702424616150971124068796214919895366652931735006402378688864743004984865,21842746636452204697126,193450859274640665521837610,3109858921414614335079802820139,261155133040171328833476143,1822363807399419796633300784689,286547592640418585009411635,2535582907033158461037272192565,1267796893830773849479407359543,144231542195280535723814571904978179641,20771366446786321243175550312142397,30507794482909274384905731513833023,85080734083956028926717007268005566016,1630538078865806371362595008402980091714476844872911907749086325690494405232973378,19229903342308632714966078421947971,10385792160306032874743317551568453,948681886718012819665461541088959374737169268627666417019062498600909046076823110,1203382021391119100291639982768276772771404,1393932835057796240167780424645532648494670,2535598632218290407786259174991,295005056259649692946290257,3377255183991795019451439535698,10973219020360998240373470658198802275475707478,1339513579948089040129841248959328083924572,295010369642650810051090016,309521317301386068491064935,155538499742175933069696183466681718427,295005647204031172940551856,115804458514924964792494821144154577447005923638543050847684643609091405666177,691514919101784928146647378371900915472260,115805452528165165056793063656502942093140167752304662294177039024797125859320,20771604154241683505321800661096445,2139311517338515957516159866878,2535562355589264787141616621567]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 3065100664617902947372819003793726582282248982212735889980680660243919736113044300192591198569118023582499364526964315370499839908346667633060512114600090358672915922162729691005114095032367663641712142927637979107569065604131054259291580667295808187774741022559738472693531633900968666203577033194262015941885963844859554296018706668544316822224740263130975007068076159222542930819982865719185321676773745391338057943431575107265273742097269823978507974091735973245551210188125505095238250341973371310748210762387951063719101968392307556850020247872710274942846280765093989310713053962567495387252859254277966938717714223536590992294227127262460747757307027264710595604661693703247361926576022993953034058174773037062109295794886659916801335493520473268716479086822399441702306314737185186313211344556070916797338082836949504269211227234804120501375202565269711584438387255682174082935240723864143092157334816835437309755909071112720257374028219073948913717637436603304260809794749795091317329092332064846408011497403364278863439331858871798521678186994706018136703334726461542713120399871632588767929124496032974717452900008481566857649521139210833002146613365627310632245070543107955228524380012247696391887686126711801233274727930899574431212738868579214765641559644124140062816648617533180341442899255526572464256385776220963717350577538107083183091631385069149782424124852880594777509188938740390936555196487663857060578198263107410023741187227741719022095045871924722814143086188569984293685298623999939978143549359887722795909452837937054676968936164882239862040685169225951479026395682423429892776588136731006745589432190928340285295360759426040287583297682088680586193270996187566050071886801705101389734072522403418001842152512046303880721069526162630044640384235476156117578286522498795709064333181737813904280067157184934706330565359834985114805954024732665523107064418736519456182046121883470119652935070670304888094329317140939252143425209648422843135673317097389538228889039492755328071616594851267285380014260163534341273523490239807266800175645167873591265579719397794511253825237794297364649045330581025536267394985234037772321857319298996225611746510722994110345856125650252375784528001671831464377943441296467513593722796651771980532980819362191592805938720836255585687148367799989802779876681610394801081190395917909427631450857780795506258671238036804547052158394000807699566506835765248871270499252194616043645158435775225430318243654117967661754066857325682099923741449987069803558299527481109890597524389445274947946647846878329846232253171424137764807069051637091486797572583207799864645233316589385451078052824313633834736061700508215529428047606201851200527152193049951702475722267379834574502572610019549446739922237661668041942489331917687742992801002010823362950331857488687358769052413610638193669129639026912966477897098691485957075133070380016021498655036546335893469245029117008237164336407427657320208241116831140958519623176773286732044022076078355215808068453439028)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1822392825456517861175964882945,231598314949824740998732382062816928207372119104237745057103502515492828108944,696982703574168042792890744317973684574371,33832327020620519832999479015528614,2535596196657632726182868179223,2416744296533159259623604246821,1725620903297091599919802784015923017505432225858162340068572203735419,295010370146974807775402364,261155132445660985058285953,696975387951878086046796524675807601908100,696982703330561238008618091037303050885510,1304426847417070569839086213646031455941336125493149900489004514992161642780973449,85080896432399603212011845812118018442,7771609417639648145530134769977586856723619179009344880505323016493511015577430415836,7771616840095812626379816736686449158042444996149484889356241102453260710886573758942,63664963640901115775220983510572635671364308081977576760832453606790062156350655173908971,13356797315032875183103044188281950040311493617168782631625978321317020886302355249647,1630468422245224021374883323764886479530211623189792139135291426361365725203028466,69999399907456917641455156900014296175168372237136029905956557030355122791529935668328619204719827447,261155132878085723250514424,42074771350938574013391909054319965174124934495165404892552847603777296893,3763492480676610689263248235006,2416686261895963906239368681983]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1580238605993675154182935669690182580936860011314705538608996914395370571664376824753135280727610211932195356188895696959659373943264103935059213932728112131868127707656318322460250050706617953437129608082675344985213084262370816771009023624341429914872351295014893617415235728670788899728272253505435524117204315144647381867353803564835852547719445347199158927848974844833391511798233579135635201076790922362482645307772134227099078239447521457596651265399488284888066085472294626521696007643816598867153942805273010495428254647878328524128953415584858708599860484193172945822747270249316427913369729964082395262289834259873116540135702112264742104284759272518754678338037251600338234963057998329366486145674150999038240173582044300695237838984196369571118719790110932937704908537420080339052052383750854751952683005672825613331475299415056539389211233989461073207286031143330301280834466056188272275157536935974695107262332681977356096273813055493464267003439854033685326447679251979302553751385821024466917909820726511104441007575415426091502469583675740469882380616334058979417204849728212244911141091305064974970555658852733362148834452159032332760125742714511928059220007635315039368771698423582862915473338895811587915659513582991007364253359755658081951348908224893164979536813292589941661381959734044956585105514034436334635003646071787229879315064962396120117216950016758050598241050793205023221468269818681471021005269634162974803921742029479115547697910876101094188633840698083175887644883705332529568180543844836087658046001731827614538204450367317211600419810679207644859893802736555010297196261297887961423027427838924694828711028130972856652073583123014008364097455303891287037006932004150703235161265603155894502959257813790874859833281828869083193687908851541270665210454651143390071820176738575470638730755381716530596161521787843413497861626260249195580164288351479956961205086340369340376281340016373749096791868620843359118190871336282199279493384747599018074678760225033341120100936922234842296403557224977078820481942895210655620256051506866118448195750530439969004318916872162228081699639818351399795102772492029741033738705727344767229112424368702737559667473967701018627055098057553107942865523615712499459918578893586048368258318069967219275534583377770453170556040719817466345233712799246553104962918885314735759574691629143985644050829872568754804370514718685682066736149771270206984695230649340090366492568023985883193301197993959874775124667492216289015516373431970488255439660778315226666967140814335958707483579264623459161977888887494531104818556835226540857424261159285303075783705679036189980085914105818488575280569368860562163728378955586827846521564998401317877932901846664262381407376913590891689613369942288093583879700601349213319494810580734570092196560773562243180292159496963317397943452389311095743148399379055154423646777111672187433865701993545277932899163724270056531599120)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [28640030157249989430477396732697149,4129916686052077215054167693887,23123214749892438353622262155467417,295010369642523277441129139,1725620903297091581955024390335521964578260563680992190677511313709953,309517479477894423046937481,85080733895791564791943529023392472001,2535596206102617946292346837968,1725620903297091581955755408763129798404840104525969603967677351746522,3451083820478203901967128300272337602864104900169017248320434196339707,1725620903297140669708664024996282249421766409781514382273980559154175]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 3121135878755623215938807862904152545820666248964211810073056857634884414494988099827490251299333042703828889190382068589693072612616808531934707044324955989407725087564496137415557255079032639656117784938540200368906018600751695482204032029553692507980104709655442079008749728761848588295044317264417786489916319863127772486746144966574551351000513742221427198296783207808516148348083584184269615047238042168487184785355840479845427011593680592984077811110891762767577289397958437909315844627128144381746553851561852695772680374018355253065243362453009917646586440579638136428431091424937622217090929681087312854406779236096786259804741272457488107997530132752894155262029897188109678674220778068879991997822517861596804143949409358466882780911754098015138626741677972729673078838186287004453709322249482093541019439798640587630946729110174976541413688162421221248883939868095345702611714406628798828200748825460545967387566731820938954556964218140625431478065357090433879132126456133862425394092235120520397361551911597199122438362592378443078971745855231250875034376915726570262949914572369642743730961796921481483599147640670008592462631763747427855961712345405712930039365590375909150042115485856543451120028070278953981098883586358788612389926853706815046934964899264571471662496215246516965997847706485408773342616136287096588380571426152834565404082788325074217953156643586596195060419356187797802543052533864364588385968667423018075637441002106969891428593912260794557694050163750123754212552676563626729180028255548850642835756362403493295297411250764167239418766239032352389576149769905864890193060787805185113625227112514977807822477310381606191658519348261899830581343896523348282948470219108744013820359269167106276635385482106028951797436222260705763407365224842933578438090740014873274668196798801335804696409290077080647423795096971267269811716908969888086888205646421732105307668494247559547124998848401758076727339112843910270272268635738329742845501751120608560995918726106241580413084654645229095643878925986321753926370839918510892528785567998274000645453947908999082226359442597102860272684227666841055429518389972389863741004429043508658196472513232883482378126251224552090050010678762052637865216432196260469129571282948078889033310138248716688963385873084989221790414562308888436736818663935525443850341713380945217552068848423033105891575369652102622504808121857938975315642677071409069468458886025274197638041751123695670215632567676659508223801401643766360256841262942663459982454374349444379869487022724930617483983210902322266014613927971069500730204835566376158858097662555048987318854972665856115522193803178666341791571325857535381635594128222293424456104841776278847285421186264306157074562503184666315847312604666167801162691067296405064435950490423647358294165004423271178648834336668719255302401436249310920619263699592406466030068558894492465300419464603923365642764)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [210647082922008249750369133824876638550414083823970739172084440076,1725643942771448318688512719228445354520496619942593047985664479616020,227305209928726561501764670,28558900518836120726646348651191434,295005056475738919154769135,227305210361142496621649186,36012007784290412420457,27610274711305141151125719685821619097867641861966947358452173401852370310,210647082922008249750458423921280492969340833072017758527598779862,1363683448311163682473028712537940120201382194613349345357556910918934172738412023,295010368435477202705604089,3853595046698577406271958021589535229114102104776856494130014708805829015699937341575427148564085943432470592448836558335]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1719179203022420913023585184642810154212800055002433091871405275901743746693263116374011548804980699750765424787583443925254206556461149673574381242953999451761523881894675597969309347253477082968908281503391477962093727471585177056329302535525570045304614927479912902969866203186568931083572050599901414564185111891559477822472558488705113482257215877529771230788821279805838897007485167682296535065049959454395637352512497549194048798547985537191951291379025327140669915289437284987355766663077246875527983867788422538639495624643239171751745944851219016693432089131544351706173499295277760862703462032194423340289551088235406005029398290707959334195886178054057448902863691195024769186223436160358980941330290598795247048708097356562919826205972090275057027084975610835500202679819609296617003706535170221279068295906212056314599380578647157359981329876766366785060675484519417253101332821035135304156095286193193309453987802285703123856906753776695490409969141572381495067950919304104799971832653191741504297552470008956949694247381528254931424776237372983308391568584552948321314306853975054134155413552639908042488902609830558083432789989671750406974604116156772712848004783068275997850231549699558666849873969829910172626219475293754070518619518740918916624219037451096087698436360855349429567888874478518168790084530746615010342623460260016987997737946903628525089402921567062877081107176600252968226428855853455551575842705711360282753663550676496100864411514462874306674545408529176970335849143870270147781001505972418248769784424201521891837653328493112151478152947748657080717384697197273441976202646828638919758889572405082161080874086670828159965036551555217456310528796718275920276883087820735449509292855917444703623538232024372823122805083932571998667697237686752563088892396354638698655878495129911302399028205287244565734134665829137008225054948820550853657531146951869260220202703913788850928822653216774497075888688632928411182355549516587125479919586322788034080217670977576288126821407071639616433155101853404243063197639724893024686901591437431508312329312040292620245273843203114984596835389805464416504288293774905725736351334869439939112634049300843704752619577169248332325703121499978475703915834138428366722648043632201774797928013557419682875872782874669543359878348305954335602642839616077730306834502877047994565020642811521274727916587829781494104938214132636458527070086877152508991041862314011599375198844730568855999194949485152754512454456378088941558506387963967501755552718394968371926348807968036548487135004215118655736874101522079883932001758904113198879262024459587740187618826486273530053338758849403147255442032399301827845896414993951630429401356265827457562791163206223787909840148813131522635993972643913532899213547878293501567302115895959110192179050858238688205387747923414872909391401076053211495312847537286232154122537004259279629541917321536514165906)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3179184777706134166669339156073,295012731402225464567684715,121359984062693911674292418833964536039112068716521040152911068230239583283128564048879247,2416724952244666249195367849616,295010368525626168585641648,2198847497065253061516075753182,27156273680172707110743,2139382852078620761445294956420,10225780077765292870779139164777660688560818872898835079118,22728766788543378644944,20320466865854716881789876283156938576396973882255108428334869267815227349,2480525742268880426259104907567563688397749341656200363702005918752732,295010368525626168585641949,220742806395073807903415743986978614323588384300984727894825892468468748541920,2416686261009979848927722758113,115805894239931359251116410526352332770083885745945280406902770329937892237285,294996200885657632695410662,220742806395073807903415743984055343439984196097099659800774054648818811690985,16771167710181523987238805077452490283491811311,753766976207467460134450924574409938633346070875327765177441394172198696084432773350657515519]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 23276421076133317501535008082457285368640774109698945529504577491059891483454174598095196555598438422033241246843419766193753984950109398449570139867982883834922421757294204196989155648358980091899651227733598748341216576557287143776779361127333902880208208156363206634617602661098158138179903817403565385401359412811231192698866888918839413208963386430658882209357417480472143880074700344540195803729517248813734428949826857191057358530126515531886154865591504705242777284387716712182475997269994764434058053596764635648735473201407249406237236538244468833292152063999929181527370799256863717891899840082085536366517591763068644469618404997040030913563727971065671165701351126220273254253394898124635392357940398407340911320334012310361886004813655702100110138011277098560374790248212121184408797375966056983297398060258073774839059055633904824487882765463344166852937959088707185579457860514655431982976910284048414186496908082156437795831130910215551692772871995159524035066530250186274730799893567982157883652133463482928967597478710432318706873871891793071283412573680973380184858694157114752995270702431533309960370092921473694174040270996568931691478214036814874964105335525011539697865321620950113086467920149213598985735236468311338318501217031027588018615356162641126951527051346343697905870985005962505061037506653279299238749361344849911866206500174914812832823971441047107864589502480491368892925426800704691911389860073764134701927920936864040136944365365776272319597219694427371546419459241888773926634610333739548406196676877884900073587519200655517909109219261070822870743690629757571054991808002571658628057394218683539208784221693643508336230799252735184984530574905704997432209863695915373536747052781056784596243508256847875545324294128582708669696982442956002741112514656695109903147501991760234168529722078419374203152800617872918100505018232721860240416382106162159234953681170601945530861442075196950115078734303714895320021715037434945528366319334640786785360840099864405359920560525397370813589710161430307111305843064993114603140860180366847590870315061873377793517994453526783388664600644122347831993932126447853508583874697451370826061426424221982268823345330331121688750234405839561614314610034310710092212975323066680402689827416255515266624605671859629663892887410654858825270129021290776166198553929430187066084966537266184218852865243981856354970251116527313146621137868523631850893117304975737754064601875937254205381552752408139595654593916182344567459779545495048484508745862023745676540783546498909513513404460817329915391599988387811823159544680669908406070293025494543322347488003060758721979171384257087995074765309746783256304462328344332367704921986499477217176380295529006129980835199236775564793984859042719272778253958074518402835858820083503558014253730780168358187983340614823445979158547368606363058519543294061374644361396392989054780)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [948683696300690977376962096182468416875026697688830048317054169773460332461842496,2535588959042431353140838293662,210648891021565149739519561757666423132054782467695440473775825062,210647082922014241907795901488803985525117969944032501973192433899,210647082922008249750369215495968499741759274784933446173283475696,2519751666262515334089482834966493092971012299112606379305422213543673856008544499,170095718146952882792936045027885616285896753104337796377499204991375391563100325509488894,1897304055328753627660482861794067818687047108541876032503750851203342168056029456,25713755239503691639178812648027707935769034826731462972301585,521544377582032929413965589798653769294305850398876030935526431950800563587313317854107033884,261146573516760339553345822,18554916981897254793003240806308420325017870626,649561485061152168551458209050451762139815455824077094,5709671416650001142848735684060898821847703850,295005055755220153918578989,7771602006945936957316669546615188201382343167466905650428120847748281413886646837552,294996496465969952686629170,3367308141019678125708656042291,85077488393303639970873769544018354487,294995610878112840958042426,250566617455508897958688523288610398529,115805894239931359853742718006407265519205557219241072960870147068273272971586,3050435389646270299072333766979,94502829394617441873710092291909744630283047432460716029195474280447732209910857716621639,5340570616116355367933082134953946576329189459274717190226984239965109807817633658727783951655249,1941312448155079949420594880851,63664174342732610440552758209432828702755564123201852420636304381139650809758766755635541,3783299521304618316306549956950,10681214591381016900283524085936451619379820294949654360192362167590602214765254423573191784030553,2371537792038750603945302811141606071899875764189279847954223921970410629235892570,1185826799794947493472529892332562936387629091858883470603935195759325192659296603,1862084283279506311371218116958,85080409278191818905044700130189009255,152342364163586595119456631,948681885613517694983940431468750321605479322739400340522039802464208419672973747,115806115271073857145552701639868509807043913718869595063264063100028440437174,295005056259504555800027575,63665024445661110355572830880701996996378376116645517062354454637962005551043868016927167,9714293143014258872295585889955221672797167027263353737425446200143019292961085219323,696981374021465525239081354661051344380415]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 26270998538767171573743497010487090710119392989253538498590766227789862086301589702667637689603031747389577040143563344403198649478305584346292057964777582281062474628941675130203713743188036371741253995584943864238798989850339985635366501751135579028946989616440527958129881674636183628226538426073246120426658035912210862401759286726615447526374443676651937885791312457977624286695106560090080786283997033140710293139973563342954660169892551898330098139382418247698263672612996407075295373711327407881630600093604200192794088707938749589663858393094061654073282313852256522273688880521660314738657471088108968411049922857966818955215359050724843448444913137695720639472403084514730439506558323768643037117539805802421829810607388771884357492724067501576173729947384611664190814440883010265498869610165598446215194443309842383832444042748878741181969818986867939062248053072628418734695181535319043167806577227562529650853008943718964810861055405882138378769520770368375222746957825798253207199298555240066530735723217488114836597027828745717104040363413144243650410389372523791147934775401774538368095202043829147845314956853809483645017219609703350214393958885399941271270661740229206522703727469580772559534122308915982340285832773854573969272766860458492542095957844409223432017605000052519088721422888266275936819609894059872553467978552501794106596046824828287872653216597813884699761770411429327454193126351174138675843276216674206383267733269037384269607811158777088331782230758385066239820368195811925431142776937754612289135424110299998034136233568838080533662203745635462423161474315177817643454226493464392100874027924946138734543050475959482377520617428624290076768810754560439977695671013784250879713163467979706364452376951359468553654683596715002933974593596169421309452327238564505088504144391530750055508380764812541247945198534522966195608223528216677988773327643565813544373195844479213479429130758778275819458963966902883100647446694375299891426847620491103991546031949501029719345071029755758194697917029031039272618587879829355212397434599112793072312427330355999885009155350409553971071725547134284222991009198784565735975124705751890678539474804624359730844851737609018586785900022279579833267062476901834186316678482471290272165272636458867515328946621044085376862080583700991593173086743845805609709558919237954218700174751005271417708366628984690691056351959640387423212873118149843084034672261689953663969375332875238780747238119282982692145726253876581393442791285504827467726853792005628476540303038186805109651418396398402401584394040744052722945397844017042766682033307152120317564869843674313762070121888115126624191619982088027421821875941910105506553495125459906171469200700598359866260006098824246777127877910778874205442458301818460221755401502122203648649667697996196650464014482539234918789544076068490705965231932056423835318897901929769168594247301941379966573399430451986803741020320664610544460116342414212977)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [222464194294377922935284384,19797493822388461071114506871923362,1822441187802396988364280455972,1725620903297091608899268843776990546948871836858079375205594063594432,115805894347790893179634898254702538825708558175615089174589745826840654799842,2060125673130643956979397583843,13113963704410278759644844491121044522857199560687640997781077954126122347814520513514,521543382692726498312354717217802458112656763005386140069456092505439171452930372301832217599]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 671037892611141906501625563623946267912246200037536101803825670698733020294177581503982519813001724625843878299116181042494292846364188950298751137951424078275629230198733230716312565858407622492452232277857682342216336032158903372930967628580057725827288820772912093230255302784298587484505100722278663771134981813994130518578785376165266386539230614320990412232030181186854164907717378751746094304364535358282432835179367594376520654197569318288346058823516237135548599600077691776330274661663435667542312610408950045240104124532877873933628962329840046668421411202139618790590437360819527751728748818532612194798283409397213305503206964118521587374559840842886445480744198585927373861047719414410439474519310583054358966806924666009169752667013747916684132224273440637627303674030517861897316728803039831071059765454637311683872998016432168673505680491294150429888829335407590660374500312693824638945920515651163936331955609218698302699470590197917840201502766456191880465814244362193550684199936051254086291758451453004173861817540415421641568697112570103064635483408608561640548616868542989574346748925778424534251602457269107705661008566160513031641678530079416757768464354615007500409371796995073717338275185180792843781938335788069684979159884614973431820696674665235416739551993485257426400816508567017887034632269050769991560249788074616061538413850098114942477778361812147388305801748820733567987691821580023034117534935092283162366885571940305073829494754445970379577925221211806534819117403959120460263462882015467775726936195946341249582338611573906847761876834896429470419831350432286622818270948283272618494121379073993648773227288479590896677856277275001421781919107508768813278164211032876783675672618804097248934105842419073165998324970058827591931980761284973894445077125159976915839046521455928560749189901522899791754353131225881337118057500123630182703952861218657029061206956097180595419806495748371312835102141055763442379177072234107041333906433187150620462138018020075896646784797295589328801197126713902350782290044780293480539443548316952197964269502464410233255407221724505740797134431650122672356773030110946168657569334953699625201648036772260417755056374008989391196278183870650362469282789306970847511128215750777960666847762055254908862483948496968336956264280246184632692074695842323006218990334220586584624734350878062814134839877269615147650028253323540771288911558927423653917422039720665697027746809124640122733124000208416424955024729536494550518482573050306810125906619996765944927156975619908133616592240335137086951927579857712287708740280079021102373445496756030872875273101332367343131118663085271856602057152384351969094204897182144465950133059864786280466478765868697882115277806167772304810195493553295529641443911910938746360801776913220164501632684248195058157364926580477)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1248264169649083602390031636325398033091413957668922448,213351479155282403686107757792408134741,696982703249649478249851455884525466313974,3783299521305104720459468760397,210647082922008249750369133824876638550412874898133110144400254305,36011359208764097848709,115805894347790893179634898254702672717295359091280300204052601819357188875706,115805342100223616407772467693564632806008905931372854791476799043248242976215,948683694864912028049494096452784337371949275535932482188468457612877651257746906,948677362485031862319654963725065330611252963881438843498625114613705287712007659,1419776134047800031113551658496107654055271814722960486510054769688762266212306764896780296801899572090755173259312096421964746483199]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 639369220622117759565800738296604570754861100286550744875102567010400332653860690740396524805696396610721410463777640752713907285596189741609783226820625825414479273088027214857512365510562488502029723928988211009984438086981826738405175552222183502154352812108203929584991381763652083223735689613525183207560916341560901890937789891286094603787277095068623029381728360119346251450390740636128091454574455589699778064557683969063672582444951719360506424965576222532289952440001537965239221632341109336068105786450605361897014715387813864812089096322954661844503724765820659646060437186567887726573012183043299428417437287544034580197548577252217808290776050271837099034401025857092364324540125183550405774151742121380550879188823359929154796150687504039912079092749675511711992957361845144622739231196427042641445886930763625430296305908006049999012190317160245605040366094168470388203437430829208256431494942702901922739561655954114883900046274683357331230671959772858160959470953090417267912634752532968515816001257651357457125821916890102498091585095404344808161964921482762072900276591846113757463025589524538520252615524261935391624524009244728226242054243409880891779223526794746811230740027144686517335386605761920360658757041562205764384220562557814855430146668718408423896933909080063284591138724794974011264164310374773913083807497628427834283940761155759358343461690312423042207699189704532346742682782908716290214491225259926674075352309311606394927006850654683554980343182368377399384444434716052844167882089047441824774982355560557952971376638961216021861003281100136737258273223110596276505210386997428290825107386658975510751212246256717457383467609377515200308461976605994514374901174088380230136343815270742957038238185723025959156218281661217874510957565868780871449223550528991438299330275069152600909543421495895172913926817952721117662232628552232375118237423211925903719959992820845549560640747067087621433640048780940927244026187724429212320439494194509330399465399644915913423643048592567368913464438806372204495224445718594566106188960647601319809998431730059556909154510837601869223599563512236510653087428249870057299422988100461230454353909950633196732142216261857449951839541822921058144711139449094685235473522669959773452353347121618348293046218545183529835609760477345216143456072475243292202772050680539131331998373912345926291279049305066381023350335179135892123144546045342280464069856685969989077960298908657650023891657276015787127100516630115577131973793839394911016810690627375380502601066487411624866099131451042068614252422662057424823950090241822428999824979005951058475442764791742860914713010524585086394580908994001560191203429753710380526157158768650469277058268404248949825371658538438052983041213888102615273103888419943546776113005289517667031695547707002855853824)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1725634069744104385462660436525911823766011133445961143396182238848759,1203323529841815644712267478764442826205052,1725620903297091602912958271161198994902243973081646982687410901641119,115805894361270866513210218152036046369218373512433661385860050081790969407487]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 52749756612950550704331216684153543935475334656019700777673420581902204704839187895161642974223318239303173615889131549733120162150413214747516389887586837560198795928978576793985973370007928352182671058452910391316311031286397370466427230230671084075600529368912528491627231460760701481323734180779334607353000246487702946998910711452741466717022121971072253212980631207161075899722640835848330550157698269196583279416298744955820772097333149970814601771950233346298947839198765420947833380714295446401624606074375815889686936366212970298639586221313694146180928955221186763877555995201336052447615914959662158009140870618399514625781363824608951653691580357917762723968197208779079954171462783099233869903928249269119239921175316243947762086254697771006502333520275395906556244158804985701805024744382271634880595165199726933844674398450509358504677281670192713598112418511551189405993601979422830670044763593681003861345323054037327629669733241697721348713225876712809249726521329303701624856804287547095102786286311536765312717877439933991185324543104955986522128712942853977480969196263863390915358201257109340841781155155723753411260161336546860129063132292942990267304260738242019624323516577669367980113252988376039325869744891025587400010795320850256148108608906417512130132400516289550571325939394340208631709837930975112084037802614232819564581359962042470830156534701639239775594093127022073361830320890289826170923197851631252718230633812996255026525800127255742682545812557417884171206693810008840555153887843311689563691040553395516683726279912526887007639519286370126619178926261820885977917491587119283177005580642329306787961318537463829505683608802023684966329200905450181436512853277831147855654397445326413261683380039944792004802990105743419321765982911219090819922156431812964059746064134581036107299455447859526555111627677784228493073945079311434587489321039288790902092613323679614935539521590482015935678660731702649421918403400287331768685603232655521359852414520248525436193983892522048371771601985850506621484027640299687249689720705341454400625059191989580777900370810365312094334277957961725894172579626165215207146302574915008281228947460972175308773646902828454370509814831922138041247177295862185377446722588583381508847454210339781021779524111323190245396707650255423832840440229011495120414453439281872980368629614633186823593260787278144454572001682925470570295779873179065767797534694552016777763351211339546191363412567189005922216676572754657812030912544591385716336874858865656509185056898602231457411100886487114331716022429383757169362314461386812319498964797389953423084535043495911659560644819763924606610493890769087536149042288674353040340501240814169001074902622300396134898932253714099852838593409900282772607057183472788426302709771378397579590794625682020600)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [210647082922008252308710710115919457273752290289573244457971771429,210647082922008249750503025411677554215623904360989102660934330689,15542870508242024972825793229578792894518359890058108870776406968470511641860367345996,1725642298874123292857928235780721095941749024302044485316076005124561,1725642297266890997482470296563197495046787412804796196600424526146020,85080896432399604097509608944557648358,2965804780469492385663122028705984250738636299354360997940752424266221,13174842555962229956973844748364816888798390470938392451565815005288769195769024014847]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 8467443188348163667398072630056453377684643392792277769040415812515306582815596510787447561843111557641832923531136859609478054783160982559369476169246749966311178030724470178140554572393625839118365392248943273592033920074789086631593822401679415514636576220773644059237136500602938431596064134947367561432378237509203418613614628984330935008876000662494298670442849813198641339477003667094228641227949888925105799826785633454961883154037615560939305710113586020866142166667581038945077480087117942939761947353318316864418055607141028131938736697220853962996332459751668952018844219314159234170774485086477788285571093455417097720622886214654505433742651868249496425515303612498885675193571702590766621582560703532512136025056060180402078809003491103008716586849671253711879093156421339893593426695147212801646926559751896669890588845530799730236656135215607505536345127627170782845510792214624740224058487425686638620371826875956230722106536397962953551922971891312054542775419795996133914062940052834330432295288203463755259085927989861293268943916484485945933985757493513325187839355782503224691649773656855659043284977607049587803063934691100938709662918761905404821613200933294488054031915102252670408966462775180863745663305601785380578850791132859821426456269048613124394785795962397105757228297286908310470332882582940167244059347799370118521199708012328844223161838483612004273127528240268974314183885707491033067608275951985564374885786429188240906616290071678217699568630999186072092590014923573669281252065157613439744239869316560178456943287611972956020471738282043684460873126579839151073220107535912251176735471808809165239986108960711296896710443992987651126321177317672365850471385080823939605024721555258448918300144948665591220202417271085046450272547868368913450345993051760654116095009653699204488407715953258837178276718771617789938612410518486510854946758605432107963133871506396489970331922840087732804024086797597862470358956331134370730694049575951139278442495728610839387322621353533043449814408588959853225176845388449825972521496159571339168452230392901149848974903065964048062900054851889141833291517016298273389617444228266680586958492383522179428614659870736830983607365153316919086827117480782309575364687121378605855385013848811739746616206362994448305201801194255969233110577520167293938743452981950173757878465611327000986349951328102560836191504663475710575561778056641198827886037394119954728333370251732056840506129276566607933779573987325125165996993178118986414507574030328240387576443548600987866836746870689237477774506885581861921076279772188051455284647365206608646946100948683669581664531908935329152854562056314174619746335984462860667474972557131528224013580176525290598981301394383260792494440190537380295501820885612617569436486235686279643172108050625174493)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [3138886137634638693189161029828736760473407147313983548390]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 487 s45 27136 (Replay.Compact.unpack 487 27136 625482329316895168030893252007492774604184816467656375057117300595019952891326584205161587140975075023924249584224075679271531722915113693008872603585852303263648099244731957259084483951807694821706210943655572703859086151754718686418287251958849088300261670888190408436603462161806087627541901257036802046789692014687160559503633823639407131896305845442100136673538227918358570365996597513589594912801691937147811883948642449479645144225163776466405196899847708696521991164304945262509740246105088465295112686033059763357898139110995928466944229148049106766218406804483714039843507843689232507786695146687930704379114312679709212821288298247105136258615165177178201093459919318313429283776509237469558242252842773064494374992975330615260442461397333274420724525554106450914580082914254190768552109399315412266673982450425398644162963621210108660801901076734555348164805458945856459382794838245113530807294021149921714405748848580294000229482987732860427493927344196800965413705151989516078273777926618015864607192436655372781280219163090502318308786859342562411459370338209354194068106223564121861940139582568518401953931929716106988196803113796397518260749507400049758048845400155840336832165180580778268657759880009053078497533574449139497761458926326179604098947820818870976800815707863349867034524034546369028210274710526999533304998263057975911590437353593292761152613969814381539000636628772301055788785706559255337210791979763005572394836011733363735749639765712671934873891348538397240236415337058542273019626403653518051791383526091342202179160769203442677378827753232890866885362131514525850657755419613159737362692262991650088878254713247138220864970863990561108888280236680160716236816830606407640949389519841335899780578484443862976372158775017431072827285218032516282035740491523839590647375933237719183853494287054801340244818045461130068721900264250754318978859310460434150930868615003435250690864560377083251665209115927210718974816674506231218941353108633146935672149117446694786228474716190694659840846202693424627325937176906888958803003567464839360414245522145702164065471191804286219106152168474170652842983650705011868484423759334280685467520516295183276225407780264644593193151947174158543310982383636513750000593647423602518096366094545683506568127186937565079209735332773560732317658706352037356375458969717288148177285468977952941402673666459648863635595280198937724469870556117779303912634019927582773144618271849171412981580062202674927619797044195298371196773001529291472296720827485469038968892994701880301289898931780875071892068824846943123369080109012629041142214532245225393462087760788747568802416601169990723322721840350882451277456187632271968)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 340287560505254941383865286073184960528 := by
  have h := step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))) 27622
  rw [show get s46 27622 = 340287560505254941383865286073184960528 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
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
  have bit5 : assign z 7 = false := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (340287560505254941383865286073184960528 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=62 ∨ i=78 ∨ i=94 ∨ i=100 ∨ i=112 ∨ i=128 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (340287560505254941383865286073184960528 : Nat) < 2^k := lt_of_lt_of_le (show (340287560505254941383865286073184960528 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (340287560505254941383865286073184960528 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=62 ∨ i.val=78 ∨ i.val=94 ∨ i.val=100 ∨ i.val=112 ∨ i.val=128 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
