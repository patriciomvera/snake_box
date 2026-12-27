import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def a0 : List Nat := [39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,464035519238164,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,107763146592284,230908448903197,107763145674782,230912744001567,230908447985696,389272487235617,406864673280034,371679226531875,512417789546532,406866820894757,389272486318118,512419937161255,406864672362536,512422084644905,512417788629034,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,525613539889200,420060422705201,525617834987570,525613538971699,406868431835188,420063108370485,406868430917686,543208410681399,420062570451000,28725121081,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,178141555494978,204529834561603,239714206650436,169343313154117,486040249208902,521224621297735,459650894303304,486039175204937,521223547293770,450852653797451,521227842523212,486039173369933,521223545458766,459651433074767,490438295785552,525622667874385,459651431239762,490437758652499,525622130741332,455251237245013,525626425970774,525622128906327,490441517404248,486042933760089,552014168559706,486042931925083,552014705430620,490440978436189,230925093015646,244119232548959,512434434576480,525629111111777,543221297156194,512434433658979,525628573192292,244120844341349,525630184984678,521231601340519,521231599505512,525629647851625,525629646016618,516831405510763,31947657324,33021399149,31409672302,31408623727,33021464688,31947067505,31946543218,31945494643,33020809332,33020285045,33019236470,26577834103,26576785528,22281818233,3664450022650534889795930886266,66311590011,67385331836,65774129277,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,302267762492004626020765833,274910391472266,266113224183947,266113223659660,266113222611085,274909317206158,274909316681871,274909315633296,257312835670161,257312834621586,257308539654291,556419732115604,547622564827285,547622563254422,556418656276631,538822175264920,279308438048921,266113760596122,279307900129435,560817778692252,547623101763741,547623101239454,547623100190879,560817241297056,560817240772769,560817239724194,279309511921827,274910928015524,274910927491237,274910926442662,279308974526631,279308974002344,279308972953769,270508584964266,560818852565163,556420268658860,556420268134573,556420267085998,560818315169967,560818314645680,560818313597105,552017925607602,3723878398533908750322635641012,295011697808224143180173501,398064284766403,398065358508233,25962752079892577304330685226324171,454574999821002989960433869,468433028944083,16950504684325989337030410764894259761806741719,27585315141255268490995351576252632,28883389355891336869634975299932377,345287726633183,252565733509590738456048842822395793635,111413072100,102286266597,36750057930947762262249,113023029482,99063206128,111950074097,102285480178,102286004468,111412809973,3773395998924552176819246731510,101212262648,3733781917667420008022474756345,32470161148251430588667,295005647095979992025796860,277153449228916991009379161167478526209,250568889313218673551303019961871634690,3723878398533872666546276143363,3723878398533872686337485443332,30506576413988409151515739703447815,101210689800,2828570663971066121,101211738379,28558900489821458297997672529563928,2069153403848387370242970064074012760346906,110875087131,94768959772,5709633288407771148861822819547954363815989535,27747505066844585657975377033466144,3763492480381300689674971222305,111412285730,3773395996563080669823899799843,696982703574168056091517517974264265314598,11151728447728343269381986394721140575955849511,309521907741522755330183464,3763492480381354750475570647337,696980042846328713859728990309549167382827,2466237714718169757560147808556,2468265072334999854,114097164591,2828570663970148656,3109858921857390249244942471476,2179001770368223919152820293942,4149729770867307780388580495672,3603145811899355449,295005647204097169408266554,3783299521305122734864689205563,567352831906111,39195906371,24795162540335207420228,29517817253581004345669,324003335781555780356018502,324003336069786156507730247,30107896891158669955400,30108185121534821667145,3134852824983638347,3711313577287061837,3711348765417247055,31583672463447323906384,31584104822205959606609,31584104822205691007314,32173968282603196322131,32174472690159508328788,33650104160455031427413,33649960036470056161622,33650104151658132017495,4143711926126645593,43978947499132458471771,43978947525521274409309,3351060798986621279,4215751927441756513,4215778315720823139,4215778316257694053,129756600832358,402469848453479,411265941475688,398071264022889,402469310533994,411265403556203,27452034198080779260268,33650680691583862575469,48110946184425621393775,3855534333513404785,4143782301851160947,4143782303461773685,48701314078768254816631,4215848693592887673,191337842971002,481643276636539,468448598135164,481642737668477,32174977212080062009726,235322603573631,508035851194752,516831944216961,516832481087874,4215875087778288004,2047375332365407694500056957029581749096838,2436561010782828160068721873292,38223563444901229498767,2069153403604909313644324564816465576989073,2535609505025602480425011155347,2386981745581888718978416480664,899405343494553,101211410842,111411237275,102284431772,5709469936918560072515004448829761915332366750,5709469946223156062821293514314445933764678049,25962752021863400093065536457970082,4060585995976298829747195679139,37635699906033354150309,92082573735,2416692306082340262381890441640,2466271564641497293737410826666,3773381483992414502928971338158,3050424501049752422387882791343,2466271564641623431916009689520,28558900489821458297997672529564082,3763492480381030438512956445108,459410703171527897864081846,3763492480381300654490598871479,10385851615283155049269660640612797,393640733708735,3224852227480261057,547623098323394,4060598090105047969224826229187,3773395996563116707417011786180,275160580959274943604685319674409390534,295005647150023187554439624,251482546378110312668205513,113023685066,3496097431305398786334775841227,696978715322273219143025261026268733772236,2416686261453242209024809800141,36750256177291491480014,110337495503,309522645467146318597034451,102821302740,3793203032468739777818262507989,696982703330798930958641621352487905661398,9087618921352024811394728581337562,1709724840527343379986451813412339563958753,22717170354137377332263135847420386,23762234893601007636966,27894593875670116110826,102823268844,696982703574227489305465317472948042207726,1388496958548881500465190639003944322732530,3405101791461773811,4233764126655844852,4630230433353634293,3733781915305984529824146788854,309521907705489559727772151,110339330552,3119755196439147967406891864570,110874169851,2535609509748563508814213517822,696979375635865440794415236090391373353471]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 342721347523674811629115244241661109180656487392242970206895694149371336045638888216752046740867929099353792704381115041505527148036400596974513440995114592438876232715541899237225566303722656437019581865145381200629129044590300519687900071379270877059576978036966254241712274597043398462945730625774014969445508767205680419929499276201233525747042667999153619705097574302314894411640651510379453401899121063202430765717772864497750315608408929627781863043672025784233719937367408153583141628627181853291916412984707370982076118901980601266921042429016616630971522271731027760284654100071994844797548043215370877454663445234074220449235946673333338067296848497902273040853927273800781700377294073516791243155735762206222578862361103263527810588145071803422022336196327279615215943874140006838068738304525017153463995054916328166359606220916925278026630764845169371693437464133012158829644118534385592270094325713246113061133275884458834180624484934843848615477112319292338473880795674118546172969734605177179032555385284553696560550416277237898900104205997613400462257588293410108335349753151783090490112497296358745477202901720708437502390029895792087970580119925141740929670043319338274450221601618705369763106155485973715221476710254136803325618464367205341098049201464387107669629030864824278438430456031858032527064860538934389346547179815754640825996790918827609681717926665875538218663466702331779547384288621271771030678244802184060536715881624808390652304999187796274836263878833976812758153800400270693489418404081483212791842758474396710385064030229625960055994566185371429009349338181714544959706779069410431641873268993082991754426118262277308559758986885880683733793380473618999472438857655027048044952655487519044148433753647671347103258834240458847132344943434269784045511060226182804870798486368197711600878312579490369513090865379942891148768807684899419589504318004197855130892284012306795369432953262998969677344549885601974776631915852810234687510972911196021709548114284642429086024533805698900738844397109243054213556483559680417153749592055103623772888759528834748424952260038149452606577192127040963028944286281570246134156570835065961373877447472441074026103186477518152277500958925843986829382474674701658098202016189753761231734289452733951914278901220077222915500123512270808102834744042338316920330056438442469076676258834293071663238008626807299691440567673665384500096864808489503470042599377149234050482148617798717059833007093051414880553231141285345997525532727098714018264921108554343367418365921176901531848192838452735918331721766167002141216766495339494962949580854648748029348867310570430033722900018782568862244267672191991601704600308966074520201971500384394524168770717077363488884370311678750656738476834961498138002499867619197966118311848356453102301351023110908875786468260816623313875900887929304626676257595623769420049384753675542355888920212750289432767185479770359341214566612519996820208013500011835699588917415548376752805378044748052088040075844950354508892652302778225976432500421643720095663644196717995997800760994232725883627620394695867111115107997893445466046928480494802340942983888164670261803002330668755708723455067351868364567405126177415508396563095855308089378840398007904490485730532640354742775561629604496983725909375554195306001649466174776604304967014521592262322531048075656554042006944583890835576483865443508748811085905964544426293099221279959852950365498839942142579351664342377581916531220398534862088026326839942071243072167065983749563216301851207928456100584975864625745372312294992755271400980887598029834170113848533697863861778738002017978413854133343684235652557746858787217062332091162032228576541258101095061940120987138621734567834086122533084266998951289266407976035852948700427478992402077973733149992259556493943094506417146348381928560247204630881686227530657148556896830812380891131692738833239974549271479082246936055115017911706597426433978145845382480579511292465050739902808789294372686811174938812794696441516744668257496751072884826732632852064970342754263813181984902546809646293318793706355924984995151073654550406314341001078182441851249754114)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [102284235264,2337513710559841927693408276995,112487010822,115168023047,114632462857,309517775202462680950510090,37783526058004213338636,114095854093,85080409416844732296273599627350250001,112486945298,3733781919438559667069225144852,3525797111177821447951516570133,115169595926,169494257635361510844028435956245074455,26612432974071876165585884099514910,101211869727,3535711512562530955135843832352,2416692303573204730794384953890,20771693319789193640304440762831397,2535592584787088904005767172646,261155133526665655663464999,95841587753,309522350427347328489656876,3783299521305122734864689205805,30992779768962932714081447766331950,2047375331797450693488095628601432407675440,111949287985,696978713942792046971073328147257774084658,2900663432448315959,167502200840368185860079440819627004475,37339615071783410504255,25962910554358576839116590825869889,302259202013680962824376898,308312096280054001072411205,1911588588438081488895001268807,2139403405146746744934171710025,301051014243997462827766346,461828554846755158853521996,3367377053923592946074851545677,3621230590160048718,28640030164507824100883262134850137,36750112053307322602075,2179001774795568617424694121052,308312834257920928134238814,30506001942105612290022095569293919,3763488853161065929439659823714,301051014243997454774669923,110876398180,82955899493,92084540007,113022505576,91545834089,110338544234,3909566521305731692,4149686241715012907255869084270,86177124975,3909566521306518128,94768894577,309522350517476503427224178,3333000191993844340,4558164037853516405,20528274693979708235415442967007864,86177911417,115169989242,91546620539,111948763772,101211345533,309521021829358088429113982,111946928767,111947715207,115708039816,116243075721,680641835962463888170527536750125757371019,413470488450011326327755406,4169536812676609585301170164368,309522645665377284733538962,538809288495763,114634429076,102283252373,2822658050524519784743469716118,3367343204000553657863777161880,4053725690921357979,525612734583453,101210296990,2139419128709628192471013135010,3733769825604958437173826884259,3367337156567550485514051785381,2828601454055199399,2079929089491877701312470160042,3060342529211794655077980967595,393664624464556,3367337155829644656380692009645,372358007887384040822149807,411048357058066173695496881,3477168178373071538,3477168178370843315,4630195248981480116,1916638458125018507984374061391177277510328,115170382522,3723869932510838033847187837628,84567298749,3060335275214119078536250462910,116241896127,4053699299419361984,110873252545,305885389230775280165589699,309521760131528172884660933,2386991418316611182935186608842,30505942512520507894589773817058000,547622561387217,305894982708713084797326037,85078462236202976420017857306657690326,30505942512520507606339600282030807,388074043542374220093330142,2525703575124884535462131929823,102285087456,3377255188124370147898277368545,85080734143383198393100473984323556069,309521021829358072054551272,116241765097,3377206820907361338047855203051,4269795122701570797,393664624661230,696978714916476474264982386933970236347123,327668424643317,2337496786336146917072230191866,3377255187534002279944459916027,111409926908,91545703165,80425352865410924354663676568450765569,309522350427347328490181378,305885979526554850129711875,24989127021736596126433122361938693,2535602258555117275268959965958,3763488851832684163550658040584,3723874771756413820453822173964,3783299521305176830838654833421,2228519375481486008107172139796,309522350427347330101252887,658851137543780115003681457103326474277669,2466271568036058535243105211177,116242682666,301054408678979835053249324,113020539693,19797543371422103634332423969346366,20528274693979708235415436524557120,3763492480381246611295070229313,15659604967093457588579049094681411,301058836167914263832040260,301051014117890070554481477,301051013685478532941747015,77050188618,20284875799048671740443613452079961,308313424553731295431005019,165506411576917374084186690055894602591,2505891698054791874441326793568,115168154465,3188933404172620642,3763492480381408725489834431333,2535602259293131225977212670822,2466273990020489103136084235111,4238861454876626951274250376040,3733733552221550857218802979689,696978715159736631650144885105955707687786,2188929472002876404135522210669,114094936942,658849143133859179823835915022408790709106,3050430546416612128104173409140,28558890615315806443604149726614389,15254194488525728526929091183088503,18256347678913287934654244387066746,37783417958417406104444,301054408534926234663261055,20771544739177414800245473228100482,2505862676308218940559023149956,4630248034129548165,3855518929074492296,3367302095947641991225313727370,3242734684593886093,15659842680596105442085650321675156,18256308055159443653868521228506007,3723878398533872664338930373528,22717170371062338806881139238245273,3260977809439724442,455778612383807453159625627,309521760131561166825886621,2505891698054629703074910245794,2060181287704392399250813883301,25962752021863695295038106232689574,3763492480381354750471275680679,305894982168248144163705768,229723652836803212342006697,111947453354,86177649579,696981374102783336584288512231770889917357,2060143812922481758209747194798,4630261234711532463,3405119383649784752,14686049306118177408229581032952754,3050435380791725033106872865715,85080409288097755299539031581388313526,3387150241382492785279350117303,551988664079289,3387186512698874105117072888762,305886717450398385488663484,3405132584231769021,34399838300349620723728113476441025,4630248025539613634,301054408372735060392055747,3367340786149004507199608329156,2047364698541441415170712255066095569474501,205376111140952779020607747143664014283,2466237714718043650172706362317,35274390528624593081294,85080409565408419409273415886410093519,3723878398533872664343494792144,3723869935315049426208776000466,111411499987,3773395996563116707419159270356,16815404409903687393688016553646282997443990491,10385792148216774912810595511833566,3405119387944752095,3367343204000643734258934485985,2466237714718043645774659851234,33945288105427861017572,1938453072505084509250413354152988680786918,3783299521305050677263940031463,461828554846755164491027432,305894982708768070848746473,3060342538067312797524101567466,3763492480380868238557358756845,227301668694507496554763246,252578308395567444243251493329087108080,459410703171492704633394161,253902021276796855387788274,3367337155829698736959615800307,1851340786573205404646491160347910930568180,25962742186043669686324902279255029,2228553227175755047148752344055,1747770664211683744557226639642155259925503]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 448314097983938092514067659814896362504028365998513373785140181728560840000323764169168153467094375909443999373424562093016162866128012742960016069854910957252223660171061169322636044631669711830873732368398872408558972564621816783610435651212335626624296828647966465089371181976712457562876026440548053239579094056852388334475350817504531800945700578656226155844162455844363016056761285496271013087807659712589079207008291420304265393743130247607747034053955649598820441774004399356272935739628458306395422743956530925765031740355967269759741349036107230440975809400226167379798207579485366613005469016031716233495642794463184030123613781652039652552982222625140266632673428433775221952609336893623033983477780805949680997662030466434159308223113171955914142386973944324009252573012349550242672984957913312436684056397932278811506644338750118076531559574001527769821677192606849580162333379704078630411965637222608275885694485412682541706788359420736548123486990410106057505660316992287563113193570260579656099865001665609490552709439323187752901915510992924933331730416447304061940758572145015442989832368489298883047946194876631098370000849799481348386837890997434108436552055129912292941765909103752382378450218136370434958493280978089307972767145263937210723609298226815530098550604037002449842825133010501796761838699276493919684279439794868949867219659101875993990798877563084915461822487208523067754435776548603418396190675767093911988355667252579909728156397263351032616323499077850922371418263390658447040804852952988630427696065558756901783963750202411311785474871357933220529024173189771792074223593782663642850051777860817286551313403275353347855801216406209447078794627360765733672784994509311543276437690160794990787379954237621747191865425367058021395419860038503261735021643976556892692468448581791716436180910914746952918471673530753961118020850379461046617732105481575829211384642468384867355097353502699438640013058383049433578030661825084882130437730099000345982621466447585316324321987015179256315850201894386710263187438568516212665976433263740374101550595166307177910738443219819433668215155149712716914530778436760790949009493569164614927079947352950361799909030112935715296065769943340107140079641632465373835277644185961859222376180934665181148136258722023162836451830500726175524846972163733644957812391443476986748844692406909733555344620680283031337318104433247759040892611810182944388949748591773745278719660969587870879194275051374843437706282972385199327399277155941866862022629695885582026978008432820837818095149960476410642363565891575417051659725564054399231637785941163286802772843453632151545001322394743176047849695300737613417125150472895170634812484401543883285589579133217454681324173676941175771075540060536440441743387793138472942358302105196180704046082778709506689688948352804893816401290460851440323915701258076853538340828723900443619595834203786989121926885554876666391004274018725350016078199859400097590712653520885479761926853232293347406280268651449915414881547044136480051533631680340477571410132767707567371329137124071837168588230857721769736927330084092603863655255784671249038707380133727808713381033707538557454357143554648950572547057236296697538771327535414848880581114695362145940245584427411741390518710017987057015638339091241687045819087297175405539855459968685145926802292759484291182919630447029238376249243296127253905593389254562482834091374388038037134853320488366925296943556166884864037831845245458407666093816720844318715707960693493687090535748730417538318555636380016177189604503201711498553839101430006848985995811801379046075268435594745317220452986596248399585502415663236051509025713669952618409019903236272769487658045864880248702)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [213350911158652800849216742856032130048,110337102849,92083491842,631625224633317973171051116414000811086852,115706926085,4630248007016649734,3109856503562993133419739550727,3377240671420984715371491234825,4485992089236018186,2466271568036058467073384289292,301058098586432271553434638,165507141783267514213567019254441710611,165506411458017094789034281427580097558,29517763210385475900439,36749247195020614603802,301050276302176912354677788,80427705743798627776626941007800308765,696981373615767782922593417160451519026207,4630230441943569440,15745023091536398202709564798879574753651921960,2525669720921750189614031705129,3733767407458171298338079642666,1377625204962054981138424988636404317819955,17850659854619059009275737274324020,3981527350535787573,146892432085930503468685570847589274688,94768239681,696962762638974782829834699979537490383939,5709649634588562268607797672161985380414723144,168167706273830821572112055185643934799,541818489569212424795082836066104000171110267589760094,508976661703661302822212704,85080734143377154207030551772196115555,277818063068330149456789276096889230438,305894244658814945802490984,3733767402735228284338795320426,4228943418449380394298445010028,5174273838200919420804549104320636114019161197,241813648884704646470440047,2069121502376488532259658396730630276256880,2900654636356605042,23762162853617411593332,696978714916545807370400921198742957757559,3723878398533908695342758237304,308313424697861878548534393,2535607095586705494855033197691,309521317409670403855225980,2069142770024421090913625362110526580724861,275160580959274943605189786606227821695,277154422952952317414545497196648338560,27585275527173273435013798521607297,85080734133502650473727616095751115908,27666474501114692461457323891496076,3369037809536078989,2179001774795568617424693630094,9817686608908242480069699531576467,20528274693987530789730627412202647,20528235079903912113953252200715419,309518217924320462598313117,85080409446555291025315261403993478303,3050430545678742395942117086370,37783490024808610927780,4053593749522486437,4053593714894312614,1742395269847870307938294691155754139784362,2535607091159018465829089350830,4486128434318415024,3763492480381300687475947508914,30830500685096632955806379701867700,208709485307637860243042913880676046007,4209126706414113260082641114297,9318321265368873911149021615724841558600435135439221462212,1393964077190173596047091837218573157536967,291385068013400438760281288,199393368086580535796344335724540630219,3119722547176363657377157420238,10304702164991478401066422056654033,93179248945156726300742228522584878462962525410528,3367337155829698741366789117153,37635573774458804376803,93179248923375994982606774208737742302361298998515,162184477164676966329528653120705008885,7700179592930818284975712998420560121403154125110058292472,1393966072005891313583303992896390014178557,251480184870609704674923774,37635663831053085709567,20771713134087215055784415351215362,27747505066844585657975377033467139,302259497341747723753035012,305893801954709855540516103,3050424500902124420003460683016,25962603507745050052967617268815115,51428270743479997838819843187676236007865879743506146632537367,3179184777706134175467579643160,35274444571820121527577,82955769114,58490900147502390790198005455852803356,3367345621852282965716307154205,170161873984538946456008863840242537759,3723878398533818651938318456096,3723869934872273547238477403425,696975387951878086046353748768245974439202,8609127665863885164719243376446236039901222184,102822352169,696982703330798934589699265315005591983403,128159419940173977735009580,3367308141019678125708655858989,114096772398,5174360963117194696409208404110017364249679152,28558890615315806443604134693999921,225993748123297664182642430146966590772,4269801720039970102,4558164054496515383,20771653705711036570010122649638203,23041728506159402222755218484401468,23041728497696921485452814261458237,302259497341730100159812926,561168482194639171564014613900504782129155650406860550497356092749,500954137036009880975372828121846432437590,22717170354137377332263135310550359,186110175648617515027247293419416589659,22717170371062338806881139238245724,301058983327531287866414430,696978715322035523773821349377396588549477,115706860902,3050424506805154581182138684775,27747594198527414205355169770411368,3152895787706750314,1203339478387165780421049212428347832604021,302259497341747719458067830,58441194949686898070903,3603101826064487812,28272963879487196024493618937897619321705798685571723710597922805347128728,5040556489931438519799631004124939291076367771,5709682301696273456530777796160423771595478441,230707494403581055309907016794616800055670833175944163093158336290363020023239,2535609513438380744113234318793,35274372424054317782474,35274372443847674566091,1897366487975913969163596370081114201299187016543363911387091367458495557599368656,4035421002550384081,20771653705708675008455315686430168,127330109592311695287570009162118416160129292399898213742315470483208169451847542544930286,69179815088315911662543575623629078127199168964169265340028812944761663891071781497163841838007326207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 294957172221938420343108979741251925317812846545262053628345264848464327867307954015624961715077567096280928974835461600816277473274191382773890945145300662481050129448598496963285194514660122062006659667391630831835619545709356255296358367716433253177428171804944133937286037368754656492510787979779901370244872100844118699574616996362263793632881852807444898874949438825099409404900948976824858879732823005219608418931098512107439342733734872576690800903963996533436578843408700478221773768078348367132380519152703341933016213852569069438632500975398748584813669525484536851256476991529205400055156283747168109968204586540819581049276906081373414488075044790166640143144058848127015665961775190586116454226840378684302560126270996848679186525598291548599328229769919809473569886453891147322649644302999714030122742737602018625798925316820165741417048539128835698519830798326119359877764791999611741426533087629192495653999500118741782307399539906443817217331987029304084577960516244827295353050150205977575468309708479291853130352130531821113520461541807300517717133506900223498940861735506823216842210829488453340525742485023232600869312935022042798563722081296049100508584724756021388259196620044440023385467255738725662021404325962410981823377362166239384204297249618057575093692725639263370592021097002783048024794987314699885824629689146492911877775938224793795185521163990633873700665330642097076740146893202005898868682793351895986205340446364990739937047661094876716167137082731107150367534078099367347358983774089755875760750338060274864855157318859878795712969602968129852480609832967158262163989010338164325670136112619125585143813556590627900656480010604231738740497455488802405065565804251680932725569861322098142865212908778336389998785888854846796700279905020569159482911687091788515413552696017380720494477319257849923338048516873101212769239640108399184900615174596355839592871475526558576901195891201972107647254089521188407320484641822876829955544414087880320740431269789977525156794352604282324939591249625116100951709158041308282186274000237457550335555259166035413063558572217215352781496138841649081969307878558292276048660700439951246729847031064842285685114306402572643660905467323895258896408370228463937070106048365436571457773741135978770064684956912948137634869455171121887745507756808153149253075653157901151051742192677555998790487425528984702742322803006847485299545459557895741261914157919079370122045719895545600499154030161511735400761804015574684341603454148339590930968703020735926509839554289281500514876021219135766075388254566869718895340168799443929231331293217127973448661104111627079602456308869858472972724339821759397543909450009356338272465885968609490523424334316066047973178421077899778635487628149234717367976577479375750310082918959594173097269446427520558984321713187456969326817262117647297620316387375220328177677919064641435881804291667929954941793891834318244665522815109253079091435206156957681272107130421513193848943709688366300286382046243888377449671507900465574863604666243848473761208487416947654983178245081444044640890662429509026585580510223728700066222560802008599632479844608177460369611928101613032301980402000127977914512404528852576313226436002098977476)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [82218789905788782762706350968488053650607573997106,50825227534305771092998076565801266065838239723945043335714356,11285489356786677635454836325847157588269602361,4100168644276659283843026130491,5397422866262004092265109251983708565042501182,696973397598874832533676277728827463964224,85080409446566175637804836508893451841,4594223630059443779,4269832506096916036,4288379048182891878979671692869,3496097423040248503044232189510,28559821553482445796168394725135944,27747218134252147840586,3387150244924393752633693902412,265991427100954327112652366,308311653612226236653704783,3723877190198438995841274091088,261155133526670056931202641,2139353838155034741221621405267,3733781919438559667073520113236,85080409416835059856608916077070030421,29856974738307892383735692444309078,3109852876785534289533020739159,3477168185889265240,2179007819424666690570567652953,82218076064157726863610773826065719025020347127401,3050428136091370625695794992746,502932032605588156948682347,10385792148212051807656014795904621,85080409446555289696609179166680159854,696981374021653717518251031100181190547066,2535609509748563508813944886907,85080734133502651802055275002784913021,85080409327713050205361769213288126080,20771415989786255937234159414187655,6253339164564211523470308352444917083373526588303827015372,3733781910583041524623105070797,62074235298668063604331726877470099095511453312637556250089182,2525703573353618755830309885663,419654487050208731008144762465168014896875533010680853008300873530,2535609513880561791650951239486,2535609513438380735317409568590,631625222767078766673821750665190008559442,419654487638749878251977839709850721273143677412345669036307978237,4341964877123033086,2535592586705838553249530255359]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 161783263707196488988676914971086004599469559451039444418439164496869475397863213843129779312180133472050487814984552842127046158472144004132655261031705906571156576119919880840337757869372138203792742434682093392012731012840251680853776793123544442615229570697692213263183456901560803693335332808831604675190128498174204834420746889416692674252207727593685477602471933248279402437230627784492937963815093402733916841530580320523946839414384587894462469328476653255842085702797526117238998882061020238670294183746599466972714658315210554207902494321757402293598435824483112707372077096448933659689636077559222900836067233439789811159959367865466177611287531081770557259435384333397733099903749461573957145010559820102010508832320904759612394951420842211823814156921045259264867433064383346333653777905026280186517689592575095639648734620231545273555331849397750033182598789540824148223427158684950971567219976493570783311099130254409080365027262836123053746477474980130330155207445026592664941928289937287213161070370817336611850747031423946064945963590935508603046903688025638150841591834079750079974411872151523677936076311506802796597398734051461439818979030468032674165851655752857630116813656036405643588803805055748166262559029260106361086210152629931081130027498942230374832379567749945511792020546324701471749440226064141906452081858034777996240438121369454668658322868919141979835540299007886876378275852340833030380883285152051546794591721635904008623026653643733513806302363474337109828243210865151680669710710377880986676005403734904404799993917268639072120943036753045961634190967387175489863916077046936509812846776785749112688657906202214711323788655982721478812682099333029715862320655455702592449542684840795541742317059576058332004029463437030631107777112113110452524330372667179198312676705323804019094870970142428017064070290389095473693227479918629256904977532592638366105628886939733778687012571379855259251123789035495722233957003685816487213990773972681436824077286198287304305669338802417280025212372879861922648577867801801839847910963401839437016963478216066602663675911461882022056160318987750318801646281899406426733672668434087986357748851001592046974082520031750607695270541960327425391147822528303072088122571027347734879010165993270351535812330349116567612684813596023486775803986275436039919423243215191717802818427689554217258629445333942806494208687067447108945231285727998423971854441472768229175638707559988997504820598540561706200921002152553204466668113535756294328230183243529690259839258948255484403538787121355822357019161400061079324927492708756731527916350767805985752178307125243368098786685010410686467202256186341310568398232318002928592856686788077457409080131221886010088533080533771382023352382921699368569382159753094799778137225967433157165558962688602786914300784647757673566728896363701737578143042642232628384931467483274255287626)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20690563683795981453724519863490725,169497097697633707674127224990917892265,10036386238300503480278954014842997435781781811,80425352617804778330648790246408100148,15209739850620408682285936955627833637412149670,308313424697795897379821992,5397281291516832871669747691206351211077638571,80425758533430588870506290833515157938,6253339164198836114071116111283878273049544937479447845369,20690563677750319049715484291537406,957903259182513882799420320937051713107186094904973823]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 241510860646856192420718690311705589094182911469433545638404800891655435502997753350844742649382935832430287019990733951066019183299141736862673910004420397617775659728475841966193620216136322605936583975226837887678159431337318384012152188254651426510285737457503103714970851371599486183007645792950608853205410693970972391475668015012471383263171508875466019644475018589264128248032841242631717357639258444800978026997682772228510675257338289170033972843049705111470680975638932454690089687634468989467931914503100178599383911376038267439732229647679987722949508510452426175998908324842551186406835480105096853896250467875700398987708734927630963532719326065487016141420933143146751149073395711713206207504763337213461927024773976925742345998071107046794685429385087233728189659438905860423638539527305433295808837122270132507126203929033830558499763363384531327560526340168178404531432925818530590573764100333566179613043588323154921208898700075961983621530719452398839625403302844889417350921293560606886630587942951808280721614841536898045907623663330725710945140512971235519444122562766609031489379342569827124400795129351707701254974271319866992656621818952634697539212995194186369470130702774131461883867186723414241698751636420984533929819640242940458684541096732696228246111816181373588650568330095335104510471822847348808900757279787322712027418692128642051176591039717727343292207209131661183743030534998953971227360225463082435813128955781342429479144367188780243919415821947375473385446669333978288770764486561678893270915977861018090224159851767454821277931923070939278226451588919996575700411847023244052997725763142945516900216413946545065842271903322926858420941083325464716604635863705587917801144727447300146405782417671808352798750482354100170597736342865906188011968533285673954971975179229493902172507397613123235724914364246263011856529322958473683676755000797116141939814746921165156806838734045177334331957370005084966539271768541654699332438138007512269497056236612745263430067004625843393601987599549525983169444272870601243718204510485535309488323852429618011145956679117506156743159000245300322084226241389824685428575682536691378083332731144010940150754805030148572925743135351758865355030733883154808291024746192883679099257040150203596288492872494976383723309911701693486958817761888783818410276802720396213294301438208979971405995024139698418030049127025180180087547348031892753118352193128195856927059671077232158711261874435127740599751305099791750046399386510380824843091261557998346895270627556483180246988354104393114653989118167261466620252231836972108014789674566287772851060235108149726010646597480016311703875533334648019060365422420654611554390686915820514257158655484401047628608120075408051019906423031442586288484613378638)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3525801946881099906468214348315,24340010744287881665600222415854123,6253339157256301297211545698160503947056371158953076005854,2535607095586705459666366143456,5709649635920062280537047598425715604206918626,20771713134086034446171294494170084,3377255186353266526451082468326,19473341764272217500552294321593319,1393966071762393449945506189550689575050216,2535609513881156660471224081388,6277775276464138770256775427063502656328342266783483206647,6277865081356184615150060018554672551195300196407984495615]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 422048618316583813085499223792391437601945036493637311913218114399950989663310646953864262461872824840406731127073397942492575050136980533002186793329643577478104707395754255458934618508772609456577380735102338865803403407820477987162291915608612661639516491219802936048356273507171709756629521052546384928393009616110709022708853225380948963012623895919992932598866419700371441263620830690232717256934371562478138079895046909637150655044134920267505263712216417242617400549507050598761715651604137821516550305714767042678559752731017521197068016359695315114460951154247063605880910404750343807448268982340265081918220228213048808607424993160935753031484752851647956219079631137759302062940167804544962504458695233643103399099038051667642275915305159200604105466099041692449682558370374924222233311005239664542082697195657144216635896503010930587565248994689837692761241804497393230236314066690928017876928556381582184125579202310846694171284848968010279708321111200822242692007352637936841694195066343097379556017825051382890969754900048900726585774641292425320340763917131133805837487883078087406860175774373052599715868865074354875434551301214459247580781121413508055577302177414923925832386665130458757746661042866517724439087971277772423743365305422151938202318243165458018559078105615582217895417848009619059686809638594785802989504376075885567030862984446941838144005476163354536951934894573495946487309989030396319641433500525684620686393980509389109290466649764888746175138378580551776964315412677843396716649578153507282554282453964117688984301013541206891960371792262411208078293736573651096907053156812734963763235725618685626479590862679532750134890634907452817510985068798203060201685588229388198648180010235860501309638408298916811097805237970697897449144590416003957516376901286193390503197832751247690013030005409624369762384214381462232311563280226176725036840330987339743137860032048835348300364161571643622432072615070400490628426459389799258247442126910782595073310702977000388045733035892626750184962077558374978502848668312585880149630990966186317649862191942132720348414014276188494632414316617720134051287981881589778688927210283733656538000894461879923051920138681968675316974501126984022263816327080472168930410637653542458380000447006217024229152605803985934562550641222127110682041127405201964229320134513962877404431278872854302917113004058865841473981904566874858218192064503621284160413788197444544868577136864270404454483317116685526488123367502314966436845592193926131580728051243619116735457215565058924000539378627883937104010286719033193930800500036019336716967242851357063881533722737071605608354277459719442676134746252722844720228370004223310392276757215011542266925028361770094668956415943609078911904764404454284)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [51227354376243622813681541666438750176221405818144459286453432,631625224633337783838457141342288332070074,3603145814046973296,3723878398533872664346716020081,5983425371983990952780851251877195226846735028251647614323,309520579431803472500268405,3437809557915138201072157163360357567859267941624146354012797450460630,169497097677846010301360746454853230057,419654487442533575779894402122999492245946598320686436081508097526,82360111496876625205732463766186684057437997915730315534212607]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2739185154726885595457786953870492086209422307494121055137463033730495477284048213521301521183010769802488932041548967672348031661163337156016936713426552278443040665585746208675947263818716672219294602477691161782812497925541012376867523364483769678663028277139034382692329177059896258301775386156480547900498810545844922689312084429021441411413523660533575864141536039901658942835844999681806596836360588144742691886452748327150060982960672615547823851107357641804646515550691066911277303688041699754879986463728820581030453872659825852953540082540056491622980681511810561973657393044056577303432225359770984933014473490793662422385669338482944663047036368811049597103385316043176484645962578558508336150716999846955228881540308831360805428403031460965087753608617364858774454395036299528120949537042328023987985002042169380020409740314005834591458761934568239267370156710476536928938637162008108517333807740381515673988332367059797000123844977470043684090055636302935326018011833530822329919767504053439303949588630179304403295727254803833912645879237242142477435785595737722839873560207241942304694942664101024163489389987218284868028785681890432830252734846294401989178994734393238044522134890878358007710037927854152665789601389080527742297053114978597168217050987845142327843485826420060677486246418968269987765121779759038669530547932243405667827882341269754536922408296550906221532890309889270641641281933377660171971096874669996313956106007162953221218637861051219969534910511253642652727285030166376402892882361472991744847436374587922870400612232277225055704221230505311682610312123065332149464286808333294982673214860278286529549826465377713609596676084827088864844578694485181980772710902298593876358246939357778073996053914928930621354436796499532459033766385736128984867470408531745167622186738494618345654203968233540113069887807990061461979889306188808083794655814850293111115989528193355946759286833597506214926963916386667248303449292613250126755868404731331764289871035505275718285539900363304072264199653001460588935891325996990367898654222470671747798294611980668991620892921010496377372208765197560947977968070548406490031315086735653491008959451513083829266730252515050805620696703081838391288605430351531771924128416414258065130861094259153376530710813193119730626813370850405835048365384015622675850506759321103432007552080081135246895104998197120406280253592776364627946419559513715256693959522654411137988182589045260502785280871693797773530581215931496699936221274149646779772663929319969641095869660145466052141429580301717774552078050402055793941279547281198550748219375715896783757319181528722847843266097694675739968849894416547835342413572665843196024408466722101078306523142401466223919128867195283956848484910413805586808141525249689901)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [143573987109859426783292477270082625204,3437809557915137940665083490202733032438119268088784926161379315031929,3260969004756770682,295005056854177621121867650,28162535898440812069856794196179258416649556365762626402162822024966315933,37635663806857926156191,37635807867068273139616,20690563658399831297598829084123062,6277865081356184566142751337950961747344009166211897368512,20771713134083672740395741779075011,3437809557915138081345943033212790508613267790177212323134868954423265,1889955791503582262657533854236587790550647669923270226378319274642401855558262783]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4829363423436464181500609658403501157370143543682991941102511901805740560066206592810472400250108310688661762468431784871069113056752924998380341781524113586419055502580994942087124635037894001109395145944051060449327665978735670668310987004832480555378718718755123360597745328895584594253556388204409615748184786031310670540384906246102415773778656074772443165190239368023496207552311444386158379797575065533330345098245650677058569480748689021403099075637771728157665194015891486335640270556297687173473685699103576520421533635418474194795725413036931469819072235989076567184639920780311975855720577039604196908043625042754994812445312680612284487892411260484435980751970832110942738124622546641943690454679018732347286692102290526880188462075350583431684972286948235466382782598646319263867788217941604380138405327553335052420927859997608285529134003224061315286107054492889303605193780858548993448099634783301155669438553385410299432467122579522639335266819278047678524741390793591704936844491398727870891565416251844482422998250270594764367625112299548993252751048374956248018937590794247954432079274385747685704002297051665421127989740294766094137541865790981441581628336464727963137126793896018329429109443917261344881745359615251647964894530358245009208055314534106425635583130223727869047440626096718739066339963513008660152215012409384509128082479208361020895773717206189670341234716546535195686410993420434774747159322619502619539088845209468435019316761909214708399721334859029298068679925460128128539505721640043352226908637740588151675355939943341878433190179084371227510727549253144469411440120123358406067842403450513696002143109103103650602598881379833761526310666909128824562814119746829616463180392317762301668023154677361282225243946595953950564291845534849342782070742607341604792368490292507465628016505346654193958960078639777736252413872093725811249230894247127926832666984537929121834637692584782521881522610308325648842021498691786013426397382874061870360114877311710189144827808109348633688325544290649205001000289062061624147820201786104569273041179825912482087137723166819104416936299864730536708014146458943562674065838449692508500579944770553471939798266079390879749416408176730839454694093454062500386008604033607610401530282832459724578503065676654441320638238130084719014116334123846412667894333893660020654814426451532414342782444055364963739037700153830684860345504679467319620094578127745286007622032677047357298735761644165237070272733857158443497939834228004072452295803893068043136617749396912626009387645745827813014863666337309057520905727029768142094504711049062646171125868263747362088738345574637800419347755573568106729499074589224705654701066938672714938831300591206571575516280201168948204)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1393966071762452872272037522319671197081608,20771713134083672740419935598288906,1393966071762383533127007692584784856621070,419654487050187736897593199487638309485138525610624991044372144200,36011359356102146695249,2228553225847157128276899799122,45200429350174212777564786311614909613507059079510468387053701,85080409565404791598616691709624230072,25962752021863695313028309848727737,2535592584787088904004961870010,10142403239017879329867730445279421,3733781910583041524623104549076,275160580959274943604685319674408870110,10385792183276952099447111194190053,231612340889211071657205602201924172893950298129053262447188174731318782992699,20771713129248412454085742837113149,6179683552318950485295546797474670566534580480058157310314,2525686645587860659281306329453,2525686645587860679074663113070,15543241085455704942577025762887802075444403903848596300461564289072360582202246963633,70000534719847377087664704658916550594369757815491191002696586608323447960943501796945215830263734720,631625224389730959715061641844788397154753,93181925579098140731069085222061614727391859253703,2466273990020489103136080011720,3377386961038708142478320345548,38483200973347375219317397757956714740722714642607125627143610173051578557676014064977959152362828730495630713309,573444380925689083505304419865663394204397924955921523867333283054236238442517436255935493243711244083710,308311358410295443220341247]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 360329368462619826759570690408715714788803282574041278376135394297397685635196521831652720316302017402725730328563664648776442932321895318893727734852610914956428583627172417994041637595950131709668841933403220119363907145283481928481240547072604731825396628001334643352857150517849642857839744897897617100114026522309021936970246052794938352063174939801165148023167083731816274774570818010560752504375770991813027890999417588427028773609656071119616951254601468597828454871262220729714333184276417775088373197055838826525576772969205366671950087622050135402570382803782171062632253276702595125597439531355543210293044407153279575256307943575309354332738740838198175040366007106972637170408473755430185569971596325059801796485891223420807138444426092345751265668982660444265605729571163036201627237607068899272485976043089082349480059539561926531532395575956137823747021583227953834623227654567558563856709684185466889459288263612399347099778884014174272671496037788075378441727962696344547139541265105027414073734261449052211070671683472061646594426270597696153828615082381714523772363189063602395451878776415406697897975762882978334226056984263462643680692623369315815598751390138774630978812830351229235190500947451980173179311490576803984851183004627973286688876185748837114138989174016781864701508166368753680193562300761543028558903549156700081779751611932546029421157564269599206138599280065356121821465809567819021527345050221017657546015625816193948666660155380870108145741616051667148491037770790261185527581312092653324346812146699342385842014193222881738371369014735040047141487979679697833578699293518358746152427676812722502027981503346779262877568352196733921861909450414467290948153087776101591740608686113595572388907497553096030816427883396279813346926216485700220466618521262108060341831710853586326189839543495508661152852103640629725666738110317641121131997097436008677453784014973415167082755207030041155022315778382239724297210374780746101973209518792337468395056391845076540828131888684199704745638666788231096851898470691368902851752947745140832590035343749995511199648113619743826566991355656783639863073365578434267940493096819265096057661375302867707785481579217921421069900914273154743814821906592677180349884749150221821592018525776018369269211196293790635556617106647328806435760164645725609212208929364457339195565306627672087914556535520933560371821747163528408546880609290790043435637055839911192225498884705721426972681584368494626887499332125299181923176523942964341329745436884257222188618846912115801662809524412152299656365848600262076752995090943939513820848652311722150565697733557649858570730077101351055650236596217784145818778210420206437467877046937398535581031994895955018253528456471883979640569399360612267192542061015242308394706080086449023488291596811529463196717145092947845)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [27585225991437814779633172836819456,27585225991437814761618774327337473,170161873994446093104884662605880500742,631625224633337783838457141342288332235325,696981374102783336584288512229571866665536,10151792288128241692079687796299741449536945937026879627856,77102688543968298745146610844988744277,1897368296564417107248172090136399236782486521840521903950629709340192747987018471,35569538438201992585960,797419128750067044649264125334756735178911422148162765602170151157063786523981810800124677028318139261719,37635880019229707379481,849427873996278895956614790465977597109019,15543241091790183007558659706419693108209302947917918870602664438497341360262338454409,3333000207026234252,8544987143942656559218156064482910030059786899152198334079422864828251044625091789022987185955765,295011697790203145453446072,20771713126829232270789476226212802,127330230972053134779163068323325649305255410192366035283606463128214004080556891141448682,4974320809783881733058811963906167797026770435572813201193047088112634,127330231009123790780452286061468662438793894938711653412976562405191269585802720864576511]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7874513677415942643829451027637629607638336968684968507353624083193678666450472946589805590756190185652267980220461905485583162122735969843292840193903567897165954736786182445894511246271664051217922724490819180637982604343898493880992832615219410567160520989267390549712068542058297704386897613544487822435198083665760521542119398963688441669138998819072737760434971418997527866330403732722821564959518730062268803498049346291257215856485398165953383968583262363458592732317889225336757864602526138063271383732363711348442077759640450857131276183428479833293789298943385883511912008111249953933470079428823331490379964732261198386200832128037222978129611195316363753849927328127376827287056456305746646266167313990873172305116359695398496551207808100449191281768145780260440033742085463318426853723601090423992331168813371739518450454806008149684952116751608241185642921127407935562044229879476973897794846016782198108617060311165326612147503758855863184301901564986028678619537795494347222564810034419847734449470467371775637781752780577308637913168200175836391420128207125625851516530660124163120060900473508597367597160849427949742787697729346177886634507664611448521779229161943074777925040929329349956538965447208039306191565378351806928244816180492273074951437680704310134222070743322914527030767122633170884534584567508104299688883806318254767659384093966844221817967896032555772898171878123374344335942215912750351826065348590887610056286351983081442877457635250458918563664402458356691309931044739980728331580189067064969646722205584881240327930613764981428665574725129781582165458834874970323919658215261395743875411546843170816989841068919488288385911194254065997520786638333382663487145995291359600251183733129118637257160240439130667791328822668179703983283027829028229591887895597527205703078384402292786873638702141648652078665568231385251003032417913121859602326415601437337153813763103463770540085144156373168250750183955666340665405426342976842170202705272024197761823132779581836914020819755822818111861268534961921311797453536653269366657457215087524314808525752754106182390165618030145973970163112700249170498609050746695357776570592031788010680208576217809491675835774082093462977350995674437638095688046021015509824018689714361078426679468845816645060080530318657438573204683244727091753691590865768431316278241839936112286301511458407804459188194327542739068096212090146708220750591350853978865537109514789798264020550249194393638326705110766506587236924161213033782117438572109252377481266601146592027534689372793415829957805034105869863374252052788410496396199319922379870423590965518000167965847443424594017806053768491960741404373195916352175358890385790858649241173120405983285200606211217504674121819754291367497296814103748047505218320480170171478873477994692427385478)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3763492480381300689676313404432,4100212171066924124448875193361,1897368296564417099017636294697383419240999430130629699157221250558950694677783616,230704401976187670493632993072028087246223576876998645438750056788640600826948,4594197233455866949,15482310336430034557444394754400075156930971620206022772958808527199692129304106378320,1897368296564417108893676647457605278937455704397872408933365574973772611335627897,1039000258773344127255623121269112014291734781079376524790436135919759283094501702962245674136,127330230831245430696173269927569139979764208112590048131694902314078762076209069187802272,309522645683371894986712226,347240370191310103189750564331380771676998660984022224,162181069709958823165982806009686140120,2416724947079145512409830958306,1524614555018073516660421154983380152689894,84369642360467171517422278235083732143950259862784110381311223,1419779518984938684471880916636012675450656946932094335206931309595676220420511635278386376537461501880236123113005315583713355113983]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 586598566521207378301224707361980932617216237069514540534988321504696652938257531770475989675958206647863101910396204300225704180553494835407955244449422883343851560802675958280319259235315069241436043058580859247638283339791018954342713826125870308074739575817660992983617102765387486122697986414297319278949029608841518074405782307274976806788440808993470705443668488092137312648787881112399446826003658357754711826958455463706683607382461945823992473639198723583325372669836639052086704027589772683114605333633989132763294746995890838006245915493905606483906557499355655337143692001648763503010342089343977734849630920864613128791418812411165274016636419782745117212210923805694690863481602421830033945186114296728067068843165599903817156232151909292732850991715140378396129534860139378414818185638518945864282283881177908698708050953868644264906932185299010613150607389552496586969013481106537752207610409156639368816731934858089302062244596381375765274912893079177925998398807595598810111566023230125829846658256139679132482474403126919932250674603024124619293393145309327573793622615195234591904854843941805273246092534545477525819714757479012794504725788800748911008131614808322894086917649362834318974705452719612028505727312903400699218432136497967309558557218824274139533008182971324709015482605618947005782481016782480698177235032925946648128404052837910050442723299225965198109222101378448491466416140501769942371723841206126657915818051288584723874212670954070925138880954847835764902664915443191161361647902799831853653287282710889260017957936187354464078285675489046212539505595069410350531288487564259194618124985604945178065547116680422686118562252803721891551833282748580738551230391675649994443085819819090528526227657404640903021213128366351958852898770214113136831321117669175327999364143098574719085896366062477391268657610222308408515864007536020857939792250741383721168830132159852464129476865105231685411550785098180642607072268842019804112783489267141652956543784862569777868854740391572518628130653477362851489266271477074481842134593161563412523275776111693505828632630977360647076642766442127714251127210710578687774822874116660048375894351156904467662839004540975967242958345410330625193198589887420507221858725181320494171799669019031979275469248962035764053968921730741455209018310498507388922776699552110665627973082660535530506637116909643489000052195586764063486705036841637931800954649600872842953009832523744079115040030335233977509727793302831232638031880817570712069625015088189281095048817766917532234874449461465110407633040279380925579474481354239596798620091466681559856574596579848037534303165077295639885791963388334434659106765005638402982842558237288848307340490809536698984331129374766635257579062656317551617934987531412146442008361532424494130401172787197)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1897368296564417099015826258063129909256954696653659750472441023801711562185647649,2535609512847940792173610346020,309520136169443359844509222,170161873717110042143558576968635262507,170161873717110042143486514976281896501,3333061792829810230,6179740461371674628867425977164086840396477243267358926417,37635699906023689299539,15543241068266822453968725638524628589560698696640839526173907411941872058743130302252,1393966071762264641311226637231107669403458,68333409204993591865947891653189388019452130240345,225978171401102459143261777304692008855,138857820750152151668982881653980938026911038056344,625367266207680546708217277952458157584147869855263380731957487526,6972997375822692597094365686987357443947693733046614633313132008715478494554383194718873153151228215612811202,149553322590653145495484061640981784523,2738454672705365964,3387244546008696476932430702541,173312929583766206642283996991677546139081472752189505992248528028124265707074149051024077042786101826063472239275928176564512767]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1472687690004456896811302990947230447683770461677398810039106680008117007828088408678133925565788620141520957915964501790836456969686914057172143923657009031486456120030730133366277775993246805528238098056702757068446252474368025132645482528570843265476424471508117129915380806687179623122909063171815574562810374892316092415302542728999172865689329419183310500007578419908885595856101327273818969946122828002187790153728535544738445145930166056870865311328230782366780697406967291316446783782219122339600098089726278477001397198590136889180313051680139375069814964279529372555100576010939650412186178756361990074803041785639644075379291303971330954879477535549716621828804930339065936739579696129747352580348177083512712777209781961490779768596071983673132370479992959522343744167074995828331993915187951446320585395755318621825180878115022963792430469491415480430419368921188656599674214380045892185356454634856863520260977494307372680506690735864999484979447774456145266030908284068804431752057271177883302836680276861635498717476488689753210127317980723039428449205149213584549535915447531677899683028647091637170603860087876981142769027958833866686978052585622889600931002563422745993934951088893121072092052768991581479659305748540049920323857031058523385318628505698828936642430272278910840151058914977490860328990493013594612484582733405367372272560850328835603171572414210297562538466628839052606124385067463871209523335804746254362930795466403933943949231658388036612723305578464972344663983981181165116194154786522066052211751514112770253002981744662652515090154698145449427136704210940863768847644781926531014492552607447209202902976357724461647422754242764049081566831483272345102091625996267795879298346821477585220288808522674080771918184769764464759012798463581967412951287931867360720607306347720186994461889900547157618107564157701248965170350286335766943790982841401851291653031780405145984046290751914962706225130393029658583215205978504082500213839775914161673789242374517234518287544879770854527783496536292703184254080130900030246106595921031820749967553242370888309392441116782374098609567153579888458833391034205046071040046914902036211211326206115548288754285220669245924230851118636046294339995118211625133555759951958201126684954344770282734594215253832811131151431886379069520695285772213989267976306212823324134414184347694167070815000002526484535478798578894275538439811480652527431111652867562448934203101092848826711352201945891244016392108814027500605530708377785586216031089111626997821328585180908001989520028553369038773440681484862474491519058058766392558534014151170976876657644946175163213588576840674889113520037973982172193946323109324460474373838402989356320391357767086332253760849818158864872803827404808935992932696872)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1897368294466164850337173773284087002208716791517110037618613274133771171389384821,28162428058654143344524369248359087697223193145990830588166957544652286075,22717160465124173262914251028998269,28883300214535773545686455465158782,275160580959274942571667651546674276483,3367337157157936372267916503206,3525801946881099906468215400617,25962752079892577412450061631662261,127330230979463828048154139457122417803224538506898164129040271359202505969175380411689428,3763488852275532122107911186901,57004139673840704679426335074915880901854851246558,4697656369363664328220153224582487041934032133227538982119975335939854075966174182578603746918309851320953343]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4071151224196527498713795783661129834726119620738160691367960961345580262186438306949648457379586663476593226408563814760698441798040012121522553722083515058468981845427577213049265315121087828140562327694049573054536460929062971880159111321937365589479888612189380066876140799255112355864532362583611347237990704376297998716020315869418553421135470083267841822779137093846902803636890196863404108381154136922437019277160440113991439628589949454010501364621577013611326006906355180447865374771682400867366240194094002038158184197570094612994286583522750469712418389184600420379402686936217844080241991040694763163670376674829409640875508510334314863228480194644108661755801860696388655109966796713345332710254921847923931136546713359529298466952289328609918722672905991339267281969648078300428643282810515402878806379643947146748492604445684074140822320008590350821642822952873070028949923967168080876892588360526584214270739773471491004501745580102045231489703922072578533720294499174299764979441014115035417612983557756562049229959292039859860978614326363074021485748157845496039849015979521484652430332326906430970256231874656970675530192656100136011096627600100250255243683806198658341312647247448768915741228490558522170876591284942713326115781219604484270327400846672633790690522085501593912734994784063495927487910643961432086727963504632430508494837867742174997500820739632173221173069673665643735183062806159254702669012538751005301653092083515639903679849675539498906459233934131507297286994204372805821720133743769270147471358811185793093448493318144565601166343005261147076646583425949713287506150115339696546814231584882721295297312495677335139097000343368933738615779791697967190266572673653700855311189496026188029204669878253374791188139730016302127766241835210223923547144974514468835276191929634159815663976039194935742850686015320831581645359184256362834509609307051516792796790494613416617079841438114082007084948280314003447498927766878365097007772744686391044018546494519983827815345084855360624147656739558602114305734423681865228631948533575936009139058749225982896086282973460021232564429806581646430828954769803764205271343616192101491206840918824375017147773771677757533596254342512956314348120142301614163032116347663430297735904108703069761417527747674048578041907432409643339020891948473347840963007447086279074715338512804122484925008629626209148214288622452770535639794715865681482158797714078591887936037692769953957498120142506820107218718373508564684610353092036175722041782713456675273807330469404906314440352024914825904118793332499685212112311397787056018782738003165441245947316692047246860611775599904021811554715637251306613133714780600209112753730422779586325137825234717114659741879707854533529897806720617571889185246291887307293084541001969109878176005921823525064)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [309521760077484973330573862,1290433822012900027748731151259301368965685,231612340633076763955212917624639124015851194955128668862559387042171374938851,691195078513733810633897800689387654422647931349475066992523029229,1889930461763205734733395237492964079014035685753529351380774158587233608931617564,2416677796463207175065404615504,252568654493521373645191966818897374037,236615970878133726837543396001729260375,696981374021653712680776631060791145671513,696981374021534866810227721660724198386629,1245234846323363366353826460863619618834997039046110165,2179001774795802811204803111897,2254113484646190218856530814700524784462813,1889947649872307781953451465008963493718222469995313644511451135337560558698376186,146230333760533787323935098008758594559]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1259354772044397831250315738952988385361279304014253199880764053245714563892036021900704725242913031892810134775168165217681815242547229014821626691494009640474895970768642639605344903122158846507137612619567171190012636679852940865834074993509638196998037977330743047705081839179295443320225909116435433806214730088641014104553140885569348152809859221364742529517043139895540172660758622115561947437953661051137825716466308667151195834959047371264767229988668334721005148585491535009362155101620103576648867523447325950418631996418550115694391241889095395095662955906907203137193908051749008577636907907466028530500338890901581691323115139503884786584607963773153132745235037113634580030747165186038279669813397008010096725856046412753893570012952515803106748080220119625843496101359154610767411544392677604315932768398709798242265925310874977093351708013179213425008632921976299630324821837982502378569944633704861458099628442700461855389244668510708064531591013209194052324082045712324430748263611174505825540435303851707924655696142582430064290467985588832458686629301906731792417515197361367856235506319860733040565049084830669850518285061351662740150584008392432128162247313438993665382831301051018539066342049580418713085515274415535222742954872051873985724505675612438143884793851705919073740297345671889028436750714099436601302897432134325161682406047010202929339384975101108347021940052465691493517396873461723121298290748106070036701156159896689365095509921891483502675236794914588884284881563771124303539267032317950766186611767043513246566490764070374703655300129119424820765899440260950025134595230696121041312638447672369313929735750361017754279001499334276869166695383850735282313489318218732567733040204284435431822995068274425988154896505867574645496393178090018198459427940587432354962424091492828893054312011497280045144011961689310627012203611992346191113502697360987174695767331516790381533414213575707038939770792896295443558573325090147014783794109594621601701432000224466638144175259944566346803254450808762234419495378669468656125773175627580814515552108176363545130579963205686303345583044359284222379691132364623096589656064224075720609654444008680004807862547944850806324524102425425830994743892493285891899392941336723571661054573713674762235406205087985080399886241899462590847892673728294236292034538172124564447170155501288760199565652107594501907384345798252779481134731358774274455076807102262266883153004781736755860587324419991333821939904662987244321177396549046552419329742492948454857276294908349172096032976876870887196726706203421784408346662413302780862451827185978082675325432140369608443491410403890906090383085558967891654453800119300723426288417601332162271859433178306091295552665958150984543046911763000591911592648255264217733169440)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [123321945666186998746066024,3621195402294602859,327668424518811,2684411477176921245,261151591571659518334741662,265991279761195515935075510,265991279527001735822716087,69726127078284927602297291051488940927116260807734820919126635482419856725335836935661708048238521546,29856974738309073029393002677153010,295010369138117904313527541,696981374021623998492318399273165942959354,1889942222891241732867724774813654291234394768344607426329790029373624419956698493,116242427262,1889942222118124782768843192111437034054490844847817729626370990812431698041646532,2525685437252084528058115993036,4176450177056128163414389276656706063041868392115741687858209497646801620574152954474948471880850883014040724454777171455]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 18819697534663099435334383181501989276861731924917621111070371085171360586311983400957070910074078438873420915096134263105432120220134315525056985709032046142126645331394221798860861757914350166753876091415299314440235055021752560556514137415990681686113549153957328935370197870008202590489961850706933101651938872632328350538164942632429029070614271550190330438265643811883392534238041153449680556260270825597990868066369991820324515978062115533154547170841648724936191868910198494588283163062475605930258385922536265352281410805163375956249142276243501257936745516843917133707005361087871430660645320983709399296789304908312024438455666249468571719370177060262429951676448409777462887032874646171491528291810158357157604443123845828505257244859924182070450777093628751092179364548544408952292633906858222480054357886440290108416922612943038538875287102847706061156903775868987656702600340782600841757012297216090903333937585232431489278485319199927102770105238393822997812683481016268750976363600913161912586620308690485653647508730104104992757836717760187123643424871553152341198235524126597568044192935782683301831940597217359002283893217018389817293937224604964547288452857864121577054099241968168420194804489471461443128384292257220915004969321097246881530532397594990213186833828240970831987358406107744063856674316827284847974094984163031951920285212251214767365218988137592441912519540492022950452971016847531105304309451269649372800689281744306765308109734932341941232315128143095486045589429541256946061113869587911346123917048778743131249295934901427514128420375649211273993789169568486497452431115376875169892969772477034309374626357042939564089333629461465477778600064094018284987657276453076654528497979208366888660129787754878326471843304133042164310835199133136310255178073063736718587725065258676512011896969955143148892429460597002907884478911105094842110640969502552130408077039937968353467230787209791464037707321765741901848684642872942471374407340634410080497023754356444954284809091947200248396336394689509722968719184375462650340218175026785264297394721680773442434776568590343934204105715151246919634930602206810758460528380331126989421169609010181848806719147896116431174596745298884605069334314420188227020959793154936698888320948585210050382920515101172100141023516555234098101069905252215340152880926408906257726299381257805486095580428564553074853279997807252628081858202452568367366482033744766728390555047027093564922829669300576483827565804838436014755890062263266485869586902199057533775802942343764031906586717584586907268958244187886888277658289286243761206777228897640443083092494208895655903616388142829999663253534677825047376145386339308153752919877461986673624910721443794401177868562915936676234196714894970667040309635493354887062446801896)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [281711595204945775912857133,3050424501049752422387882274526,265987294813891301225672415,85080734133488141592878647091749597028,230705837660903904145116087050664210384824456498287921610858120460520680206301,227993286014781777828533170687839710368370183895704469509141701335125852205055]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 153048499344730412784986783451458558328754533226701136168655314912684563770542534917445806059854746153816624516658211182791050166940204744204969547469535163891935143022568321057592106212417889977984728181014906928908906439960190749697502532806986207231938743301364113566499220592795506646861571205064061737787282932344573296803127327127905976367161873092100546934288069724413276718007332689547368319029276696444004092192816283525461589025160866959408518214020649992912840768678365532169712167087384399654555783880419091459996839111221478837356351389451303564532953949207317755552320594690885170700164343751761140680238582448483228600951308958388109998719212117402123391383586771862344292408247600994245466958811858971758968989617887645276712311352538907149744049872421872532188662596993562694219388903022297064514379087451064680646304787939173129729353507996430520914813886639991544829587495088385965647770702825512033301507481664546969696352679810491119448895302015316357854275995487949112613007390280462758795940475621480722928706369704214140862296627807242151375298381570944585132013325743200483473852392805342434653132819929253217001448253906269102812300072205497984446695799129764068659294228779203632921676564875763600444238493946453901429694898583803786999300743837531410518254326240009980457611062893698564146178977835865091765304759862398864042622732235950771522975468050183675336143096977902812028799073196296620296955815742294158049047440313503169772609185412826786310007832844267171417096621426244041066888698885049147617279180042095355974397432168866285872483632333573948545566201229431832108696137177781819149794164102032360987409953917414995721749100763384320033250564939226900345443648302468321308880053493398364513760060228315809013861675172419576095653644939773672853460124769001127938568506396088279267649126965445305619561198727003452277608158869641043751964995189513782465849276490756967072341273918734411263778255536764315419896711402980591964647076811690768652313812000736249195453434515957069754395530040483561581067951242910727208075349417625446280011270652385768567978122158661389447861555159669104643277155592355430183750172639632852544776684931702800730318843113520052050709691496199963554265385931344966537393258634506989274226715116259948401501340508963081569060609688547769415247396823131770845519478806411892705344976446848002994720222858302967859207533020750878753198954924092319587636416483713942339707670629170685096718480810852570500238878033681251496979562947236022891532847033113893032077957498726222592252001909063503562864165943399924334335668990570877618291464030714838926682004433221323843765012697467800485636670200099510862427949086699014201798944921806400872983934854948653515976149057316)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [25962752079892577376412468519678081,332092512809098,28162158444373108070947607263308309311225623847540783644219026345115660504,37192869922289237242074,37192617700917553017052,272040188702045547884982493,10385792154261403776670171677896927,3723878398533872701730648797409,208709485307637860243042913879870746851,126832057677197104548997613373725388006844468413217939307190240188157555851439291238592752,35569466310229545758961,696981371668339547112164735780973986853107,3119749143249679667988829712628,309521022117658833593446645,538793987551478,4197618765567111417,3332927621004275962,3333035391398326524,3909388378676408574,261158675986180504375537919,2436561007091605847881825431808,309521317409705596817256705,253900693057180352771141890,3404994012745969925,3404994012746494216,551988125053194,309521021829217316309446925,309521021829358071515525390,393660598137103,2792522055609626897,3404848873453007123,3404862071351161110,3404848875600490777,3404994012746756379,26861179837989486833950,340889142702367,3188794843964256545,1822441184408178196353467167012,3404994014356582695,4629973125887439146,3404994014357369133,4629964329794416944,4629973128034922802,2900529283439931701,2900529283439538488,4630107279459365177,1584749446703605406305039692093,2900458905031946560,3332927624225501506,3332804475701965123,3404862067592540485,3188689285478363463,3404862069740024138,3333066162691518796,2416674169685748197033971167567,3333066177724297553,3333066162690601299,3332927624226419030,26612115992504192394536138495111512,4629977526081433947,3404862071350636894,3404994014357565793,3404862071351423332,4629977527156748647,4629977527157010793,4629977526083006828,4629977526082482543,4629977527155175794,4629977527156224373,4629977523933950327,4629977523934998905,543192570933626,551988661924220,543220756853117,3441027209423040896,222465965343991384744145281,261155133346521670568653186,261155133526670053709984131,295005647204097173703242116,27747218096864454390149,295005056800169633320153478,37783111678449780797831,309521317409705588227322248,229723652944902799149248905,20771604159083880686265386021040524,309517479982482315373719949,309521907705524752689803662,309521907705524744099869071,309517775202462693835420048,309517775202445088764473745,309517775130387494726545810,37783219778036588032403,309521907741557939702280596,309521907741557948292215189,309513052187373504032682390,309513052259448690256654743,309513052259448694551622040,309513052259431098070610329,309512757039468324679856538,3404994008987873693,4269898481625084318,3981597727599243679,3981597729209856416,4630186451814724001,3404994011135357347,3404994011135881637,3405128185109557670,3405128180814590375,3404835679313473962,27893656907024627020204,265987294922175630145368493,265991427100947726281355694,212794558642941571084333487,265991427100947728428839344,251482546378114711788466609,30108635455098540700083,267204780931709796950389174,267204780931648221076173241,552017923551674,552013628584379,552013628649916,552017923617213,552017921388990,4522104459341279679,285334240503034159461446080,4269929250501964225,4269929247278510531,4269929250499736005,4305958048057799111,4233759698275676616,295012584026615990945001929,4630221644776747466,4269863279804297676,4269685155697144270,4269863279802069456,4269863276580843986,4269788524017234387,286545526587043738820194775,4269924866682532312,286549955228785302863786459,4269788517574783452,4269775323435250141,286549955228785302861951456,286549955228758911361659363,4269801711714316772,4305962459794518501,3188794838594630120,2540322667446677993,3188794843963339243,2179001769039697793960267756014,2468265085219910128,3765255598414246387,3765220414042157557,2900529273775862263,3765255604856697338,2139341748600321390945778545150,3693270590666191359]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 12013900711120553198110148778625232195419514863043737214687954697309631287606767592494532214600478655329586096702345081186415604886457136811833444373541167383204268888073084626010323427952625194586990263069013554615756840042542043718037245272884319197273213437516566135294190570269861859105774275659684770018479218618578418688175053957807103460071077066792466525070671317651748385610361703239848267319881919088588430016092667651104305805701303914379543101394647413810148999086426780780614377357511158856820598967289028039341938721340901704361999072165462597171148030081886997344542943682798062084065393540733314547441546194715774989811569650085049272541460252540782668994425485954931561906781412684840560390018191033719980487388121271486674283358139248405652589275971091322035563998453905905664443322754271542145827330506005681531509839479121437799066401094251937469008209457980955716465687925790703536111326405216022576101447429424425105151209413475900974605442847233311328266705929719422640600933445950629514261950268124903919393832047374176681029572417916134611235654534454170018080274229561046170683202154123660713724217703604936969992825896211151674548690177783880949121153467320421196327401216862393309698922093443128370251056786952054974551213604478899375405763106054102363723544017616555304797626105657913575844886201258978893232249085454224032941373092618921787670795166711994566644067907360576272958325881881322577073753396786624758045027979624779274612441495452753495645838886862671880160880295005952876478223540836091934735716911510346558967507395432722630865750660872065531922039151320905478928725747988450108664324162886092329989117863818621659361145318332172043059900808047739832567836486610209917798422697308861903062776066831382746514473484290738532074998630795205654952188168965362548074486171661214077903881541264989680350371298453660079697584146255732981560452557205493934131289290808499973992046988653721871870990887996334666901658433322274472088978520393062182403649567658943655048383827534291980779724955853093860758487128151883041981423764560388152281970467730137447287437307780848232925365509047974173812571219855228849813016891212615934434938996527619226039396002353617069178522791555855966050429917575275880540243786692338479400944390618368326765090248774080213900655107116605076749362774702124847847786888619101803357466808154649167397264094448382990707657166518741955801978471653948941561178077759139584270411244585675924013544841778951032668939861839425393011702723494141049331949298971173537307994401773554560506133944610302674239136676518366593790097087415994916052569379280565026544363485700300119410892335574584710869268263551005237187430903087873100957208926175447071176307928288922214608589767839531160538137236667415285166892511479821470562834873353148615683758108183222785945394344967643512093441597297645334722878845537856620929541089099609945863550553605170481747347390651829360737482116035863096880504400525173971951347560518172510448195374922643323646385655170178580084597914729951506334324445885154310600470969252429419100618156300390692198783285153002452958731517924177153139910738292969922649590510526756150729483870531031623466468711825139748037981099611683202515577162191727117752316168771003513675758191669109252602896674286128514394800693366546383245016426519204456791571831397873330099605298651256950622288954625244155193823083902074972035994084837885)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3693261764239569408,2900458905031684611,24794892297939217592837,24794892297952102494727,24795396701117885362697,24795396701117885100555,24795396632935279276558,223678138114762767283827217,223678138114762767284744724,281713661005989285024936471,281713661005989281802793498,280502669871779273676960283,309520136601859309996356124,251482546053851139497538077,251482546378114710714724894,280502669871783671723471391,2540322671742038560,3693261792425685537,3693261768534929955,30107626648762680128037,3981522957050458662,3981536151189991975,2540126954376933930,30107626648766975095340,223678138114762764062601775,26861179736819384496690,280502669871783687829598771,280502669691635288582140468,280501489100014571170837045,481642737185334,3981663689977639480,3981663682459218490,3981663689975411260,3945494157615575614,3945494137751351872,4017692487533474370,302259497161586142177210947,285334240503047360043430468,227304030166014491901702725,281713661005971689616749128,4143749286165000778,4215875087505732171,4143764709393019468,214005550966207418919858767,214005550966101865803592274,33945342142012089971284,3134881389465743958,230931693140413786476229209,230931693140550125918073436,230931693140550127528686175,3711348761387053664,4215751927169659489,269622632606906276981486180,269622632606972247679152743,309520136673969689182351976,309520136673916904034284137,3134819809297478251,1709724839472539217797954163102001209881197,2416686261009979831313793167983,23761586234516103377520,32173914188796843176563,228505427822291087000515192,228505427714204695943623293,22286062947366245020289,262354761052225875018035846,262351219097215336421569163,3981632903649833613,4629973128036496016,4630239236962792081,3981454775249941138,538793985323667,262354761052225875019608728,262354761052221473750299293,262354760872077488655479458,538792911581860,4413934498418930341,327661982069415,252565408783059526209089317257400300200,340888605831849,267204779508510738827096749,3981659301863240366,4630186457182515887,3981641709677195952,4630186459329999537,3981632903652061875,3981632896133640885,4017696910007612086,4017696907860128439,4017696894975226552,4630186444297614009,3909584115639268026,3909388385120432829,464035518755518,3981659314748142271,4629946733313405634,4629973121592472260,4629977519638983367,4629964329795465930,4629964325499450061,4629973125888488144,4629973128035971793,3909335602118275795,3909388385118859990,4630177648204591831,3765255604858532570,3765464512067810012,3765460114021298910,4017688098882204383,3765460118317052641,3765460114019463907,32173914188804359434982,4197726519855428328,4197862859297272554,4197832090420261611,4197832094176785132,4197814485347742445,4197862857148478191,4197862859295961841,4197726517706633971,4630212839019918068,4269924875272467189,4305962474826904310,4305953663701496567,543207871755000,543207871951609,4630243625345495802,543220756656891,3981536154948088572,310712679785004512639496961,310712679712929322119508742,269622631183768794732409610,28188912916191249412880,3909531332636324625,3909531339078775570,30506576349909879917184437866738452,3333017807532864277,3441165780369027862,3333035391397409560,3333066177723904794,3333035376365024028,3333035376365941534,4630116081994838815,3909531336394421024,4630107283754332961,4630120480041349922,265991427100934532141822755,265991426992848141084930852,285334240503047353600979749,285334240394947768404554534,3333017803774767911,2900529273776124712,2900529283439801129,3333052994590618410,2900379739120743213,2900529272702120752,2900458903957943091,194651372802360575288455992,3441156977833554745,3441139385647510330,3044734649991181115,3296967015181071165,2468265085220172606,2468130931916419905,3333066177722987331,3909456565845635908,393660597941061,402469310051142,402469307429703,309520136673969680592417608,287759176700890805498819401,309519841453954130643530570,3765460118314431308,302267467199971058545210189,37783183744840985621326,3188911412866331471,2972668238117614416,3080825021809439569,3044796200899720018,3044796222643254099,4215745300034663253,2337513710559445538330243380055,4215751927169200984,288967807336567059718386521,3333066159469376347,3333035373143798620,252695900208876776013214559,252695900208841591641125730,3044734633616618340,3188920201175380838,3044734620731454312,3188920188288906090,3188920188289823596,3765464516362777454,3765464505623524208,3765464516363563890,3765464512065975156,3765319387536962421,3765398552374162294,4197814496086471543,4269872090124399480,4017688111767106425,4305962468384453498,4017666099254408060,4450082058265375613,3188858635233538942,144901349133823219849134191889670353794,3188933395314914180,3188933395314258822,3441156982128522119,3188933377059730312,3188933382428439434,3188924613448315787,3188933382429356941,3441152570391606159,3441152570391802769,3441152553748607891,35274102256442300445588,3441134978205758358,4305931677227496343,3441126189897167768,3441134961562563482,4305949251964777372,4305958076243981213,4305958076243522462,4305958061211136927,4305826106662466464,3729365358919300001,4305896488559981474,4305896475406644132,4305949273708049317,12982267467400806311717228552008615,1584734937823747352389596230571,2436561007091750084027724608431,297427630913880183925650353,288960574339203587943445429,1862017788374426322114429465528,1916636463795692325614072309806430837289913,309521021829217317921043388,2139411874859382312565744087998,2535586537648440792181857596353,2188929472002606168336065115075,227302258882196275537261510,19797097653767791632988659221410760,20284826289905448847676945359844298,222468621639056402794034125,227299897410698060177748945,227304324917506126621848532,253896560878381844193489879,295012731402221048802194394,261153657138559822728279006,2416720103701300881718806066145,309521022027578026697700323,297429992673582371053253606,178940503226575527728788458,215210638998255837792580590,222468621639056406016046065,2139341748600753815682359768053,2139339328978659500904604513273,214000090081355298722165756,261151148597538578194248703]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 199314615235440430100372399616632235903619209882700663619025465330557745004946128817827049862992064332954924718896931944807170863819108801566293433305957568468436601609266883654689455600842115526784429095398623777400600268371871348214720144720108332978199677245426863819813185169659451983869871897156850163996179612173471437952073373951368235969120385770843634183518298058099494144910838634936487437311484742681498471297688261150831861162099876950459378166634838536308590945417560437410208884965413742327364345517170320510536847678679550700504551434461164347177347587247871625883004665612844377681557718686327978508930998704650366405618469960563711397594594270954129186015365023334027986277716853995618004363154220556467562746367230906837234346900283024091933460691753146520887139696238566347500735018714111083996412265703924716520507699370994979593840690248443065402456490195620940235551845675018100627937046628246562048532732605308503281564505249064426631688506438370917370710648922871313130857512045493693364326182062890331155219055623319183051102416685555275843479455218181788606466148235158374626638991902314809381278437425394711758519656794283251464168222791785655102879729074600594517206039919187538524127141966308122878457834200202871297764974736791502282672579530241441764063767113021195749405298486420106504860232001049169800613110302280473324509221765144706718685070698603804712557995829489221830599231311942281989907026565577178483746929911960547680926968422205947803634418497115975123052998099305394424928496131221718454745117637442124012338241853904156767858713315863239607881928948919036085412958217894620573779250017164745446411569283392306915505974469129348605885533805737505446480068871883026565998339130487491994801356546765185287177968949651768737496426074731355511081693966160274029118793911948226606186787457648111092062961463315312358244595907046609322956544234192487839417830273699469560932035038529039665409085673153961248953211379999203412567430017034415807606666343544513751516432100085523182706947707270459729397340240262336829385345898672773320345043616136896543031561662627722030346922084179335844311756531635451519064795571446400704950243985191644625311416227000532526120792069558063374528920188226989593819807386874060072240829078476377606397084012980332846347071316235905252163743179137052286252251852854599530768354815777571003077697178242715124167824328930942592427722514447150445489724963929334532436447891248762260647246176128261216355211126247066632115479675164736484744464763827849689457037847061351988543209970362765219639087895788222304452510432644510452584193265199267875137599395601242328409992988273848899262126405083261142414497661918987576516089888736836638685456085863101454296254845031041724698261925793720215627781720058424615478044561084999498549998445619919461861725425308011016443334240502029435524278180884227869248441425772684163401520681283905161528347246180937500623279970754074549175986821495121739877917245749553383608481817678857481936622793141997030229577685656085046753320109544503522281802549798870673393519290349283592072420456331322495812996426743616684036078137592536011396883797200499261711168196003500807774010545135505528928209430090589443691947076185285558955153592721156816122371523747676803614812101046437951118865905039383029752817118974176017547531959141602394338753522436109602350538190676380484503497781284289975390812016999630671946142143165418615635243167115778419833296205043001487856890879819885116155677456302374911052605901835820132612093938699032790037432043330437313556731876300907121751527613772789216753144812192506102414497736535902432122895274228913308567570203254905701053510011368087633703054301549722132437448686319834753610992062028408135675901013302939595545259478638922499564289945139911107286781)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [261148049256180663871878144,27303343091059478246402,143569605772624238988365413941470868486,280502668286327467560154122,23761730499256014091275,166828499292906827820227497280958903308,143567333845580147722294597092966446099,17931472532025100451799034669970457,2060181287704068120257170519067,17526062023222714032383129681835037,1328608592659095868902732495505557891363872,227305210361248067991778339,14929438187508089520926071361909798,33945288105393228624936,2179035627817570763241108288555,1393962747637560196879402538445858148463662,355454296696351081051147556693672948353189766278363513286377485361,1203300930207360714111237269054331110077490,267204928253599367701541941,80425758533430589018134332803845338170,69792323650986470628474871555748905861471827276859,162183503628755323419111549355014140993,287757109908769475543446596,20771623968550035493797628031808582,2535598631334360073257549313096,2535603468218824695829374121033,20771663611648611601989458031817803,261146573588835516111664208,170161468177813165923924059079623652436,288967954964510066754925653,170161143768267149908631502665356948569,2367204931050850553443844568154,35273904049691459269723,295005056259511152869815388,208704292347160039917607896424129573982,20771544684762912596447036462609507,1203300930207360714111237269054331110077540,2535603468218752640433017271397,6277850110828690433699075037393116337434977442547296253034,34536322565486465266796,34536232504485276038254,297429992673586770173768817,286533720436622982919664755,47610958836593259608758562525608776253556907786395243405522036,10571228424746867775851237815301226152680109174,2178967919116730649118830900346,1524572014448781902403053922931165847303291,4522067079435596924,8519837540881466072062855913547922577394644093,309520136169463166354863230,1393950783449644545547652123200559959684226,265991427100947724402308227,1465838286044301806773513761934,2535567196014765604528758207634,1393962748205616195613820747478534190675094,4449939106989618327,298632867258570470497596570,20771663582629964478425108410545308,309521021757291681923478685,2535603467923100116571523134624,20771604179638571621174652308567203,309517479477901026290971816,2535523666421370264075031688364,295012729672812405223929011,37044827386399963755702,309521907543375366842168503,309517479982480116350465208,4269801719767413945,35273453658931121894587,2535588959633141468272687068352,309516888839801699788666051,231608032608649754311932758244837172957120610273619519968612295232797565662406,2416657242362676021826424550599,30830530399283615339979516988208329,34683860315545277478092,32617572777710674949327,261155133094205713235588306,23854134017363464790788227461357250580640942338391889697127216971306382549,208704292347160039917607896423324267735,33945288105411483808985,332092513105114,340888605996251,2337443590205144230533671564508,83085188219319142924822189584050435302,287123064924724094276169424281807762665,233958488471912458624851263858265830668,29856974723800044570442618959869197,20771544757314549063708646326678798,281706577618392367849551169,14146695820297461171389003839804359735761992671685328700841795264892537897889810232647,19148654818123022965204587353257291,2535598631332954807236491752826,115889732159876807548167269316721194277643185019898842161991673351698687898342490407843269,16877005108871725987103547402499526,35274372424055123097032,421296978794757594123740992011902180550518596406463588318211388888,4275576459847989261782670024578730914010076719663373786150637377614226240494869563889941952408999605934634495]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 31215543124627934654400838592188338152974411479790584541663643972622514729546839827050185051885024124240260885599274480932408217379487193947512133599830740395940188908922894510290598636985119361288430146115688312698797964340105655661101129926001340660329417057642371118072799311061599106757466875632886661691499769264257677968277180465229705365487360679989279309670884569408836873687604742634301834172897416517147930102627111404932998592367912529358095147561619149489439018224757823377204201184102297042174213173531306605845410326877702566646270877911369848984200100703812501130878712909333629833882544401572714067632966062908233536311886834515944233180834039960345934135507996960457470858277682367554478057024785135367815551403169922070870196895322827834154425722351967882334870947182486723314646588512618000670605932559211012841016647219237189538292794661813212492355149673167859955362623495106074287340048488057998156043918852454705989092313822847481494407697441838643304175310824721950679466575730755691123858197677934796300836141819426523170561517335431311008148932683132704408057457074688092195074983422439696137164868871133288240345796753539381686955446040982711434062440428159955060252723068212140285925092060798121548593800393354493874058989013567553605698124154845791817942922358247284745705486559985321494601008437975488413897726321893911905570720394849233696937722336890358317805641204517765529134849457148102865486099705789460020325084502529321344651395032927975107132775092191812548490051032014659782437717071981522950120373730683457026494100022652059541767883163126117100046051962128566704132787866164271841318549042641840174217628694228023981954765524394336575309499632160201002117210625935345918715342498633754376533617799175812064878735455030751782060948048905888058657812657343985051346070776387228449136330634729193800952861837155434091586827987734204176397795493898949597829129046485165423227479250447382866533059758676314795144893129728690869771540734653932676759897928862264939888544246292299607826574112506206811423724296362649776494217853216108556256384777724121414038725624916032307067020343843342433146382471381305907601888502140771301737895362297798653731517903402124570351959753506520618576642614465410503459661918679022834817954606580546857090281621123701029686981655707947474191593698741600423730834325074912085483690623964311758444733180573903780778898034667626775096631522405443767805410805136537308633411832113326562491950428588423124585401584041543449285055304220197384889056517844153931658828749689065865301618929025133387066051578538871255594146705690496084273590654329144790046547122606733833670225912194917313554851997482075329758012336598369603282550445876169359109721769872738428032221292047878594366624893770535896157200165986413987028694160661590908374577955116272671009043528421153394842568328141860350374895032770729470126075830345201308613800860717533872426854407064644069412544883439745578870153394458768169967139858239229920023469939951311291149091235427808250633377078956401674901831796553247850107711678434003919493955266056899497502684026267502797777229398854906622500162834149686113033115648059514621)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3723878399419406515654096598643,1726891579626154928148071757788618131806883871055337976176976961046436985876657791,28558900509164714133691718383449728,3367337155829680722555200910978,17850550866327872476104103329412743,2069153403604909313644324564816467725268626,2535530923371389792445954537122,3222080611204478827562522638115817867473696649669619968077394799376043,2763685813001925982796383076028372804139675483037274299210475325503182,24296910747531366740940131052579678969494504093154739217415010017282766668,2060145021258005555851467175758,696981374021505145368362236227499430131537,1043071843624134165662778078496822868738833420070459249091190288742976348756237564716786005849,6277724386609967177909765338104595199871036449278501861252,8544844542968907203711334782243295422588598254894609080748786532914382448715602076172964155504560,3733781919438541619676507977655,11630656348353910022767661863668996453879653522962090498871046495623423606581897410801878818419902765973136613020457692286005489107613675,44194719848742076798130688808831477906862010600886733112227822,173311359283282892210064439781773715078871710389971888421550228435736077320747718731072856709608361226612932233718515325456660479]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1718259431472824549051964048534511287235166453630014751978621183758737473994190779293877997682063299497590302859790070058647608355034603832707162305704005415506375744832117716704827320244664660857561522753656733491782996605086726420351977796347061464009695356269423667498327874241691495512519349911311915260117629557970765435520993671583231976450510845555442414582059817968873842229964694661693749003619297499213752149792453110494790736993769704158450980003087911450592625388045541357690546678168570155531780748883701348632154020684539196594860822741137619766212889165350629740304221971019934207077549649205176633702653136230339597092550797381584586201974230338897415927045857560383827024646892964112439279692826257045162603650991220773345182580797449560102101807283517319578262034958663102225659706944822140899850219271207235902878177331585186404502032584090159073236044149613500448148813358027760141957686563204720759594321610220873269409427311046486664139089099219174720603518919504582165521821112160729367946464613690037572811282918559641598099555561287457356168597525614799582474477192122136571877499308177971281646464113047617809985447807987306804274578166509675553457670833669976397371386493130327112073972491493734860696431635089774488249153217955094448126270101459016330379018180933734513314124267704337240247826166100622508769516398266122309946970776826590971915183585290064947315295558070289297249930088590765893093289331061487360460314426390347838358448661005976209195744027547560018616370029931993594011800757653192675524775981990356700738208428584482675626928844916534093694913069454127237900046965535285900865083178984708439609332425690733573458585419460543147748570339667048178370400359965314527216803720225406024018414167476757850457448555946602652382616769332627124555890590792196689034180108803944439509907400415579411676533739823003970075695847183226035481370433935617071025940158040687770758948328962597519980363287240607321289404596446502400348227163058347294493500669919705502846619974698231008515357556066203857465672561626057063207842371110191959317674409157637640396447893391582349516399322474345097799827886377701186657306562058656595826728333797889997608721902998502793066590441774251059453478744030111843928292891776538660935948780360620720457652412322512638477481886785617662567032078973638738766356482161322282318463654826481058951318833078953788966513858220058758589743510833496569587655551944750146436146017595580812933883591644244539396201516825182168641262068295634762176607942193977071658547826497673082640465053754656782354381922164028774609893625143549486650463771893910159481772114927330792859369909212371635568009684811313398324671848567792448842343513819800821604571789190288857743260684198667434026179836808946372958946461512471187116743726120486827131637121394891727229699453126559875776659236)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8544844542968906833144986771115661110088537203353098680727975955336001506832861919054918506919981,28558900489821163078004112812980270,696981374021534855929304634939154931464283,571739446144317656791329214364063210917186983810644118,2254113484646101083546334440602290145605786,28558900489821163078004112812980379,2535528504486714880682568464540,227302996751809671010334878,4215789310565005471,309517479045548845933934764,680645161547729667905055652140372305393846,1203383350537975331182300942282685817436362,2535530924107241687664913037527,1393954103679779698685740509165739033639193,303475654573278418782075162,88401856744210458505897465629551507801,3397021115976288838954561255772,490914385042961457117486503924555097274911172443584871,1257898213499792208667982182760,51425131749570499214435346486602890171100110671995209912236466,1393962748367885433997987246779476648933834,28272869498274265933829886854173981019454828033510459762171345881785055696,28272087574246847001369829794086703139558049767583957780420663770730084830,1353219197404446896949394998558043136831064189272852952507811245696900899212763858702774060754963708710464588049804069250745959070187,15542952020451720332298766785657907212860615395289412996637257304560063045886381210111]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 944431947428556673380454278463236066227210262512193877725436961056270999230793943050530949141930535136150333882735872953876322509626643815678632256229890324071311765960046790234932181455263468369853899171864578511562247053711830402139537157250148934524760148174744061340393522310081766487176708627403833319726243021770576223956361306164816350643538931414825100579953400900740486399964240787685545600649431779920004499622838114421900786368835208628661249513566171050029649833368479294920510758693587869641290857373208467306722548160362746912016123706718221136266967533488468516331232838978000637187914759387382976286630172493843504832093662461360555792267886123173695768765729933254413609827441901912612477360364799293162308652852680276967749592917523543186792739990519324781634841229473773340611792715242233644484258194661728145942168810659342858013675207522177059078465841491584649592012556941225624360569060912758001267476746461999220297714131144963145720440397989877043309082935455089077539642244896027425748055630473150871300828981069266478351209991758216561015404000698836927926566568630538284572508846025154577396206023308036919395588582293805889952542153956860335283341961118606651772533466384258271979282141217940508786701777797989853293555592190207750851282248404417872952363000824027668509212923144475968540139254705306039625191125874707976820418307601494651468924006776262035119153124146978516642418423722479609098383538964220483904323665375035564287866790541485832072447081068889354706109552902037028172589946510251675969009998596963343563087015074604964913850891012074348405069426243816043194449612854492819766467231839015077930712011404072447362255856521472505602482523306338913030719726286392151736153486378152570965594233635787735737783872368703063670298138612245895368331512003342034142568738574315219887714624074662209287555633643172312864903131785556712795936796231873877590465888717228442261977197686366819569676314986234665865003486628001027856653189996821473016589964173677308333038187579169648291275722921189524554439517506045124749619345756662713240475211029223908155135582087077469725265294287529099880399129944174928073051372671512291984900311150737496098469128018981018976996726096058134397583224310735599416188992550599118396518223924137637319319881645525154918542127042812586883028235187069926950465698400777661694328024281827094957016365555255142681700694287309797387661569674731378915122687678594505220035521169182341615272258952048495080975297520715053168407366434658484924795262803702916151960599868738230191346381560208164740648970587355442145493863642385634199636247664504925995431434527213926429769556270889559062591314755754069505234731554747362065414827387783636501767850559770979943643559994545533654169273219397072122242660196774022066466030587092605890267187742243309018817)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [10304583310654611597380836070144699,91377797763469150085585461689809961281663397154921115613875496364539316943588,10304702164991035805320445764057833,3783299521305050677263940303596,562761441630642946116176415578398347573819622910900986,14929616412183102225111127906204412,309521022117588448206273380,295012730825764712262679397,3496093804675423790061449001848,20771663611646397596335467165924222,3451187498515377259206747679876112425397044048296116501876392191671179,253228318989209752806616308317693295505,126658752092671671623807740965113540367742791696451248600572141993888252574686,1862077027363117149589393521633,227304325025605711818472419,68697178672112576322855961288889438056367640951787,2534527913040979976691643076255828593830901928478156964630595904617462,2534537794907463941505341337205487236765109634267789920148670236146682,696982703574227492932538104370405039881215]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 7841174020233166655648242866788377810446570363200085130351200154303273009165158908776933713609345328253974261503767920052426848149622514826050080670355364028529131357204420846889240260269567636340405568099822714953298336375584057558394358175254386487519972428302302237283018905631309451639116629492075362384102549640602011462082400460406992799302084858760551274269947244555895251941953359691725511724552183893212712125427233301594186393688479568432088164599487158010837215404514709787028133094196689388518908057918973096207726576288122667124664259471010794996142681108523307998221847462535507360835383725882407219998416748570119320705098573685711387068747559575313939628140823469507814142682028524804562452479963722866078952450725662817458980921945517565763973232013096719740774280767631908831261947080695212379514767204825728060767627594621458298547199511588478350830663902389044048698748511354351443532487750251332263870990905146569516388137677949773813284335056243562724928335370593605604874773069103350173580498695171380907102319173013367752127609975062156588191742653074991513506732600315436837526600636404796292799672765577611158751412827012359407268379778101477158758813908560755114408064325540264096634726695903704145214449155684393722986694662164020932716726838262727599499901530761129112698570356683371503555818381214500736808297414753805238253274698837124104521229864557845060275914429247026168877295101733134544601186754087773844596537670989013472807098784598992050421885080070154107491589508676392314536367827958740044749263682018418571488555870908325397016607411933329928090586028804327064213133838323340473949240596746016640011861208628984140855373955256568228025479718086094066533010938643948221890921554513666076642466296367621100184053741059810194188141651933908360892039586235097999538042098854782070421605622135243441816694974876383747107061053517651297343234851989421230337336479327791458431953241222049424184806739272422202454225186338014514382371374984876565051232229869833685365759803813702871114087877558752074598484233968392467092680890890492925755049577895494277477085049561318237431019690287959479781809093684054904946292624240526200038726471473053957502071645606630840467727013121607393562649510524878031790817492078727965167940158456538094706613353601407304761340750554791343034893401947278839618657034104702175189311103199396084076790165924370056231540113795791274735407417091029332797298604373167698012552422654179961663809157865409937740163429029684523716334006702740244902664556843237366950063487658205412310647659339754039266298751548920173291602926563085916622863052730791268726093639313983354755623269901651626243647153508593195272861915411968261372318129256189710629457230665829487120393542972989653140931440534600427995029709623748027585930811380448753567188648)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11154489357082879276976111861141153228745968406881682415409485233267031114,2188933102911955516578702474315,85080734153315734698410127704976276592,948681884398769898028800650607934544161557984572448320710923979479775298443164893,3723878399124258546697969089785,985738069482127097223584401410211400941996503683292021756543599476804194551348594,9957215685582321933215015616673228500125995311599028545409984820508996810953323593108,15536610944074535345665677816324972056389234935284003779942118096781977539860996437089302454007752736406323131388244265156061,5761689641316027948839566066540148461360258104241471001559777648241394157762317241691403158632233744827497983]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2303867683056305823361877717648338625149585520422455998969378112878810072548455287648427820412457545143609915500287125149921227044064795235463513252993763862231348260800085785757210443158950250792291373320576853354495601416687041123210432806375975384996520093350019740622611644935122192051795029137299873225969772512850788095193779696995797282846376806277330510333120786584959475815872168482913752254513714549850306343379078464002867872440776498929611434775801676700380285379316406143520239311999054858932524582910831184469499756580972859511823736686216738573247124717227629426956388486855967510345723730064145273647258034356991481759407107303230087155520902682644386394881865670326532049900285091869337316805546134822556853542208335490336185474706396970841428483082639637811554583753258302556571750854008712051440211901292943923988300533787694606618251013622736973464872631872077811377539047793574991197244762022920580285910812550791431565587194882889880751631884451435952156715179692785767912783796244558268235080990992223442947399429851161478246030005836853430840471895541872457545557806157164531631521290088266390063543784206014081477151854583229915715037649295445227836718840137669200836306572219806911267552427327074458898119879192894354118965868566022855803338414041709491529246332438369273465428136828315723205300303808362928009517847268238066779438669780101669096344689194699538914064757857042633687666981033182908188426438695384626227425475651848142981564653160726090081942065889905440085055086349040476158165676911469707348585667340274379207719341221688185429210885929121691552712762839691634285064078620700533728264938903963798181982345032369361911436852590436205938992065156074296002629685058349210508203038164156417210971331181659603578932211498050489166150095934560043291778026480431042784664445612105322504022170308149932652534155602914530646134732324708046607890029392669862192313560995813886193372013223596439730933642634505641980333135002099186020085412781990908073731756744887369141291618853794625198220997414483403189901659016823877652362837412867122079152026220492888971560870325364036859133138691630706925942409856900957236655393583088472071623841366305303598904406324752301893447165829350365273155229584639117671586525771560677406060618920697018914319861277703939077695242805648449722809296453872977291241885685625993928751084940515809865856637275952342756831092937960907697461900782043748691456082992627114673770608551246740166651632259997999706268646397200183483858256348513064954310592563546366198920425813668759836203491358996058330659468768542802917796518813193543565142775703868081548796393497718471346978261407177584240572106118726811604219896191662900467875256982044607646445423658544737355332440143134941075277315433142819754581618197393233522213476)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [62868275123024976572202583,3763492480381300654491941322355,115805894091641778148177016259929294962394209359540652680644401447635056213983,295000774993570393043648483,766336931712368702141736674587081076735491900672196592,4258588693265449239065768968177,3201532774477322722410165386398809407924303768555200049381800958086901944811667451,664293658976105635985007591731048756232191]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 815820086234820577529915603404256959002130666797157084979173347427090775343920546843933192643543412382558123410927581062847427252581539883589986179065408387195525644039788693465676521108579076433094277653181954407218310446373157219856741713830547823204045735517858896682583631061319837173674151248434613992866400606666859773230059200230483845803022917217535580214014228788776803884889171310650567021338418968817595075031358376156246058085581044091906350322592671563609352782912901305520643820471998785091430379959974951817911109990700334290063866482436091467082921915730779642351694754813047733219615688657096383641252522162931025053441026341169989727049471370639010776570053176548094627290031247433853622759889714456549592893764811401435930390011028381068578056926003017169600967308696161402783735321320405959667046642669743059184036113216454914644913553085062727879120833408809884349325849450849492106246650176444682742357817909405748454278407808602605520590718586931319380387170998742812690889932480617432912265313419800804179845523067348474032949090328148403431261456569960083729158686429566984948709455101770400182926341435441937321501136909324633057510096178090903760063546565679499598824581643328573212113131288194400957820794299479426269930188035007938026583276811316826305094179165640497172533944133593340829909665461597474911143617724571199987559601898196497863809927833275589553826933977366333029236367010697294840323234558830237225478648399420363059675396815949578409494509568349561494858096680884341051729930431992895206608095231974362122375484919560160389753995401481723893172213378936027067992539904204694878975497966574121597936897140859343261951861978936403280552250980359241703250518674481728928559893418077924602445641139006324440293944502900437324680675246841340535911760477337003835451610822748943999449427314670730935098832984091050455878678658410810933156600198888385098654603247383798891908449139663502171589662067542952939887670478868805611249055182921799310507123406566613619145248275430846334123803413302087549261684155011036456827808587156551953022327013704491894565547765765745339719093433019863374519415545719623087252028405817861594553346317562460325614965277669009277156172923821062966454983121835282219945996825321155130092928449761319506120627601483817686373833763676947783450173237424862297267725354329010552177940595302577344518513042077788518642104415405210243689598422473298848230760383934095494724962862797626055180576337471725042121522446985760298406539152506463435560641322252444176019378914640515528304102615557156408554269783240896660803030911156133243154962601601656162801587096633336806572149272928008102237816012687585144916187192597571253825886780395812666421052570536286769550661788794525774839842450758547083771340274095114481182840328790834914519113206518564)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [13804854325582724606031251241387109124224693900088641186817439721926574110,2535586537500866839592181186628,2416686253778423729694073831574,696978714916476474264982386881187235283103,17007264630493546203400977961483648934162008463175700548412850961769447737,4209121874843481996410426245434,696982703330590957036026642619962600997180,1215480427386963458837424866386163429640068962819320891060347584274993746725192043,3525789856442185996880531571053,3733781910583041515824864051589,80427462394490207673849234980856185225,1037588497364116580145281611133543499598360186978355454562754038593209830662619547,3289459087116996267948505083210009430250523253152918737505013461729719,114633654712,113022583225,102822035898,696982703330561238008174828683799009477055,1734228987170140014335022879225085256822718494121390617957117560630444567512105466,49017373095892839141463639133923046959275893571959824201859583]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 23575528794264727789201510233882257655495727578569826446700594890972454418905047517687552933502397009252604142657888615803450870400957922908372493099761303345609029196959747398984515204982030157238634333533044788693976796045440987879407195663228522973400096126552721066223305511876483293767892504629691113301904936429839119840839947771695675595576031271295404055973946631149646811705270874734413864670714694119727040683340669610743526074570543244995607806003638244533505213482452775324211329470055058860595862053477139067639125080664667269521394868236661231010157581173799194840289142014708720998412481160498198236625244367259084109132452035383654809471521902051161079309486371180881317585183493966921025482116786951637613574308444231689250008946829488497137668070537898660081506361617815595532040243499559486089111534653548420899994208665805204431703667473082212059109532096930742489744832074928247160262832057559776670919939801368727983277054764853097824159952444814072975420004105801560649465945700269458773761650950245119789823925723107862749636087671792609901544587497713445629104672361189869897280038197232925035172386276700979955548399576829750390896842320734731876865437837330889941048462833940392434544335805769931369857562880949214243694335915639313441931727115378841359603744045385732724135586129955130304233704516233857326105642450949544722352720699676275537102193205684246847163209353424856173540449326675476019066753336117191384303978232239757228290592149954239983137379020148120251453270488279263715818795716649694195052130930121192161797997687421347029917522230452706776980833807156899553021285975345019474130549847932518515609588415902818756018974319399624208277971215812472803284254184037280435818252017796968233464446638474780868588929471754007818032617242485900056192082797459402870604893197679544008234266732389549737466151233234451144057666494626063680623627244115191854588961044848566428149744660163974494880495424111405284886399920490583438147286028183964151162175033255193658210873318952583489156778560752345681851416296690878581602408942042782671364825915409506781474245180813583798915857548861337294364356488538676292378324923617357835048360625312529504153461666787818575202666424453706385942008019040216243840502248158192337679472276787691550199435471464759467245189108479732044897309716640191421435452784476887184527926657056727137321231705338038745720074807168031805627384614905181242526758051078510327084148619149930271149291005696779665593663197832894875968409389684399770789277065008570306388592147905816497636360277622031213046508803960036572221837956065134135677211014717329975885604569465674764412348318221817333205114817695569259445785071864539373369050251728743869729422656209119160976442299485019535211114772163165932734765322147253302398902754957832920248238540)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1361632001597031161739516833058219322475955747868076492391274327982715,2476175091301586310109243392636,85080409585234804917150802399112741502,157523903292698228546997120399262106239,2535598632218290407782499500674,3397062224620361103849827091075,2281419161134938358446809888973286359974533,20771049441046023515519247469789832,99064267474,3496097430124626995241842918099,37782823236946188092117,261155131941134673973363416,1637875497011763535974784099391079707224710773024389041325999451470857846283977542,28641307718628366613326958031061831,263574018381736817709794165,250273620558495683493512087,1637875494913538275218183873324728639158640891447775320082630604530386416552788934,2535528504485741876639500747721,20771524928510009045533165497107403,11463258232688417329015930090931848074054616013,15542989060343822295317569025595650817001127718210028700446523323131879044252984034299,2047309535579646057770658035542789707187199]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 12207505313804926633080652624435094211737862248354149223116417674657352253763389036807718833551203866271195149013725780569495981274469357559378356183486610372773188983473813316567136327736881832553941856398845742989592532087646098381791176677993803544304676814208749532429175665857207554339556008616041620091482828587173100559390035622093029153618381325111112057592563333197050550038556734524416394648603477899159459846042244224581815586632729912312081540992554373663153484588081491506235374417470450199992365846522175092831346832942753406960030573658474894335155903709679304933077559566090311996006198512365983083840673217012189813911156198831177926821920950654308485766313740317519616436521872824875095436347632302341326094629050164946429789051432990780232252138355815422540446701402781293960272784343655311373154286892307183008691696893585330344562585158565743618765337815925543691114309243648812693703101173221936585253645282367890361647181030574358026640336349661901338794521462831647009479989514852042610509200380011468166857590829244717131453802125096445376072466180915806633479242701612627919241930782302216119612760853132326912445404766699884152334565156042120943732120017064679383107280201881500700394134582588442967099351688002269247253342164019421849807610585748415293853670028877691052321737757039941615780060067602035207185098161168744104922886458608789739489080710434929462305469464576169601427494843932565387645814447144641437954766395283543135568266941407294210650423372877772651951151684060133639985171150363950423580989127483317210144916017180109169179401007876501460800368102301187118627236273537655613000501120625952021313440713476123626543031884761190154043602642932843721549324526346657533609034186031969901342329702238641687588336299486554659380589188782671735988373640000759569847278219693610238366977119327055595563057721272218662701154546348012034848629418227798649336741350189913905626956511618044164018368219130724214385215892275950395549210759365538708307433050326988989833298975715429401992504034778236699967057363457830463442156436303499719411303823125179984101881737481853054601915554515370142498688290486445526514435947896560786528071893266202203558802336935621192578592103382965854812182095641795321757400816162409945522439453293615559062736930764111704554464086467550084012091053514410698228164161000695476121522249392603857783306836888039754399143132058531194585488550329434649473359799492781146888320388589754419093978090718646648416587601727674362999952419615875317358649243932147022906454797301097792078057110261765345583421707423718865100348191508482315748146697712134087159423905953737988691278002648521075451400819693269249726233329456167551038501315530267424681614742341879050679641687681979979505154225597123435640023708709512238075943604449334594955525165041709964351843916756712476904247875775790395879393257)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [696962762638974782829834699970739249890321,26122913731888301884435,696982703249649497592664569709794021098672,13694426384034075585432295147323056883572795038474402898258828425135539461,288967364488604090190808352,170157735154665437418877463789403129133,227297536119247087384544559,253228318989209753544558128860113290650,843988009397500809115655253593214241555887,383170293335498164294934427589270824533823187444221368,896796172912045792646785356143594001582907871492345452554170925939135585798211016,889374622919482486932479133810603420906366987922821029197472376949685138774705620,9410780760522110303660368590506009414337869736599497762473104308737898337891793389029,68698784500006729324480631754943670841955809019376,51405732627471275062316833083654674247682557092142483400370003369167027369699789107021535752052950527]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 26914456963563162595197855287144362397319112357144193793313814493024348234075900645366712608178628328702188849133752558871759312098482244120675392200928132025007002500978386078972035721938900057500574587242807774298217137767634985170101716267884581305662674298822431122894047723394833517980427576074394694232728464005938020252311846644509788246983209845765505489001203722229031764960690657942713106569574049231984375275456057270568702645492228547543920788618774676598489960002501427746303451327784802367600200136747495980380416279312772171421026323576989511545075380382699770527963878107158252609844475217436772161663503371586773195562075804118594625704653713251308154236511251319632481867629988810228924827701637571926351113516576994849225351225626908510160718234769775986726677576901650912911569978096644527424058058794836460424211150917060433837297668730389984163642220264924834436622615354511995923585906996240593383264069068859132994794427221011714990614346907001980089671960262837655666000675679089125059375086730023951453602118294086524611710466244005121191854010639818736950606745835847576072320153362710876605607217254490729362631371084918146620417565718077774914749451784651915406728993517003662964737451178305086620452456794286345874113490602956832542113262013869358556297097552521530574750161578374114342927234030652675895794208959040506394035978085730621311038402149316504244245024264878345332307018626057886378552967142412171874184111228297929824785435897835440920522486399043230146161078568779159298397400359973610934373196545627530773338331449925346177625982034314922487510408461512627692726996649597123290437442902617599481653803057728053592364024634253844576131816364800638508309767561592913089766189305457978756044491793355948956643697005352041732602975365806901655648344610050644938141514709955178323942765288427292842375969650496203057488130370231646864546270931849182884360088319055417319025777382874231573508736949478767164489766647881625606415099193365338392818491602715830132288252475491698481449786776501054273488226732785061486317027143415585885244728337396476725183014200335013520174786681533196136973957341658494205544300851467886910931479278715614941376933006383263015174688902700977030232651693642738948523926452308762338094439017831215396697345128787971882949011335738476921312672562053931734534589963986756200937710520475745359131345869875292733294469347665097579679727518206352666848505979401687174920273806664965998305781336636604406925799213791080078187467435968080737389319699626372460547724427437990057441551708750799076595449881637204987367554972944037428815956981595948940643668215993297118811483415371167985275842235771765034903096685936801347385719843481835074596222204559120811556866979479059140337396755394438188562753988894187974150992688627981849208580027028102965628507004)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [85080734133473633745173506402570389292,11154489357082879276976111860873533395333287288822170311733474324056786756,13363142559388128523635426865933759661855141807810224343611027262393173839,113996090557604261764815216792642132952836706361616510451513360166242205452112,2188925842863928054217504737106,295009779274655323624327010,309516889110017677432473443,261155132914114527249057636,115803243726673278302847955132776573241956062072432626571157785951881557854068,116710520044939324200875840613799656127783195868013020495576166763166613784440,170158709047117440191325819968521389947,3783299521305122734864689219452,696982703573950159300313915202383201879938,1897250679430850690965360584479208551520382355725357884690437133710348195438151679]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1107156432917988287316905309798263475429004856893180132882150981683197903601414304245947996756132266978837317732649337760900701271160426945199828456436985457099766047902123431872662976088427442570632803447987532141313755884835965742120899139113386850087340738334962867067546837450638804715799081761877527176014528658030509289325286905171910280570838463331918543066545617828712016843193151717586155039512228655160421393743824503469389000164086077142662079113648590729584636654544056048709413356554278250366207882026014305892484023714710792437298627733354139572183988252998740946204604810472049272130197955288524593477114382243860529339604993416592763226537312150108714270331921647458907897523200969810996466318970308121157708322540533676683067925078001189600241191928659820433583352120701527355051730024286294983146554028632665198463779604180377397397558056608928174204803139168243375858369850426831448687074781906679121155706855987936639022060003911273317759017525785611848969886976449554783146657926177822878505677253584676665716884785181450502300426427634680247106217142891124135342133819785401955172064346605469819912980475672543055632217740140680637591031906166556913997983459886567642748476248075863349193361347633384232418651725472290191731782671492063309646055577972615750339889358963165227638775912726450140658828410938538524757536926898048025572043580473766047058367539348375017396965527642358334892455478380394660917824292518346647677416874379088157865917938073366195752214805600146317009999300354986456663372435886579107896340585367995494039611980659315188530255626470173260990003340616394458890908089036192397603447536347932100374228474486197699344716777563541599649271716893355668062686530747750927628287347602426125728546987904330908166253843852053401159000115353240921370756696620870205500073194120179795763073118339465492944285797105097666427547492490302323321560549318692490773831049603739449064761369030508329792008708119473718396981922506482829049827762317449455182254360202167414903181567476374728777744564765126659274777830669765013087289270099359674111458223285985192405086379298467395244390011347278511791034733652766132065295610697903265199176641926436275582267643627060719979060565235421695537378763184719323669205709590682130298318303064729404305613544176698313240922824865536069656363154383373881036412032096299645034699108498201989444674011862891410724719890249775383035639418018974770515359295712527839741786518008918611265843463166780570925823242226466734263350671079078810334250054914524719473388388157404825478808280322969492735656432136004811680236533241025403378059706444167526315469459037213757995303249487923773915323790423123000688686398081086373117352711151489280546741099715960322299564563261877609940778809630766882062603119018269888187859917012670789490915804780436)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [28558900489821458297997686756886633,1361632001597031161739516565438385909794837688355972816380365117737078,696981373615767788967665741560503438690423,33913100087572523981766689873873017,85080733846266708632088552369308715138,1862084287411306759111644629124,115803243767124718241766700201454706407826799257819818743242699675584080005262,17850540996659252407963183596750992,127327862929283076124817813158475597213383011364462488291303949713720612585758521429215390,146231631844632595875175642670782007456,12689204976584936531971392094249951616097176006341545957552966063186460872920113760461,1393962747637243261255917841398660347644111,9947330288072729101806140964998766930301012185,9679176833416923408444497949905246373416683743,44215688136759866990823098378090565496151040739552,19229903306032594525466783772100908,135591316833763334302910348138618865993,80427056746302973590760540080161868115,112184740964978613801204787017484446013244801300484974449168825269520171157915,11419272027979309335485849679804865292444518816,1023675710514405512932405553099498145335721,1007320886982410251457752455051406848182703,11419272027979552773917489687886957117475047859,127329137924340031581723715639504449746097861973113586234808066960460520718666209568541127,231610352646949059032148144815699895444362448377661945928092750570205991553522,766334374218460323983894101374259940434684589776980479]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 947923081808256867986726413980102940498616339376286158046451920728403956337886632023294133641983238525083872279433942649563470800868155629203888694154963631052554289095819089845051431821965065057661945548676429081766646020848722634855501711985704441867306181406096941053107860969648825899749880539182573776959149324516651178666094872404395947931359216029692281837038065541751080378028996053149044453931646244886591836902499112269947778340546773517695511359509816436678507821058480336636149826814560975238843350369184401166759070949778305656883630684875825590691769592648094505372969342517609215686523958355700783090208137062092846318150096219599271977293525184883716154312811098013676938292393462545641763738487038358843064348304060495535163330366161276908574190056164499008230775602327876387854481891405714188384564831898754048557013047794873075563238297618426733041405323487274806290143206973390656240292806660587826642474956189782005225726425332714685901173659918474987937822623729801313118508318069693858833789959630807683590731535997402755632914752577586375538810589301899961802356811698675855208384963192705274090226832781225953218283457662574524281076973260480802238790658982546721529269339521224554415874183372690711238329150053050153004044959973018281806051691786449770685712949388585696075997054118781698036643656840822197608999640721080423210312383352456364302796028872138884646052431560499515033687335335849552492631301511903659660545898000475317355712608330707348871175089607716489521066661015233558838437329476660660824670443694506300069447998712502290843020560928416416379606376885081685250272496765375886666800344997098542162481147265706550982717238242066006202099517977682177604064589160560283891553525702017840348194106152066802246692670259102541837765143087651419656349756013485191210176915601840893075284213524184081685293828677387641421605015634259238529497229753681672932133809218328963977069784281837929678861506009105142307214693950764174444883361844351766879382054096092154165109524475096353479626915988687058116543200600977838711625167455058035631568686596919192292603188579576641103453236229624878346533358377558856590608451843925409782009368428661737611705269565151693571186024120344529493083273002977601728639302549947763535461890557884128638964680581718361975109530203689265492808281539605625723171923817815478321233822775287366468867748637356205809450895115433806204362658365955423025504190399123657709644318866749371588770423489047359267304066363716737036502706590398368789438286959474228488380979681824429299046226951632903861839701478711805216671249730103170317046173008391093630657016201286172371075656118299538061098454995239245616408152371410224782937241355008465821490730411505677944940837302799996331710648566961688761695585903976255147670796079115779621672551047338069722455706806788025553941)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [170815939663535137702992525245644458570,20770772142470139824442782507387516,1393918876865766270613911727824380323842695,288959394504172196780886664,2367161405736433252528250473097,766334008129285576809480287614196562318130034286054035,170161143778169461150926210684360346261,93547078051767582522187787124387058048439151381146,3451261556666706437808812592851895491977269278437978566177288734263979,91377797763477378010278218285345284565203506473775407010256163394769777740546,30506011840789780536712614140758788,30506011840789780536692823468722949,658863765047480833564429114803056401861406,4197832094177282898,309521907597321788165475176,3168001092075796836018831978025465296839937337227590511801685685193641,29856974733472189069180194777516970,7346465315647816456094875534683909405431178712268815724751599837632315405662626663422,20771623987891077449909866223127551]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1065280219571490207817536789348948839669590305521333006038018398684035217813928608609819833903696650439389401463815599235547499704251503253006338214030031518427508455075607020344967575487245017878680730355145783130319453355590741929367102800777492182772814173143897341020181030152318905317812531347984898812215177262801495814267082569914638589948523076343905506956625643380146392279453371367911561828879796221161260180979984816055596338484778591112044308995493270043262697151971845429226373253963791834336529811196060013530035841497207823420052648983916454081150552316139086142641585850112192200492519211146443048390641857969287794551101121024027898323422301560830427683523342876766488067626304183621169408504804511312023035908580839561550290656601320616669124196549219848390710518802388317927253143357102549038034523978452754404381677640113495187098903886664531648756849619106239039115167877650418517683297386882063683644837506914705442253797319243896601493277540571124184926219175782741434162116274244923094723570254145375145205432873101297999860406449922016785617402578739691963642356617621592560035912396356889335438700240349524919172635730718640341459143088733908763107494263373164153393652200135991012120945600161438625534919117053171011890108875544151945117283461969712069888557785685967946012576605534467413355247137388874771969406195745969381789264270586339814119213099784441979112286512547475132108825390855146158811814469683695333004657782146847060187779851853314267136089793524878466913277793399540860435153439715034061319102453221788925329229941804444903018240518911752486872891848545575416722469056191597206075065786630360225550029272987087842557292814706570986649988664874692628434967548660739708068243097657665315449514760355613335968284374496963621099573204969705220146853298095741121664285105878498189638963764447515016441119284270751742101647932001904435546611440000484865975445641667690531551014172183447728729488965617217744925241723103463516873028054361489373500478688231473042966256212373875096158548542455417502688981378057061922342120724226839203665054049430574005114920099455129010569716420779623271940883010352784951377420423118244032439803613791173859004931007049304758845609017576830191257131014892196799303425977276146199362999735936769964774948640751677467095220814873936868914921353401257521110941441928337585666614581986787706035968268697799639591201138399757962981896061510746277582804242344456126106794555021880125106849171022115975093957001554642956349783785992099298647753510001727181147891574516962971251749376071704049874615432502539759108224964345493196290889765395846678944178793405509720237945506378743919236585980641435366892505849099651110282753683385166435274376889127112147215008903141857630936990511977716590569952041986018329440603228281593702201802581502207491928903158241262689727629764086740)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1279545450722970522794575584202046189521936,204716121522546432317279392719275904019,225986365603534355321372511958849997846,8251945478917522665645625362517447894324890650,236611995357477056886263443175060720756,1938403226779879984111465297202994679827574,8251967260312400202859753954830678987793419393,748566919278406680660199507478539689577852102913160018184163307083577230432029865,154870071730134526719767997043048893615,227305210901653616742780081,309521317193286483294440698,28558900489821163023976310447590651,1007320886820101421965167302425823148821813,6277832133988982715199031736616527247079344074900238028089,6277850113384979818692331980632228194852077585091017887048,91717435091947194907922924723065134522287717404000,34643504541972847946087474830396797,889374622919469006959145558490706087398828922625354945640676520549074905180818896,3451274714273353141438256493792864396432350047632867533873825274711510,275159607076763946997125635692680596956,166172891338591739148200365719557688799,10142403245063246297677441790692836,30587141450186330066371035576192485,44214929807970631103403048659842687662385200156154,45942769056150800602346663748524425504217286469335674580186611652752330239]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 3152419705186926708847673464883735540410244267760893587489395135612554344747394369879808391580879079932045091388246533935444538048368183535183746882013069140122014790010453419079530929576967757424070660909302794471975176264768046743569396850308238202172308316544320912900654742974047278798662000750987017945087250581376914985005590334116805973091727205171475449742567502754017016817075212670145281973292067482301272802273575645976634619849234363187955905639539174641428880337418850563413705437391038145811133406281473883678480984177476873866482866165965151487509443300511705933104296322426864500149335124877304711405968325111012950855768942318089525644091755487571793603676764177508636211933060139526974612977775482662435068211024895991910223751201677101908680179100170035578254625718840999318569634450494415553742470843602600912426238906348532077712277714238612558144241075318144598392233566641413313094960917385388305932661629539896595454466449153331179132907512231795303084261791479664409541737129485438593067555099409177854910877807081212854194763742886598317090752137183066972683038609949300788185428260994528296673421102949312215476412589468041831357103961237732983616590161338527997732180293458846147689596468953664439422804817321006590902061355429973324648363285632475338669351084347297740399454965382868145439062950124291428164905250470982383132733923378874081702664656211383055015865423449486203719756556552334798918197270490222342566187998877165088192461618059315031749058981161062226894340159328942365291277495836658410388173488967438548001067820454611368274905480127972156683207633949192138829566169165832661046091604882332507618219820140450773226738988509958288689421286252130690755501644020617081892337098546343774988994466879492822014640569250391850927459173176429138333001228545926273641651826198759294446034895857230245071284442694621161597649899588438450530667451363342814134007989811845966166040270010687909681919037990536294154942504133916101630094178500930650414521894638597005950686184079640964820160156553952266575374128000293285774527453661638344057508932289379284294165576741876450495079728631413594960711932185386625204863194976521780607201034405187299047082113738028241079346876682935534443193457892551850285128576646312406294354642264576614638834309075045288478071741679093276877951980717266709707734580728024973069014491981390317947357655681291553279410467371297232344748207840155832717057057611410534664486272188730538877293144911520221668613193972267113246061169914524626873453819501920967627391852752302675900628904146958522224197819047970424478437427040371321090406542096194878386725517753501453571450028379428294279792060603563774524289698474167393686773818881761544694305049325337143870326298328527048024441018241322662489713501671244403332755949067067780825892273201313436319881963856479589)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [85080896432399607344208680686349733407,2832589371556780384488814104206,309521907597427358463643279,413474916154993170077896423,3644784427818549212905823817448,748565109806089061338264567668370619853376304914768177302226172992835607502933738,106350248156693229353967225722731286255,1862147413749195516107245573085619169283825,63167640322968270114005886000984343731855065233865908919453809083177648881698669110382351,1185802371366998467243487280112947131503200083369394789581687935609332517059055481,933838785186598426001796816734042244014484596736960922231828232808113546962554878,30993294759277258000902227727372287]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1055358259855748938936575604311596622730231116306930054030021867090342003997489346139970298428968516125572370575260919023951871461104150031172652198908475463185531765023712972161847833631643194467827049625685277364061168778483487180114221546067670735483982380589162227223948811998633872796859236936736097116261317659409668464361271623968220727081849943022515813550086522362723747636026941854447710797916933459560036225404182573202704164888552150570874973830222702424908944702145175599717774893544079967956195962527586926204304213212460883993059598104649893789805013343600092155004438247313827224663638035758347370175930618868287215686878187754027521167795777176903864918660162421019388846536972312976251797594884655775001886705133487422463062860439284059133495487664304376950827593955008711852491156317810085015670963991035773047642733489395595623134956503781881699786638465860043851593831281232324155545830231862608422352665639084950782509356353468597053266649456689616528764793045033404079959484442564704862466229421185144238178959369479096592516838966554556757770057562316870769164803268303894743022530245740347329006840973463388941994750411580390327266875480420528054617417246286338811225806766901167343196111956711738822965803080293574184880199580486173799855084152047238363303503875856148404523452861803038711273995865278343597515581411863924650058252629449156696087508899139547898467744199611473575785617342997352782910704350284255522511525901540864137239194282251500699509771330405628401196365761561181555969888697712612967962208184243669256616934090670878309706608882837832390202116797093132145234829604523946125963803779545916046223758747385589305614458373023590968470723381661042324075882458825951767871280910001437967977311606865404625307211204773318783793116047355596042091284414159252672422035455447752905110979129594231260958896878313501737867691299558183335987989158740883310045722782577100410591794965258735817469367691772150748366281503603486116506236522189977705878420830471355853710450448137708646480487657208556574977283265035091140891841141272858714153799232595172120292848298817319252274723273779718232977882679213756536092351640517373687964077873946915432705067634527618480719727007867297067023878694592920193038344475766892835681654820269469121088788894867520381605885338176923980810208785513839758582063739930649599983650539677268619090742496177987181986581402863189318539967324773874981583869402745913327257252465484178930031713746875744001707136807678062131263978316831401655115082683084845208420510174308776823002496606664611301642883733285306517821764232007503657074546337521945725606190249362317858290384901151508296153541530781119070515720226993648887898227139681653917461339941461807306483912547677304965971420347859660919375427423868030395868213781045732874217315471538292532336158922247356)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [91377576880626106120393623982955085715440393235413817642275368302069546110995,3050424500902124420003460173860,941249479229097447101519572211261218521478117103888786138954613404902253612126474,10061125052635147214813601842745614,7710878772724915216524935830488137420608252795135312084703534122775507959980033724751,697738128421795773665060330140338492932569301758182966822601380177,696978715322273232442685178436080498790751,7710886183418626404761442939031177976634355404414330685699632648060884466420330680797,1043025587280775882018787553481525033889042192631065169276519955533554497547635275883304079856,27747594198527414205361766840193521,2534445636808605972285402109789299100572141845174740240734555693011455]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 18845093877231510038366429431301865462695387546133003512686105400860714849458790786969770266005430125684621231939889891557688624323605522720826749064220761020952491100928733037202997851446393019647717499468033259399096930038086439841183541219426508756413566254623166157731380057074019193207840906611691375882201094356664933854448215093992545421606719425946491214304335755913685172840282017811947258700734534725021565027952397560491079589772028161001463394793453314289268330028019131581721612584584794752878112641488589952087553834600109186898904893218553273786467754094813389322198356510951424391280557552539890759336849593495549456494025213830576525356974641044203532425462604516142674012789219717742283870373317427979606171007856177205404128717765626254357580325318022595020595494942982131898870669952259007827093644239081927541298190095905109607448105423056394011415350701046972996560535731084783597191487666636140040272561678652131272802818728686655459691336781149735292079352694287868145736889443583309958762261987856858815925146362466820756913289101224943026209246224196700973185649071589179436493663490905206445240607726650169656826987143180166580714235603103742324064193880447447633826992077763467224476507173088600028234462543721562050816694882842584224456997621696857265208040342589084080180500942749540884277061110668812647157101082603239651896466769662706471171522920671440788459392513955695612816975487507356991379174997001244369703628419456472389966257495649114086466439760313090744495946612656361999378205907045694365118508298159869209150679763190434595143747242502919148114608189207410797033146037043299006675909365967334963274908458933809712748031899443106700627256971301121034419514467452026104451566197990109797221683987060368106067381568212204391662905693192168530989445969769046313336830946355652610730876903823264371124893437623537604021483310433168474251459844597467512885296493716687376693077941560075713660334368369603161246315134120191693260959309817262238073601032374468593666622357791002401820328880151221241145463420306925250090866243279661254048345278150583655638321248041767213598463932543737440359558075139340900762517188559425201670524761414590719629394906936845306171555815836217577908217155750184080460922155618063795342654358518887652694939816424133060616475085873764760086604032761760841380200583327289778680237140762261296329875843242741609331432823723396842163625823334826985130206493030045735399528375787664250223160636424213208176906471933528992884966281340388386344376960502500365937297095463764015046366204059184334751711744006586017998464202594973869502490254173319410407300268115861231343525134009110724548012004696549550385252580798738188903301234737598889053317313508131634621288610887690306634405883758687971474938022620876597)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [79292128867887865149875098062666531811225795875404,9679214949693342913803112556856152690820436558,93545918293216596827508197420268712624887538700919,680631866995914133150873128832839021384324,83084944671924604485621699283029643910,265987294922151439010517705,30830520495764186554722439661015755,28964152526570973050110250131804876,2179035620733156281831045223165,3763491271455481086040643916573,2178967913803419855137935217586,114898618029506745526101312800168407112006164068464084718624940737493576340420,919017397985104796031544922490637046417217872808868054288652572392782545140470767,1393962748367875472442148667154574142264308,866419994678261,22828894172512889917048042221493452621522764078404441644683919928196024611330107266047]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 9074481310162844041029993876010341584813790666491385976349053336671583510388278769677467438305764471589434510266738602788616272566508164285741912384834303733403758143319417062371080507562933559271065172593902034301078415503488871577291957359220879748660823349751422110570736800721230054320915013957900171410642563384064810880045179741264928618430758768634697312597441727990347169153289068498982631854420245184016360593133104357037653102467970574047185600993746344501506772053517945052510150282863945878796399926075624243245890275260091636368463335381937607100840481912750053232909426653678836039571593678131169131601384238218653486536898008536752371862677835133661090089634823250902987990856896789798923587480277026351603100148371913843662883986663964092194749545978490040213275179390803394087571099681919516534951467018047671073725092011014715175587001714244670401174651592815956338895442910716663113466320066457978330307225170435837897478758652458600639308844170854003832570878529538231286322030029318500053745628572756484084171708402541403229025238609972808200888382248544803874212873907192923499512591561066380629325493139688761490533593305432174692568249219404227582762880722240494653507227805828129880238131941396450865428645484383197971576710079448158311700134973500381079141782340221931098380002909906382108606276622509860598875873109035849302770078313933960722606415042823937777383504366790922691711580212988970697083582131175731596987456044301793741886513559824444453389793492395542609209144318815687788994253373807434028574011496346240849221341174918663120679018790710652368319046821917381888239350099726666781041232073358524947052480549072257225352287857719354172648146909906313163731195471026548477615803076211091487877538420617600555144759760036348189836952718388574709892873292156883737072240228344728554572496970716754388385227556563938416759189951526458546267421079253600835834995248512824560954923888385774436724969979091122423319978779419785297316221760410850699351984417931953907865160905494369708690443444436399282393292664105664638606282871272182089698421265563253737521938961588858342990101579727667138238116880949281544879959699871649789117370964213534489649674805806925673385021373542009516315161947714142063339426207542177248016881062464496820435680130267037951855630193996871442359492907493142489919767042877689158157670187554854633099844086575651443664999271800795630306377163982698249144808188339332699938779682167982081320612737955442363346392138094289903110314235912262976232283142173751459667698635799019112695486201891919693575233685211423107822171263326558099615603403672482404707749129493674138135971411544946190404320176915409472876902907342412888491958177975638461364265432862395003830830164017371781967886467235822544133928841319438634135573356588172088666278899196263844992336936)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [14936031058554062850741966722986206572454313619242853323137527473956043614590436529162,112184740938007147195861367839027284271695148802863133998950153612308112364645,309521317301526822622418049,1408201885911321601595530824565988330733961343675324942135822900481839921098806580,631621901319691976196587732371290186372409,17850590534816694935412564659426794,60155670045365028337732954520843181617465505387953962949669449497470223763382838817455810076320355839]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 593459658458779544985330040173993906748590706034318835004390921459770089932760034624939097241136822797924883856360137434023543568966057880469479341586024240140588331745014402940254807673240029512048880351484104102791571188964085355839882164450464323103921413187952944690320030990595503023965683474950445860583680412096445753928948334142152216720121954574260909084502468637276259458848105098379113086177235206331752131500009128547175439192982000947982893656372461501124656493506870765602831377178963721273236276674081831971352149125818227190332040512297675369280361391887712573262515698809662478653921892065383450701428640999349335313940113551532091968265173360979748477690825304897418092861353996540305754011151277724320565618820784010629084083959515133704602609971192950373303780490846275802305544593114233353605519059612332933724125387752775386361599239646699664903389278325655463537840142467892992697978700919031827354300782378220049993846906043888143660711968995648644748029132020196942470400034061375475811075206708924383835568426442311379223396599437365081510740285783626671148641800875753071567909269285477237443878027847535416441580319479397441685102965444074734378919694068976111797685348430344488164591580427038402208823863774171275661224906356814318210048924305770190503188680558107710714693443211068671237268774539826508746038031715582892556355299736500218611088825449400891800888819428875636084285363440559247625984446009450071758531118356706143764265100703859286566157281717843139390784576525191306563662563161926968614442516454756047660655555086322112378093422670687536485448568223694415936746760393474029978456766125595559445890103411829222751064507226616675640186739402751386901217529280026727981725037405713956816092717125664198511062430488412208321569952438672187815208190527770179260950911596167208009536512758489051321155164266092576060330845434325325446837670010691334249180821974831490009240971869194504400839124863016411155132831703081478521587728963972088765279426476880034692652074674371798958908065730259333537071758606336580457811135987402223797675077716116076979260457466826940947956773496212873605663844361797679750150980796977880229062806789154830384338948160613915042058634502815073709226769618488504539170980953911424230332052945236014305341233023669218288042652664914342838524988083692774616584443190519803442168707817860253511201205516950847239349755528522996021927771447186464083487772288303850618799806491951499117331247481586705578370772714819733976328497989003235888216571949246257855600491852990783601799880716967624069314269573497018205252231533463969110309621985724980559426219159149808885337729552215297223850371565451308219308674386505152351560227982377840044953711835812627664260740618715841734263613300876942109443775546856)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [680631866995914133150873128832839021549078,658863764641812804226588524073280242243095,5174360963117194666684139023187884317865039477,11154489357082879276976111860873538839851158023837585725619104642268026643,1307417024586530142936145745687,19482031696802539788056,2139382847946568092348486047515,2416724948111604731999782229789,46773628212517074228457896424602584938600830129950,2535586541190810320817108834079,1285044473919315515213890987942162798761764,1257898213499503969488221263673,2535569614457565370476894115658,362052786923381829428041578292691741006473500858738280998724687700,7589447145573384773119455244225586376160458546351021189158476006300719500290299156439,10304702164990297863480110254675928,2060145019929353439854069307354,170815939772488368565089270166217250789,1393934830117289168279579051821067371829225,7589380449329984078990891267534386789659283198594032478021147837768657293427710515198,460619628919076135833982975]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 21128866546090354276023598406616068746372287653192019990147040883993734511420616107903809577545919302328697638927052788586033101540117445423697397461661474080886952838722714579054977661091795708896682619758879375230990272356053878390988310676151693044086780124536125228636174156163955153615984339279151322083370673792386588198735661188855933680619024663969592164102022615529682052562949703999575858095772402678415039318011249060101709584273373668420141878204229542875323849871451907916409277262455932550420788219625266425139485676235708784310763739941116951106778492520402349730790598061056335931872092164283776402216361734800970166706837390203618252659070300058969218777537243277568559434674951705799731666478262525003508856280473352476282768598966565573216413640724001863666680336036658664606009701668354033188493197179471406243993128576369264947520403679200217162453477564227894554803837797448252108060619163282427531016805361450583736442575267099531143018833947804313118880908469246484476695791920585987568338553446929209275796495429898741892734299137055043561404290123469863484236467886122881822400630980964661347965806779311142585397276328797132464905629544067811923691425913282041146404760300427709006954081378665458544969258185544302303320366095163105104682973719694966695152772526505559629291244455032915511858400978558750214486597227468101240139732157380862480983167137255438172339760346201657127893587290061330238449596838198068431471868416452828978083739437272540848790477305045113922864486868195606819461976379209997525045681142135819405450552666734674299293465862919431168691193575944766968012641710547666132347171074556167276805595888890698724940219910887099743672865627676285317543202584234345489789183802143810730540920177915484816846379913895717294858402755258208210290447064011897025913187092833522533346969796027159982118503031570337751774120742886376907955046178989059181933791336210773461435346142900879498357613572281634617554662900937303916962105172208180495161593088088951647000518638814834217309366474869708402599793838564740075612074846410132666740341441485230966834575700253817255485699889832825281554507751580404506404313887951875134173691983820908576798709066402677282475846765852864993671036971007925309627519141545751731120549656137290987899014871884082335426881931686945946490102320039548398181968261747438117419445780504669715809157829815467039942177021560406452897310086967995485699426045445029837698669689726649496968667939852672667932695499190172785318025253826433956024776022524397125334090907953032365075958541899904359139835216163873071870611795159925750619646419047173035917456132189886215353720236546179410356940687296024884680314193963734504581929243481673129725711343078088976445590556250297369338754349861319396032231058081741028681262331639387938156499669698505772783490092247740651233770470435378886810970377969089235065523141960608724906578442308470273)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [222456519205638648858433633,113089366635173679972608016159407926166188379982444387460134658271491072874721,1938453072505124126963317885601132298524898,1938453072505124126963317885601134714444003,124961793134527297363079825343017146650,15700405264262248925558997399857179481373956422,3367337155829680722554127014273,253228075402195085529418194936757115274,189491567178317628305790786609451802452911489684082095059053825453060686948331748247886270,30911630298118483628291263470295493,23130827943342723429539247984872366042980349563444661934583491591525055924004683143671,680639843094124929948421617759633093220863]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 711011315280127684999441984195645887530301365750859380488429417157905095889876714709462082447586069945318607194484984540356559921514368074754740200220534396829105102397818811574587542800880619940182717795476950744957971417289181010171311335298208647122897348473509569792061920578320765589463175497181601766467484897940694875376404189945656469705520052301555088760749865496727369405595013858941409298677057579725553273210045179781394160178872223918595372555161132711394164432592002402726406266389572624955458811658545426800709059171487537019516008854208159722728409110363117224235693869278301310297741180192863901272781144482381972812180785627133264960864759765138427370926913432499379059929583151484092090271805458893323778140599320322519390305643760153225171653533750230967398992920594494725500209845281455539575188973748158701989912726645263976074245913187117880856541372584426720700234487535996558220280719078808505104909115715762674394244702607979415209080399787644842632272716003232998237939988473779713806994360879953582380702066032390291474393661846891787230679537768508363790224332271581650837080682462117119237081926218969308107624163366917344545522230513725009448842057984411705483509765181387935812922122098934188067577122699870920847001975032471882874006839478514186718699652222775413319335871381955201043282085552853061297115989415532992476983871411192253709980773285096887873478757189355519983049979518642234351781967975900892883126152439625788605604709593145897066048718074129732567653392708052822880506708614615677024714970360099111433114480198500815534394941529561705120036348676983645577079993513002075609161863592907699926621788898830715595653400947018670969379949348641449432290379199821294361797779965865005844686044828212340429736307820733422114995583687379433892626699234272366887695909087159389432902658290400471572411499531973848373574557879379253260200076386109097520218148106163995273992633954135631026155942695109382286293661840866505950974074691196759757974390726160482988421478369125954787339559220916888601736876906952959731727852932086788062426269494603360442294306513689128734212997339292574074546222950094417132865138106952979502676559510785724400594437664827631419674162494099438907262665527399144668356706414611279417070665098433102988559169532260922467522086662967893510220248913053296664540111434395515633379837858005850902025993990854080399502459857570770327138699890685137663854552139923186398767054928416823393128366414683677057863433246306116543753693038563276279499678827445009409042166856730494024810113161937647614281577935319499326249752071213217165688048786590767631538137111623114420843776678213449685856889582473799813207783587212266533850993207659547939222333051091106764600058657438475006459962269529347934641708643809523501810091853598579217991231357858229871319380)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [34388009956585592347373,30830520495764186554687263879355118,13804854325582724606031251972583942694311379462654229846863820310152633073,680645826161727565198400144518654738717435,571738715348848478348411919590113496237515107640073026,655987756827179044346255169292654398003161986235380497339561301705690841063307283281526020950,116710520058419297534451160511133119069802614468192996186328907276318740208607,2535523666421370264075032484833,7589447145573605723367304199286253374313124511499840604789486623561949351052451142650,884137278692874559704307041064737114250123515551442904783757939198330432517594957975652555775]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 120045363096365853036040965896530360795397720608664669231472139721142514072218053804299714613496541517258467378074979247336108030293573554299688774341205939804267358157109411018847648202351909485501228210301381359013124619261147307464247049859935702427499001885196121818519231690805192758632977788310614627839967122659895895098587300907124734643896923575918438456621836909019541327123276497246005585511891291593300493469913111249337334684091880307681285587987256104701672644148591604109668773520038288620990751524863869270688386013839591772908482808649399353574422093011843915878376386845233231492222817239440406609437461203480090135461601755576052837035044516319624938235487499792866720069874182521763309659115721898324132719062289192258762066638094836865452040898649906364245825605616579314731638333799676984556296735802300810425085208457021089350290994339630546970959827250995598442661760862639688287822931721132770274735528754387210904624743427772292577911953710713149504769846469197113927158369364004374914583829234067954034232755448701036693226226367132268649416141086168386664761744888240441130892262740975257059153202125029580506254992853395436627028945115332228977976090956147843104151798696409227210924997282623199925507460079164593059665212270924735013700293483840416521094468854422810632642479192821441139021009425299674097377163031248914051267634927475388833509544015221464137631820060283606857842409555178628305459593574735655621867955863684607924150620225468277151248850519053569155715391082683556167253825218898144956947349805100486676785014637840991146503732058774751759630397216505519394380567535286222346126535692296913713368838366280274863113624158155982622875952370772406093034832118714647378926453007108517099027008511776734706123776705793111232903285862964231908968947034930011664118480826295747316554763168552693348505058906328242496833026217441203936051677800625310641009096151288047192016860331873301474177024499751918961058476046624168770199084491114214105353203079790365738850438039323247688824401640738993216279302973492726174316106673954453437664983837328297856771395837619198156940636783612319332444431507203179749358686618740167742806251428045384656470537574021893115897715260154907652698638194820303932276913469819627775939624338125895555006698034674349477646205600389564084778747035058313847064321049038750840120154841904299574080058322693866075121866827119570114789086034554753745712929248598691270004423379347760920354725361437824431517474693453683567916233059498890408597104665441511524922787070048223224648338172734066217095975957948622353953793656990031067704617552719287453283254538311002225034755300755071774516685198989948334844291020463435553859389338758934170364090929422376276830668091229555280103309519803470625769843411214166132580350004070266901133848614632)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [24339961233939865276163394434915331,1267796893830737765706001865751,265995558306801545015483430,696981374021534855929305049270319038749739,69792323650985803661440166505418759598483134110811,295005647204031174551428193,295005056259517751550958690,5174360963117194696409209141979780315047681228,277818063226809448945831058095985024312,261145687928841642823146857,3763491271455481050865130691956,680645826161658229675129880873460645158269,1685162881540859937259674313059563317176682063312283880807103411150327,309521021829358086281649656,309519841453951931620285945,2535528505667036179848013307386,10373187015621025944789283455874575802621513321229201530367]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 82950861396875852437269474693532003603708561925079554050776218210092458008479397785032366149090102508752399382396106245440474928654887153245539813761408108123486972791997036356140278456602656681801367042742024206606817661016779205901609864793027598205407666184355746525729358049846132800283489555727708229022742485338922281385310833160702506051401691939667856717701555612696077336916617680626196204004983797450505908294389959596591747662313045179458976396917183778445468079876610989221372436155526005714652851379006821853556490512722612540007584010259071442693030242493465085043266049660914289817885884398143444216775944342283759364536126102885921140319596954835087889072423364196054103842119502344465824799467767124646352725890413360595530851221089928878184892271791154695083641079053895046566855556559538076691437915413883023410041726405889890069178622466692149258153355693871105448369715164906785875492954278556874551034825000054709701075725941330679506959102024226509082553855749256792159021568366167833986266405728358524736133261424348259262604876428225593826912723396423280483475048970477888001238371133075296278320590046606868576245725775082574942454645477605634405438681042423115722632860185857718467956880473694325577517696715359217557945862760405171995421990837298079417006976923331348788492566583215111778744774353077416103169394350933860809355901891103365628355842991346468666559886570356370128116364691898221643194164007539022148872180177248104869500876104230539619715471834354584842656778345644591765060143885693388346597092594313037905079665793833254708815032781612243107445094129562565888677576264155620928006200645705686742612842987350788826749792813073365899898130934017852917701941112218248786428513661673769589214775233582043529870785315905401289915149756890837206131250697490867605875401630630210541336277191768280144644373741037086521399984756345976674368152565971528155441501541179462875721422273346295739169343374503687141242578043262148416557586038548156061912428024786245501464486288715313283752658312556768766244051227837526675409565314860807391775937670983355122249327352448530937572899139492918379875800871005109701359586330056045363477700496519068398859913388245285572633844438439724654312088873834689327680170467531414647194767928479373116606941932717682883256483076583793246839346567174510244489133211862221009533381035826280328106963232553448437074034296834785653950228970685469737377194749665271344565776066681944012656568689844035511306959009328080930644877064904359679885874186556058326501083323532798820778711422974917295430374235459968358400120395331362235028736937159578328871035271928851521391435624061053542532418660226051478614005062854691620683849318171168975564715462708715001750587410834929291777719299129832906848058416351120474214406594114490098748212527983948490302872306785721766659408544240338827797165793102735899610580244642584918447296703429)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [4512044055195634851394043020302097326135695214932287839766,84215494865367667949183386561134353321444790568414430292517415502657034703489458252372806286658657829,571738714947331618935316737749576668665710993759624753,69999366141505301335393416154187182445414067839824047989667606436086080516676627232502593912544845472,691494980519578966802372150090267045027493,5174322840856977451371709639765039052998991528,69998164807696349535137776644630393459378368976227185165626742031390901655412850144315195974328934070,139583219716643022757180117654748524502697732759273,1608286999819268523461603746727038538999939776270440316808790423206756761028681502,1630466610453744371776628823586805530919116389795310313319086542533493559795015475,6277850114117916709369285306512331933640334888129493655374,1546350085606965687228981647318056264425314,207358484729416583878367584909435688983609595635136916652231778149,1608287000371677842191458377217745811767121458836638107360760144922402650933321642,896387344773470533794585789403346091009069202615576568762786240277502519268758757540614004659,495042923472416074684903319268619620942649250239583931144059955696039224408175866998462429648890288562110,412147759204782815210966592230082541046608087452942072400343564246853641175639633434067473585439506587612,13175087084426381661159059113151911584281930407935960011183359557526671769796838842344,6277832110603618435079717181105778250011281407727530467305,13175087102519447771168923494145953479550921224577519560533806994806793412381704871931,696982703006072403377599915781830193733629,24795396738501280456702,20284756968898734161355306425999359]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 14031849795881806129493720493294354242494863611309436552337639385520571260218420313579313078915186531158307653828569281891741141447542510803213831833059736856618495874283896640956229713763078867465247167533267640082673646880599427700851534605986429331744816394964770811216960885431456436688756254747203341813026081305932491454777138255165601091923914663330234451715916671181457453242911082044267639401448440987189165914330531882033479392243622209687768585142894254937699234599919296087703135340944839772140689289480622890430190734781194356691176474008978087409620089349149857493414306972401170833426669118313146132021124689351621725503487835901412134241247374915105754915624045218764556525924141136012408939970778653361261019455349145945023055846882556664523835724025075629754796797056670106896197713881158293346116153562590829810232814344163004542975523349528961186866669750427449157997690186592262303646630986182276549437992843137636560897339663298643226873742749658157744494455637632828805844318862822708178504618264485084130003269129380584346996891205635637248469093507242519486547305271398559471126431210692660268470012521420935543125093845478165001042455755930785615936726927623067711193979692489926802556012695071945852154847417839252883370190267821164455910108015318416453257347782062685915000267035049792404813098520909919081031645663278136059222991587517788941349387336243417089517266357027899166857432512422653452769482685193375071035471997681640668920303200374690745607866981614963571302253138546859795115525137353965404566956622489732896204510155655716136480180019590409562723546190452773985058117760132202279557804796570128010668232486942721919706685373518786669634975014501116835454310626834199710359904720915141494370717470618244192908646954392581343427033890702152308747613924551421763658759057150136403376680432968043503716387305479127620209957802580711702170238490323566016739553461692748646776661926596261983867093032385294431223871374105888227927670537631755898507547979936155231505264856859966490758769474441657151857874188519120582224464413665111908233982031811754870573257680864216864967063199371519511595734547465676967858981964196540966775454846859887810218764097653027842494047804691464674388050403708845729202437947146163657376817458845025828387068110072505200677511900235765600067615715892998089257135141056428273493044805419060940539924901761531025367786325905047335461154060573074686972612489082268789485226237475060430375813698650272044702636032638408178848987699113028953330386678966230326548470816035977514457450928122007614059718499774073505928107315812933174583527813896541501848193674480474214907602650751808380560101058701410955638620592320027095804138772229101106827119385098063649101070057194032353318837559251880972997424757692032005326085022364739433639974398376994329803638727561542442587659644)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [170156112542091316681658199807118729228,1862084285050087471287615643694,196324096657625552180371551114140045230952842772690612808364069704626283372673,34536232504480978460817,80427868042687119805151450560694214805,691516250439418738324179123966917217149079,32468539656637070860451,196317139427697000682546320950138617028229897549972875549294498659501907009702,658539489663877395575044701153540193057489586592702643,15254035992299359008612283017781428,10199841773258307518038918204828490320460017388570344959703270763355309926672209436860,196317139427697000682546320950138616995562125386957204048397842759764733485267,287123064924724095604334960205500670199,196317139427697000682546320953427084969650401945773886719919163236256692986105,236621812202202102685812492783981355261,196317691837015730537176811660699852151332968143564438689640878882146597626237,196317139427700293097780812903349944273187678565950307153982573169855848145309,216683068182629600141556397684493115807,231608142969191435891170601160069924424434935411040278128237428144827481088503,21371640534323473730171664109868785394728974813754122860574267645109185503275189297663]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 22082327916664382442317040240545651903347220497892730380844088480003828607596415350365307137279004965662514319525805505421600728302352555099007425759132174377133405475427613036518555030577186640305570310070164417288043981192253630854849995714391314276206018641955262096047115408986985453431630130860861055761304642660712668762478316855933477235001430653538033248749844255200314922601676854699799644742806428032268206090511935112596250643911054491821827825792140130333325818881474719070066235187912360981399686397385854727623557994004879092837250506798184985965675390779163166630190796163613261752217403905600763615263803446160145850356856621144337220440614665248857331256594697042754632751001287466543985420761484200002128930316551683610664260867722393373737751463720596282442429717297110906608043211429636775893825139296132042792806635286877740079582146530575654461200886419174168365680058520086977311707166454838026775610073479687952472146089247597487343751299287070500340186350970765621887545845905617303540338965998845572866823144503977112091846212363339349178571727420080222045548335735453834420409815862977210427239070167597970138797215338817517956378474927095299998998607309455273575447800680910910301069321843860627342730620184531086495139642394028147854880763089413714262860808523691525650738799627218581427813767841087798209971262551853360846836212876355629117368667809752118361050460869165966924523460469707235964526809927681504235542181306968899349352564648450965102557739523496637753998855366215403958601762097564997211855111310455860522266913961932269392118351829718017240816915320518113532390663487512282167954645944035260309899792710830013749183442457510629418602164958446086073234097704355221355661273586125838392675726855337308023155576890334301191819869224792676814533557941427856362047465192865154464232601504864292871243428192606519956013433688532661073368279438236717045103508724683134674736090872761763653926386662071806745914142438985528749016624356635476173601691347571808132139980939004528482928417168188113632301805626261541018589305180043142222366769337082274115772804495513551477705439549609757004915335172055000426950951988275566950862585482919049439660474163226047357926881728381149846866674047918910518346409297723232435761753259817969514387501952657471981287244835528929687918062128030869486455730461822934224233738630850740068914400601329773484892477560214849793233049048899239005561923377661934576010381173594791921153559594049204650876934843717041780065947982727657587023163529413295712404953034347362099606936200690833883378300450806347640912253746517972210019013870205939288449440886819495047486057765795315079941014971774860851427494920156349213074137544089814914185509391476015296752000605917197232889798581743679853134712830171401775757029163414376661)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [23964494559045044028631142694108717894966079759150049322260129001221808725,1862084279737208899713297310413,658865095573719212306296994030896693797583,13915551878117983154126138158633368836197265095669966497943493731370034002,22798686255236406621918637526410078,20771505123888708074341511910155128,109470863846507548865621422877886161431384133537262184488201312204740412728240,20771534851374907582130056791614387,261151591103100416586179514,896795268286375597579609567575980814266941743980772487894839261767447038784594942,27585225991437224429773019115316223]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 36883294997692852192273045437911053696315334697372026087082016132815688469413175242872799414343880311880448432524866370112712622524968793827526744654716812044837234142497267280211796808372533079774795264002659085476922624238507502758309175008592167642558302653314372972889570877920645225348810906125912181692318530714526865713286685139209985282022174708105075275436308267346413405252420548779324259111670005864842276021924478700018743451938806717559466074528334428377978212329982700574634799322224037214911433032584999282653988286191128569728060050061124775605849181145969511043517425897521502389513387431603448087807889958969909574718404325168028447320991234227444312002969000117985923390537496966705276869229154970248502281851488518061811840553527724711419406640014462976727517469539051654235547879721648968012020748106286146249155944793939611651047704326807528616102896710166684784622124517560180902950607922656398480164850833232044022550834728960265048001577468468295239166504447300588677125888141183408716331996482266562865700398788189517570769310188949304652258892921725427027418970406280817147502345913694075143757332777797654042752947944752310237332129369495648405024147941956598830031889856744221831345853833881146727015402631299783863659606499646679330729162195164500621214686235555902807350939361429269098907119279615451725240752298684900503693023988693323583599097327492777902423860214784401028980041782563326578926436181385025380910002808307420339056463267824489689252973640561543214239957168940042069325677010722996516780892526157184037104046099503243967590062489241649504393553474232748594897621769107943882005167759005795917000642782091511958336827742426239551034234040429496383353191696965575443836395224064213065724092719002136219140028551566440150973877446619018546473846088748497391870504196318740482014023453547656938840661010361998890361538342528521358337309483937739070929611703798533157747643683899947018627995042290580655994181264123080005779697256980748934266205196881218605527916558822568758577982801468420636221758075141617739304760815243606232775254199264092511185099101110584608175795724247065109331260498506106950998473463109914060138643097445741818298027636810357534789938415946182382082284812160273379713610363250440772750057794076085303477240699705512801871970549321172416999497172182445830053949625909160494584139888650438970576550323858027304477646625525271115599760027629047783720891774147346312779107879994432349336031600161735158578845016566400723559731498295873166660291723397435008914729360576997022104698538904178254256333066898735798311525336494035707398228267100710211066907356364170038026673224812603730832392035364004295673482649574425096929276021558602537819154797477520514297021121293912398718057631116392096169574020117056421604813899912237356728678377348221983820)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [3109858921414632362678894289967,2060145019929677868381021692984,1631242988206558657670340282885524055829407774467202735844896190653675,309521022099644417903715565,2060182498991701489093278459127,286545675079834017578116361,94768063774,24295508772704381562932080883245054049809228116024718454940709457177503116,23853797006509785480536256508059324420852357141805813715410307906854348234,11154489357082879276976111860873538839851158023838794651564822260032366044,11154489357082879276976111861141153229410582404774140056695469185544906221,112184740938008793102324881515300397678111816337696735320253244836053468210687]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1940838276287829684836198738115416350921822484376537171833569809685970084166949569309370921825585115460043209820576372906747361145703140484499422031217584698585645114763933379114631623465812737791838894954701408825319233982413732362491387819997136845138686385395020120254914425614233767458935417509455170831101173266002881009330895776733610093368745336374473014908964992284627575763444206938153473602761070018904182286546369667909002460344163835257164961440953934088262099102030461068335288355829288872820861183439169774509833516262824229288005885097995245759233216968167132772324161982639103153799876941178120326380504876164600089787612809742842508735423791652611322729597429573479730063256517418412041783943191113699054570389464764762979551737172642634975971321013383778444879313641901461385622824863653550049887138505533511944914811206946752679120935560940783237805958492694935575632439876986009666274982898004734862984103961470520621893717418163901769906513051088261972431638450538170176488905039965269320644671822965947197637245561414950093103120203658178207956980467242548166024321472121894423181890023772678878605834206987294691024184674946756948115842083339887534895625354124911743958466357302726926806687582035211518604223403754258736453525327681042356839531852279497966433890638973059611326839636333151043447309602862407956265103459811643758567023606498655112659832518761632145669636974926157536671405084882139254827185393953160511156397172482277141910257678554289958638493561214715247067920323019038192309158905771805139134426117611595109728803467044388965132782723799240647628633341401316394876045623891318634961362897784191621588702159846874665263725267142578844693808257606084678492923381104916783801933087067056389867439336942480602774131486005816162419309854908700552660388933535995846819527779063118347741066231088477454473882296321250046530494872280611296150155159147558496348065012606254971104719233550802172862428324438444736625792448911789656918317116436706552999217687974638370017422889109222129440162753339158813636415069231642437304526789025645693933076255826188440989019110799438108105524839063739567390175621919981833498344950554978694685689344948533777821908650379123608714282771610322299231958971781776034461316214776000952019015364737578932162403390690611465615450269708139851176787676192456214260588287092002484837399253496648153712778423274398594254435482837359030985769752082699282463809335599830353238856971177118246104479875023322482329839173634621667095674417910516293876156931856066469481742292864602228514730915838799712594624480691996531115578290139617519951083340783801031637204669168418317188711003840976542354052404471789441932096494174047797537620061452098926533197713568740667417729630679678032929316320581225818441955509981929022175266141387500628558154268100878415548309150453692049659452)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [46773717312050034802692597759863117974975927870983,166214843944950092985870120836400074360536903498100738127770576661,454574999820965605759805206,309521022117447692461958936,696982701302320283691474797989647942182681,3783299521305050712448312403738,696978713618273499355357021874203723982619,85080896432359708217188662077546981151,696982703006042657753380574843540115318569,85080409565402373894641550811883792203,13363142559388128523635426865933765106373012542826848683442375198368753492,35049202243182610560976807781361495,16999286645760536851814337446714365175375481552174731845344225403086452081607584147290,225986365603516221433988216122044475294,11154516328548480235056818322467399412511973578871268634359164687727355870,884136283257044282456833132446196963714298591030590469009742334356171390830879969934905075711]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1734439723375010857023657692845161648477267309994785121153115888504496552146369684168879883011322284160036683969281597981519786152127476608563105630659215132669972319468932677942921154618431464946925691413028990375899927364440400146092299438005528491881244969746559094582537329761131773647142619338722303946472167321227078382286361225591625828362120549127664776417471487810116575325545989818215734091940269329104318701309066166375506941974524721285121697129027098120624120169561011147941025739637141941349854207587570261624198711455772811270851266617297014403696513007077402496635465117688098123385898432271127714750686090861117220490747747693448902137877486161203101099371473627580346915623225057930108497190676169381195008900152404317554491275212165655749156071002904724627583179373506784493868837447658048265182575178912204776869607005431746191836067656518146947455006847360906828206789070303967104131553246986234249434188591055664691796130572974861615513964230012600526686697747230901255142626607484273576631195667647971878204627697402633084712403769522722939982099440458156575620178969913489960885869294682567974211510122580099905331948436046969611602449636449615654434573337347933642457100941967838750868010919558061165153579712195148755194426858619457050132104006830586317483673152758131386485039884120260600412084353842396759097869596946818964622740383370578245002809389229713318091419684004726924967626459128407123782603047104735839840721855926124855090334883680673476411733817170144938750789052263573933133926374512076158792031040719602902176759807960086183856636532951107941618733637358926189490696324833124375939284738708907459306797781399577268747728573369900290383579126529169592343019931501825358610711790493193254870318757820597374258051750226718691349449678126287309047641349272285742753126644074139221841380711204458434402677561001454663545140495921798586622442879372389002549596317253059506055523320304048867511112569192636518965366906134684080020593249073163936209376321187558576058996862790179435629791591310679830768024566826308391531382185708915183048279838292177265922232226281455310670792905913118043813955581713545599869746890341324917165021190999793002097537375707321689993310226531900516088961293449098547531699070910852663689807098073725011765122670519851551680009445433971377999287083899383252140149545757525088603841709694227428287659274184215032754671798839353832013159011539217796499149730829548282948256401133047326686996313906632130428757770385633003722424209210772913083770508191693184939783287057982192413100525144949921484848074403505056801625917401606275126763753459317156844779240008366533777545056877184878528173737605835281160574542787274805069828518934190659760776780012570860602989054484588312460763709666354866370457718823305205244383724084134291832304994557031254423516)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [1361632001597031161739517234471633560641170187969089425917901252225053,1361632001597031161739517234542412957899330967377884037849996465432606,1361632001597031161739517234509745850674920874885400075536546717132832,1361632001597031161739516699253748795906214791111408016382068980344865,1523403201537956098491672133263686006692811430233785436981227937753122,2386233390602916848147945672682313241764308191008373044627440853477411,2386243263630260775384198602497408585867338087423566846106620945131556,2547881174889680410689018795844191498408462998282958384567071977662501,1361632001597031161740248029924457180999926298407156952988842442516518,1361632001597031161740248029891786749975350090746143670075577858156583,2547881174889680410689018795844195486498187677995807593319388785305643,2386139596843149539403542839438907472785524175064031930575229982763052,2547919022900741232644050789591215945033406834429662968420211827566640,2386121494886776571921016705322073714366640131747419657655684840974385,2547881174889680410689018795844199474182175032743426304740569626339378,14246889622657264517202595774097441587573002239219510651281984501011605555,31879288692395890239541,220754732801520181580539622922987096743501942470193025699483248472001574234166,27156814112127991048247,31878297830102413666362,34241048387993196062779,223463641323122148698964644799747644967757545713061265572160382528434569635900,161040381697284181084510897423159093052249519920768820633240894806497540859965,37783183533699854133310,17710892081741086615615,343771901384963563779345571016360712749326863712747003754038433259200289335360,454573966370951908428539969,411052636684676875802011715,1408191036918608576811783074416923447111004570859308841662743864849629791855470664,411052636774753270959335497,413470488450011326329350218,265981981647278481251657808,302267466641313578116737105,411049685295701477432813650,3387157494937410473054398376020,1363679828814375252822575842098858722521161592262590749642726437437786440585078869,2139411868069124898237791004758,289492702812322425415078119459820189381809058001031788574271136514365500581975,289494359231440717230595290641242902851444745115200319947518947515415276972120,23041728512206097356164621438445658,3723878398533908750318340204635,3525783811222792113375952398428,3248549315490802066600730978397,4278467070700948196155867687006,2223310347214740127419214560397133074864782887455266237841141841153728420795017311,2070083603224962338983527737440,1267796894125921754658760255586,1040019230171691080839106987120461500541027,17525824365341722594201208133281896,30911660032861337989466492813600873,28558890605644399886687116328986730,20771386279225018552927245278472301,236621487644023482079281198804541827182,21370669623073143865100557428968112508664245796087431100353318264492175356422376286319,5665020908974968165121436013098051984715049073,80425758533430589018134332803845351538,85080734133484514815455886989712058483,85080733846231645060448782714455877748,84415795567524419673373689532724045941,69792323650963870831602246492302092579593207474295,5709682289068607763996931078269480923042736248,5709671412660775662653551661583467309410609273,57828314430188008564460977928385915002,8385886066379031834405316965822379625117542523,1685162881540859937259674357661063683529026371667373886352567530842238,1363712396775184779361583338841675726033968767523106710112490087926287936633596047,220749432300760829914604869104358925716380751848178182684236835354371357305008,80426488769503384219310991888440158400,60212082380763015047361,111947933890,873017064450243,59769360522993985808581,18664317323989897573518478196583637116485487286966058971016922265928493255,193450859274640665521842379,3109858921414614335079802824908,2535582907033158461037272197326,1267796893830773849479407364304,9679214949693342913803112556477848120145275089,343771569939379237829379935380077232946331549534994437028072243880412007524562,83086161735366037685848232791871875284,109423558166604381536199139503048706549038748398557702231534974398656317814962749970737366,10385792185696870026214208710011096,10385792160306032874743317551573210,61151384498883296907039192653349939420,7771602015993960870409880846071219339746024795029954438776222662776645405291384563933,93545249053028080751416586306079157500159229192415,691518244768239767417667387265196460370155,295005056259649692946295021,27666464563740470516304002161862894,1361632001597031161739516565443830427665572704980312647728301093316853,1808323262062347366125037514633188265668569576560515399742594061847261422901422330,295005647204031172940556541,1897309488384124861557812503113153808630381215327080363505144253578343243569064190,28883785502748979957204058613377280,1897251586154894438015743948724036203714151303802386612692317197621171095834093828,84416120086069619899548297712387516678,6277832110603618435079717018806881293583522200899786959111,5664901122933075807996443776307065343162771721,27278087715277187696051207047797996956018372222054318623001509869226453259,696975387951878086046796524675807601912078,696982703330561238008618091037303050889488,12668108303944599452461950083371580066676500754,1304426846533390891627277776397546168873107982410842219022366428393441406562232597,10304702164987346168193954175969558,1856687604563617845159831013440524493941016,288967807390610255246846267,691534195504139665176103415536965032667513,109418822896353668561951945569892460546973025796602064198326007805750114589310053202946446,69999399907456917641447739871824881194059322501152322597303279724743750421049111524498312722286537106,3763491271455138766296455211415,5709682305684201120033085184072376778090146201,8544697836588016567095942766363428295129410607755070756147616344088478042814834253814442724845984,7771424134012170206059974635516237684003395392285340399963794224474325633452426291649,933855973847867140911765297884616795251176436519381314948628357606144535299254730,28640030157249989430477396732701134,4129916686052077215054167697873,14207278169914258500716471697324868051164806384467819113427103402393282856746362235352,7771609407688102814700690340705494053788652632414196026841821473037047945249748576759,8544942311742677571345055031776948415821828223853902419607526388590892625701852467799863100336637,170161143639377503579621558506105760255]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 59865496205029911081219640841205884672420608215447612570365135559915277807101554411403023269865593236225192232171718072111551954339158137566991090182012624348006900471328526164833035808020548714881507015561615401637275292092880418702742675708043827650981841249874628040796505249126763378887830098228911706219077559751820739452447260866462538357493103263165347929982138216065546005155412122027783291525183046998491907637770330093687578514228109665155167937307528260532871943306111071029555642094387368667665015751997567544536927610622557059404062863354218594365173927850160043910137237690765067652085926824211181480343466128105757769158966677350016963850170130875368108071636956378848884743642220709140773311371263016185602018401969887932332392970308419671033134815783022786789000200178977003073624168424068130442925676974453992311960974820849570387326698706592794616543090077775083747855568392582713848290703276434499834219179748299646531427290421154819400200375519356366569252752565422590844562840210898854342836281179021618602075324455090012851114619752358395544697456881073706865018897487209272050691583876126182042972083868730142366629366180393354614864004797517167467258940886270117340158414507286761050578866760826756794471940159255942569820024882401613737798702193971872703684595244105932740247861437792950980473225610889592470465970563857760642968170144817116258168726523105310267602605907340326921547876547402367021576311376514504172659722424607175690666008483577638182765232833411671482199719974347677996835024518797862874630225791299994284730344299509728017220715882867689870303623937918564580414618619692451793543880743557496041133549701073684974064972296608321880764627851590163476649521604128991331688044299189543116531744000486567903084676151062987410912759350981723955701227048294635077262825868960033258126027215992900347314048115386948842266625975956053697053106692048569358340810913813255328693125605306511181809306897785875900849731537200262283420217163375880383369710530145928477183875830839300799226903290956344110259073636133556180315189051267319872080531661243471418611026816879234084870458027373600750746928396536922981812238039937280499113053131207201695467060320432443786923035018637299849255067512485298895167530071361608098630306561295115440919887290742663565539579392383432377196464205606011255843748853852338198733848441860263556301359518959541015969254560454721196483224552942183126226715611683071426543744287297418250134714512935732922169012440868528890031221520741669890937013579904414052438613166959389234815675900454849867121107708499302956140315918636734012981370915887062229391914864507424242924405983825244631079325452335446667405091372653832728741656762788638571281603483156415155728070656983637610007451207888404400511564256683322412520108164004900542682079850468735017145595122345348684578272573759386676992353593337641040540159600805082045817619943329855179169298979109068112962974189213555425968014288705505831006106468502949625815350981396675184332431432686705770999909238023835116479558997781786912566058736512673387828226671486702332908138683045606801027567951647094938011241454345441335570669855852668649507110260227105256933541611151093298388566553757798255593257052251495166570676656570672374875182744642772608249331439799914897496001979935851482321640)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [69996295656067093256650678469726338238974814741206275958420799908203796746706593608019120075829307918,295010369642523277441133165,309521022099574049157311170,14136138150228671667828119522954812305536019945556061757067264049845267263,62670317227367996585176529480384212434503300538450130081749235047648037833772850250672965,3377253974623127430855205382982,84415389701440395862944139813273267015,1734216324950316713119759969102727125284652269606894156180914738840464392183769954,926428091696293032538653465534186228319101189492433394771919510785948091460774800,14813806394896877039484704406481403704532879937494725979737958551395838678668830469010,1043025090139775841284306700233334766596267607307357155016015973407469181888686651977060477859,956070866651473920115736658292373270994311062041328991051058143369131998333529022,11154489357082879276970123358182189852044056637950583715157281322800671721,169597909221091575872948641128763683968943610467402072033465273752006163539413487468047355,11154489365310803969774611571588394376255082129607504141966209995830881279]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 68004230113763219422847040539528833460447806804285316865654682570043466147853432663079079211494926590395323026566084246130822020951720950946941277538116926634682620950296200836395000852668314691520623380194768954550634176030861445630756256347837592661233957241908727961338539778625723649277133569366648837502377513892869081572988362922277237605478602329034319048466359602122300781568098279219200809963950590320038202923675944628875132814586181109778747958895194212955288553634953390820708752404754244470789872253908731898490470772519842198314144690946820087959592192568848284295932865611178766010614186143856519956468642482708828568736683492690933775723953776413242461685075008220871126136229915873094471333734911817663808294896444027482757960844291129537222429321376667231514201009958408810753778524145211348446598287484873089358537153302051020404779767733387138449822881224215351633427672608441530633488743395705709824454993974441089634478557449695309286258727325102474264969020619779803208165721803546651325918473730344662937658066946136852499861669725801326983723015659528656412236289531319208310756009471880549806436850653483895305385282176324958017755049090978627709827263938398833811534118012099122331188828284107317548410563350863325707523666732872121730023537063574409752833187685050969570654432979528888946835908280709620486962691459160277422255461203583681078206122625460053575870904809566379761424488489987647669091754742753549880968009764116243328094264557827510307721732110514159345454543468671239100504977015167438204451019668369770459072904160204506821486737030070720663307600412642246116670985613342230907715100079936466414401841228188398466741135282975757790535884405035434026489127573299481556562224577540330825436696506560236851100839941404689566875209468312526260851585002391462023159914140292524112129357414692783139583505593273908155240581183141836134938101486111709875885918188779985901945647541102042651215378842072218134596163119288467941370235082961833844406133620831723105765642836164086430487992300219684328196886861397422118251018185361267746265873091239067358453899941486592935118986158471110418003451760166745622704723612052465367116376034830611193208569649351577228236993519464730265433615538228425474004561350647395247642347742626580450694637717986421473096620958243120556063538679229638370261842281719623740787421877762959382356503265443369220871695067678409824919096125989475641016411060450775233709205423727842335281501563407178877977002387216534027102304162042796970853326609490114176232682860975987209023298880498141648432162608192901892389368585785090028615616381894510659216261685551605326850013387365985985838180503151501697849127824902613615754910679159631693791135290709999089268015723294149506045006564406599715249115123959843250634719336864338165815858629622117255305552122053475536464399193)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [68301144641316311332294777677521156655695937437785299752741928,164170043271605879850754357130708020418,6277832133989072081520014441631865690072561380982132632839,166214843944950092985780830739995895333923603773812036014971186517,113089366662145145573566096866600716892998234707972078015409035260546418634127,79579307235657967794643342826241441952990893937850200167838670693705747236099634325777919]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2037395631458909072130429811141695706604154114883908449267170092898333792385020243125934043853889965684166271494516583300446171255475648446907799935494448715673712666304462243559856784536567284533832893542408778659780943524009282185596350264476978772555017373947809358882316201116570027654609721626882307830353930973464499033149821419614109918238100491554313044315477170591982466242129895295132016410153389529822522960676770323867281157119705012951388630572017984964487746092789134904855679448278232235617398710624340915182023841683107539439589602150892097657491263301422043980859573500729759915773315001611137512095349962708234122812578298672572695452207121843254152869322182938874647106411339576290560932539028448776751133039101579176819799708918226421895945968575485404753548049219621516523444878373118240227220734631410395988045772471941642953450567146911275053902042866325415487051960177403490798560842470847969808240862020690195519447868755917808527219681609743258397544592966703596954758890527413116470126893577216158265100208138763112246067296635397112314254954329650715284127837264956735850969534665234974214919964920003018872319693386762622038595700422556702854797228449307048508599755010084831959090637397823065978092865865982188995808399395374555551926059545834918826730835113062041037953745371714553268238929143510519922405892078122723741361189461506218275998264306658865439847954394128120083945183118323322886119370965615342021651488724552607226774514545349037373150603166530310436990369197538608945933896047384425361178835728768379295946405009093672357167539801679554865121031705008457654933492287041067327810444768015934410475709775813678102337675266235140870740286498833662440443089033703770277876928759854440062926072121501136179837695212350042798565719942896341142084806769780957755051740989973196477660813286940783146702532286817939338478038799215125925745452947334829270669423772612387186517248507341774554627867731515764208058399514762556568919280567996282927934583748181104184742092362351886877141682616616935997342579970935390448400009219135869541720242754404539752922198562757238234460488923332678924355254815913854172097512630065093647408983674091570188318896558573618033868012103636252236432550606998427722895852183079370281660095809168334915089234141790860267425233191858029353507680602584329528876807336432403293044736598959561348624991422443101480839515894767263054463090329576298135297259891317481818309553739066955079137260726410099135015669159675297408760056788396404861622654051874584913231591151454402396894637978830047351159641332019122315380753156113270467492041059345080754033892137801397810381656076134141134867934568886468897933691659620123758272066089280435404738182695597188350454297368169435084779916375780057086027809521397268368933542049112034918358983951983165890071105188)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [227305209928726561501769221,166214843944950092985870120836399749752850353021859055370485526506,2436534405707068896059181264876,3179184777706134166669339160557,63664235058546186205720539412293490958207699242385796234316464879465504029769323014942704,295012731402225464567689202,2198847497065253061516075757555,196317581409074182290062369258799562950125378480142168935356179775604249489401,48102849740376556208166255944819547283129614070116730828651003168497346725488248861122087283024596390614099193855]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 685204793286993553125931481404718382831102293525759615589699681803672429693318836244310112795908978684616297007553052659430507002610374304580464094096965162496752488608018914941576565680072708689958052517454615781734098536894541593086939577128378899343520206082949230264696385205953650832765161012011761144861990339694971237862071948842642699395898915907878327440990540005445143933489996888165701924615288206739514068031611574264869718916914981848030229795275840571344535291244150520946239222532410039114818306838166487855653545416863534810275001537108713780009724841642300177342633349319836910098463147901891678564649271823441543027341061485905300850957588303887730186324753603015576341394150582102098996490799831046778030335024184032326073925081578942385773407315415729726644251698494400705123101275595950780255887129610330185645972983110817484616184922881526541637953207743470472617659989854356470830626199585499505072283824353422867558913729616282325614050884749179490192311371118449495320144733412121464429029280045014368322504256080969068874890263700478870129227941911317361016979920145499474163492897427957482392228454295279758088861020483035494516886745738503884468516914799936135920295223524854152434316088456600988148551138948261659105281580175595211592029165277853394840044970022130691150585934863086370793425199594152127264472157842778257248105395843654213745055923030146196067434165431578752557551090585086093313927664283730255235650047495221326524838470079289112601096995247737463369949240374222277209785275316515442579806167304943969389214545356802291790306879889890191405013547308026295149180019637650665602740125439040648968947470646543058800812577849341735164002889152750282875612254151424263166701166652693585833789216959253626671206124736447708125714850300746449317369720035031169374327729389195699125902868402688932220237185417110828844054358125029103094405519718633911215644021586773538466610686521473350433125309959855559484552373577264904254376646763169171895072344663438659784817906051998926934851910790835100740718712343749762908074491042074541771907064847826239875023705026407872900747019355515478836353026702035116492616586284938744102721630915186699101913993764521013323662358392881630095159422193037605378461629737443047839327817085830636105399348426308491495087080339866234349881245943910751563044535203699206678843539780357240011344947610638554586079943641824679123973279204078977927857152839038848581141940870639757668791245415654270907200513171548482596656555844985352830129270879192460912267644228803332722090068910978616958318479607582537070636486952985978129208784236823475970065567983856044667672914297925847364049805374803001859806895537179602680907469296085980703103725283912267667105431948228440440740871380768124134881172661831221170500592509439677395532199153357993533826195930200259912417856)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [27156273680172707115081,7042923299428073984627653425906954446945053543381710876935751368804724899398289617104,20320102876953016821369660775778067233348544392242537528238606196005826773,2416686261009979848927722762462,230931693194456982004691177,2198842661361938574202359804257,170160494612280095907264490448736153954,199126341333808429891398949413504352008103169087826943485497471347,960849642111849721524388820396153065413067162312667522,46773717415495873940781889806878027099861099901315,1897333002909351192160247229468694812495832829268622060678054847391324773166510497,2535603467923658562910819873186,4288302885413498270775617024419,7710826897868936898869386070637804690921327722859031169779578051096724928705161490855,63167336780955669316088770997913157739922047944171946526322189802403037276830992028561919]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1049777682953459581775721579324344209684350035805241479469660901286087444466241472740078254146824882215110863671593329873269130168732650623225682212418044067502170453517569905078426135740541806077872096912781173892299877972139251252031633078407726923586851093917041365892929728912607599217273414488831314187516541024942575164795756317719324430685969543896430142477049983511310500260282944978945532169178487572491636332881000890356835654087334790580812642362021999958164002441179116949771245007210593530227907390641766847290543856174805218079008937160202639531857522949448565375826698350683039144763448379342234453232706144976283888884101346276518738696693020476502043099149264063593804014345291981338978676353147039410244999898536638593228852077841058050708978150751718503621270849224740991218253097635537456264779533713292260610551705583927546303030559721183145473133829646026806737376103388507271437682065509703644633034984547338189527382716495704369022026036002261468586814315991322652025988013715629248412994050304431047539168231320485062042828191664437887128799815814932051442987966654937193381895776447848844819444653959679463959248554649209054984673961097963194615506154571457031585592869878157148962217009713813881620522944299797483786837986043473238133751213394005666391558079173761861742724120975258579561398239875608793377448333691797672147398294680834676780398692327717778923723957000761746160223927163201152879408631684857529605706319907199502297121007042130037064442682331343986146238432537850375089021696601087698785880538949398970991099188108223324927732568252113909501600277593781809871868371643239685198360100797717282362541115768589572348949489637085152755717577905898074450440939587966663421770144067143606861396831996677064809442090649257224757293453774412055249393161680928350782396157947830013346523672325668350951566564337139733850703519081733915605453020205525501941313784188943191128476852264449703792469655854821073526786697237755275145236091241071946105067228424017567076328074107588415426033778569491552416357659223664888506301396972438586133320160381581630708421205892716893381068157237904345787254515265144387332156915233682862390302047653124608722050508715882445909938606802774272275026625261630071396119972163841152898413534236501963608147690044265112406813110336503096748273889484622854816577722750683593261536148484564283870397586320307940476674652536880758855700469247632445031396681188046326566667303987975621914749763697491426119281726663832740897936645509779595131537380149025705207259359356992922549880761778821476039803098124573194506504987819543904401614518790904175004300777241530240800506142377713929194742170265987465521294905264360598945308568719576406901080065686703218926236629820916648801289286162180587430862398947709361511619150574742680378171974814649475210254784586440646516440873575227744)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [20771604043019327310904456864002600,766336932425644071433388163539757647185888242937000504,166215245851106647179377352036049628681821875398284231973003227881,166214843944950092985780912411087756525268794734774743016170222318,307583891525979872879600930695197910964032071308407234029412553247657749017329,204720340303358077107022993012211512051,3367308141019678125708656046841,696973396706349784441266505570185579655931,85077488393303639970873769544018359039,62670317242206572668902608764509424364962809759027972503372376279455391721498651035595527,3050424501787622185336264356616,115805894091646716067968829419913884752677996967745019854908676232381494096649,3050435389646270299072333771530,521531445477917594538955701371010898408029685122634872088556874177626264457494774833179947788,15745594767906829553062685224250269017535083282,30992779738739344375708780486062867,85080409278191818905044700130189013795,115806115271055755390046989692274412430049725778108923642629301092052719792991,295005056259504555800032096,7771424136726820333605147269246949835704353023891205897621499616091749064393281926096,14136461681108615496603639680167117593532868830453755298727325573268534227,115805341951937327318308513433402747621457248956351933235462212857825685828596,222464194294377922935288821,19797493822388461071114506871927799,300473368176842478918426254232828104542040339406882635571636348030827390492143926526412472803708335453079151069787135]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 3418528430619924815172833379793515135569847036906989307919848042242154967028848351073166229888885593573541335956767110919951766316107481917786277274563560892302547503306088396375026007555017324599027458753945216601980839701842659700074042009067777347581538324329948642084428642019475799723290151995944432770233618885505170927353601645151371945104778726480074538750776410456900736598352060444753945183707413653562116170247220746112938441489298867354892268964412315117777652650062618858469928890319957640489416091561779727690576941124075025853900771942562474686510701698710075872576177280226676840437345103472948277870483389970058158574527355380187431042396669560668045057912175599011216045599743410397273098675365254335441842055850968215536992383383076509806105042466848503073030357588603671676845353635769600669056471128458530955865569732159825971188697075556203346266032060560962421548967120363748320876460268917143784650610552144833155003614043055549950739105240491300443588246369349823288057696606158909765834790860059346714991241022184767022384166510529741362156566260910836182043300040706389909027320138359961734708475196903495512899185502129255323077844956652323568290715741848467887069594009044834970095370093393065624450533316703120823895276847372756065776552113886696951386820252440461811237269137894809113209432576720927420712679165262270574326352734499372090042980513503878180217905185819647901206461527869772979250402505038176936391067084785454846814172574577922567400687356288473289569899841972143137402151568560700290229191136939043638279877688973808835783364539241319996170087803070673601102068906836562403764070017101612422406858441931980737831931325727420987991787165915538313194490155212760578812908209783848315821437843643957749136792062916036603192509896895551653040306466845591702248826474842471955157570416171938373726927443515734097757614326591753515235956719761378914596624657616326554175843838230984983158631455108535566838178430480665426298894922940259656238403817131794022451116894899992205405019094700346474055387715034691621605789493629396996572116751161401448595120010076807047580516364779407121775001877547714287793643307362015277571842405274719819285619580521850347333780395372365174612505740980427992407697788725555092349459850620191133036699457431770864391618151896806729436487592538362814305310511872848546297658614940889345146375075509473578756232318627920994230331273196178210723985240404142657051607343073123202884492738244061723616323933728199489797108287303586189496702371716248457815189153421392446313573993418629884506490715572452316879587024298396374503618407022563822926828003781993245820876978021507731622675697028433409908222940774078794711869226776236672987883488013761765024795513402606508329946742192030378342325050953787110833271957783157709805761027740914150248965619271985927978385368471764529254951926448278499809260443228050140896577)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1822441187802396988364280460500,1725602801541585896951674746399996359008111165437444613197618342950275,13252714621131894737528424714839768187264290711369196004628849912556189090,426765720950691656703997347,15542307229479316787872259452501753812689396449181741220733594285655955067934378980787,199030906091255050363765666954454791171384217238327987271860255455353170458065,21156313032624125944073825654049443700196927517738364503003733513893808709237663904396288444819654449574830958375824926078463]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 184492864071733575842656173201632589269349667648011923610117188558058929542465526295767710230815608345750851143701263641493905109295860877200427873920444361711380881409011364888839937406256764225958840394376555035386073231068061604468542011089589711791443892227217291228219201006762964030889277528253368790005420514863708081804433232302639607921148613158585328100322232051586078941983708236421114012627437179362270300670075776572001353359418400016609321085275312858954076178048129953338046542874738766971971009216959789285062413199633223277918064911003624593068008539422374733374752092643254391915246169503720055171511760184195077956123813351955472400719924312780123484778953889749434711673286711858475792556329588577443337910050026697667391201732738233821864589354676954507988509490750645737455947812526766704101599910268562164480054928453346189616572983846567169794698198806232175984207529795919793977891241391297284105992215825917422495087340323526884447109085507642319480581313099636257761461033796687971554232712057059369092215939583521743336473717700678640312401878064524960102115301581889159817879341215801679324525738310647087331972882857057826783178109010065881136890891787774942799641105225223661463263908550497694907708659164012787389831984648483277917204022646865044077275415261695951630472884834655363320239771216441569163721247257103310994052811946886636726840908655286347303990515301804215099067322179709177164962551952914833483833573451034711694427342060932714026830131046808944849464032328700404153144397081293992270868900441125368487024300391604133156692038347534062206737157476886195905720838446818118904044862563791441070609021918780461575696512351038671329897989501890918872268463588771952826859996353278957874462425937999491110460477164997162703295619282215296473781021307655078362510957355981764388568163314838787232489113908959970372385017411721617096704113037340659347633366841592781245348551329896234926746380424284322244956051802275427823691654134091655500412615992550847880698087216623528015657828991237457359179223066641372332672217656755544696533136860196346162739547345492087304765860710151179922716964595839012593645521721179944249059275787864984677092218039411573927194573200583202228235984086211641116224512454144397504723617597366447948441489054444103675691023746806709397283052857147932211798182226787532399822195812472933289902822098446148673322313192176287825130856407882050449709570283059906228191999860919343134356643361239011369794861087319630640767371103808807720629864842391160378924972085790714636803568844028535322887179853308589575381922917552519886322042261874090880822040585483251367100710545992920409296350104099448278013951839466919835776517482311533584499199541938572503805715449775738573719915953968359637959653851944)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [166214843944950092985780830739995895333922394847974406987287000619,17606716251562299090001936396482114,36011359208764097852995,14025710208680022647229163429158418013245697513223203073623666807456036504,109422708619530382336525864438399891585289208515780922827985344769880791152209598383028057,28272936871809646256901166926290755477211236294189090984327198178865215323,933855973847894112377366255965323987774294303326881889000160911551557574800340891,6277664494635925271538270659836028413374150807644499933085,210644873235056872186483733691405805542982319999688049939261323223,166214843993995939162537357876858781219146510010462703910429816792,113089366635173679972608016159408238431067002732516415572266864441165210613730,13357449456984969043862472970373622409472797293224335242210153989358056742864617109503]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1999053454147481985734370813853610501083775401130013450409688643963172890222973965646120343197002151423411721542033918959638751579351198806031579608697881372858876805367108458222375806081181487143086539666331487951451156521019527645954647162692403568723356976013931791450628567775678378703571450772558898533453599886719507698034995772823076839352344600750160088991348089026914673402758609470006784113059612093920731137863701814314302631525413729677784130107414140827134481753473306369057378648316529031958724208593602010314141250224857718657273686896087193746535383706896321424354247299983051324179289303142709972183657973580861890681174885187478617161562498786933092487826153971841299075208229438407067541795729846724836715176759761345177649324282313743623804039819003314330097547560048308463745135452113102402901207505904816678763990419393901816936959821996611006672487373902909455594808837198382141826880792378435335703268326587207043594466598303837348143640797446887378354778326243296375505472979182441441008188661883225395092422569735659132297572090503023946665091980026632864337726315521980064659866039816333221798482242544737128544086400751992526654313630966539398218590731630039453067336546999951646795834483080001082144239798358962871513985584691646673772038814405804411381385030793322520426868706442650852144516377298060986411337521272893126209370100220668202914845728827012838884370816198264261608686669580481947899721328145615897976237621373294942959973975857167662031886144400366360884959924131831480011785492884497594587195804693339709081890854897436010291619218505121415541027851190589572111126176611596251104138067893901179110132075754121385487462889453282131036934842989735463159262724212910417880251168193537621676890784336095091334592754174878909690417262569061733946034695074648754949928803389347944078294184215244654770824643946737833419546101457907154086402492157437052584008526898653358208395530096211786599122841761355413369014791404782067893349213961471592162073371700300735887152346430234258808474931629081692133722020194823805439675173613188325906966310750499278491058983499426209699880191141145173960514518968410220076995456784794497247977142009447186574837040493497383398288544751216350289069763992864504191995251687016827727516874580595647047107795355232426272679697976764729939495391399873817122570268610800433915647000477225244380549382842594786716445605656673410012891137069559575381855001820390310299291801225673937981096349354088763740174464803059949197114405297196021409366731212121885039456124039372593913884150512573268298837952532031718931241116664859654347209474127584203920211386419537865940382507363852073549063269216479304867937783342779755317625240335811630014054356176415400195222231970267609563785956117886853200581742319338259236864587060192207901673556840269263132485)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [205708359563093254060018826143733754028034112402787310349215496447,197480836776487223849243980230947001503120433074619411032472451549,166214843944950092985914722326796810999133424310830399503821076987,18779497901542586999722153955587853341604608511]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 7079099844291265684754311300683207540835668578159848385458922110609607858906891984196234647476172407762321103545758571702107821041647677581774384828279800906933217788168043945213618988114324908475068481579138475952357968862959055478592530482530562335638621861605684014901664661831617627964555395648150508499540923459472804994522796972161943082833420965155096419760055668947548172819799855413882799512454968199370097947964964448250607207581941058630983156015399044708649361479509247744856355934817640807179430295789165608799297958047745953283308194326879214699521022400609065726555601178123155902118215296530665506180196473579746212303823296735474264485610193104348001810277310416678827590480543724164999295085356972385900003343807666991706410177205872621063536368709047652769531645548623807730814115230678075721035972547743265598863632848955066153560345376443005538642575954468683748856850244627945655480372295219808212042708616048982827379766366836107231776640555708266828303240347735924587411485927003592451089391980146951925976506946918396297772892753763451038366741519492074158149461497237117705471979742252702697912647367789788375237397312763121679071938359385387577002791865424250050644686182381366510880395900654121693749474532181172617320033665574869893586416182177722130050051284653627873443362188528258661256373911737317408842822937613532688900552898074916024870791209463084057226412625007804662688610950793672674048736681761872855749993742103123875340788024890836064838147587429703516332744712764486311168417630281779014081494539784681971045117073745735755886748309736659661372873851934892186423034458255250571567992017804579904288003842631131208236621231673074852959302873334812591901902554118506150533074007095891827719963403922469916206466682034716805111874297686913932087794046596110874121705048881845876265341788381915762975758765133684486199297354025526577156688804895779291079095410898727584973977813579772403076916444407013564284961332062053129157439964808222180107698131593178177238423530593350384208313871937428789049826226958305292047256593273512534518917303908835454912440965582717648511218218828510170592731721561622882801845382313582692280767840851459541582370689508220948376348947500984175542354582659791543874070814227471486112591519431290920123675242608396076553693297836006661247374772331537486210651331706585252208489663771277260744813272790495765117127730928238331123969208844190333493002684044663027313948524791618048366840515823018131947294800523348166122141724732018824909170317362626102515244832854734577977678640479891198085874795145902940605845497389833745692918127753748377277605730986525705423534424367361007253793018845803568744656757894280241757277732776671669881703061547849383929429089514415852851336009111719743078820359756716258)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [2476794182433934405234170418083606590836047765844514732785]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 242 s53 31232 (Replay.Compact.unpack 242 31232 234933719635030938855681081125408249514833161425683232765498071680817941576300689927670427509052112393509911035062764974673465865876062979969609156410290078453847921136063064540498782419605103118191418757769015718822811752455165086366191949068520981693004989675936766381127747585303974452340641178469151157691846089945224807219624097940091359316008300497298741079650575482233528313920147756561618867626975515309920872113296463386650550351549598404939159893744309959878016578112664726154664963822368985035453111638917174676659665390361302581942096830309532497428086250143258331742419002468460965812595143857535949153069012375804810389229019598323987452465030765516208840037791004008443792059800813413928672409698519454948605860675603982180536252497924641332556236695872491570486152097745813293416214213677826359978474251096853817083738491735075484490182256849699548360414172237206495407058204801699916636409435578502388381370868421829589173979995149599310959478813158138916607931438280998027430511138637718057478701117595144242499677165782557121438812536072685242114033619279779853087656150810582694502417763733259682285531418412195057746340071209598869388709528323009281181383667622430661655239392440149738156225108447378099384500628193320523061491152899824151201360385372051819923643336794869651536370126413775065936680444470099790041261101747976051948657853)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2555301971452229890309743722512 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31473
  rw [show get s54 31473 = 2555301971452229890309743722512 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have bit11 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have bit12 : assign z 42 = true := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 43 = true := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (2555301971452229890309743722512 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=62 ∨ i=78 ∨ i=85 ∨ i=87 ∨ i=94 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2555301971452229890309743722512 : Nat) < 2^k := lt_of_lt_of_le (show (2555301971452229890309743722512 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2555301971452229890309743722512 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=62 ∨ i.val=78 ∨ i.val=85 ∨ i.val=87 ∨ i.val=94 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
