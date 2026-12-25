import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,151742536912904,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,332092513292306,340888606314515,393665164447764,464033908625429,340889143185430,393665701318679,464034445496344,46981746713,49129230362,62014132251,49129426972,62014328861,62014591006,278079800105610851337310239,389272487235616,371679226531873,512417789546530,389272486318115,512419937161252,512417788629029,107764756484134,244104198328359,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,384874976874541,420060422705198,525617834987567,525613538971696,420062571368497,402469310664754,420062570450995,543207872761908,3268289863133344099724308058165,55572860982,63089053751,58794151992,63089119289,63089512506,282920816622902522117689403,178141555494972,239715280654397,239714206650430,486040249208895,521224621297728,486039175204929,521223547293762,450852653797443,521227842523204,486039173369925,521223545458758,208928418009159,459651433074760,490438295785545,525622667874378,459651431239755,490437758652492,525622130741325,455251237245006,525626425970767,490437756817488,525622128906321,490441517404242,486042933760083,552014168559700,486042931925077,490440978436182,244119770468439,512434434576472,525629111111769,512434433658970,525628573192283,543220759236700,525630184984669,521231601340510,521231599505503,525629647851616,516831405510753,31947657314,33021399139,31409672292,31408623717,33021464678,31947067495,31946543208,31945494633,33020809322,33020285035,33019236460,26577834093,26576785518,22281818223,67385397360,66311000177,66310475890,66309427315,67384742004,67384217717,67383169142,60941766775,60940718200,56645750905,302267762492004626020765818,274910391472251,266113224183932,266113223659645,266113222611070,274909317206143,274909316681856,274909315633281,257312835670146,257312834621571,257308539654276,279308438048901,266113760596102,279307900129415,560817778692232,547623101763721,547623101239434,547623100190859,560817241297036,560817240772749,560817239724174,543220759761039,543216463745168,279309511921809,274910928015506,274910927491219,279308974526612,279308974002325,560818852565142,556420268658839,556420268134552,556420267085977,560818315169946,560818314645659,560818313597084,552017925607581,3723878398533908750322635640991,295011697808224143180173480,398064284766382,398065358508212,468440545136826,30506893365331175986269552153202878,2416735833167861125340178550976,454574999821002989960433858,468433028944072,3723878398533656513547049144521,1065652466993272279562242784721236364492968848858026200,3763492480381300689685440237785,36011917996005155180765,345287726633188,111413072101,102286266598,113023029479,102285611240,468434102685935,111950074096,102285480177,3496097431895766654288593293554,109798592755,111412809972,236619865813851644096680911161841193208,308312981921943310526550265,228510151053491476870238460,295005647095979992025796874,1938453072505124126963317885607733932200206,250568889313218673551303019961871634706,297431763849446150641553683,3723878398533872666546276143380,3723878398533872686337485443349,3724023470665244109966185074966,19797820673622551787526058064613655,2416739461273719718727813075224,101210689817,295011107962811134633742620,16771488995229394045218368164736512012200972577,2828570663971066149,112486027569,101211738418,3733781915305948501027127824691,91354959443790588062777250682542507287217298018622,28558900489821163078034899139006783,28558900489821163059899554081837376,3763492480381300689685441286465,110875087170,94768959811,696976719776319439693567222224401157886279,27747505070471363116819264557584715,3477194569871593804,5983500207079873308716917381291156252501825889810859397519,295010370093037186571702672,30506011840789485334709264214954386,30506972598331164416485742591906199,3909597323735077272,3723985993964926163634930586010,3050483746679072898637832458651,23171650879269461594527,3909592900726428065,111412285858,3773395996563080669823899799971,696981372966780231897218115857675073884580,696982703574168056091517481936670884893096,10705577402895226992347561985749063910454366640,2416716486811801264502432108981,2416716485631858346867568742838,2228558062140731386156382589368,730412125162184727387428508046316144407629593966514635,309521907741522755330183628,3763492480381354750475570647501,85080571636512317136627024050283909583,2972668251002507745,175569916881616613133954458388634742754966487309091666139638634965228806062727373509333503]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 19679042657438577460614067097588349307735015044427490655151963907959511270607448106076405146550952589860034889481542091637616055038415616620432422131632164489749748488635966101207767789023849871290541183192531122971874946519086313269752344136347245476315650040207225905608313770969392726517777520493825181755658364056812679487423516836644990696470170321552060640010261268028893402990666280138377310661902747698424771506675263281986737715860133348718677753474177835078374662159511809331154086139006647039295951647163392177429699813619648500788000344451969635573975001144309239683296653740309967090020197264933100625828045699487995188252649545091487947560737312533142607466843144587378123039948924830231296661244589450356001518351583171751149556722957428209835434959693462946751849084201245729729697415445404526313921910571554090059127179263293507857650415439099725492634312043885794519353778325644580759676770418450013242586972743157635802413585974162909363177489502645696752657811530332348162128835204298486727361205588293553213834386417476081187917787797524749445908361414321625057118553384109644290380979096156317306752814296106688457629411130046249093404857364996976173893186506247624293178137350393654598010792213701731817412202725879118344441158680539481455715459202997464026804096381702064670473573144177585281443612703532084130654033737959196324603771238041550059198399125299659865750385127419582915132592183180753745002627856904216553296032367530501958245000533417115031674753382160720425965078558882378434609300359886333012918408634751931651427989612842678856094113285692068363535726835769150007409297522192140107507746771538907233028564623642899474966773847956325781967880403357332876172049745208586704676099954636901221129267220985497380845476178113885285234665470421446189413804897247473061235194499858495176523951506954942215082067367189906580069700545892598131286018422032643065259622498678674440835678485379430760643238933198590810918005997766999499461650316485989210680514119054448708927783103516905053790598671439211191723352136477957397427934802687058038449281417681551521001420232175743293894582818845606655629678567196464545219611704416655262823439055099846637834267309335787313086015998278091028175435370723993539115619992126591014936433710370992625040710228404743903641644612393581886472235062904297734510192385382068276661531096406143179468831503156406514505778600986526193771385405322612246250579021870845595627591810610387762755078911676073787661918100587278367108717401808299834034481240815942613568014043959873787389796158472436138609817593502480724891481244278334780017341422627970721856054733866155361787407587185640368629768766256441618240177702737538918386050229215684560685974739460873132190413976022386095115383782883795376909420000858503439461057024157575322841604377891135777334394591233549919659523173454285400247092755377592404251351379468282988962988607502240483007774013554134024126144799700327270862226283782144092003503882368580163037026111902314432132220483871656210283229809170651330842292292790684548001888311943593615302275014448872270745669978227848446569198523051124614061593947492550132118183483008332069951707007056817907742596301958601551711575480892138381532916299055698179104755432683140212625894640139054616197250963672698503529211632478741113762124257894289191673885313515327028682004278714319383643414607867375682975127694677759205191398349730526879419853142112498394430337111268767870563575196481934638660003379692080201024976161416958397734059293627617494973059642459172129247337586922336007722978837412621433668286872248895818335291499686604181119429439711949703359992223556683617632809507492864386088061466529083091992626245373244074885122)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30831481137233343700081086729720334,2468265072335000127,3855294611787321920,28558900489820572764194748761084481,2466271569364440307728103641667,3098725050708693572,114097164869,2828570663970148934,295012731510465797989470805,2179001770368223919152820294231,401545901518259484012776622032530145443914394552306067649474695784,20528215269236653302680787537269356,3603145811899355757,295005647204097169408266879,92450862637106878052397510576778483424443593462449,2416685052970198506357725467317,30506893365324092436534248543589052,567352831906496,39195906756,319167042423459685991584453,29517817253581004346054,30107896891158669955783,30108185147923100734152,3711348765417247434,26861305980577678693067,31583672463447323906764,31584104822205959606989,31584104822205691007694,32174472690159777059535,32174472690159508329168,353014013965727887467352785,353021097515452191935173330,26566410312165588341459,33649960036470056162004,33650104151658132017877,4143711926126645975,4215751927441756889,4215778316257694427,402469848453852,411265941476061,398071264023262,411266478346975,402469310534368,411265403556577,391706724319651455163306723,33650680691584670012132,33650536567599693697765,33650680691583862575846,3855534333513405160,4143764709665116906,4143782303461774060,48701314078768254817006,4215848693592888048,191337842971377,200133935993586,472847183614707,481643276636916,468448598135541,481643813507830,472846644646647,481642737668856,508035851195129,516831944217338,516832481088251,4215875087778288381,2047375332365407694500056957029581749097218,4486062474086585091,30992789678531565876379095108883204,8600633093964356975628342196835085,3763488852275532137509664199438,128627398491811972173559147576616383868773358834448,295012731618618168333964049,2416739460830457272853517996819,2535609505025602480425011155734,899405343494937,27747505070471363116819277444059931,19797870205724148533510801257304864,101211411233,111411237666,102284432163,104429884196,609134273762086,101557443197612856434627367,37635699906033354150749,92082574175,20203696715578226576073574854595447,20203696715578226576055978371224442,1137511580746470614783996993217666788812770241674646398,32027385062549857801088,2416692306082340262381890442113,2466271571725911845520245134210,26947383682535592800160783547299348093512982311513692267505041104140047332,20771713132877993800007844271756262,2416692306525116163346448126951,20771713129250330392972684065051627,4139811735620833014505708590060,2416692306525116194132773704685,2525698738683375951245570020336,301058098604371898172445681,233964330687431858985564340729951556597,20771653705707346788856413580563447,301058541002038669656855545,2525698738683646180426214282235,3763492480381030438512956445693,459410703171527897864082431]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1735976329754369007758011400630454168013018577121178372116941373258609540228346061542948650613941065274145896170286220839939114149127558363936395307451291310062806016857901525319855180959383709578640670832015430714995040650498106785490785829275308698566830778376689041848471820405087580709137383859692924165219194746944356129296666974088826396682862039928325501775039556565144227278505359803167601823888499594841728845129495663590806223055156184654731193969525228374364651876556778572524707378849289206374050673614901422989169222013260715756909489236312131597382376973723431172972934646687013698613239699511510844047087607647212230889451942454991833693445981282703935206804961037649102053483920473101416786409033146251972731770073258970015873224433885062752156079384489086572351919594354513357642263879045106092306988717081417273651425188996554313825524993240848628057082067768771069506189498150466263295655299460030469129852521708653721349269898507770890028333799254163605317524642493848087124336650823276274248376145593233454104146435507010407032019778851811559806266976147672605737383790673717443675468426279699062598420187610468753736629843209282041828494141089098536461511179881566577371868397422550493287722077953082865984059052346950392110554283613773153012599251880422794832488642881580593229129015935946509377220845747150430727987937299116118729404012909908675107095706751790855238329265696877077669638676407818933757646260058342600659628905053092266147072234983967260864166322335159929039231988630795032925349716837341956589665964101881538120054279359140811081933213664742596151571064125587043480274047778601610155751977541745379045188215839452112112976987103669802888415470977705558280276417273360381458074227478380208461528368116068516926263508630222029561814719968498622918376124924737648982938412381726387417339561097575452582372675372249588369337650310978237270261477089995231880849875916477134151649981749828881379442473695507614439343446749700134811531713121469964412374503847894315123258482983829230874586583564954742042439946965904895179799535984660608724202176372853696647583244120347488754413772316605320944173523526712362283813653818908933273682298257131632042329378298731581739994153500888903027431836588111380139067742582963043339851622542625070021205557314682733071512482887426085689020289130088872513393707139573117069518063771762254402626703700240116527430668884853645690065540542379150154251980905429952435850054074603058437363599407661638519565391378016895145809640514689718390919226053221315366816096717447019593266691907079726848620628802837314472359058270773114301010329272268802135046111155032653502208116111096201702206002590277597853155084084142626927112676209661083518625262674103712167988723307511133430606536374820051388680007507173186431293164525969479105390161923081113048363086902894966665718479060168914620991802790030870829108339108218727299732905151162723484324705790212568358893017894498069379813733848859480881678990987184269827943993128991126030559258005452875048719349613628677521015384840578763299168202384346160296780496359750889551451172524593982557198086750137568567819307855514143215691928400297484939942440550366879161341)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3763492480381300654490598872064,3169357424292756897252252849233,10385851615283155049269660640613474,393640733709412,2416744296976998177242364417287,547623098324253,4060598090105047969224826230046,3773395996563116707417011787039,275160580959274943604685319674409391472,251482546378110312668206524,28558900526089675608296515823441341,272039746142385536235869632,113023686081,3496097431305398786334775842242,468448596137411,2416716486811801317281138251206,2416686261453242209024809801159,2386998669362771676685198955977,36750256177291491481034,102821303756,3793203032468739777818262509005,85080165988320243955554520523034367438,696982703574227489305465317472948042208726,2109658994280714175353414522331,401545901518259484012776507676387049796939684273892155873158567415,3763492480381300689674970961400,2069121502376488532262019579972065099388409,79295964639637431379661905440118731221244790838783]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7570894050658935566487562444687982935051413438795403020781709528118456720894073278489368820174081662633781531442237688018719797956508818846511083045266127900342308764339220674407591976044655874575789848679469527954366621987008854762690442318744857786129423530411395753281277231422765695635805623084574279633758430149045730760405045204465097857430543668884646358097415206010202067552108560058189103284765943630485456651314197210802819131037663764680952337689419366245574050686727922664184915091406320267129867188497408193148236131046741112025731266712328631758374012714195383778059106299938086585196604549932830902659611616924461865510907751538259005526155891812592193587122219792410374524142766899506253181565514128449314101157854806483176377522147602739790013123128642230477949030568468512225801564916867490367422044022623167709033242802767242760285881454625644134462764220131813627145333832573043471432968125702041002174558653652633662708044520359244733508923359776478972064426497307328872359710164179040461184760632162870167137842303472409279491723613421644860508933137493171240797068620246673458573794660789843408521192356229598967609380990578343043956237957278676916206560085167199718477712428351818705999060601986110516469950039396032856381245491828700585367595433952776064366614049183662472775594633566565845319877176730190210778756534674328426847652068816279706542612988779804439109314024911447636439201750343644686948461202830960851262730357893316877044540193555414959104071763924741169059514093451490917644956198345555476262373389591164802391800943582739071496954336502265811047588578379892438304068634340240398159534408803897994980558156762462855023440806562725988852396553880159090091944279031801899780435479588230497647129257638801337034194219517073791344356407070040028137568117787440136389434028333344826011919235123390947754074406305243025956899837527239750614217184683164246327664210243412674620168607777924495816880927420621720681612873526919023487195717932229749994079147901762075373545148384371133883833329393224678604094359623642061329534502065071832520529011478885903507510483761077398251645867887565813526941656915675949574286437003111792632261429904465097708435760341094032105014800338397069349673352156480713856874457786863809138957776246377248617350583197844419047604626238787719731176089429017673228681624119782093552820168918235259272754754954999868203718193455240693987982426906247147995801766909261698396823568842308394486417084528290256058461664380820082461588405599030131046893616328199614426895276574155235534106328101824696075364319038398582305832092921214911221954925313943556139528204267007508679755445919992124252277871700377701239662136945756566896705574959942231591881098136528068348129170229618560872907246017831979548196707637243412943808523177187998049983814411092830614574950791934034708631478191450284885907927609529140251054272172086884918145106644041774)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [9679683183549491135212634941420743557280863744,101553901350693110162789889,3723878398533872666537954481666,4248716608564269051576838264324,3405101791461774853,309522645683396082896180742,297427631472515647007331848,4630230433353635337,297428516934245611226207754,295010370129103360006690316,3733781915305984529824146789901,220752967127318412182458590142959485584419804582917055796435864208571307202086,166173703189637101787670385428721014315,309521907705489559727773228,110339331629,20690533973234595540424794495194670,4110115682525797128192438310447,2535609509748563508814213518896,890609250473522,114634298931,309522350427347328759076404,115168024117,101209380406,114632463927,4228957926297193634582754235960,309517775202462680950511161,2535609512109710710468713059899,37783526058004213339709,114095855166,85080409416844732296273599627350251074,112486946494,3733781919438559667069225146048,3289510102779930078746707015765137913260188840230948169390615983363888,170161711675713076072135289223885756228,2069153403604909313643881680776333404280645,33588908374265346747397268000872264,170160981320800461591939052975033718610,231612120033319746233800551611521648304060243584506232536325295369812628281235,26612432974071876165585884099516314,101211871137,3535711512562530955135843833762,2416692306524809903176205080483,220755286114099161334677753288089956837631191623516129487972260469348713961469,2416692306524809903176205080575]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7767594970099051609444992757477851255890237666398386491481125122250743660308189998505621772101829131857428215382115076561398503543869953680005877727726324840421878267471594633358378287009015024629800286709676247828582287990777659558338634430283561078839143207170932825279019999662231990403557864790715765914723331818039562972251065806385232466690390663795935273692381615326473255649297117992755773649642004014356270882455805012742031772089302338123321604431196273359880535781775744164896501630406448558046519289154625409354443811646033352473789458515224953774062910449127888033631439222956028744714629017604082597959436918264365577616120972032316423967145469210949154602568826380955699500312112455025202829388011030323765526973678657181800459012046677500227043710495526320410983283482548261866277711311990422077167958597202053875402430075580123601236504897337960212991368737602638136586311849841081328509420692946528900239423906360995731240106289707893220879707524489537182562859688623628759806286737940739584643413133171110774009893903187348747358882438835229370675250539105968419556581035806365634867885371948344385708140489266246164147177619296442639703285983513834111478066408586501640593026258238101191802200510599139820338568157056168972974181164896969598184879681966206614721213054654453684926694409285302802288500829955508500080345832128449218959334162903171982667026508767560686778676472820647629739101333968836519499537793429270058911858914898649901744496924634994917075258439261870842192354203774124506956347444298189217852690455889775673116285414889265953161243023228913935598552000161292333545160474352295949985643428370502013792424865633194371377781189190123917367629186644651392268120258624130094618441674993731132605868725079263457615353396574285538959894317842091495157465566294570806518774881458202496370092307394399580944088050835911895013723758829544263374583503780522101089807575771113559530298818547733009340667469496241171384272501076109317350284790416194234286170741641545636527511189072961608208485871396786850310490587471492775550194324489723774796009259899384394807682738338913482850370513534395474356703949618610640377672922191140339517171346967239855596857171051650104524071505149683788436699618449435705063355780138757346641844623418811197154597358492935344063468338734837118925342338591613829798733573732438963132033188070135634517199082526933115888267033294723338733482528315044533654179290711051780919489259933154332363562545807871631435316270543368367167547935671752837204591266849098040664635197643241120989492961830305274382247776989269371507055301452995207530947118134084629829779580017351993501532216659283153574044204776216169102161552221654820206324064599658217624359427809578719846727203849940703374320432412050672154527316171170481900556915756264956083847573773112610408192110837861596307511952438766487187380110771991997294173523601562838342412082477484885646268106558150832)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535592584787088904005767174183,261155133526665655663466536,95841589332,2535592583753909079911220320341,113021458524,102284040285,309522350427347328489658468,3783299521305122741461758974053,2416724951801295813707712206995,111949289620,401551526218253177594262674017180635250932609928667436882021914827,696978713942792046971073328147257774086348,275167477691614204853775309866681637076,3477194569871595911,167502200840368185860295686196086315424,2900663432448317858,167502200840368185860079440819627006374,233964330687431858985564340726730332662,26947383682533181902695821985203188115178226940940711814760151858910140927]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 349682034820300155269806147457606789118072205075415084077392894482393851160677532865062364925636638045278899911836725220283722463289170479326769433049537898868915176225599133234467891673188953384611874224359415394861415936272076022441986482281159421448402990213850614126338029251381727984830075478627595113952023703688922856411255842300088576101906388848000669246340518029451842107476261972578359469333953334775927305390861009430078259887974306591535841876671836835950729840062415809830974082707294072437732257917246873878022868606498156606513640890388408145540794775616757282039264727070278995980883147330779051376857126284117648956723223195861471810642158910883665230223644622917545445164886819078379404756575922906142515037856638331938502229924674205611595052355648306143404823292761232808339285753256788491414086309503516441424175926455662784664934599806905790066522636100287960200940865845451748904245667491142738707487322517993766599983088498259941021535380054065704609607304775547496091999926462364117363873986082657563772534396705866290224932728919956793986388682467739820435387401861424501453437780911549578835009973118930140761046774441033986292235289087657141730712768547050451093896793862272617539886013745961817117995298478053273225303614704256548724954105820394933688296913365501000791651246562437235615897462220930004066686093145556950714268566871782425745776628989765880695450122873324510239995422319690686924915938196313848219383694452377234619966990738101413797676785805217789244830443331661703607253808610567110795766071422965569404793387150438397101135904045324520428108148830138074769346171959109600342232210268214480163112016432762813248444579068171000295805345810939682695104221175105404936890699240326104826355732652434610009569690837253215832003572908086613672091682603008243871077201231123719906697189157294483151751505037816170434647614446374262472581067113303175692113340638955963928095133084858839949801719878624668278081327861670254609179563427007485740526492622838472356403476582116472765442030045312052057958182847503047929405018883965710992291266160005504178658498781557331863724120509887944996022079884306134280531156802140128301439097792611118137717857741256882830492463560657821938841924644803428002238023443863267844410068214904777161285334465835422213315470958311093741210565571625352723299525770682829566306444498907051780886422507796922333908517048709560951852043637832513329904768907458905648861690359443651099244396809721255399140235912944060495874963088013742835706802553068591341195147597153377787055701233206099519630759792491352481300335964223301645480164767650337173343815275964613372199292518000476039857634687452516615827739574187819338890799182826469178693466652451832908708674024557252010457854101977389096046363821386604026210075909084671605617086629545623702079964179267082022842199054512)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [49016833645500429803521708971739971121004540196618772274551343,301054408931359562184464944,298635670749404501880969788,20771653708129330552812377542400627,1916571988692434345138632715137577458309758,302259202013680962824379007,308312096280054001072413355,2139414292858685480646556490419,1911588588438081488895001270965,2139403405146746744934171712340,3289477192688783678571106920816961766344246617022962673023039843146586,206901766672406732085883424883072786574704832642056505609833103127814588047726751653436327,15659872394786924803060518091791279,3783375683779422487672324594611,36750112053307322604469,295011697808224134318660534,2179001774795568617424694123447,3477194559135062971,30506001942105612290022095569296316,3763488853161065929439659826111,295005647204103766481148864,15543196623104787607999690545778762506020388662254081355577057612336435459506873899975,110876400584,82955901897,631625222361371146222838969051248666745803,92084542413,113022507982,91545836495,309522645737434884141358032,3397062224620361095051585002449,3377211657200935615718815570898,3909566521305734099,4159589762029295949455062080468,4149686241715012907255869086677,9679155041386680342756943057076984121366289368,3909566521306520538,13738353512688271525866665707454544426954267616,94768896993,4558164037853518818,2535607095586705378292838964195,86177913829,3060328025496574568637892533224,631622565933907760608991022519300987165673,111948766186,101211347947,309521021829358088429116396,2416720114327129981298092448754,111946931187,148891142650239109224179772432832928767]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 850496403026771733758836340807279968554638710894735004414320806288647482828678058384756222479796659095411781918881531352096261081749538203903935465285453844224501243348758757405449531948925139614158096821362360615892654539382652490983635653710327485944757170236057572803556107632508489609359131013659989682095791766327582181912712556122235259525675663709722052216209555833758360214853738411237024638687191607457311780228947048913332356875085598550817429901243851141255001140277786329322101495293647229520217231332244897109371523072784691643385373634542333929101497660892877100431110690431161869452154224527702514966166150831755896581423424902267204977549457594003797199390477867398148759187998720974884475019275696702037118687596271204609616157673856886399443219226816397107478453885760299715398228850174460174915644047709134306012266730953861225206141284791292185778343088986656168606287747049008246405398533792387358631634301253590248162810227835893064418127287372732038836562745354491874853266724629893945061406016207942335263262365815142945466350874807906761147189827270003857465725252015951703714648785375775969167782299813770418328664868222636848910569721321118447398159220446790717812530943804244034210195582264573647701273654883217242167401362184534393134911772736125451636538298236700866379376615279656156117817505458510329872378565072541133770539525685645947279309903699383902776011511142395075028218174936890463105131066271638922179717115014725711942870430607414815644155650864823426237338048892659393013691232436264491751037963490933929645032169075303496518686333116896156624659171441311783926427507463481407700537832249318705280487827786189889856934053507416337329869037075387095522981946697471400244545886353041083954206928323189450844963464089409673408134753301064794566208408815566890149403215767171614292840913296367611187548524144950126012869062743045035822293198714232925983489567055644196405992096366302118967363275524050030960864580979031130992457015086730717170812056743948027137846919300134172294070912242260334066980066736622204497536114112312312532318935856385739465453798484638773674897894099294533410883193082387984789562973090907069987622560786476889521342192000918644766765901738700503119521491629668921036374759514730004660304469048686926599227435758734599952853351245872923618651238663389182151984012884682474654223706000505798695637679258289569902893631289922430394292857790113145224633002174862526293384966659895860512884022065679826417847403327874717308985508596700739621071717212404200043617337417264287702713583219892615513217106137163928054670618457647212447694897128960415522526648395797915756000831043081957617865726720864019713402909990208320788203102164404865022910077693029947773458094754720992674233582032244949834906311493682820544957383159343134312939872206026979895255494292783760628506652931938776709157183316744188912466219441369690861498874698714580205487101151997470051176551427301602765374325266202692)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2149306924869202491183758711809,3060299007143878265344639769602,168167545163477209314014555199000484871,279293744178296237845060617,2505885650621626557101383457803,111947717644,116243078157,543216461880335,268413411801764561581710352,268413411711560621195205649,2505885650621626557118026488850,413470488450011326327757845,2416692306967892101700038302753,309522645665377284733541410,43118491342313097042685969073485379442566333078566,8144306229532218777142908897515315335896220178107408221974645913002272034525402751593191129357387,3405119357072055374,301056917436268435808066640,1845483487605178392549971171175542908037489458495177235870207491208393229766892649,102283254891,696981374102783336583550101968687838141549,3367343204000553657863777164399,4053725690921360496,101210299505,696978715159825763332973810843096483241075,4053699314453060724,18256308046692092417754682300013688,10036538682142428356381533619134124454213983362,2139419128709628192471013137541,3733769825604958437173826886790,3367337156567550485514051787912,2505885649293406934004113480841,220752524660616111617787295236906265716567212855339422748474070400377272540313,2416720115655457686389712919709,642530211840993306454961979872010243284128,1328605934365581476321575620068541156957345,730408836248021483981237376480732336155533114813848740,25070256736320466302424559695568040,2828601454055201967,2079929089491877701313812339889,2047364698541441415170121905175157940034739,112544993242351917377126909123236975873576147754164,26043881727981985266321210938629307,393664624467132,3367337155829644656380692012221,833110269172743580856920751196601244327112,500952141814851964633178850178332608568521,372358007887384040822152395,61149356139072222536005628371969383631,411048357058066173695499478,2047372673909416101696358834950747172674777,32616942341947599756506,3477168178373074139,3477168178370845916,4630195248981482717,516220180421524912612187359,2525703573944166763373861182698,36963327016062352679183069252070034979749348811917120843849017,27585225974511820179247453560249658,9817835170175732827109433073605948,9220516915197674778903077953053615770469310960322495159622,115170385246,5321186725129628328714396392141589020593257471898737319287,3981650504697388408,3723869932510838033847187840378,15744968640374217482894302666854972003862584709,116241898886,4053699299419364745,110873255306,2505885644570463920013420666252,249905248999749882156299348689385987469,3733781915305984538622387297678,18554916981897254793004451798469615983517801871,309521760131528172884663699,2466271568035752169513573981589,3377255183991795019451439521174,85078462236202976272443904716981280153,92451085660902388209360285265476507807464800001437,16876836768374066806367159872396702,36678767912623463254496251984742641073979486541511830653776141952175357566205648646720214058097900935340043181567]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 393591421604745581931573779009553919182952507978986922471807676282014718561745311511954253029554098460903795647906452061101427092458859384602927557337976141552482870447925239182765047726891678489619975163724750742433301046919687329343952686677444504075801394218259433660162305973993308276366582520442054785663881427619474460443339045706949111430456175224717951745539981376074947368342762787379655480763276646036638168643803824831589663796269616925126991749926400665168543868620101879577199426995413356560312877943932899538825997450602393937360815010772270573711393156495855451745600818997057887477539290681792929248392028675701337008557338583352841794741253725363252067636790659404750678523048862671592383111965661304691292725210548561007367382775198542313292651905323548080352552277062681723934488281023656598239315086099073090835398424152755830590566290149840561726221341307071430863669077796827814631340712069452026549340720284037558328223987939982076523408075978371909372553420267041920339692609558641148169767273612559596134159715483459123674673621228859409782366894867227085877840591291768240080497631478515405548228252572417988782442394527676276486800443859930092722929826562795900151706309481423884420214286879268658872511268075059508713498677860052865686839313649578374465487785181751090711559657478949884387831214232881089039089332242283882974923108995593067594470857149496176232109705098459516418495428647443304614547243971184901908383963195850402925213016288063496878627085551976426389324928301700408642039255632635397078577418499390080663607809941219951303707020055624175426708340996694244197312288438234437277120386081062125549608981385870192419975112894233176340009053901681430318284971632137764732009229167581024127166569839687340058109361860440633537239876290833515210464548328844685794636272572030985462828590573592808160368272351628088773118998194515842916499049984998083510660304832473511332178127792018281080259340159235893123647568409786793608886987709077420882770098233760088553478369909352463818912993689547448446794842552976661250875451309304176434664779001351036749713753202106212270514535918000450828109655556343521791414826436720461112033013696674549514095224314283911913214621624159451969570635277254025973896454804858165772631623172894820618897256502597142211761892505550746128809848769162562786943994454213413217591805661127681304280393030567668200260109026830276755874371431350635425265761574837304709389504461360349558014011613822911267966331365099414545949780116387664989742204212359570007109311056607225442759115945919110628221106453516707617926749219840399128168925133562315071976968741058973043039200961537253978471224955439975008456656302707457603292646745963851461784770510227268402492367717450907226326233352782998829797197611734746668683539727693011552124955457914865289315130072423136137543762594731802387587407720672147036025087200892990695210703600712310091954369876561890592447032751336707250921928439012934072337471679371445906833715762342901078391168849005614584669265242755072881759202664261806900969370353410080957473128713252)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [49016122474757898842707148641324453949438341194429082108075533,2386991418316611182935186611742,233954512812614967934271099628589391391,90989360907221166715442637105580687881255154032171,3367337155239348846021986360876,33588541916203553834712629387075120,9655298583894582734454872869576243,30505942512520507894589773817060916,658861771611115520670695318147372310732346,301058836672367999632580155,2505891698350282044397877730876,85078462236202976420017857306657693245,30505942512520507606339600282033831,20203716526244156951539152937066155,4053730104537194156,18256308063624138000538945099701935,673538885160910845211457690312767331152547245182820030,137392037848919196424077064078554914937879530315473,26947329762645071057297436025772936469452032130538090636789581888302489304,261159709220025824889741071,295009779743183624014012176,102285090577,3377255188124370147898277371666,696981374102595169701268721568162486296341,309522645737434879845342998,309521021829358072054554392,116241768221,3377206820907361338047855206175,37340551996459176795937,4269795122701573923,308309292032646041167404867,393664624664391,253896560878414829542285129,259941189976454990066982731,20771713123204816301605542233120588,1393962083753946938481796895512651570552653,162183341597361016073694783592749637455,85075865770822368599975559560033869723,162182367724748708061852624391780835230,89160878097989621955873722949993244981464033009568,4110115690790947402684741459874,327668424646574,7476818428950293101540816151329717383541759279149146326806892516203212002512851610278543587942366,189993595023121325812862383960904689440376322485501233474588857973824318578662,401546302958429613878846587012520667515690637727062687065596665850,85080409288095339661941498308821917691,19797969269950366480689589485346815]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11788384966460560718027283687096788496842278917485678580593099349402469974448594520911633066042377729186237227521372134170276963672103116209434846341782114648467540557110869065106490577521595304716878283526747361605267737873652026093246975481637748823556219863812267375119099612749066737494964197898988080096589038814298437821528185250710064981482352396842423640728170278003457990807763897212806069157282556418283908311823997355015300611563966121348879853131303678016699564690364130292702632023122261758262701626169170748672459194023186279748440632995698160258295732688082980510205256614534054091644217415157469504255142812789854612601765922668698770998675533724814472971848879158602360496012159787397124848498031761042619245734471397368729351212011414846451266073777116768373905626169444149478548521867225584742976186432660380055844619603045297949544089739186684800383349378202582824493835037860689266992622264432984185235135647007525642403368240147287477853858456840644181011864621072388820271626880766860362754489408246726364285276462755946175890156123031797486074859702880422329331300510275805119652267649835353557748738783769574424073970974263299559029693432918494332038298680779073610764209700296637947021408172777197790536792680617016461299483057759341786542773779546818188598146824382404351414854977266659867803269155586186459228593037125482094126682654490504149689025803099447543791464304925895881198966360694474091348862075432546105333018028099540967949331314208216952746946571242499261500024282615893386368748315318434728647742302700401991100845651889286929617634175535973278464873594693689490550853721974182920425508141693490094881074654356210879865788513525859263504436988881197333278193206454299791074593875416859313898541305179377450025174236570447196984426879734003129810251058381967878006397957161984610790609859158511055262653742209635015096449911632206909908808098298977381171764037566432037283325795588187864077058472271749254768719916226554267354488831682815309652045229421353411491165127073251703456317617990962622328357810139871400732476931296868048868542140773045827528097696334044607110381752126137121837155728962804845989501428052554801931639965441148820652048465065472057877374502435314310453486248423407075610862875997765175579997119438963728765710673374144335969766880365604395954098911879770507012690767740575787768258862237534110892526870563431507770627454348541173081647460092906467979292052382556620796662079320828705714103498547867168816759786970564733187374544575161238900482224062384539527020690966632291307911321462630270277400734826863028293373895358915442609292659678653832178291644375190230615178024507948843747931287968104282191041284522897499220446177411701352351397490084692087608153023545989572890098993790932924599507322833169344325428616267716290487686944241547015291463340001406448715791926846444466757276164275561962539890240471958621645214188295797349016074853240351311577942154982059644627673085298360416)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [49017127974455015266400607892731439638816556469428544843587639,10385792148216774822712206363861052,15255065550300759433314986623613685945437200450,111409930309,91545706566,80425352865410923026498103261363052617,101028792468096786228734916771013337168,309522350427347328490184785,1225160094902656701037130306925262658478167,142234860317601584149933623704369635420,730408836828167566109301967579933023911963176477007969,2535602258555117275268959969378,3763492480381246631094869958755,3763488851832684163550658044004,30505982130228542017157719531495527,3783299521305176830838654836840,18256308055154573659469040882065524,5517630544678724921492382235320945639004166451518493040760,58492928645972421558100986090490568825,2228535087975149991943422386300,75532071616297486929004400630312786777411173078448612709245063,1667599697114612306193615143019314790862969990289298291090631703465427470469341346,2466271568035752169517869998244,455773889440793453876879525,28558900489820425064035816133402790,309522350427347330101256359,658851136975565636971691910924628455465140,4486097655238762677,2466271568036058535243105214648,3496053900972332122109131497659,116242686140,2466271568036058414288235176126,90989360863655052754454819248204713129536509747392,113020543169,3289468959340160011288179112132648209746939370295641369110471795450124,162181475328440330828584928746172096785,742384381378294090350869917100147435092179379441770781,233350430457794278639739168,24738784413289119869247870960526646515729502962576881316808442028797337901,20528274693979708235415436524560687,7476773605702679597002729869979485862742379521059251581884017081904382382219828167167298274468144,2060165571225781357523743842612,2466273990020038672796010553653,2416692306525116194132773708093,2416692306525116147950869389630,4569195799831792525169546178570496069665222599543844212648473415099071115186230170166003335570580175461949777,854888341061520011151939620383784455250267,528176061775805911466235863845846427246945,2178993308330280545306609066339,32142316681950514794732472094107708053050784214417353508102508,49016122486750985159186559335345942121201943551380596292460926,5149654997512760614201585455743982423928753953548259697024,528176061775805911466235863845846427246982,1225159429233894267728608712877960985715090,2228553230422868340097043964320,696978715159706898119611463301403809292712,61149356139072222536005628371969384873,90989360912665019566482039504726071855168882778564,5709344704366820958463942658111237387123663301,165506411576917374084186690055894606281,2505891698054791874441326797258,115168158155,90989360912665018836077585103222146494587411243485,2466273990020489103136084238815,1372170044585303708402339811307051012202977,220753519280542333276116780509248661110044164824024497995730020438222299603454,4238861454876626951274250379775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 314013122991755879466433583100842023185370547876565622501008977199212856397145363178234515656871937392778475178567495653214132011589756852017928048839669124000371569711889442377425665230656968292542998512500722902046236251664197303084291694456291314894878095959735934309217426818060115836538386892546118380925164796232103168154857228199885411324080447612281330201909693821988342838979415410458793552275510360368415411241317797014251180882510624609771200568977523136574922054271408182812044887768377505649209771478481122055209257449867262494831760379424509073090599546297163159467043926262530485649192338389177990961829594169877794858009183798922770640247500375261677103868223763980712561898736306317634061038054394622282464311567347262158332784065401626808704852967392995463106404585473018143237898342042605864187905566817332567607075298724745001662436578085770225379756387205023543490132063243524815248847343553700208608624966977226095688774324901515887381059869786856563543900599944463168679698300367877076433157802120599730734416959130830226643779902015371493317467453860987489680629771459965510163178734207438236053529430288896530495189081431304937615478494806153621158435148990101018724613459884522128585222573653438964267978691658479152950444462551599036615762867185602023301963964066200995900730163365416295790854767625838408771890830430660197130373864372209408320060971149586558951021791018734257062672252665682923463622842453307045873056139959362443768152334873981224523788824358312910448992309885634069380601963057602200569509461898225501016955746179549255957995907757100533961998934244029945164591984476110028603039243110993036624408742798119077001651081383079461018782020232957262693522963248556750208770581902466792978191667531448617237343678735085342145443081964674513712267235466003479811890795000383594377499175522189906969564292295073582295472354422528802937319501500537663742200135317507685215062466184806362067960730726598350702959557023945676934944113450721177487183136691503822349117891749096288366351385987528618297218714218636280676794655938686171315847043221308631413785389397175575918012066720406196454804476068805132663501005708114306195278260811548744625278535179557840086376673120654574548021182170972873425063448077905994327553337133709519771441701167441654973924667521276190986648423580044071098981055659462295945817451439315180408383730678990901235876879096119944146224510622043081295315478305955121064703671028599815152348666294969746686851522683941542387473804845294830348091863415434039065562075481965134796184373228846926324924746910578656339584207760697972382218302093937679915226958689397203246788537309967261095235479473428510785205355431291644858384221007859052425197679461991813772541329846375040932734802619627300658040471077791296161840762061547183923580536490879982222598541894968636982168596841086310865190633241419773758332521458000799494656819945729313312709321524185444344597057632574960571363368547309285468384804744158444387996121449553)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [994185466383174100167601659988894326913546679245104443689688318969953654374956532757690720848,308313423688925805147923027,20203716526244156951660107807105635,5709518950208685319577882329461493187517850212,994180493150810002301180106166412858705145674683596470212513914330184722779986407423935390368,3733733552221550857218802983585,696978715159736631650144885105955707691682,2416692306525116194130354840227,49016858192377347241008845682380864375443078229105288776655530,44215688033303393054756238808523593282693672608435,68086323139545210080885084240015440948202470836165033414028700766450611670494877627984115286904545984,27389418987837253052310245352119535948838918933338441129455413765308293912,5397411977226668240695237446952129756540838681,49016907292103973217953560206079672590577151345599246720705309,26947329742895600547195112170668024634056773364023013115300056904833311528,696978713618332922894503631139159767917363,15057492317627028041160514697777739787738447754978704053539542176091451639403890647870,93547211888898570501185469750921691437586031190857,295010370147111160102134602,2228535087975149991943422387021,4477393138238046542159504596739347935818606751112714155995805294024340218371760745348617734475418037209408360,4569195795730430381141833040935287329448073183259752955635831545140098605231167975762163323581218791077749631,11107110622447792616764323315537388007411819395,100364584167914002897106703180253242249,1026787492360400668345990230258791425141419102633823566156482951777803832174830416936827233169,35569466286038946718611,4569195799831792488489470512894028383449068002572542317823760804025070386542899517206354826433749186788074406,401540075386950107983610653364873377347267349929266652005106099123,300473969917590399290963012292708789919551226242160841117109649101885232081242665534825728263030234694641697084023796,1845483486611016836438120388575895764089494161817701625475756119966889780456334335]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 12303234884972398707018343893015622608944345691882641667516491581910053653465046562677067081178135188386311721276475340447351012303161477039457014106932761013552229942244684575181586738345433857749800534463834130679915483926399629447480263707609956382313689743353498705664398624727491298915722977946345603420499960515106339813166146815258901433197126068384191566719406401142081811201744911991099798114848190132489223133921655781157647847559735568675383377769247889933065719132883179152169886603159325337584176454290950143391042021093364964826622611926843058545494527176299374590710892746981901794567860584144352339059268614258924606504005999689601485198164813929254944528603903355616911329007116634951528071275906286422910781727535133435220658393503713968234721750845285175867278766933890821256529722579182835752793983955103301679524210014656245621295079983372324298553446257516899813590480660500925781843901829081444399984627643741423661673979795452593527186874406458983382014875236908494886693100144037450657125619110826071853389282853164690479689657530099222129932834444515665581884082134804184306443643806995727685170614091918467298724718507265614187054681376343547410490026126236360802655559120766679634062372534322824598146679959715303098634149935999419831159947345271692302126564991415215750742545727307294457271413919167586253813137695497676995085876041403468379356427910630092680426410149757152466111071345166568980966453791087508892597167274499197716482921041247165591171722387989491651380994537970327895151218443625549786973141918943587778577477135692839709682152967550843936819299471306365149289126932662611266495996057927052255438531429353780809076487280899378588068140037932868326930131667543472669571895421990632394269821973601559721083280130885203280614048452578661799231086242106870044112786062909712371288714632952436638090975562431447925876843410433062434221263592019450108863835605848404333329063599750458477175629647544031111811782157605392341203611250826018955594237473296632839820057409405014716341083352143978694259452979184966340363204024167213158550273362040196220866880104535396102494570680177085829430177305086751270685880779714455283749421005691428787803833553314155487786937739287904900330254734438361127176726107225444381560680562321440552282942607961040819061497715056046269843463722860429195020804961524821514895851809316557763047817700079261601969341226068351691982505352795893401241594825517383931051020265039909128545253346567597452495652259427988116529486146177729867380611405415079539331684404295023486966818716514536812808093012896421702150921169601345463574718292710369398834547138960179003248969764966080357631380086288836736512446095576720740315099400427300100600022619724302123960714484445859772442619299717669589100429543138706686557220154344775666483174273250448233226970697631225891827664511376363301933056390)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [401540073817405277732205258099135926830598850969581451053350692078,2822658041669001642297349121263,28558900526089675608296515823445232,28558890615315806407566541582214385,4159589762029295949455062082802,18256347678913287934654244387071221,5397411963268962988569475304941016887807321357,4159633288820155353187686032654,696978715159825771800767841024046118479158,9858089164411217491131970223551321512183080250,1148890979368570627246405889747279896257859,393664624665924,253897151210256208181929288,272040188702045547884979531,261156462124604322755126605,49016907283108430640013050091151814135807737442687262833386834,233349839621496987994826078,2149306924870697767626322093407,730397141692332933298110158041032181871080381553485298,25962752096817538851017276966020595,4630248034129552884,3855518929074497015,18824215531317459691448955432084984,2228553225847085059686940288505,2139393737724686543423185102330,5709649621961383353906856150312050012755207679]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 142497763737804816128355895283357216363609937122246067278015775210441937149192010902200940231913855502064058750847612444174895577737793776840029576405705411962510340909168571111986379453183696066208586893194522027438327973495873841694059472467246955863853643489934194701994752450465430338470170625734364010303209747251808051767085404359805506096907373923783372796060292524110939171692432081343239684394758482191438581601273248729146449035638981990913757236658547142680190064929230928176857366229869074390659548015062813101186843767687231193757392934275490067244064113609678980005351181645374546172363250250022624401544136525146732650647691226176559605166092597234411268944212124335890775911743493127039258985112674096416946489166524580132433837726614064971572625748996687591450757618101000325519811492237583138823642062957418655999061904408194345928756334009094175842309758045261303198388282441745360580055346756504397499726524877703682629107563953000923360515098099739268378111007570140481555859268639781053568042764404539718477451259673549052407505242577018429110540850967760671905486196283358404704617810426253124286519419799600215305233353098424352994742881040656216620041087685256484404538275976896435773824902202957923293264264200475907010235936922022809690284361576144144222966270684033201230103671532153201813795683627363980455054154803152571798251402505809419918036011233322739285697807694360859738985763616014027860113641820186470444403541871733464465099834878797800070332898261243438543702772957038592395950769311315866209952937384504409516213175555158876223684176079229913750637138445309114932478232176963252859614548216333032997383816793606158757507948123852806346069873493449632252451202768640045965275281984875666551333873162083228955014394972678461878994462813258695599195850305958192573238912944101725987597661957676565073310299935438207478665548985213689229455367946854997417003464178562191726887402766490979615405393656826807261216379677970645598590477811304216326690184364667441980432356729201470270877646491937754763110658763076805130804398505479999919420053448961549432717784883476638278483648867530729913453292143555755509878610908795355398827931357578697452082130179540245622140174146199250693948156986237665510835918555346728023465845118645691369496827264685698319210753299215500436515861788366787501327278214450944567390050282278504777579150581120343945568360040446999445644800284862470352165334944592767403079856079847293150842605157419010145082926247761747499539317132091891734720138739350060771390021750477285708627944833981874440189737097499766361929390677378203433131237050539028968001410495228953975868258340722415574645498327732749461601275526792843119308948902086452368714014042794686144167121101860398157577935931181783811144969358017470808050005193255014945015284285407658252932569446815245208020493942293384555263855267006831227626311402192)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5397308517429418825196500614753909703564469761,140245480879952466342168472090707633667,658847813905863394908552928707944816977412,4125695326173931013,3367302095947641991225313732102,2416730996874286876257057121799,5983536130425367766835511132771233948543855438259376760333,4100212171067032228439365920270,9220516915199102320636307003103454759391935595938707187250,1125520324340097137647923368559517553601906738110146106,3723878398533872664338930378301,22717170371062338806881139238250046,2139420337929748923379275769456,78433863750121253229365445259921335923,658865094681134689895133317838673648690806,455778612383807453159630455,20528264790463526527589667382437588,3138904102412898656251250532858979309158784762307140003541,261158970269176840963729110,170161387157154585189711884206973069042,2476164204180790063686679865075,2060181287704392399250813888254,22717170371062338806881139238250279,26947329742893792619298670692243930441914438547955230319750022735780423525,253896560878381844193453926,80425758513602996059906582206388774760,3763492480381354750471275685737,2535573240645719407059767666538,2535607091896852215377641351019,90989360912665683450164612871502528434538792757139,696982703573930343793219520547930279126933,409780054101377398873062101692498722941035788912999527200149874587,696959437215928667055878524734971201333148,229723652836803212342011805,745384844596557288128993605410610756432183228719310775,696981374102783336584288512231770889922489,27389418987840267483448755035044714382669200425478134207698791691643922403,745377902329975490493323098260987638220886166968707052,409779651900981703391645709752517964377025434005610408571345348607]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2220601344447846003360990084915931614964736994206433447816128447901821172841569178708144653818476113011235931341247155466153125752571546293772663072666856723640799423586401510261823443157150512058295258230703468748743925436996128858615804818211886452384126397116060518533161502773180083244867113513959774595515523696831988359685970009381627683063894447742518863032451229325563797684279365627929959652496684596737251365596133913595807182588979432706649237364933870118660536277841773371057231931570325978807576066459861229714838905451113741112475022249449631274338588243047842896032540227375020704028455064433720870577544180358766181177190887011991975130359689609512345582577338946711708122087375979046902940502958987010310754086695560336517122094073542381604804081239044370811486860631644311060745611865870528414832332661982770789685160328377888249257146210537675857774944783066836090297942477522588428644282658376038120671732469114327785327739743365818856573973925230282550643123532382492028161459176255641089744699742629872935516065728541298670856625838804190539890636959967299512344277039017362684321557027474058996710936346838198671717708020714894805813906294711817264185881994906481283855862417540734383410208831566795770889314586447100353855467466642432045967870641102533488859049608604236486214975046107163632742199585239945475738238260841963123656719303869317023718934026307428737964395059774619503777640629641021630352155247794872963929019533332369554967049711913887102791448998222657044008624403673903548420279686883336972510589872777249913223026041788405114899946241152392732530019015947697189436497211414282980810196248286438210412669336412409189310678399943750389304332486425708332468875306069024545726869121633822052972438789513147814360889500083037327983795429101803738984063135779802664580868679861153789290712938513990752643544148034557462278014651094168382318533208255948513686739567502839126464398051376392042259431449434205301725922070040194160453988939796965750394340316774748877326661071013919173116480378269562325990357159308526308753193144055390277976008819642571667104842949737290212318778799778443720659548696486175421766383031867162054670012489890039947339238717684179946186048649001383051231521173498345010509872957517064786537940934910093103666929191557068298238609144075723644281113625546524726271519240709859679503503950702354237215890892806479911068090526747376151539561727604877276353300025431499590573906978372805563037952290911566194127046558691572531441157664614975038284906986510888215932790508816803500732484066095721230619292365591159426440290965161277635082160674184525089638215347189245834777448310007748635326791824507698786532086950718729610389095568588366021388072522500738148317659399782263721229054579761139405720944002493466902975336182734567330499770565826140439055179386802115201100047627706288847015974354060994995485439298867895234147580913474741033476231989037335483097013597534498865543535268577694701546487973155436)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3724005336778040008708385941514,2416730996874286759706408626187,121360530675528094546023169160728795098779771040097003369441386647576155939002702127999286,128620753196453763107427412763645526889897198070072,2505848169197843091267099699521,14814510494035385635875542665923573251467713995973406268118737190442971542084544768424,1026787493513919623130153453920938317581152645800880026266797912786966371607704347499901102512,27831130734285795427774470151697891661960884141969775364311429333140515258,401546503163641106386229055592048359126616436576368353044452747713,409779651680272411760548000911523455012023867008618020477848037838,517429106241139541786896847,64474616915991933142380636037341391315,4630261234711538132,3405119383649790421,3289468964563812072891872654970840362867214533853483473727990170003932,3050432971794649077610860653021,14814510494035275207978424247060366535942525434088714114077668940801276881486246980073,8277943945184850659340268741583020075394586966459327324060809757408224081039965433930728891263480,1355848464654330998923961993449742855318010,10883983375783370552470684642371488829591595519]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 644983300585402984633904465676801877504781416029143028453573548568850067568774803646159185509328081906838942017899703863241319438542621934263903680341618049793255883492240617705158746258201894370423930020153246749785474128994068960684869254334818677036966845425639937610062758182429299645594884940490790398260823993847103273904195500307588683927342667951590459475276621747527406179765834070210520135922519286113899246061888017494730674980802045159906522640061523476494764256728935331131698084571045964639863567679457577244147121531507592066982099837141871712983429211105591673422846181962801066905212492768579270564094016172790145173877131089822385887857271272885530590336787041392897846896154918360018773428284960275409430601418325698847848898178194463411833142364698829556365430153902124197495723309270162046732291006544710719143323002862568127568898575191582299722273261414094089932537533605688834653508193037511849903337031412132667280679009859509763170108951618484445573877896464397647978772967437902838077123158511973086300035989008297332004436128685483810964318168925617195026402800717732343155467107800164442514178201321898080449234924344435215232722065637790532040003218235354675622509976678859056264229819919961640952048919987197030025846202290679199816804593317308863132819873281512892405013186913625340150297349320463032305263027754493989427131953945133950459483074086929010213064930812055097887253744858009996888969248580213850232790889123431877692965380656642148311879744822701458509574547692448533947188339077177995743567939354053441621543767063690171755833658321035481352320797684980571317259319335829146650597214297502128051222566674849807722033805639685404898779174278194560877919883094611890880965008316253357886310948885241355579743003427412183134360579121855682781599507997374015535118290053515546265760149778312727758493157677162026490880741599277728615836912327259765393970580574459174465004106686543561864484397764129868908193736773189238347315111279939968421806731379758078941575960718580964230001662794512481870797701938738400147016918708805397949595693614837560249067664103328273568736508672698188768817331921180071837242909133193172723781908941391174835637631069926805705837209435385667443125242479705107712206102859469428807676816371468235861922444852047641045036598952983862733828744687727016115630277573122357813343133237789046841042545789769638703734189740369205478003511987422419409652823087709395249977432261940010687695969521533071947827702463184861280278072111404402388236786646446277896931172620560500857027697152458387765482724219610276867458248166587200070126604509519132243924821576761790321644726819853708709157233985780365891700947647996655738406997499788988310736190304909215379912137524049402539015468968797943673966042090786469034744168876005554762839601699319280186792257955471281)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [401546503825511531550040003263840633825246911840415238019986140004,22717170371062338806881139238251365,26947127515314587158154374630123279753284539562958354992342012332530117528,696978712888096815043700384670390925536153,1181593977776820612709610556425394759019425,85080409377229438570808282338099342243,1181593981022917380770916061015327021607844,82219146717755828888140537503220955548693618273233,1393966071031929546616231770352971366575061,330785187276498868298474933450482178052238149692127398862709730281,5983440337759285121599132058299545133604499261999700126700,3387150241382492785279350123501,673539250224109721229058296071788109182603085782592511]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2563211516391002551109650361990941335291001941057211533635115888583560385145419263903146762355425127204628481896447708144243660990967336831427934616990367613702424933650160607621913396291155406331840816521190777921923880680065735058635924474595017513163500240392998600676310278147482841670077358121261298551177239216627747637636097281101070320675238987176499190342069506679589213788966269002023758109307098400993152388511733281500438752093810673798888241586069509281778057875725681177456345172931948145385963114336376892751945298799854457425387507310589189876816314929403136585310118580381500595978736777664638003860083810531097155268306326169964835176640902104084519654748911997765991481452957984752229691905542308913082600374373309762903162353027510778894383464316529045925030999317823797798546819069090119259721450574530608329939574036901899130846783629673097048783289457915967946615555424632407843087577390147697343391179893091823260189821826447092402969504533126035512732511970667030065619310319226604775659296323252686529485895193127190301576575091180434267375626899536652854299506718326382325649934584481743936861088214021572863572403665475570732752418600324285038175771202841328486926663047882524704486344635835201432183395028363765890257878127297120735180623628129011924517696403752104274425032381050466305981091948988310281039788791699762201711343486648894752883724728284468849660919194478588016785127956081011771447539589573412153595066864536014135107229910235852935425385719544023534157327370597998711515847897805776644544664170944833104962933920601671879487631205195803051821836239207020755761772387075044033055768641214030916569800495401637196165228841951987627575110423829265143899645690053286896735584145588019540375886431107078254904435841755410630630704054773039478859263475670737006114915381203978354819436469348522439328386530821929920063049587609311911716251897532525987964407592300172754550713029631058575904859570689665687108364033526520825188680372656488130269763103182611378295065403771797581973124322472424944556020600417811404623544778976727926715789661114453401373940504682442168869512240198359575775143069433663230378652336706066483734519805184905773654294130510352233219730143226226988509846520273554938402690267016626743127028047077806162326223963749431142262171416908259461967727094043056405077355632099607413317539896154525862980144538639381764377790880441288426986611407672123936374707155758696166704698681411264155892162818921927754295538265055473765480213594970077299825878149700607888530387877456256444446082652386614600423912230209309722519828188777400200623474417129833312479613904521474449803579452292398014782254293012404314923279228346744254755165065278828356871373007235495598786811962375586636008929065569973367137267408440366920605588122726860021615364851906003272)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4486062470865824770,551988664085508,401543490816678545943273362084917494145367182709801895283419950360,2535607095586705494856106388761,2505885645898683543118743743770,3289483775510702673861756184905089939360252539715691320060143787617624,1393966072005841792354512108599409581010272,5983536130789985097839456212250880236412278625479040478588,9991915442257397682466095763025610811229515137,20771713123205406849617474164927924,3405132584231775669,121360044889725797103482639653479724087937951096483133140930689030887714557189954539400675,994181487311615602436645325368803430922193669097092293275556094310976423651278751559328247295]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 25129242111611154742636956054740192168558182765810902238592826084270929324530502119916565120341814444161340523391887896105212395696183710909644504825992183311393843973459646548749974984689213076451247993613053533705290127117114370261027848945268501685822538769015347441540292744103241472362691211818855604169892969230228896716785734384095191227162295547551758148479264695269450358364931993860759246868497244217341387701076112544668544098338148596549363801471323581106418534283728369575634401741044431790062511939777273133024159692348977909096214205592385563578819508622199167295782038578320094735583963285098622520075067983932328303094091691427721122274510892576599236053593543416863878615256576839520795521736150970458095541331486373151167432725934833696904060586133780967968494996255884961368660151015143059201738519958735235281712335615193306859660606585895712262198455795721071530459858541955787444513088673488818777890522346850857889938987819230573301771811465130970962137717896665892971245679367571847957322678293300127329115194116221368409652276879783734149383658543540750304774455552554767188212665568358981946682834290410674299201898587903942331342782796470256205776300522351979424938139905131112242106378108302167167459325640519855904683350741811576702439969963506192227292018280532929899090594965082772781273649327586479301658806699632951115729357396543142595731833215681590480530688955632122507100540324452342219050126406996520633252033395901990676099956555242232334962699499969870536017314546595854921568764063256150474467201252968871655246568170243064453117716462382760500246307912660709730267154184641135865667843700120353347955728490640852269485800577686495868721485196518135397034345634320575521932198020547668697610013055045078716348344507078236044907335947495534520169174664066725256317834999758945386023758098350556148439160707491765851689028374024988358739464724376282303250029623255775032462097093385155433123695624436325982004727253199389843459256173880767595995623502551071726168284963952547805927890740799698950086460558551465503537765184049483374062831058037346726441395101836028500983859491928229034138766034370520269278662468469450128212329837177730852032617715684038193823700989897589373444230621091861996747438610253354683640187943007389909766516925989519792100262063191384832298224061942323320577334501579500732404230994448351634767521261399922737587006213687398828808549409463405193456958207965487263047891612460477689032143354979949412838359878109912495661055119521701253856293746060714343397147314359663795887454566405869847169205079000285196750000429948027906044745489835515470468458234376057003330231332234844482435855441663939595515318060515332208641405980471217737683368005714971204695388429118365993492006516922721443597163580979481101325248625178075475402734700223467595256830468)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [49016122292163730191919587170304678568188336299991137849093749,34399838300349620723728113476447865,4630248025539620516,2047364698541441415170712255066095569481382,205376111140952779020607747143664021164,2139393737724686547821231615663,1808404685001321604895025641010026964968805098388154590123592356074475813565804237,35274390528624593088206,20771713126832922124148122482257618,85080409565408419409273415886410100444,3723878398533872664343494799071,3723869935315049426208776007399,85080409565408419114035370538346458856,3773395996563116707419159277330,295009778626020415356710680,14814451187675881181906752321748877151494392948057474381129407147713127175921175015283,298640689741153570307321716,2416730996873115801805811003256,500940842727612975655387475453718418337660,464033369698226,3405119387944759235,259941189976487975415820228,295010370147080373776560069,3367343204000643734258934493127,14814451179530826533340664607673317778951305252817923732468042256524461061672439820248,5983509184718520636450018004581987358711704938082609377279]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 29387238486840027405542156460072059884270853839728591088205646953967938122769064626959329084763573699593899492427446478665150290119512940491217401887150512429059320461613993432393956432427564205289005413099493698884507263970568040663707337609352954861726895796894225245054603318445385356941564932401143430356295917068421380490242318362759281712517636092827449185120253010847473955965745780716035279113053000970320852182234446043703527860690527111778531158076272045748238940905686015961190645636799847996895638408690716779168959087163389378110337567338659549017583054383581898583674107912503782089488459974930466797705166224594408930062986124746743822563272294904363559821518130538438214041738035491881827079148070462900294381010306904476050950718921616237979457187854080344655095672431467495212557123197507204991258221348407847328099806557846940946501946677343203010149122200897125837896032072420882919555623737676230488111039740823280682891902415403695630956678317075531459780474059452941739080557738310294404923924769853481469260539641244310699817208325645273514077315480501993838998938411576563495598591417376174440959601498064589861819505119542692426371507946974287934991429423708535570727209920324672089201302511552964158718613810856393055671982016651854976115823354680892783218006427477646587870526919705364763309560464362642545961032837291748966289149730376996789334661320597602878344972611555124481455506462848241921990692531727863980944301199671430520823855458273507715015892733528493035197318202205546849500934454893189757033386587921823071329663601266515598167644598321161389745030101433899250446456337997622708269551623026053654682560880258593816840974862245235895868115920222490940757842583102865078892492975640474874500036271259432811159033366963106008961441134676696708762489239889147011566732531134076793958366335523126444347169602535045261889374733014192705715001891985768964185920391948621364188370245756581874341939759072151313667982553134756378791306927320800367907600701448456629103729645112117260994931534048083937241975148384598583319275426170380985008013848986622197643531253609926033703570488225582135777195485110567199699026603666305192140363895904007848618696178528023028674947982810602795665855095692331377468746250209764859594870877269833598060639591408097097191801611721295132526575777869030583533241897991844556243785893154737900558214246813927422840108337806374808841888307219774108478496461638692132425938164775075834797765427191077092047844271511909518371018775824129852026218827534973795099832199823763108846926854640100605097801954303254660616778524612425141934064003272225597272949683495093039345107552130110335192992842102978710974805071702179191702582403133611879483178678052993700410742508402060841658578010502478173060741588822700682984879482338265658639803445671139523407938517264175104714536465668020628497299267880454772656440189497285415570)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3367308140872104142332653875209,2139393737724686543423185104906,26946898204363818603302896252267454220066783793424017022825200388160008203,301058541290275644221698061,1938453072505084509250413354152988680794127,3783299521305050677263940038672,162183747275267284648992891652345475097,464033369763866,227301668694507496554770503,2466271571725911823529207935049,85080896432395980566785874392474595500,252578308395567444243251493329087115438,220752525024575390417768635563755251546486818468340377537113204395074044211456,2584973558849151643516000022793,114093633802,3773395991840173693419876528399,2505885649293406934004113486096,253902021276796855387795729,1838072792899707229142689889671954725621860574964496744851371782148358346652168522,5174273840196140618331341941049137205503996241,25962742186043669650287302724792658,2228553227175809090344280797531,2505885651211994240328923132265,295009779797226819544527210,2828601454055207348,168167139327118250309228221686038016437,2416735829182355440764118413759,1838072792899707229154340778971120097620861409739228599438384263449106513211339249,631625224633317973171051116414000811094515,295009779743183624014017012,49017225883530542080439169517031731179470555274336453125616127]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 63852437775126435485460626348821094153573458376937100424001359126587806976663621510743025400916263863963735614168553274916448393204617713030769516326024731984588757989336191822891951353311691284315582528756393457828331161097520593278496429910007229717082376206001691893730465275582064098564599363249823706251334931660053944919562545635151990111497598342324857969384364258073233814260961761546082287190555610755863867358919204860684261394811649478508693303585808491776849654476693495817509807101624354781581980580235236604506712664260048342928504040388939708178393173455857277689549646162181563725865192470875085387500490974810254106308200535600135443774268931711221650534148565653045576303873119939440832215492658531431013843007893719243653076082375770578846281470282475109229449611123943834334557771354193827226554093091889252461973302080567496066792844379465142287753373468077233652640021683570326563458210250765207322049482479326985078101825744429165683203068579103879510276139134176702640056629856675852757586270382276331130244032230300784622390463274351565688128029633520067340200841795189455406732308275530541719422771347556597797710841169356383441745771464354234515685013411508261692655202474211427800543303793959167466234974011649950699748450798417609834354124484018063778822638500975518521415818929047407716820732430107428145401683986963596205238911683009056293483533252289741610129834806846503104942236230735459263840906779671577010335837562116497683020439152564859706483560050879278660815904907596589842579095735567930392740680173155599947568621749485601847275736757123806213812883208732433101309327531849126765861157803508101822807279831805706591415944602052646888095509369958091509066547029758172311806009252358118375668740607963337737995044652527407822232182485837551669896356790401577832715651466917065715161779257996558606746440377438761660701302232837863843000413333751617643811299826820289543577082373998634146293790748608985716062715305027283428646444442075015494614156407311858643918252070950746977122927498046048606263042396137019655101445916612069827276832510550251631769406564147017788572183354783592170830239368462074886649769586775736343775296379783184586988596827568830359815903874368316786794100552608963325681998828450451863209259849139839622424006141675260977462242234568684367024933059403550541044345001975336088233014581898505631888479584640242123717550438261790399160980995845916298744661343082164001502815392628373402014898252504582956777435306319004355602775299923665377875509446286659145883057571812660471646188466245217522511292659941058624534444532655902475581811430367624184322756172752420268415645110478954869401230595009234984756721326332108733543763395988591930437608126798311483879080530758546410202816395645337919633236673831695625571518728850865256766987130223232255044691912889665107873396676666130994182360103971940958802175274449322549456218888089740865058615993792929512544)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4630248007016657491,2466271571725965866724736381620,1382992619900797707603209543515723709526710,11107099720784385176884152155400819184708498181,30992789678532008598230261161767686,30992789678532008598214867998978823,29517763210385475908497,26947329714913986788454522539548287529069281293962764760692147056309089202,295005647204103766481154995,564483761352011404851226498880952807507660540867631210840059643573632540695823799414753249426483274199989,80427705743796209186721612236208452534,45803153812212018874504323989431710922491909462046297550894018,4558058486882972612,3289468965166413920316247005266691861454133507202232673320647802369003,25714074061440493402659602358121569121282436306844611345331193,80757065255602587603728630330108256071156792177663]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 11018908379192268426794388588942521095472895865150546680523117874517529076163293516785229036847846915764415488660084859280998565193397983729963496396506667192612343303716535974070109502697460600117581424427792361385432964860884965834726558283473895166309756526686870940324222735670034520953226496442619148548133090668829216556000019163069383451954722092751264587006776805937862566886627433776999994119248294689201133772997628261050281301907161109690519956861756396908464210640427154508291486855698690050320455095878611865195502294088537981197646590563139995503530799077458423224824132526194676319091340621260760562350539822987211826514502110966996487204053887481594190961818615459027141383779613210160635635635150149060973099698492411625304655942153207196827225313497476540337578945088631761831360187508424884525765818267895573457432138419123122950208414782404417682999454304552109631281110877534812053655146579013941424908967929731663365400772548879428817777519937746843527265870127167490007118872964231561486752045281887681615239341124643072977427785885532065368128929013757177333320613135769355542387646685313664138961421339314572896592741120276522033670999868472811215699489323802968780104501701995452299176744200973992946111204944647295393393425308365377438302472965014221458426058483308180797614364300037324804225839501946600556268461144895511738561358182511868717180989706248380823555875627187500068257515042774248159811141521361846370939147419428964322421998668727601420986984714286269526502584624345091435935883557816117536548562743225177055581524265493175760044523906355606454450863137459687104256360332109728458898077280840456054240130638582751618297209787227194877941169917296404984852779147484052347025071654305348927343151050326682915370572075396731572463514711966783346832641503755234918097612334598571511690409657312144666670333332138827333476575337963817234567749192647440818448223587963291002422905373774787612593947010734191796849521736849081811358157946528345763937978938806045955458763748580709731129427799636059164100863954074154870602018020914967957755716344352098025783889297617352680723813038256940419981805769878430169550485441270672460356660990286983072556392830375683867674830703267912565297144546339827254288664985886908276532267557431641134796042507691258677484085455199421239756371968042677123278344359992583208784275292088532751620039751697477739872254088638560977189363789758389044385526629377499043686558465142203920968134185304219542264077544313743760494863000758909747023653407914151944328113646993915331448990018577757278507188180022335483969389755872277019533792091793851845059245393300189709475061234446892211671203059424187214847938795618610249479628851362820839158108783513862715553716624098693806778071434599230317842787125022045538628515507615979245209393613093546851948798238375037892)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4630230441943577612,3763492480381300654496773190669,15745023091536398202709564798879574753651930132,3981527350535795768,1203342803647942690460396748613150670861378,124972127893364705967815209285264568880633238729796,696962762638974782829834699979537490392138,168167706273830821572112055185643943018,730410663794444425146301512019750558003342085726549106,85080734143377154207030551772196123927,3289468959340086277887514958440953067513340001704439057697278450119979,277818063068330149456789276096889238830,305894244658814945802499376,4238846938763663436497638012209,5174273838200919420804549104320636114019169586,2416735832577565314980130698548,2069121502376488532259658396730630276265269,189425375231147869802389764286326650171,2900654636356613437,23762162853617411601727,30923113049906438638381707452834580057235065704249820801340650954755847489,3723878398533908695342758245698,2535607095586705494855033206084,309521317409670403855234373,2069142770024421090913625362110526580733254,275160580959274943605189786606227830088,277154422952952317414545497196648346953,27586206572935639493346091229558095,85080734133502650473727616095751124306,27666474501114692461457323891504474,3369037809536087387,9817686608908242480069699531584864,295011108088938316237157730,309518217924320462598321508,3909592909584807269,37340479921228655146344,4125765703511389545,85080409446555291025315261403993486699,24989127030200700483504968248898925,295010370147117773818082670,4053593749522494831,4486128434318423409,3763492480381300687475947517299,30830500685096632955806388292826484,295011108088938300935812474,4594096082679313787,137392037919699923559231148237252981079833895810439,10151968903661433959081599386980011846801421901807940613528,295011698474836061458314653,33798524890939925083553,696981374021683408729886701797839614031273,10884026937243248534600095947478644943449503147,9318321265368873911149021615724841558600435135439221634538,30992789678531565876357098164434411,2387020436816935488611519837677,3289508459686490985666999633358025293895068266063671649963509648274937,374541986280246321307266988698471420911582848694504339705254360381677269235199]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6152439731278825416675665766710471198847074971077247797720324904656722505343223989498190696845755234442404378897190712517860757775381363514685052317712752920337833541027430503616323621297996596958719102093775015515080593143468822768356612745447269463378326567345727415996437181132397783245742613002648792520803684400160001419433739506619423095752313551556489575249888612557425737219442921719784687559590590455239337435575108173029821302176767596419280162027407919980410918916910415915223518686065794977702133203323854033183840637182988859890113499139370306520214383739766338677250594521357990889655191885217679409775721046466037030133689256580490183111411331224292643923679913776214144562566468730290569499327443153436863013530777673316926295261831380101707696280733861263998529521674420043043460643034525187115242517083217618122364012011651115726411775973218954347860631464754445163993596438663916346120277357497342086786117494548259028828268621030487124230119219971345914090935085840451317560901369597034344654727682144351287280382870590781002533750361329122863820237328656626889362544284428170869754404356276335156400112935166938687386285230966444660515711065939979456974364309987390427496907189972091728276550810468966007397890041654976274974421264378355561569878602215487202181787956390181539826097754885178824790414802621544289742215836620037831076365284524848639561363161511585223229373576961747585977075714211049206946301872747128705294982710931151351284591368877805204201776391411729908629865346736286292848316297934382247365918652695622105177889962192058628578258761810859915325161813448705476265518502878046665281779297878425461570141363784161832234285694793839044332173079925182470441410625306249272515255286201605344240090968164938642071645144224295147615959141764585993395454883663571827836469553243896088564906797392144863595835406971661646632443529415131686483498733568230001294805442539241336196025816824105082022602984281361757454068357447215744743708177453858886128790219971103950137438740774890378818824001032169764284269051752893146032185107132356718858522843771241060667365699350676622858831828511656430131944138637278879666991634427306989930125180597364811224211433114929832734552163311178664534110388014187056289285063104029640244553986890910343428396366965512066745739809775910463826649023931316067190650179595013676229087133628317455705834763870843033037026431396685784179965907143625717521112665655706339969468077190280821065858718276470589899360596053686594809802994143788454289303595171472725787703524148321342480790346576008119392046244030561673514456257006640136886752824742916737945656295069142358896149527778278248094718201977618991039071015200959200337371253151412181118869726382614720718732953939478266294199792777212407204908809489807428441371507046651892264912313486419079397575998284608285103675405660538317310071514019678640749279412744728016502412380171866421905656680407367405572256164596606389189256163451077921)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [401551325645323606648803660736881701144875459730974745224301590024,19797741466013547452198608935106067,1393964077190173596047091837218573157545494,291385068013400438760289815,137386863580520859698360655193359660743264448591384,10304702164991478401066422056662555,1039985999959138825356941495696395294750242,8519565311665265277163746358476585040310449704,2535609509748473419240485959210,3367337155829698741366789125675,2535609509748473419229479876141,37635573774458804385327,6253339164199505250850351606452916961660626112405103720056,251480184870609704674932347,37635663831053085718140,20771713134087215055784415351223935,27748544965491805048157392490772097,302259497341747723753043586,37340551996411657500376,301058541002001273374521097,35274444571820121536273,37340191303813672122133,58490900147502390790198005455852812056,3367345621852282965716307163009,3723869934872273547238477412227,419654487516129281432305347862418701712972149117858006037900441560,3477198972749952985,168167545163502599707543314227048265695,102822361056,696982703330798934589699265315005591992290,1306768704853120661116066561832734226921444,3367308141019678125708655867877,231611678348552984588824344930276918808807050885950763451514586544638024890350,1043088257780284121229160154752317934072932465828040972569265764168169680308785045170255706111]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 17029515243147141650910239405188484533154078607105976630420554629547109846045271931447384007651308581504704468316776705761564059575612706032988432648000997143300258704199719825253669890678558817082631685468900300535116714685922932189472329453866615590158016843471593628216858465150552397186760238934474985256854156239012732235457860807816854339855540846523711837513037457023479410558794686622684153660424663815840538149252004272186353926118897681065448785407287088885060666827085605759181316796294609385784641091452116815249907975840637790593213340659752610515405453725880417717812997366017647445942097668059208288791898217536578665000545670627486956927466250270216463042197188073778621388471827834864766520257522856920868255746037369258085588682404291127265775129033973000250299434324135427022080968749573197572744143445204597384991653578585658102925420126803319403865706294309830082306932459075180070686161239455752378538402269459695678247403608654657781622736349159040190354403207765623910446940517999350936348671184826118138896153396929831635855869251800133943789343190591500864158968070666822915254049098729512754076031359734958586038691718300221106603726680201142076739620631286357100987254241906475851297146992266438015562031986398604787678240670470420271258859323874644996128745150439544788972506751998562753804454596191607014642085957978621796843080231845093345285696729804752408035736110409149931235703959134582187396116828122004396463133835594546847221476916956244785076349259069157812903106659244482118507446414612179742145528798528177641137683890818189441793601390313834554483469493146160433274300528378349014561377947985113183384488476326989221907145317191366871399855700490146779555690665806255876005673383719924736510367736370428085917406841147502992366583468142432388679189985184983764642108653572490361655229026752815768102720642970234031664256649860014046271686295632811515583300667129023276115431250034654595233435582975588100020254739114494673664277646442442601659657764048154463194918976455220286164005483926595695913223112988833256590287240448438327375876416155217173685775956236609744484226112567312966881846420382000284618399484999589832326457805919096139406245122158789094938426743986200169348062787472439914602389343635818075981893235018534743874876063192638673174539989872168198705712904867392073012709567216213361011802327410556852644892275001922206416145526093380416785983042276122928520262164875500179076501760974307119404985244353609246507936423448983772719960982650157951669663302178399457028652865256801639498630726190881006282007637831851054075915480826318707880228740264934595267777870005499569373735081479629393558952806465135943594760664652521688560326097809270624631976657362774500822859991943022898663582323043298928839954471869087688582162130981526196277369033072912394565510432469753456732308246323238302630713713008163919251960546582932164977576258997719532)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [114096781342,2436534410725430145578361468961,28558890615315806407443396011276368,864220971415671,582745994705016,302259497341747693687257272,27941558715330571046566425369825874159023351715536837103345218199742724309,472846642591958,225993748123297664182642430146966599897,4269801720039979227,28558900526089675608296515823450332,4558164054496524509,20771653705711036570010122649647329,4486062439458420962,302259497341730127272032483,20528264790463083805731898353203428,500954137036049498684588010755248139679985,22717170354137377332263135310559474,186110175648617515027247293419416598774,22717170371062338806881139238254839,1393964741804221002479084519859043618011390,696978715322035523773821349377396588558594,115706870019,3050424506805154581182138693892,3387157494051966750919270119685,3152895787706759431,302259497341747719458076975,416361670424499673400986093931093543931931699569794121774020311434,58441194949686898080139,512428528089490,5709682301696516845443603174216382146270607774,2535609513438380744113234327970,228897801230081928491669760834686813717412528910996111234910595481168742070746,50825227252956475306004282650766129336610891672631432882567645,1875126263775187978317773143430134773282126230697132476427632947046112357811370484,272032071576140767028034038,226182930192733766029605358027798354786977315462441375330586690198174301829631]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 91107969134542374409836121964374490828814474967617455477756281141987707380214967028145439065568852298050007481091057996497425275928875365568076502545911237567526905264086342714163126779117682073617704187439788173035105742488121249657448109472091986829087392462209617567440085307203059302848172205908825411690979843537307778851619010375740056835345813926604386217692768694784561117650397800765449472635726257530940980240309260149962662205009040145743482303850058179894244833814579531127038493571941660525318019806764102470024937735182929077872735022748897926863626689819977688166508402311000663148362281816725108524049065341869353688530923837817514235638030818880789010125602981069554391496130374809924367817415079050427147659030844079300390567962146562031034798045162637838712686554552546451698472677464235154745913560836047223657164238705817641713996526182716387894768124239896677119797024768945833866456694007156392403969667628652495279090074866705203011548208331669527210836995451611490603637280997670167058914303727680195951349540366857731847062549748591214887667187247275678569881007407998846790747592117665207735975434645187957417158131483699931122949105662271050910856744709994445708011128694992997494367016339469794903323202303668596475383753537786196885735510370845266717284106751778487242880155578396272581219508235335180996613547042600452028815323476008243385818498932342427248222792634222232713276883339043161428476444544867005773165794929830367213774848748847055636722827268889776261772725029902925479223238771393020008650765236266256430013587965731800168376641232663107667421704794569061237560278736862098168379899478535597175015493091054426858472059555098188402361247753490775637800895798711875291130745887582385542175455621631300874438941973666761153932502529371456176555333826129238701389314258377764002103183617668960359869562611299091175868005773098046015540754246391719930195108868151827437971714130377788490645345417598844689780317990767120728339208083193817597829108687761610748406517413606682564193401014530104727336406257356245238348323513724929987101559144024563992519616690740298228672181094151713827885812574485419298522976989967838556952404393930750353818707733473177172511384511751632548344108523683609570491768802846418612549340474325440608737809947319331905496171994622744396223129844179065195065620743166148495115912617833992303572000715909805303340815933316549502044952757113444597491503334183742316585515254488456461373769716052058795463072299307863810271206037115311841155943442305090662077195678320181728109272556665961673125513271296824572880770167967401602862432493325552334492536215920815058325529737792943019675708890424987623743436357248129237027044495920411359233915656430346894994677442701871999505209891311053331663301263477564282916370867568420273916368823246884958172111419464650124094512081877949504048935050480575769586953219765892397170767598414124257794721989028)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [27941558715330570850131602827306580812531716290152780409744992078269921910,33588581533914097254983533853293176,28558900526089675608296530587433593,30992789678531565876357098969741947,85080409446566175637804836508893461116,4594223630059453054,4269832506096925311,28272963881132700189385208075491471137380733079549398407260299187366279808,3387150244924393752633693911682,308311653612226236653714051,16771489001211487547457920033072803054536637075,3723995678507222218809292896921,3723877190198438995841274100378,261155133526670056931211931,85080409416835059856608916077070039709,2535609513438380717723344648862,3477168185889274527,460609592719251970575710880,2179007819424666690570567662241,18256347675286510475810356862958242,5397411971243194900738650048891019547103509166,5397411969249352907061276239535308956682992303,673530479117580098466699459183130813353133419493374641,4110191854149645906175587269298,85080409278156758284847949072724277941,85080409446555289696609179166680169142,2525689064472805861821340203704,696981374102832885625458337764288428260032,2535609509748563508813944896197,11374605215990840502780539647811508465249696455,85080734133502651802055275002784922313,120903798879048162997320397,85080409327713050205361769213288135376,93182014901873615674186560072421797560477623696141,2416724952245188805322018012052,3437809561731836819383819716523257513213099898693129318060371250396130,20690563683795981453724519863499752,82218076064157724510445194916814339956953588874225,658844488645086475197946986103024988765170,3437809561731836831368137246120779954627818985754990076948059070544886,2525703575124848445081991789559,1897368297558605618367765993565303356149871465454371001554959452987144078147075068,3437809561731836819385650697054039654005357963522364669543982133820415]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 71592988364196732934407009297941199191408058052535498927549820157238602176165168769328504776126049153473328104654266021972802685946735065290849925517477243160259605283177750749572713523033742263169598788295731803932656884743783084325336291207492873459219555894723917918095334974568367818808109853366698928314563189825959654189791790409434209623098998287578657988016113454678031110059682344917388011322941947048549933920790287121405730903587809390125139683688997956429177547057594113087890224876539443155009190969980125555503298487526163091451081265083678087004506688404308613755925741394759500872061884045916206398613820621487727044714555058499665037668631055759506440129572867498698892575917262948258305624519224719301941245605967317619637549468078520672408895682496362898585482802597094186107881942333484199566440724348242693700008492785286893758676940111729109566844738383205936271324468835776087574443869179046673162183683343349017448172760003420924807231931134286845660243925732022592226320789019321509595720775407686720298363552192885615070242769071445981492200069324879631473168611641608382131713573452487292069220532571984129250966300348810131199403470862099554042800478248597171858702340500775030958518444253502309530671426025891378718928896425503087038075330227816380838246679898711480805671820453654385967277671740047037190834842227895217474046262854091938240568865978122032582865321167213284445782748021064724694802874487193503121935816652563420353402010168445320431522666046015554737895553894755790653599849054399187123181410090900349162009872629217603364258900484145943386848411189839783691527995770917277272545793853473441207264013772923053551111413670709373943414519333905383735348496302903979796683247538244772711966270685299496098490714843688909144823767622304958213425048363817505199072311647825603963439885053289618736994757835573486786224294858727059521870888063965787353291883543617559124769616880263723416587844328335940153443303932486284669624594967623734351352835234825016549000356216070938657668229286655386526287675477037053275095633211766108157697925730092445464983978890061306820131075868912260181552311177034137218791028244963216748580709702927579156126216899740401513192698896142391986680808618763366117418941031715634028857893311570382103987173944956934832932493919395086559638309273827460489304257262363735302471116976319094646933451287318945926305452850993262927821394302720721415529963267656358649091237250828792150666509703146688283982845316599514247068215324127948899610888152391082307176881029863334343916830438933715929332588519600681691292282324158130506949577931193474056058909064984670598840613232870359437068182077036576692900358172880283639074797635391703186916550440222653463384903107695054593441462876393167698801766236885551467605450044786283609242682862033286484191544180148792201268892683878426327962904988572148002160260398758889827587030269971511027998531548209613652)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3377255186353266526451082476551,278086736225526344729148424,309522645665377284733549577,2505885650621626486725390547985,302259497341747693687258229,3723878398533872664346716028070,1361291652728855717537015272974824359443625,37635916048028336602318,143573987109859426783292477270082632913,51227354433116865446922476835489773667888349441270149764496597,3260969004756778198,37635663806857926163672,37635807867068273147097,1393966071762452872272037522319671197088994,1393966071762383533127007692584784856628456,2228553225847157128276899806441,295005647204103766478241003,15543241085455704875137665380168800767814988855110176195670570200924523362916055268680,152007589652457156501589629229416323765476266917202,3763492480381300654496773193043,1388501613280131897320932553352704697351514,2535592584787088904004961877339,93180765929396965399372434329674339281044310211934,127330230972053135000018974457486552244596227940577670846012373370485311755387898914291047,83086567334034467470276515978724130154,20771713135295107641551540827733358,1529994602086104729265390968916284338388341,3289483775310325816902824637010292788715747313439420207136337262361976,15543241085455704875124488686890595499910664656013664293706372937937580600502021143944,1897368296564417105602668047982148379756305617947362647435689253012908153407683998,1897368296564417105602667336811420465149723945012347464678988775668430711179066800,120583742864049633559964012174037150090784964033990,1128513115656149547521669260328633063972963357056581071,8544987153392101607847138509925000884552458712989602367335711601839956558609454046080698147028457,842214023593614971265969781250598108665527479994543059216651982586797270679223182348597613557616761781750,17728751009855458765714949281718929481268145976573927335604050728130742907475299810815]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 46975086292222822588432737262023976734511575787813227596916151719196119747213543044673117924767544827699318421435591535643931506931044264931621004110377010583841212588315581639470483819019706880632547518271767396299470084181735663107676118087766858380767149004408329870502697631255770561780040825983582691318251485875797238452081037899099833206357292818888013930960666434822809754313893223681512780514722563960578876505990347002982366313015668932685323097788680868097491103291855715882787069976799531774660038637122116391599046588604625694925205014410254625273538857365702420877020639854889097336982356371988648742865077364973535246343628856175405157759917929772806383600324258152124150988132215302446829876363236616948499100451139875995789765704925753574065848341636848225457478165456488548085755227766284468973061618440809083779487637670133254399344672497904414892362734148300754018316243808620752574126501619165292515074223659759705165396571584959331358770117020065339500316180664554194968866727948394380091909629640059828243434146433652314660263602450936176505114145872744016139433239761632963659780232275756932394209709545178733428642721733533602591795259589818763152587746778098335853651968427791281781585106354965006033345078569937168180885500187092285522292129037262756546981587204313831254657721149234074842035623069079882613111161935321197292415794155527466171802926767955362960923387638669856505502633407383500165918350206511365951800418642371720550440228216755018778604123013544503238211750371033010621650737341056407574161553398099257815568942253008868254331828667712604623890693498618498656474694823845143790418294262329148725044480371454375186751221071814355579048400742089072745176452067590477195702327741470581795582797092229503967289264043537627920055888775252364212943898091215096841375966110050841787017426637574240947730363501565680555471882986282371553373533582962563585423310970509822539729698443670663281887641675398953778082017619401541146320402374586417536077924743808479377497231180820836189366117078089494478439762210201314741526706873972477221456650854807736226485860150340756898947213605172698963532712355730952661637550304897181537827681298160068399522762652886712006369673664998966077078113395263668532009086197373722133039664918970991135121173506963422627309938454516685412893265530839972202392077987242125329639917626306434496048224163585660524201233465930881511302152600135234584502681375865353686806324134570359736750383551706406844078267054773655762140655604783369470375404622411991854083090416447860291272081099758016617861041712609863415385520506572946125617923997557418508739747940709364308939508312764242309718570585869890553440983550143913576827942648901547538176890376733011072382197066229572062245977889244343775165727514812738787407062177253241381792685117455714361852009924182337956740433401617512214555048972174528874439311726219909215582923452401)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [275160580959274943604685319674408877647,340167535125447526580257975185216454660237767035838645610698246619138668183132,231612340889211071657205602198634277601371973368791621739072676182307987930851,6277865072216803399586527663723397938958254553212182773476,20771713129248412454085742837120742,2525686645587860679074663120618,3693384937730359019,170161873994446093104884662605880508146,35569538438201992593140,4594197233455873784,309522645683371894986718970,295011108016880720856891135,295010370147117771401084672,2535609512847940792173610352387,250569863037253999955964889059222503172,170161873717110042143558576968635268873,3405132584229158666,37635699906023689305868,120899075936034172304506639,22717160465124173262914251029004049,28883300214535773545686455465164562,166173703189609294426126588039360659219,3367337157157936372267916508948,3525801946881099906468215406357,3763488852275532122107911192342,2535602258997929222618159038231,19797860331230304144716669972692761,2525669720331399946787579739933,401548312415811256946145280658276935062513498454391400937432891166,295012141214655439283830559,308309292032646025866493734,294999742732520198994542378,3621195402294607659,327668424523566,261151591571659518334746415,20690543876752105810274801710055219,36602664210315654479669,265987294813891301225676599,16949894933550875004150487821561024488243281724,85080734133488141592878647091749601086,3405101791461588800,332092512812865,2525692691250264705708864487238,28162414578680810063632181258461894832004037510493660157508166481728651082,37192869922289237245772,37192617700917553020750,10385792154261403776670171677900624,19797969280835569518417393873239891,3723878398533872701730648801120,15482451147754497813177389077797695292332886136356705415328176557609920467338338385790,4594096082679316351,2416724952245188607386301284235,15482451147753945632978698115013256374446480915154339969491018318319890619573117272012,295011108070930515603668942,126832239920979564629930750831975277254394914640368207939380279387888173074062332492398571,35569466310229545762796,70000534760596053968239957726006401280225574696138110859495620327590943628853747916922788486360481791]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3841482536204655979991775977370498915142751620128718614631094542441141101474350490392530569696618727351665252872123910231349231473753799463580138808290056125713688660940400614586667434054361131377182662235742489646744254879805547672891234805804435926828075752846447583582322546546016606562562178828874276922902251342954749056171230849372989852609713518178950798757496875001699164736648516586257032892750988537863425208166947666572363619706848387398332895023821967963289316291229347987299419645588288529097007851372370083188525799607415832383765429393355328890336071558207927749251529431781558378492044727182533935141901138459517750286746510868414347896631383464721192388565271203908966928291070035626747912447795175867120736914972668128302647204762639503776308973214322082563729275109184957726413564399334509399283684605008417077795839020104729084812482325836613901133851999019170832627371356479861647540709099410336181094799801660890452431757853416930865301544180086590645916587477148838722907913456431170741197499645815670622695165996658549284472729732801627811185917109871515947013882262908375795076783755515830881199502828626697639611857243366559079033538685814754995274522691909867837499786825971748887905514572268027953047421215527224650562179171592181449439210240938041221008780064728009357450354907012890870820204259613200798440931071678276352902421399298749709489200906507816848936114431978643755676378342807959645691128103524899873706716523243102318866741634228332360796661393967815939721635353526147285524795416781513696828814162078604295154994842479225591997346905261265157177073003562643070773563849957587163570431638627596373811295703972928438441257093864747937665361222417572615511769567826750078193525725762726815182254807459678729064950711624156317831790395227793978452244162529660414987592545518659316249278145903224840780169658179310561378165841226646406679335515616490900200326031164875232970615251613280700282178661070103122160321389549765110885505242378330271512440846221688584191632799567324163724285636609335221270618331499227868683798988653467456935305975691871679671783665485089681261172082190969517710306005806735038962620965202832784412015236949198747217469061782256511407894789429808117486162517745404078929735268317812815190095442285405624073769530073297935967666685466398772935965642081153843984371093994041451636035523473284146117048308381196821289436213511100116944206587646606132932602133969315469625082376277734812279503809414556154271361749680602611411904480305564250460707231918629515871139636428566082573182040218743456073798659120390833949372813902027534767842497002571164678843072300839349352165623722649597316503322050491702740716121096190690787865651015432092280307351408933252004262211959942651307056674289880025567501648576955416809035945578031787762710944369538319789998747272285374957168292510829392869559030256562589182865685903373617331481856824555239396668625868388755777294378707237021814197689715831385344525889416876291917448)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [230706500228553200259487281862366662430935391304671414300524915050501103829221,4594096082679316710,2416695927988399339584482492647,30506893262560675186564740404756713,9679220397536312097135554548405518147987620074,464029343236331,464016995139820,36011575443127452582127,295006827147071980487459057,3909313615108522228,3909335605877948663,3909313611885723898,295010368921859365391843581,3909388382436475136,3909388382434509059,3909388385120895238,481642735681799,3909335605878341898,4017487970317320460,2720464469087764751,543190959210769,3909313615106949395,3909335605876375830,4017688096197525783,3549128999011893529,3549129003306860827,3909557724138586396,3549129003307254046,206901280834716006076213738403011845103838666982061571571734577776441454767069688601395489,3693384928871465251,327677014589733,49016122414894792848080025006708975658931707543138804148289832,464029343170857,4197618765568033068,2416732202847744535641564791087,4197618765567115570,3909388381899211059,3909388382436081973,3909388378676412727,295010370038993982719672632,295010370147111172987044153,261158675986180504375542074,309521317409705596817260859,3549056431244460350,4269685152475922753,4269863279803908419,4269685155698983238,4197601170159845705,4197618762345890124,253900693057180352771146061,3404994012745974096,3404994012746498387,551988125057365,309521021829217316309451096,309521021829358071515529561,393660598141274,2792522055609631068,3404848873453011294,3404862071351165281,3404848875600494948,3404994012746760550,26861179837989486838121,340889142706538,393665700839787,464034445017452,3296967015183106414,166173459523378544448469696753676829039,297428516934245598341316976,3188794843964260722,3404994014356586869,4629973125887443320,3404994014357373307,4629964329794421118,4629973128034926976,227298716170479831587111300,2900529283439935879,2900529283439542666,1584749446703605406305039696270,2900458905031950737,3404862067592544659,3188689285478367637,3404862069740028312,4629977526081438107,3404862071350641054,3404994014357569953,3404862071351427492,4629977527156752807,4629977527157014953,4629977526083010988,4629977526082486703,4629977527155179954,4629977527156228533,4629977523933954487,4629977523935003065,543192569823674,543192570937787,551988661928381,543220756857278,3441027209423045057,222465965343991384744149442,261155133346521670568657347,261155133526670053709988292,295005647204031185825710533,295005647204097173703246278,295005647204066383082701255,295005056800169633320157640,1065652466993255928724366179248825734191289487198929355,309521022045592442388627916,309521317409705588227326413,229723652944902799149253070,309517479982482315373724111,309521907705524752689807824,309521907705524744099873233,309517775202445088764477906,309517775130387494726549971,37783219778036588036564,309521907741557939702284757,309521907741557948292219350,309513052187373504032686551,309513052259448690256658904,309513052259448694551626201,309513052259431098070614490,309512757039468324679860699,3404994008987877854,3404994011135361504,3404994011135885794,3441165773926580707,3404835679313478118,3404848875601019368,3441165776610738665,3441165772315771370,265987294922175630145372651,212794558642941571084337644,265991427100947728428843501,251482546378114711788470766,262354761052225871796814323,295012731618552189046374900,267204780931709796950393335,267204780931648221076177402,30108635455098540311036,552017923555837,552013628588542,552013628654079]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 15987331738151487699022230090658265885732943793616658129594949734115082347565362297945057506911071080175741555894964722828149189386320854988298956135008913645013896302139277290691176420499214890732754634645480921319459473515688082299253222056857485240074727800266745430325755743601528616505087305492458334950424569034179930637301883631497794109072584513445726355003609043446522119862528963722449719073266098246716082899263462652447224742613528870021589142788104896424690812560762767484812081985314378342392317351661387994626871350354474794121967424116696992836264943741725313854592106342237125515541741848327101833754396346510312489344636750085301075804858723496998609018305357611035695189007686444751995494187175033911095592486029462928632608115748664518678077490249831069221866295337326094466280604231300589139978065776648556792603093479410766880873153407225216957970900275733177128446159896662122369679311164295755024075147083486422743503221119189157036962951036590112330228542561761677906232954466308606380017495568025972213054954289046986217082106427390447044781366187381177527140141133224079048081458879140935106658895062592573260751091191035889928439008272159969326138288470875717763044086131744081186574672292396809209814462056124610757664239212325429380209897372711024396562211322555339307376916814926276963016534032135412937448072119883287444061569121740619983353836114278576192119161424966072272370732100139325215793296777086419273133618448233422461762712675689394228323277930869881214293445179067236446423044771272713045187077519149333670758868709435871621158709745619955413753804421594164101632889672171356464764331392002070626219304686806663347210911991002895217374169595234360307704916651961958612960787696047962632217210745865020030724739432299588746379606100844943264459234819885082293732341219851469651081529662046654644560375010548986497217089455662964958716636452511209063214958305651029174272319042872618581263242444702628191491217605474321844332594038578847673115449244058532362584723778316590545445701271255619673271256539972056457309296870730101265013891327528278574295365131163328334773576799257320986515697679711784253180687025450955543405480313751933977677091438083925657678122252613205037772654494757161677174948982508398978288890799086998463918065284363437312590767433967488154793105678142288021188643546320238594939010457195596732002263465063770854177540646627381232212137461764400180840622414919389662531942606556527384559284258776778590889680929198885022318991508402437472718416863576091057028188104303437785909009903796093835188371805993171074678667154179340242772542207977993953634988685536017083250019725331549856414177604071617401251221953287917406450824577295839542251632136369693691115103873741427703808173658913613848889719471781546616364045370131451952920703222471590144867731504966194463863568068833753514974026655134256523912022702981875489582944854623394334620624531851351278122931498943033205823010765546697344992256502167472394174225710140038076986632142894961660942192547692978509091151128650131380073865921808979674276535034490959212270950290255557681514595776186614902587345181278144342229037062056259152112035022517949035021976624873606559564526119478053881375988308573187995170287441367956674034494432080160979078187865789772345904653288672374545385803447539395607660738826010424)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [552017923621376,285334240503034159461450241,4269929250501968386,4269929250499740164,4269929247280349702,516831403196935,4305958048057803273,295012584026615990945006090,4269658764196856333,4630221644776751630,4269863279804301840,4269685155697148434,4269863276582683156,4269863279802073622,4269863276580848152,4269911669321384473,4269924866682536474,286549955228785299640730141,286549955228758911361663520,4305962459794522657,2540322667446682146,2540322671741649444,3188794843963343398,2468265085219914280,3765255598414250539,3765220414042161709,2900529273775866415,3765255604856701490,2139341748600321390945778549302,3693261764239573560,2900458905031688763,24794892297952102498877,24795396701117885366847,24795396701117885104705,281713661005989281802797636,280502669871779273676964421,309520136601859309996360262,251482546378114710714729031,2540322671742042696,3693261792425689673,3693261768534934091,20810305314711457546831,30107626648762680132177,30107626648766975492691,3981509762910929492,2540126954376938071,26861179736819384500826,280502669871783687829602907,280501489100014571170841180,297427631382417280946881117,297428516826132819005358686,481642737189471,3981663682461057633,3981663689977643619,3981663682459222629,3981663689977250407,3981663679237997161,3981663689975415403,481642735616620,3945494137751356014,3945494157616562800,4017692479480087154,4017692487533478516,4017692487533150838,2535564777426914143719394919031,302259497161586142177215096,227304030166014491901706873,4143764709392564858,4215875087505736315,34386910944130993799807,214005550966207424288572034,214005550966207418919862917,214005550966101865803596424,3711348761387057801,3711403721937437323,269622632606906276981490318,269622632606972250363511441,269622632606972247679156884,309520136673969689182356117,309520136673916904034288278,302267762383909433500451479,3188924607005868696,2416695927988831702742238642841,267204780931709796948558492,22286062947366245024416,19797870205722967851824703669191330,30506893262559937046592414670406308,262354761052225875018039977,262351219097215336421573294,3981454772028719792,3981632903649837746,4629973128036500149,3981454775249945270,3981454775251780281,262354761052225875019612862,262354761052221473750303427,262354760872077488655483592,327677015376586,327677014459084,327661982073550,340888605835983,3981659298641625808,464033908146897,3981632903651672787,3981632892912419541,3981646117386994390,3981659301863244503,4630186457182520024,3981632903652066010,3981632896133645020,4017696910007616221,3981632896135480031,3981659311526527712,4630186444297618145,3909584125302162146,3909309213839213285,30506893262559937262784987995095783,3909584115639272168,3909335605341078251,3909388385120830190,3909388385120436977,3909388381897638644,233961733657485314798940380381366469366,3981659314748146423,4629946733313409786,4629973121592476412,4629977519638987519,4629964329795470082,4629964325499454213,4629973125888492296,4629973128035975945,3909335605339505419,3909335602118279949,3909388385118864144,3765255604858536723,3765464512067814165,4017688098882208534,3765460118317056792,4197792511221318425,4197726519855432475,4197862859297276701,4269924863460918046,4630212847609856799,4197862857149399841,4197726517707555619,4197854075283456804,4197792495115191077,4197862857148482343,4197862859295965993,4197726519854121771,4197788097068679980,4197788104585790253,4197814501453873966,4305953663701500719,543207871759152,543207871955761,543220756661042,310712384565024142766687031,194651372802360576362201916,1916570657922787225981822987213953116685118,310712679785004512639501123,310712679712929322119512904,310712679784986916157440845,269622631183768794732413777,265991427100934532141826898,265991426992848141084934995,285334240503047353600983892,285334240394947768404558677,3405110588628550486,2900529273776128855,2900529283439805272,2900379739120747355,2900529272702124894,2900458903957947233,4630120473598903138,194651372802360575288460135,3909478559836291944,3044734649991185257,3296967015181075307,3296967002833044333,2468265085220176750,2468130931916424049,3909456565845640050,3693384924576105332,393660597945205,402469307433846,402469307630455,309520136673969680592421752,287759176700890805498823545,309519841453954130643534714,508035310175099,3765460118316270461,3765460118314435455,309521022117658833593451392,2972668238117618561,3044796222642996098,2972668251002782596,3044796222643258245,3044796213784888199,2972595670350185353,4215751927169205130,288967807336567059718390667,3044734633616622477,3188920201175384975,3044734620731458449,3188920201174729619,3188920188288910229,3188920188289827735,3765464516362781593,3765464505623528347,4305900887143367580,3765464516360946590,4017666091201020832,4017688109082428321,4017666099254084515,4017666099254412197,4522139652303307686,4450082058265379751,3585298547746292648,3188933395314918314,3188933382428443564,3188924613448319917,3188933382429361071,3441152570391610289,3441152570391806899,3729418120178451381,35274102256442300449718,3441134978205762488,4305931677227500473,3441126189897171898,3441134978205565884,3441134961562567614,4233768524702368703,4305949251964781505,4305826106662470594,4305896475406648260,215211524550189711525495752,253896560878381844193461193,2436561007091750084027724612557,33945288105411482239951,2436561007092903031927052714961,309521021829217316309976020,309521021829217317921047511,2139411874859382312565744092121,2535586537648440792181857600476,2416720111818030454326137242589,279293744088092273029694431,34388009956585591948257,20284826289905448847676945359848419,2416681425306701353005884523494,295005647204031194415645672,295005647204097169408279529,253896560878381844193493996,295012731402221048802198511,19797771156019946381779232079496179,295011993460532464421454837,1393958755003714060537512396598761583068153,2416681425306701221064489190396,2416681425306701353009106535423]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 235573855344435249654062906390482787446175208030647552297625341574804310392026652756324583250043820398099194978020111924502096085037082010842246251894634099603356514429120953910846041635622868226658111987069310477104779116534398163048493440015856324866523079988358612707112665650928041103722594763330666484107899602173985920297456013959476690940389334174878512269159435888265296930665071524863965593132019535881023911304577424241811480483220179780686203225703305778137469865291834444149770474299534829081597773768237370092754526459235287102716387045354067834446839878840144743888237507820502910644025529458063908224714614838599817319241163332948644720088102283404635431280208863963200914374893288269189427793639660647596552941774908079673932130276576524476604711876442149568831181202678541448412706662532177963362573817788133637542619987246612284394431092431298201927170405550133083155633978318576460626530493617314986296784123633476434900745915923484565037912746374884598685962600334420674218606444100259009983137559266987816582611142344288831591738674393183083512770216038260998754210547987381999476749320523992035426260373969376062729050388562367437453446913622984538146060690690331370156197675682104945689579087655250335068477221790938974088971037212113968117776604823181413208961712225957022692846668670496442148713472433974846570308104864406378736749053067574694058738769781927330478108691530085440232434981647205069874358669120806814668847895984376975062636652527504222023099114977001773236064247615732132327325299570597664145584707666724183816595459596463459906614233238761887212125663191932246539701476415969822369661425664666489147907305210869185961112973970187770681374944586226629579469154817315167485218629266717834200669674694960688961432937442655440206444857739208921105849730293279838681067622858305569895353671657500065341699382316911500290231933230644069290439836023588534125250616896661036904071574608452137328916223892879768540880601191477191952062710024231057136835807947443423508589114759602743535717867041037785468509966807885042820239380146842745881026828758015832995606671838276496470932013824767835439943401293021623973500191081680197662963674709239971056725963190717596521679923325883250075856287018937679921286853740527319707269982226301542794882812222855329713101576031315797712610491306836982844621500078015280968038159178178924178914662588923359716890634509634626384764794197249542605761656070397098939165645205889123881661978368565813737780541641972246263620155173552119020292423011263460306823182214672902837478818630656727566173957759972362760462828577270389608496077262667643756540743521319777748253125009442726969951061274454713221388600737717629317949065180109074604465197926108254139961714408908764033969780903432070411576393419103398079869624209837316544696683544008922478711189129984561109102877352307375505186066334422107850599990176602398762976899868559154023999267573018012718514131992427912135509234754079560962308956144608889922118530677955421161066365539314558464038376001628569577847085485557069292997467564383864344164473642004188311859164658585760739897239799068551166886223301909540205594029475709075604675523269824849642860160100535387393261547510871184096709766342245667916619239151465874194132576563706450751788069608715304120528029881334574241428665346187352588762958802706180706313612561330715591225334656693576974659939449986330279077565811900234130519387925066637310538288423399411603431519865675990263580260380751522670354146913028909283369378490317493799168822224569886064981055902867048497404332000230664875562474241732427799822799223633944095051854356339704933254152211069277668766541722408562531607799493730259033140630270515545995603804281096493694490478375420131184518185250452761638441484988055333821764848822235017625485310)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2139382852374705437348111074306,2416720111817868307143875118086,2139382852079341289007162606601,261155133094135344491414540,2416739459354501563180329747471,26947329714913184030606105708327124639144325160925802857929033513624060956,166828499292906827820227497280958907422,10883939795042708769420653695529368734338171941,24352170440183073260583,2792522055609631785,2060181287704068120257170523179,261158971134057100184601644,2416720115655295504017710269487,2416724939404651450613618492465,295005647204031194415645747,2416720106505422160305064264759,309521021757291681923482681,1393962747637560196879402538445858148467772,295009779653006064391701566,49016907205275063747286606278726929263468438956638554970014785,401550722945390465270161514218711247859919595357045575579536344131,267204928253599367701546054,90258610072162339000617069796946516682148348085321,2416720102963449177155841967180,9946829340583293374601628581288711298145207374,295010370147111142921225296,295010370038774063212282963,28041321078955369514071,287757109908769475543450714,20771623968550035493797628031812700,2535603468218824695829374125149,401540879542356633853174644256417516742662521611314487870557340771,401528625193180180577661620926860556473647560186124085716880802920,2416720111817976419928579785836,295010368723722972020098159,295010368057190227169264755,170161468177813165923924059079623656567,2367204931050850553443844572280,481942227472696063399655954559379803220774033384326266,19797454231273252358516323460859009,295010370146974803480036483,3723985993964836054261940634757,28272923431335051363451395101193686788393282192414022901869590652886860935,34536322565486465270921,34977260795473318560907,26947612855243888160712002912828692059063566847097510540824824200707851404,2178967919116730649118830904464,4522067079435601041,3441134961562567826,2179035627816958242905461048474,2535552680641041085551486452894,1393950783449644545547652123200559959688354,194655800579454989729809572,2535567196014765604528758211752,1393962748205616195613820747478534190679212,4449939106989622445,16771488997880953274722662273822327665559749807,309521317409670403855238320,309521021757291681923482801,2535603467923100116571523138740,2198842661361722366229431207096,20771604179638571621174652308571323,152007588950047889452217253181082140835156815824061,81484425958058340947725492758567557959920558687423,2535523666421370264075031692483,295012729672812405223933130,284125609867331494414271693,309521907543375366842172622,309517479982480116350469327,4269801719767418064,35273453658931121898706,2535588959633141468272687072471,2535596210235733552875030725849,231611125804347299410612700663967711365232870336849738692141570845239790683356,401546503825523515864625777202147235700453746149560937741908788447,20365975776477002337445484609946850,16949894911616990451206012632790385927225230563,34683860315545277482214,32617572777710674953449,19797969277208054009418049148830956,26947329714908563470730646591895658692901005568610613226402829413531403503,3441027209423045873,2416724952243531265129094726898,33945288105411483813108,3441027209423045878,26947329714908563470730653534028436014689867036113568628747172779210982654,49016784605619369928004983813163178000049359675462429713188095,332092513109248,297428516934113639766050049,13738544073474069125600190647202798552849466627,233958488471912458624851263858265834758,20771544757314549063708646326682887,281706577618392367849555208,2535598631332954802822607357198,28558900509164714169729300489094415,3723878399419406515654096602384,2297877871589615669211180844305,1862244444553102835293899584075640397415701,28558900509164714133691718383453462,3367337155829680722555200914712,170160575652757818778642468789777220912,337363990844961667821824095071458985597783723483659050828228347196,696981374021505145368362236227499430135181,766323777662349509022188151624091960906973532580758980,8544942326663832436101390176792180242845488635666047797647860619789893600406766300538134579267061,36011737594704270476791,28558900489821163078004112812983800,85080409416855611595542364773040047609,28558900489821163078004112812983802,3723878398829110705291095983611,2535530924107241687664913040893,2416681420879212401006128023039]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 885201386996542805789756449225721604314009702940200039842989820047915245218072593194717088878430618817505715414533743416062539550414552112202147619505984468502431961581182215643229046623435595435878854279591843518815241852419991071574988391498303160321667158884172149043463197322726700004053597369731640248948854814172806625133081360391612728986712620976277737001431741343985453849695527574749421672358143726638030444795251278531053153791190159140982271743328490079251555722752827436782482803337738002476776456991358981094474072622806543523309728203205877592671620667204861953745911908121680304516378704156812449493515294261838037774811986659411744723481188473229666009880895712209573277305773298952423162262912864876183532676210248389601522135919444763613497433681698720612369528035863048410354409180484741456383772588951174647696141148650499899213291747249494435234677120371294080753313132732554111300249359951527517590753422931711198333362855854852941288445254535908288141397953801406300178939681402597876330241190700478543396707110909886952410527901063796407396283779176571615648563771476802730618235872365597501089039325946090443430021103718117392026784401743940047338913690843823341392208136369048716177279727671509227495916221671820394510634394930419604986469892339871199386336532124632883725848602267541985483633383089260985049638574661927025097545973396322831003352221763375017667821576496655262044022331964085629601408380950409763020514847144733262346143512423453298857961041718741594948495987786028417161871085479766826734359807070478991032812762025696805335858509276860950037848612504445838760540975033853558193583436255348492826933504200924397210679319431940797384358843195658118672649374865576429523082638512203850943150092970224970733037164368478523161064719309563540885735647939820833845900957908765174402136294764584765786816820655772077683368393945518320260692754052651546884533019813030024584292887257801398262248259294823655226629984529773357321231701285881245082088081024190811337695112653710213737727568154292723598680376053705462359789277650492438532426326258203031673084820594532196501771579209630142838819669529008606319230705451161172930572865774688494118548151455999790507606465350889478150832296355920433442028475243308599973962729763376632632561033320089124362697136079032523616356934516878177548962988078105756483437132787425885948325534448400125513972107792061632760355647222054625764628339348887590979431925705877819371546969572208126957582625271623609852798675754675020405577901619460220836564999449866369074587862482674189925100090022804061106601441380477058085787831852973326899750473183769697662009910185843742142405805350143968848051415986939815461122331514326233275315942023502053974958003771770222581129525822455799322467960772924791843896817983399918258391931786265480101034301624654736101781211644324476550101149481909645445293532471690239834593403177626705755226108630722629049758526136739425651680010858540272922788709969464400419816610739362559499120898731026094885748275606069162384221612056487110652674598668350576320480644259829430691533943200495280278779816958461540684695129095912750723881881510913462762070117398261076098156469210505130666021565311304798131442334234305762814)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1257898213499792208667982185985,83086648750906405624236197271744300547,309521022117588448206276100,295012730825764712262682117,253228318989209752806616308317693298187,229723652836768020453737996,36011359195567810823697,267203747914057069894878739,2265004514635143648297930482963120938239512,285334240286808576361907737,122302606976210525231227183333777131036,215211524946524076824610334,309521022045592425207645727,20771663611646398244932978344478240,3496068412215102958068530693668,85080896402660028639841881043818792487,3525789856442185996880531572265,114633655850,297427631382437072156182060,85080409446566175342656931329540638255,2476175091301586310109243393584,3733781915305984538622388880946,2535598632218290407782499501632,20771049518417275970855514650986078,261155131941134673973364378,3496253383621626832231899875003,696982703249649489134168797501668012836543,2535603467922793871793639016299,401540074602138776357684531391458123229383460042142657905053747089,19482031767178800023450,227297536119247087384545180,1624356273226471383263620122577,26946898252092490576772505612419201419310437339044042315391688174868187095,1465890275757773586184419428312,28558900489821163078034912023922649,730398604978400165790724235758074163989147318724642789,220748990629421390479271732485135774502385824640672263754052514466818098284543]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 5618252546700107440098996880758249386946393421130663298938478456919116000370205260344793307408110735054305085809559209407359833066164647686519811314670180622491744942881577121601577106809870431619026222214708447295466753205698756303812895256425027691550470319597114050250600202355650889237861646715164781393440224665411813884208241775347101625541450355753891152670669574731212977537884198736256259090327959640410480760133955486582021059562288338801481552877609606192653309473049331861632051054372905859869828667922077029222072539586618929971062715450411980998846766133221860354215777240123066824171259728000783696073697648757380106132143820005319212390504465306984209882937118545631359705427204649610838932521450635223678407984821633106169080749612177289025876723044191000931294685115171330017283823853345522723210551337336189024532275308954938700071032536852439135167860977724125073829301567962076357884008627229796723682268271928177850866192879014626458234378382165078276393370060619822373097036910915192863013732776795253919996239376922386967775341040893045316297503112070872973515241352622849564456890274791932096194038332367265107865520767417402012628720151682063895509400269986845710687662186531649651204242727141345702519422098011401860379058748488929273663441657165810151717859151568567801040347813076035302586988116473364259633627207238773806347479599569972135021850767143707059725210915621626574717105743746823155545625740562483696255870644577829254382502859703630995706652169075802627000840618481400223655163381201178838561290399943853014508787518313773068081092888977240594050608305354706072715828410223312255523680552851975132907283260709017892919159057330368273118529466577727456592679118151029910750624771501664984475324038683539946715267493988852107561974937035551764025512147214516730775413684992481835304653401983812445960775049559153052177863559876618767532828947199710318100632279475030309439349973008949827877245131650773126377683711108353005395530125390375628027143515074160081225787519643198748310571373088188347973418215655305421248457133072187313268277108842378694776179185263822164928899854291450667423819430196131276308647416288337030008587852255221813346578046624006876078040463961045254676943671662836337801008641355146163131377836910335091415618569418558719095418049530962848522496808971845053755067729426730481204627684610259893093574039515612759278914937658861032308968449513351449490926352096359639830749541887757671955669576003943904986625861724598713830245143339109660967606584161312756688747812233699975481817774214775291523348421516005387412222910150350064548217107059516361794167711712996414519252202704617819773218808937643542400751983505056909905147840388452939309589591572225981345784520267753815359221412691068306294336345959330619266364456147313663418952936367325282206271101896663180498107671188902476604508316674175631854943141163296633211071611854385453619612661610763219518344363287867037789456879198926186076819215523703957743703023044128308215574524302558373851475473628856)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [401540073817417251084458332615042973225377875495869077551305017410,19797929626842934818383679943002180,76734724026360939554573427816699901511534134446169,137392037848875990591483040489621365951628989712478,401540075239656930126993334328430319982852646137690124818204674149,401540073915580782818865360706818488524985511491099523251572394168,220748990548553068808853809004211382836548749011757307643905331925257489369342,28558900489821163023960917284538627,1862077030608663110708699842842,295009779274655323624327451,2535596210235733445120742410531,2416720111817976411130339543332,2436561007092903023125591247141,16949894935542932116066131612558935623702694185,1862074615857860480610784922043,220748990589001221153180507503393506938877258798225745523653339894608153692630,3783299521305122719465619835351,28558900489821163060016102583028185,295005055863324144141748700,3289416284712184035182225474348129488694456775689034606967319031073248,33913100087572523981766689873873378,85080733846266708632088552369308715499,1862084287411306759111644629485,26774038560525118978765806822115823,1808375730794670024291601368879677622566993572688159235054086281136834973352217075,27748544975168081707646068865157621,27748544975168081707646068865157623,288959394504172196780886520,2367161405736433252528250472953,30506011840789780536712614140758523,309521907597321788165474813,1851280307024153438792683635985704170473983]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2627265743707900375653842199650001893504117860406443679233237331614603124837674696854097906123356853187868715520744021140093694826221668961021599148856335254432640862061078174870862984854896761067892625870481274785516193383607775429650195139439467770974224306124989735910109014908411905803911179996807819824321382095026335175229685535310646153399268784985435180191070517680519460786993776429208291430157010153767849975603171869471783174389176149085514243500695411817548302566771728091423456114902936966500510419369567592845011496596998765253189583714740013293797467373183655441348486283835186196801518415475970558494019318586130230543224430752535491478410629251609261921113586415601019669741406119246328280770579878784830791057428897189109951765815422579064419782975913186847232475351251473651225449493403023718825803853088387404390787670649992264816551086867054149749091430066490278055270369032389759656793291790146684962901675460928024716012426047284402414526325919237655477335837165634286516552589352247019209624807641241048515985898766599335574606654688442075899475341592578634441412756363385533151343409718263160277871418367468939573022792822087670205755242832184568018509995464078545044352726257601307539001158242306965065608317471031886349941416548431582805868856356762804405472106114831789486114370443074702112970089880792884632398578928092774910342347013779713273419380069491086804569414795107947165540002461965167870447557530104685616818357904618039328733884915757254949210485881726019938116413038761924196928084521250409894548011764798856658829689945385347424675762746601661092899323398878750259156423515479003673241588623798812699010240992767383982412382574585456900031544919893364916626931251308946187576767993222994951209059974049048808344644362340955360182273481621709338691978291005157308581094643070619941514969126430784987344940129850254395859502639517058053049068654074924199654097896274879745497886462658449348882506705007460320295989784641436370564565601049385992492862037731121388936130755888559617878494870454890062747307467212452516610947576110367119502346813520295443817057033662814883484557516037088244071995976807614312808300424851262199840918377009744825173739685289572043109202039501888099773812200863402251114954466894319799360114531052838125568847701978047339530766074216241343305899288022388788507921381843319346479326730182759285781295282020621217132072216433498131104821501115781959616359598510144919968704315488090977091728513519169859322842001642015487595399664732705215252505136070330529531832989788188671658478087461843774187845467986418159217135119095746257440378020179799530330241190867280597184513369142934592734330176271948039906120659532947755582098379534612985667756605904072934364619331014580346116873885495354075387643070102554325439104190819969287598023554917124431810481487129971838683191262537346693789113527363049390525662419606649856561316430467421952569454094843198513045)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [27586226269962689858565979925826049,295005647204097143637690882,5983557070817036115857686683036770074649393474776465197604,421298182894876018815322926413023022101626383721573837370508593702,3451284598550832842499940324249830405144626216053721049939452528839207,34643504541972847946087474830395944,83086567383558113670699728135531579947,20771663609223527397759881367964206,20771663597138697861373962836724274,20771663597139435731136911218788915,3387150241825214643048379271732,3763492480676610742041685412405,11151712076953426178616785884384918095436237369,28558900526089675536221329599482426,11419310161540560920952526444180803385414961724,2535598632220308038011507198525,696978715322273232442685178436080498788927,3387157494051966757516339890752,1181544793663738137769156596524914416601673,144231542195280534396027303168565627467,680631866995914133150873128832839021382232,30830520495764186554722439661013594,36454765969963087645276,28964152526570973050110250131802717,24989077542822864854470064651553377,29074789135630457391714,2178967913803419855137935215203,866419994675812,288968249103578110230055525,79291638120817755065834043360287882895715547531886,298631539093010370434976367,284130922385447976535476850,34388009956583444466292,10142403245063541571758180453599862,28558900518836120690575755425925760,28558900489821162807697973338229377,295009779274655323622754946,19482031696802539784835,19797771156011976901864865741195910,1053679845579794683667122497654532707061088830813424266,5709671412660775642841675329738924394325789323,1257898213499503969488221260431,2535569614457565370476894112400,455783925712684010339977873,1584742191379025358923307436748,26946898258676115744101588771314620114290798802150446066222910881552485160,2060145019929353439854069304106,1393934830117289168279579051821067371825966,3289416290538119176136400886694527104531675835258738950071640606133039,295005054746295081003535153,1938453072505124126963317885601132298521394,401540074504071046056853418394830515248127053311996945454558956347,70709786057303108712062973838565729390709359620408305141697364,1897360154933021227795849832759675735267174057293164580182308504610584367137901445,189494967315808817022054049450720027834130427626712428637421139292805125877212472016259978,17039163276476479889332722964336480395108305827,189494967315808815255206984672335698250832926883793912809937242417186167755606270723640241,5136274683230205102845134689945679988393863730321383389583401365425122,2823695056487796655498731586867532010206295988180247469691349727547043069189835758,7670312807583869016250384383804129698706332703480869255625492512949819459416135147707018286645901705632697343]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 215332555027835581421967556287217347121995460392394818404863202701421585519281564941110516231109953446362174685720465874416706481095762493525764601167247141222119691896548647343006400463352494155281068816408012369622993463077434825943487304255133909849273618274652191772785431761807412908909276397549456522427786701909493702072811798544236286087161529295540409689075349079138634804804667933755758990685356647646790898580198122201048749842863901051526042494867255723708896741598724084473102348704315345168285509290445762966955015779192339979139365648398042835438264458776937575202161043403007538590342555464136199113004962738490576093736737369628184801379129375033964182544974180191792966519850641656796387308158148499352574693018444470180002603755457062550272297850629291070386425191773385899972095481240243449036008837714513674924877461255832874472236762621238240119545187990525242293559235068970074978769083958380269386387690637618732934433822188098197671137019544738663555410833253966313240215153561587503912714919083325894759026292029142159249893690535104627013309372535894280156680191417965020300741078892618013569734415590102803443208648777430433417980892234840691851927613200291877785320016680766540844231516746186227571003997824615779800008521023627330401119075239825687389347581488536532596846240423202956698678043882554796064517757364936379254671944982079658289945941530704612472284211324809669933613401478874923722424798414456117345196333625944523176544464943839439016788490841469045043726142843743482620494103589836988423588958857824724341723169073710228328037024946718331157245992027280045685537484991596270088929898104796100986166511303838333473263897089111401458445070831515426397530516847348105621147640282142853122464393424794254606151333612213429124551969515399690030652956157948638607355104889811033060367888437591370225337591043831377991351348289479820153682116832752624720282090219850054756210635707055329968257620690519505704767234877116207457187753252766701318127187455574271759656335138880029885061967990544040143464054488686030055545753337213947711716794825317041017993332831987264798381693063853977597969868762456498946639168029529415640578067163952035431951926023554459032811466646767052149885479131335756691246596773621067433705134936852955742236937072244589320219530111758520509439344835118495779059967874258436799942432259915100791943197662136645496372801161562416894474596179914882418671284775936245760839543430798739405219314625696709433589085012573669940110626326233248245068415314717629405645509979597349217465503589319983995185839958583573491241936353861989866427025884469895301028321733760991523205483354833193503188099873217492591723221397489538757623661966383838519304075837654776488069091126279862234401787564118006906860145942333689124310048743363125657711667095990821366464296614237343779267394943525514098981813712198698299629225481375274015495406398067620103443918606873121885206910318710587343757933547453009558125493326734221513924348495603401362391944699118860846037912356963475850265)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [30830520495764186554687263879351362,3289416291341588123427877718676086113110593743192574900874491260718157,2535530923518963604298142338155,20771396181534340854935354393775214,14814213983955065828616813556870555598026178521231584126654522189994184327821582028057,220748990589001221354047760042611938127933343859774060709106708006917556817315,147559723985865621717398738982632705455,14814458590221445415653311924364770495068535768351586608504231173947723819724898192884,9679220397535906300379796911529086679696297462,696981374021416008849682349984063517511160,45720457217432036116091250709441692683149256425399833116279405158034984442,28558900489821163078034899139022331,649561485284263068370474957620744398227551099896712700,49016931725204448397037386220405169840607033521348774275599871]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2139924614577277252212903422481558802738122895565394820655855668611263880512725417674872698425234372811244079849746410256453620157309875077691565584725699030386396631399093208062108794559712470299716369683601501925829093593406269100188940992053443570350123699863399385593479800126177793127945984493806959014978363669796434888568575198932576026045127848613232214243621168465989108087646561918063453583444796915155808573492754003376262865033375319471114313203617844409600348334427411321331325335973318499708990981783638672755184940767496984018703892392983390909026748385173105192139979949747740790604213601876033744172144504548101071437189664984634705474858444092932623988704918287012420902256940319563650886725378344917231032163888145979288661227791082312030682290250212515680925269668986492251601107138738564142164804958891733379721689675487728924010365971651484080323392054667666055803669908544892163103780886222445592554823933953136373162054024118937526683702470318321785322556029945905283736264035816096524902402203301214005350963926703814878138005457591604419911864871299264077620503755006926413743048319272162304127798255548332651985616730413094437634739373579373154554595914569182671792993042027643963005747196983338789649069085591771001673141096919493397801047899461624722344816825266060830457552963551717907904424315561483196219237991014963576169472527188936981213528865347743459283754351706550880378769543934883573399527691022980796337568991006426817146845299412711088383238058458924980309482484288677612788706830185594053508020729091466606210899140213575411476171396376768925261311449397198738841056526393552584970174929779303645444743807003954348559309929507852590881923746459508587549492666464247606470397027010265387262699303307453679156985111022062035229428235026557208520640911748933874946228752407673726884309776615754071016203005738935936054271467057755273168819459841490128126389777437241525401895718689431735392840095363089785560756667171146913052083476825999913613796502798474684739397206676180342009981088952136647591427995652331855967486379366835694845997800878942034463084975611675672492853205516692703329683860280097358615982010150956989660457783916755162180864602204495252887863179204461300157158601508077804166440789656637935906155855884130065956513220206831713753065756848493342212572338128983133864352478015046921986621258784197979405793408563624322936121557735137606465326120354778187578772817933593423106309563392777206423694152443960238157748660125636724527874869595640969682181096640002620799406766619297603683414557488637482545369428036137134055571335516577018333480491173573266048816681910308545057967160366588604543269767584607449178453180075818110212965155087012779014863559171031848066482394190232083963879228744952798229648453084400797291263671471444615530297896856266563437778229489317806107096539122765618269972985399270490244098949647932)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [23071001470913535946063366834170936259157857475769484223607776429768116976170232598039,5709671416650406979207696902906889940396297851,46773628239736340025296322227651976395709397487233,220752635452470860118370119947050135290412081570332838293073577050057004699324,19797771170528532677318195191369426,19797771156016109621097509833821908,696981374021534855929305049270319038746329,2139398573428091102713608949501,2139382853850444941256790134536,143571552982918521759669971539892653842,220748990535074740979835807319764677008532314544346708038678673154029331566408,696981374021416008845697781199944704380748,11151712112845340789462122867077162191831748431,19797771156017880778713777266511725,1053669613641259913170790741251963410240296709643849659,220748990535074740175900906545846309024610330877511712785757079569489098854352,2416720111817507957593517739986,1808375730463332271523189766234429075158478028425545049719390024949721432569827294,295005647204031174551424991,295005056259517751550955488,1808375730463332271523189766234429075158494363308547559354654478816219406858080226,128983229165866174076626465393364325508516498067427,43391839340823984407274911095661935405580975141847560144834537,19797771112493156206982034696720362,2416720115655295451241153581035,1808404681025578670313391915197499132825839011010141311958893476748334097520119804,10151980871531137604802622827686004891721954535820940300287]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 114105985579896189958302445805124367657036416312582635056039308888964093771084690891701124643887501160404890880375665223262686484298392271162205985600055753425091719732344970085762973362070294224118958031770739376296243791387841272359153043707150879083634053571864746544514956334941105032338133262877999112694284686980232535753846893964050075570209645771790052037791369056526856803913418588268709141607811508394177424569824794077944174776091145703243073635353071445434307874876009237594638201345519161717276669384048405015767306589144896178078159378711551421980103480025675065360059621625818617774931155815273644685095972863468046472435893025733598185430987221450495074459447203551179582412464880460814365139201348461784271907460835570897586420567297691262333333805441977381025202550730600971094822047019951660475133961914400882764164331096003519701479584284057776528441376633233575720065235028947648928006062680550057167234618457147174802301200555990321847584094416023592636034749070680955520176149734690274294004899635251608006770887357020729154022769235436314323952438719971992393772668132319956016792852286700919396233788625065672034942950280396199757459362662166546150053299560619884404124841020890891879739036939071095881912234246913685207124006732057010141079755616269257515141836677500372048111470245281735450722436137551274230098238899976179963216437078013749217964089940996585635950492116113756039828434269758546087941922721279343308937011347311157141527773011858290944667419133722145440400015876638695515186323361590395033993307943112853113592495124977377074022159579319217119753042438329505998317855005966625457473503663625571062389187250639014945045290658427712390660289911899312463263432556414844756476069857124874224587670165422318687125492297760330143532208220074892667568430334118568305569071916507839099174801758859969419111586119948977531428312007341696681246991663014790316893009344237543186738635697816313949686182256923473672758202406855294947047415534637719281189280770294355658311751612644653819110272337559296759741628978145311049533504142069074033885860220539943117831397503965931018166110086577743106319502074677241059008008013236393086803833191987343244706893845275004466803573455088734586386855798223482546307779816954638678622720395127515729036679009204526998945333860101358353957253042778350487548961447618122547389113164794474699265501690140355183771272076219453762618182407687099386444309091604820493385069248233898683862677518475082029545363252225942384524738641034277774418160321382702545549158373866539120463364009091509766242679133562507370532591710082403830713838723852780203469881925788673505465064198641045384334557281784705234476440520584155560065888353393299265329142046315304215943121465705115540817081961809028348579884531035207359451871966408627513520527331017102337725434259016459865868318018740481427132547961780150783980973431704292362188)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [309521021757291680311758927,309521021180690184077529168,5174360963117194696409209141979780315047678046,170160981231625249611961609933617385613,83085918346450797260202215567088701677,2416720111817868307136358928690,3763491271455481050865130688878,3289416291341588123427877718676086113110593752864129085787309863227901,34977260815278487687679]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 149088108775841500590371594114643309574006232268717752679117311846059638545991486157985598624367698967692530373753847845951953469707713046957249471853642661677880254720047349104842184203570770171709337599326414688414643739636362756319377122653858589218466404766435716628496567401005777112698293223670853188010753026397404309734151712971192586349105968098163362139245932558173281571905889354069383197985996121661952663917816936900002786585781344775809549680701700809513228303072548416299738506852789698355625800296971752749595669327709227842231687516312993996181429573957018037178430992090869427140135624206436919492878482539567428505517361849077215209736612702240317617126999900459862084091305639034016376429106078012596233983682143104571801105654855063139034735063115858967700451825504855952049948653985786264238890482947178700671204256726330033599462411769278903805225940200630964239841707909907064412390298091837218028298360032622858075588465593419850597324780473394533133569804642425455387493136495486333566473553006763300181646095637368558076771213211771713102713907162183863682389899889703751752532308719962764723051969462721635559053502991248552154576710083424140530919423886646447140865764171546037911300674117977861512172719474091250050936471391853069002357965218055958086082299536399046572925973023647004768151531053989758605944625259928890828881158118329399904603676933500971459054436480004592122582964842792541129848999010262128093087911850853098733650141390892634787816289718467054490719440972903254150576966513809745056720882299232001987231848070554644533532747683288624427788551102110196774058514066983064808607001142910537143377797868704790913496189010367631378233142566286592881484416997513188547300608124831787627791769485774009386801709543834092097551860921100404824004636857977578134809924091859143278152886308051848765626208438291004352900349905496364743680002124723011456994914811766522758486825376288853470673823046829076984833304758111562238078543142614709077222378445266182585854710009083824307083100109734325293766264477543105847243580609799910872133560447810967006128495343999921084256872884919807306391308148450223975528100771093589923257183524127230445214835207681385313317521893693750785257093316143040337312150076651804141162122735944990777777111394860965180547240501614815943575958876416603613593908406996609138439459823891724896419035182813136667396963915839271189642989258667041158643736337791622803488916440850773469246537149268895303266154521410356924197079030442408329247073912194241872644104212408401066956603937159832139210724777511247261496742886881756198167606252513353418547822236683753074450014183736754889182554700436363691618423226304979725287779099375059049317066049558150763248798223662363247561383354744142671808806197582790105745364557819831894596739235192218275834892795194422864080242979875602426563606981710471234464)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [294996496537965968166376043,144231623334843022827551643220410389147,295005055106596246944109390,93547256452272025230042140412008119280048630715224,220752635452423134660370824557327721077779771211689946463045451644351065510769,421298182796616703185448877749158883046357757158986747068081918834,24795396738501280453496,20284756968898734161355306425996153,1393958755652731328167426627397968030782341,26947343194880892611609357264206737706421975338355087841214895584419664829,3733749273570877078898041574334,295010368525626155699164098,85080409535697858466352200908467622852,28884498559839123862979032716596169,1198462580962195445604309554123,2416720111817940303155597824978,26946898260315794464442380313549482956042337038080945790269735631801701335,1808381164732831254868508961981031129352266497930103663631899915060646779061425121,26946898260315794464442380313549466621159334528445681336403237657513448422,4100197661448115366699807691751,766339125169239204992751858704702354905232522202600440,1862084279737208899713297306617,11419342797407276596376876159631574066673538043,658865095573719212306296994030896693793789,143572607975339485954147054517215843326,170161468217470773823224656551129863167]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 3201310359243042083557738043926530168347199016933295757543999099655441104798800498632914330714869677904474110804045800119944462540507475514711486793992285546932330266568833060422591618961476356913949040657728508055587662873456659647884549216611981511946555610062079833463912239096753046792999635463520799968533014534738289474011185361728324062962384133184727347646093484140179248593157210477748162134430269633041468685302741054856201067472630071554620570250917994185010050354345022014029477545148568265672330203866152469976272314309869159811121407416284716716237778947511562658626208628144291772408162502419866275162866823137697901235379359785691589738702670540259967559362529147326298383670094092657623999146110083842359686621087853009751176122365929735364573927729720367252078801024392007167088468387247294853115822034413214743577746350813177570392098304197220030888271954137548357201576127354840523503486161102130692320123547045246275032926274691376154717916592856842853212307484669886765108358816155235584032719208510055263403884361535200049426206787960002417025469402971415930678755764932777777391367358859563150515494060601029890383871753818160938290115648171612234305593589756964134647938000949667095934430641798208618198416263719017010643528482601218373870157361057145548671247687818972574438807382371004020710045350023456209006970728387966994422715684715299298113583687283345850440792264674800211361660254150850845441569033041132077580418710580828147511249796691827486573889437510413066653182042288139956115583232784856928581782427699413927430360549967357456394123776068554732085332050475240891617774853702048752186062716073128426031618555408503639064723248134510297994016492160983457219643511776795774747184685880248488261957500344256016038458905457687739746399205782361684850681118781225992828299733202882497669494694186706273693180950710875890231423039246690199999456127067501477934368439702293721125588034398003692927889228831242580701569418484352860240014613982937314945520045802064852403873536146064864518394736800010423698275326427567156966220149545345311840784531659783239741627269992300796188377947427874621477852870763801110027879100735477206926707231699193036648032848559994505106884702655495883294252468182942448348213352754017642614565819604654446900458339839781945870193522141817341771031208485774034203154960912402056355208352184714908210876961028888772945152917967379260767257518327407630709254344413414876907673704870090002149467373856403224558710122285358957818928009873973293198428277987512764142917229323970490134623710394490229227252019160265081769752225926087028083529183502693225081498834967678350695028606237351896467572708638433312618031397712259810094762152998599905621163401831455148123398507393428982067585245649204119871278297205879564958861056188361189136711270244557133686774382221731989317027363122868531558337282716932784713116214583215641377583473416909191261184943095351434944379580405293509605284911583070)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [20771534832029731627527569276621824,170161468306633891232992272972762731588,658863766751302283940925627301862029907029,2139382853850444941243904971931,2030448966096610019133438317725,20771534851374907582130056791610538,84415795379343029543531424819310286049,162183341567575496416736700034403947775,2060145019929677868381021689180,401546503825607324214516880499088707803501028683040087537653208431,3289416290538119101298382580905105066940012451603027588895913445578109,303476393019532904718554494,143572607906006375960495949702813734276,113022129543,3289416284712772531430311998291622613783822777884538537825649916532137,26947329714901733199309045430779087858459444521390386646177065363785012671,3289416284712282120883882660782432036743504423848648970808270327797194,284130480582260752565327330,3289470604843147799637322114781080936693332376748942073070897527674358,1808375734328296758918215308491902352041364194533974458027004353616900752016823807]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 2594613966427768489208990284498118518929488593812718131572677697961925354342809749315073468828747453348744808578266912626817967399453263298630507162478743650599336409163981749916874627949030786770372765659694341578417006444380448551394092943038670878772533567220959730958011073716604432200294455654343380905979980244796460831532932495468716755775954156780788968852117765514110529523932959526146175355678580688725665397562824442074614795711614175794318937469869611076698114006168145191092008460461811462916469371556694873737853348231133384414763945378281502308389541627989737764401473362961961496862438281815471421417689702132034641551242661036843679465909459772805320083530057103509137950313360381143816964927862774229860611730588487199463324359444535330170006722046079141879218545278428110765550831728294429591168475600697111537405179130964007844144665587583318684426196454575921667689487106269887475293744841821516070494585695675888047424094313548809868213182261265501299188038703992351263226898366461111967187398452619216227461382519472525643252830058087849135772776268442501422206372775673027112788537864226373458181415530794368320239433332242644864819474063966280372715757538830622595310763257759390370627600424809398593737898088893376810461159894769045745035064954168646701752317586184852129401935525743241630686697089341088599622430448888770850126704881194174060043675560083584839441129649216013224232102652656351314244141972951449749174071476563931581429515961419804669785868914524194081146416330516244100789268644152610706671992089834428188015509089953949191960232243417298108701289340759325928999337695573991871509114329083387677311799824429552268739822935631215775740784859330782751367855279404273830721197555668907592276053047991659194380176327676751194728854940851490976364281010088463664352419684957440884879733732921055653137123678525003483949160397209052880565222024242839289956075260345175583263822977278622012541451632933849833787540415611605494024441790181750529817092773571613370903140056106878057883761854258198104120375848764894895552903062822108524387722999767139533156272420688907756085894557957106660598520686995378469595276306110365741559994025796161755486153162702199149496239566536281641611348834640987269762525188256730638727229498207380781343790766702739832229370264437603242400157493423437978211725724293422166405485319968132819193154334597655919430060702718558756645391852815830004463872870422563853165482355247196632852296171781721391559763122790243265839822041241178928655145350292762783926358590186587456420909331493327036902594325535004404111576550994809950962648823332757620140846888175963088279876629628732654891860978935458422315520954459323424877841384937572372896819685192640041983444503218568138767739815793047526437625046604394242619112168520843333562473136389978136674566608907928422854380275942047100617533267119492370114792498417647195318521710293008)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [401540073817417251084458332615042973235291067364337032567489713771,79292039670351588735838439290981634215997428520571,454574999820965605759800956,49016122292163730191919587170304807324833492460054506700691069,9244779440161534910760419624682398889352559214151657870986,302267762383839047575393931,6302358065398380747788847981462787703861675893425423013530,309521022117447692461954716,680645159194544252935937494902690819135142,3451274720902021622852134961286028842548629918999824774029514841806504,85080896432364544363243069945636607659,233961733647573330970902385238375159472,28041825482103433352883,16815458861066192632015828911533701126926522041,2416724952245152637959419877052,164169799872778653235274473033784153797,10973295243604291867513019125582894642930570961,2416720111817940382333321500370,11749069559071736828107409238313362883588481869609445052195357843979895701595672110468292789294833,17000161182705702793759030786735912910727533714366019927925286867368287016754262464246,236630168396481928782963299904695981822,401540073817405277732205258099136981605035970232766518893222450943,401540074332419561165288092320389046460842235593712527416924460800,3289416301788573529427472766726839523580133510337014764975395151697665,3289416301788720648999395892057241924894739940018642163931124777506562,3289424530715542805868141775643969330879143332871578732710909199144707,3289416284712282120883882660798766919745964531839977237182430048573188,3289416284712282120883882660782432036337777002403732756517134530926341,3289424530715542805868141775643971324883465621388355618021290583414537,3289416301787175893494203076088016711091372428361554474895963706513162,3289424530716327527394876592693951131271627478611065060266683432064782,3289416301786685411111314509698839713328101141985322927217458469558031,401541080409612158919450900347164224960832926375925136068935309072,26946898265258937442411535590425521512084234229733034235425066826795996945,2972677039846905618,29156265985128053916404721875752711813058241550689691897225527325301724948,295009779274661914518542102,37783165745836175873815,26947599314375235663686595204589328101021480552472144714252012273904539416,295005056800081646619350809,36012007788691680155418,34682941583427567245083,3723869933544035845960016647964,295006827147074182463674141,295010368921936332549576479,454574852319145377717311264,411052636774753270959331105,413470488450011326329345826,2416724938666709575084342138663,302267466641313578116732712,297431761831604795537119017,411049685295701477432809258,261150114426746624975329067,26946898342597853190402570909540425195230952209235483982699560853498648364,413471373767621662277949229,222465965307826231103477550,3723985993964836027870440347439,3723985993964836091648558126896,3387146615047755792576671962929,1257898213499540007081870251826,401540073817405277732205258099136981605035970232766518893222450995,3763488853161210035830299449140,2416724947521867306412284860216,3723878398533908750318340200249,3723985993964836065257055868730,3367459261470054914375728944955,231611347037722317845486493333187745035425807479380419166582375200689949857596,3367459261469784698387616651069,25256504008144043710475307453119192947862770826123357120030955907548981053922600179518,28559781940611000341638938524407615,23123214749892437849155330336511808,28558890586300848794992708804433729,227316080436573298571631907603017946946,1524572014448781904819577396587118719555395,17525824365341722594201208133277511,30911660032861337989466492813596488,28558890605644399850649508184577865,20771386279225018552927245278467916,2608784935329495295375265671293514154125904026043395666858944078333191602540271437,26043852017422370708912691553785678,1897358339054710101094520262499190029600856954697617060397993674056158959016236879,17525953113526168670173080490628944,85080409565396324542186070927821395793,16770857370669050137290785313487732704216405842,691530872677321210459296418401600739628883,85080734133484514815455886989712054100,236627572248052661368698637317915694933,249922448552422044208484159472370603862,696981373615817339213923635121848692037463,16771488995224119875918707318928756670702835544,9679046146374939158731400520604048405415122777,130084529662262686611633314017331402097189329721178,128621779008942860494481291656733814726587713345371,401540073915580782819400589481948760873492192340794501148655048540,220748991006880392887077377068586611992030265417292344147881613334567008491374,1897358339055195427854964777057948748255433879282525697167177245360594261784287119,26946952275655826576538334721393311997195013444688316932006411383742027670,3763488851832684163550658058135,34536322565486464948121,9946818448222453634569121529086078627112343456,873017064445859,36011935808072316901284,295010368579662763821946789,295009779274655324698335142,220748990926038395472412164800419270884204515739617519716478603965596111886248,26946898340959982079190168148278715007283270914713667339282968354870417323,294999742732605970833004461,2416744295796136129417184696238,2416720111818102467931923961775,3050387024349236269296121993136,1822363807399419796633300785074,286547592640418585009412020,696941492394576843570999783915799811250101,2535582907033158461037272192951,1267796893830773849479407359929,1198462580962231474401328519099,17606389428134829904078548920489917,14814458590221445415661539447077804765965494896326667585340325595198481959778571933631,186766919199930102154062224684907026368,2069078968703216179617081740057383867668418,121360227051980668410748796761630836411664266262670373522853334634299399609541421699585988,10385792185696870026214208710006726,85080409377235487480055438725952231368,89161457982704315599706068360422179074274033948621,11419097784793466888600653375239019559299602383,2535598632218290407786259175376,295005056259649692946290642,27666464563740175296339029747849171,186099627597115102067025209761282545620,28558900509164714133658722028541909,295005055827169988300134364,220748990548559654040959179353205200543513986614995529981637564657557660129245,295005647204031172940552160,3387157493904302706545837004772,1808375730352783016798164225496026568027081915747079429998743648303033505368397803,121358040926913506362253008937152550372448110292902374809180219369256545479753604822095871]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 3197772302594203059902791617991583593135462464481615509889298413027849927470660259528236488549504453662107301883381421053119848180330403999600617473341848734654250437753501313108889197700240502112202520739970872198473751065659072581218532322857260836660728754454439739797980955635257692513269922761524900420544532878060413427889893145283477362763601071058045759403840206065399734440561181090259534688398664366037948243227536625455941202445881249622278421521411326257531540289554709105457521621478899639517814684946535809510387834410137251814711262433090763578007519741576062802014894934304717777161590032347838347692755872178244169224971360327216629046466776458226417522476469984212902971103898440588838924135624833347389868597491613410462348413318585488533177760668015455386312582008195893948903140926071359668167581376521311761655098693274380735052105202131922176759967764086959840282293175712869358004869774483963558342304394176187121556938880367028451122641501458109685229719004815735219206741456119863931222543441650816731475994573473831685339027311905911862233666192022290808559982913160516829219580527656120484157861743016463257015481693697567548652094113632027222128375957686378517479795421509971197311479958868119118033721542651580377834932036587000056800188280615059993440405855645358760735179192843239127768678525246871521611582007083874729844902795491674673192934711426590626670893246601093601853191820790607506468981481258136315957604898041273708809236044517351833297007763626682056133805930609389179111934094382382074777410112490112345085172789913935981351711943185311658877563390683065069315418230128583969331500378530337781140837693330042047258897639813936973145960843182427084967036026699707806430031936705931701238747234774669751640591545353074077799502681910798912972457978007449934043368028584634705527740138817256748683869276604570662901949584323332258562555583223141169854215949306137584119927785005788387194214546249597756297980145287397154920875712496979561301783791170977267959544131547168947622885818184499195435030384578749245584666650621684546351701600776869641675823299205527774517728812198835306092892916562587261115350920206091694156775539635701404587944112528243062727743044250394021807452157284673773775006106485445617477498983936401407952643781463182925053793582374717953209517920480972881293008978124627792185429518813881244496212897505675376325987203201864650921251091108422804546297003282149645674160055617259596543386642770678587641759511141746727319844595027799866478117690182793052517528007371331977371840735042887401337771424440771628381085700492769500232075065456828798479340188411085545197849341102640945814209776920096993633592929678116403469632475499193186700709928806100827340128764159720079965313380319946568321002332930683114248468180561228638206476240639979173382668108792555200846966468356941100114790268966043383636583287900991121434416984762843563169279584068240967310188248508973675171660474939240950387451513088032545406862208251589745679791264260381710664989152352910014228644249447077872494021577274229113335997473392217786673618432740825774108214080138697346756568999999647256360427073033629067360513572991258458228456226036904961664812991870013081372181336877074045200928331117311376148035555491714915679841740080627224516725941539014577110576546728793455346735997041986873604765281957274015220)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [26946898296516894725508913240958804972304048137797614519925450426278107198,26946898260321419924649645328251535725925751612907223545576622951940642884,84416120086069619604328332739973503047,421298182796616703185270460897205425166874355005638985989510027384,26946898237278731152344068800464332740027070419364873206889302322288416918,26946898217532675876005321560333833572120172400765200155522990457571563674,295010370146974807775402152,27278990978818095459995078601628666474666293505685304723675799335662409898,84416120086069619604310258960319699129,66718390186617939657070203192603094527018467662906266365141898280323015218488946516562385916156860614,26946898204367032577477115890004988787000078696161883841451195285920700685,26946898204367032577477115890004972452116670469008694933227403163728238897,1624356272192570948028753009004,1339496299578436233903888876517266375563678,26946898204367032479391414232952353511789794351339399182056891924267555234,85080896402647935396644543494769072567,26946898210950658235204772125984825819109462339641099356752024508710672860,43291042503355128553071101881696059939678112725694643562198376935642683871,220752635452464272274794253281458679725683492614765557089221780825712147978734,220752635452472499797580859311669454571596279367290470768549948725028891023867,11882422052381032074176281306371254014320327491532867324397942704135432807292104578881932908354047]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 174306376454535994771578878456203831907693376287072717022244809495517817471325650096829967511615453620465365676624727070924667119566970786541115257951329997219593550859630481493912319015988641781996988912358027209028152149993235579447652979512213839234896642192967799059923551862401121279105672688236975201588264590356869161579207863750416445986801038038654606405220970103454935638373243577602577977138754749244208067763823234566526162751294720553822226864779206209292894521680177086888578172074088031587908185969565651618087514777526212992176123962101906748231752655772046919768529072176244032831237787372881043867196513576307783383834301504771066843783243754425453249277581194792094468684276205304675436472602606482331986707330331412572249714399470132550841217173527653201843872329395668634544109769962383696075660072902419607571711926939890194444681205346201608808435686391308768460919487800009392813039648338846302304629672742792691565126876560002261947347346230490179384868942680922524502387040693667624588051649530898241096047526658778145598837023391962118710117749614285855325266351616370935210510317579962788730591026058220856428120592998375156706079649125168370742975711853900975265473503219370529972412815826352869991145921223730540415665069964990332001632652524734150894018790405564722975431433803042764385098226111305474781064058327137220319779188578364727030256250437181322622738600895817521654563125810759925637281050007632811430728866581428096638127034888159790054084963169943965686843686629943481556565500075513488105253776566493481345987235166635699241578732596043279254269886085029609719714722158424701848677749090048974034238150748064627218505016873669983555794492796509322521347645843926640694748681406435369690643172472790280611274486462630964779961571151698921904549719297700386757407012091884726608176039996300065523892682144795840526553971807793145211622904640984428413409976044320749723327753593013621929525382479928052055874587298876010721553897124360820296905021674724835630099537521501010933561544229539385427319461469584315474990904145854664429713665181898151008345996876848604880532669945602230004082319350720978349400484973205999153371306499561035929299637319619170057084374159427612700844180013975951961306473394478675796566442247247402799240355324581128845199396899181635345036594798148946696260533738331666754945115014016815478910884243499230826463711920152996808550733046557460183419906491367919512377897004099947311448311751779356748950568927706197303399146699722629543802650306215696777215761765839934968440488479712641414533827795873924499366620278665279261699033126054698086009350379002694341632902718472342671214731776329370031334350629283762106518284987224059970955437273221354650051798838774320656371217051829693401750001477830146805441042097198449806088947219883614657810342750988321477912603101406570631025517100298018437864696415588288352416916317853722948336064527846179757323094584619104985253150659869925265090709707507958030908873204)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3289416284712772519456959745217106707386465101342638326991021983292008,1808375736095683055540837952887319191494460797607575845101907581407444668510526058,288967807390610255246842518,220748990562041274686897108274592669966397806788779239744665924691186013330132,2416720111817940382326340999908,3763491271455138766296455207657,220748990575466934919862619323264379462918455283868830891661606455870648376084,220748990548553068004698213905900720545152963902785134385728646754077375879963,28640030157249989430477396732697375,4129916686052077215054167694113,14814584590113564875001900195817979793266040974507842211572437979903897999984348781351,994165071637614811447893660490898922195282999683490530519455783249222077144485934042905467706,23123214749892438353622262155467587,220748990575521242194537374029121457842810171044602370002937992831136076028768,295010369642523277441129314,797425690134865964267646239851534834672361688298915911250767133259632690080001438648856796717633962924969,309521022099574049157307307,220748990575473522562375059053898963736516007879957870662834619015098966367155,1385305821948429335166956625054439885502897323901011441839907877036177043669587428999698996152,220748990575514660176308089204952837966079941642582439059475458511682681592815,4697631714671291356679270246883220360354161070970501936524374307757828017418774675516301468830718120201444351]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 81919518844627283888283684082278243251861533825287855677291631601396700826261197894511005369822882817299594075112955956408853711538096606741930490207271771391336347436830624187586991823363468306947766510880636618217655238452684520387172648568291943761766548560181320336237592682068304564268591374036728986335782406553538271376505943703781598017874545214730445630019350923833565969686233264767228459706813389384447772973801378903293568594304119845647277685498945705709495008231634944042945691749670878619226090166613573029833216626567566832498772408399718319774449606310059364731506526077954963508113381496052067367735546759666767430042005571107741765823944635203588299179604833697974844651526359298177229707516754605006801072784339479834265144077414055353188362157731868564318575992519401421980452314585976230817433005732590012935899097904176015459476074335628881693983669925879935232636384630341623184103330332738551778885936011317025509999686430629700426673371769144530248921732555031246742958789111754205931201854302013561462671439035941458411824598340948024080883869933833539541970268124450366773181506826789721927602234892834647057670766566597105214565655384220860113267523647784220341918503305632990027606945839811269875641629953312100626111466084481351028184795741564825645406199886256625030939735216800684304584084826280060068552671659297187271969368324377743879585040863522708175041086177596955934756336931168945181260323526736486482836393980616317505112815006399600062677994138698095251262785867807542589213068925282783594802584700362410198497712209781418017871502622923850735399186544212956851578915865603718738788388824281461997570506236523964597523229786388149355911998398612854935624399949838067872050673581279259952385850767493834012472826069816283500260136929533618558944506041248983327583290198385508483138141119083000912715231460772106733942713412823937077407439012278454306037122597179971729474380840229175784995940486311587478731498505103591879106412154523190158156429368749721195715962259659144347069360760808157891431750011683363809916921869814970725954507901015977736582973609706720752360270979994039670538857180806396737924061465935383130112752391855558639116539099393845151082028259828815613203961124501694563528915744822845990998208361295517470457795992463276585705569222987257850147693588980148807684145346657665231045450129589213594129477191885775074054461347623660855533587855063968006631723430911281491276751589120313838236233262103255006698882547527826231061184468602714517203376185986926898927446743465132942528987695699247304238641987795167070014947213424748010794023548211141061137278696505780462977058897695231655746435124772855779584740653097921660069220630136550628395575831980739176865038846249683021216646885104430294580916361918578805744863413632594094765162189581494131399098141765324215448151016845333709958675296781036772418777834636057825)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [401540073817405277732205258099136575877614525464126197939556474255,124969809334626825328578202993147977076418531876240,3451274714274824352133129560040093244537221312824392485866611654679953,26946898260316598620094348575923594446180587784561339657532716259834486166,295005647203820064559881717,3289416285516437712989037969836473528373829791448017651215269777268219,3289416284712282120883882660798766919745964531839977219161434469326334,10304702164988674459872449950375423]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 6835971479423921913711591704635643616431902414088202847560017239263161812778453101344927262392411643519709320777606118439890391703168037137060373268168706735179326983212723213942913022173598100508897050129070620410893805880409043192822106299906475686955530151609420638164043125355687563811701318151927602929465545879815145629204845581543955284930580792664596462998010780260337175969123130301948521092001695948908025119126368069811226901318520211036414248723033934855417038161257726111283846167575734006685304259999055053188797532216281921188799688677302501159791138999890843692311614153798785828823336048533357406425792029138440106148414253399506930968272708225214245258769913314321134614621193685080965089571502725307955043675218741454811794069303915301922338276911600906334041089061114568974893056147006882532683683467372176921050583805917767565461253299496546606402231321175300436875516366516973301347473459301852812792837509295240567261407200360235146730123406668992867545675369314792249252738020174564720103662566632738272630831225914641727562430712494500083332205638960713559107660040315948230413033846501522280042979608189004589606748528753873998773021128078707745191568857026366627410305320894688872422706038025216378042272966949451958588930273958168434441326327947477561770102405486639077781481726175542471304945340344074945215401422713849884807501696008310138887840771147087333723940814951162213031883125686388407989954483511095818014328060163974677105897035460025349469730922459007741145941571690506767344199413509139708250958721329849874518763919428537503918193411676986735752421257305580358622016838213443026801222318948884004209476653380060315241317328177787026583839297701566601952145060309021972833931900303395369668113874578477506588824944149323789868524602554055479625569240241360325504012315478467644329774130594746769314756473332185021121870678708618556310959217396387512861172067957152504936318341731745118049726596133024609339756021748210219562361329035216387335793725616652284674639630956632856457420886131222417442976860039562910110423557578440471821065021381333811110896752451208394122807881556221095963046155359263014760620894144695398561217586997636172193063816961964994109340347640114104186849373805578245865891046975955116893057914203736755678342625435362467866904894521502653669363704175236552523834292268060769071688408088460277023802276396587104872270834328731133959027088727459576649737084181249893522366303526397991063409138808368528311265963004946932015373602945643414589883438479124463595886724778451040831096913977249145880891011569346776152677045042940302329568201108456496049744392427409271955796044052031700677709730596251494444386219763921351612101352461678059963447856352417001539984437194948149499595343127035238782093190107131506475517236967904104519105214310288009917430770281299369144273244830150764578042460924901608954880803664889736)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [93547256457698592356981539955834224057236826644019,295005056475738919154769528,27610274803453396361089301841608724327653767058868198180291181856369827718,401540073817417251084458332615042973185763794238754923151431720939,220748990481113709228034455598373283020796668677010150533930495497603129958395,295010368435477202705604605,3289416291945048270133016380722923658603866374580031612754091431452671]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2249126633285276496472220619290975426943286664451302763628295580109727084567645155007280899818968960859239124609934131439954290284954388272975840969299854899291828338830015586509760247220161460087892613783540795285353087974123795789979303444572649732348741090827984597407950340128758773933752851490449469570154394240286763991636295042960427194662467726944356180028580513097786917075134416023439091048815459293938881964619973434326029535429239240461522420238886396528307199640076138219946173805428176879626839905646892519686423183471837273855704466716711131827501055274936021646801858165409103361279849876683863843635930581015191802410229546370136936848920504960607208098893852358812828989824138613468759819359215185058995823753075917327818099425025171875458269347059264888937354332650890135591904375086077183565140265605436452056648802729812430903814859628259182340997953559302476485933712666783079628119275112182205276776435757865781779422535856666140759976741163090538937972574528942908212180693109516939604538911700297569937858176767042102626599631013376075911969767160356254747170444553049633363586153764683055742214769273262196057111290418640269622335275802324680543935832732679493174900538587891847337737136429486861080569686859616385176461573673963814418697912681426161968445990110926599864857652455838415857740754611512204405546508125473629883786427861848278079244986782243918397105445299019682159532457011502855297015116077792910726609357426919742410877928643319075726098115674935808170935904572110841284330323853366540161621819671047844438025665725875617182660266290843156387110648842020467362503096860211992240832827657800918246266327686935524520830608671242575733499221004805394244154005757199437015622621190860649503583002969120282729544929078371316229198336892601725708086481960572845528782844925211756348598670223188959129788056766911252010280812432505535487340000044087908163521894995007125861211230883253703016499154711314389453044066581819644659867002183806576746570158994787553587936141008817478342399715271686129378569505148690123406918511254627052676460876452084280244115458982428004734089221151929035867761182915721994877026151654717983490058451480807205987485238028681361288459775678488941652154419265171488671183228405168980239406140362021921297615536942535683435253400237696036099109060712467273915739753287581222251956051045465811142927266738882605447898335194986010498585978917077308097428724064009494448773547920934404087376821230407550147831002756531657902197878545484195290636803347998001331558196469800490533403247175401557737400610962051178287296069125913510593713769336359641709758117821550627294898613592494582569528518973725695359741969327527740086149457044752891712894716272766103691225637244035607355291957870961535059160738807605228457246769406151539668369935635887775937344450811845734670620584287909329265545057758414597)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2416724952244666249195367850131,2198847497065253061516075753672,295005056259649691335418143,1248264169649083602389382559600372702324977192302436712,401540074528578990396121866190257465886554537971329025640367546873,696982703574168036743981461126198185714170,736396974500935475257857509480571628343564270419337727]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 52622811773821167451461286126874538670401668261257920581885997244225147682395730674648190496133428908993552811020453772021189880491493688819809988371633300988432330212380778991348967207320048933598617288794087411818622865506477718940733308207425095143170121713665311645143047296166256425050535800012587959488882431408997964218417979301246708568603252770581399036610929784028623454357647758352445321059490355360402522760323378847471346757247432024426057785629527772678712760952609789835467348277444887028831245541246736050748899335072164295034752893180713907052500228428542185280230372485099782612051640784757275705453218308915297520386571237091207338803895629077437774185363286408798543841477301166401600029381835288272460959462569392017883496720437532680248429473064489179896123807768351350941780623665545265473953295246877296847614550512107266070565123151100576594033070770412568253010308284482078797859513406516542951712651025308720524890415096439169060313309231311263712028213866194125385460497810750859887981227013090538221806897773551648066948678819322429250213227002829529377369901559717361747416804465342224573259418127547217231077849122000056167829668717199596758032556220996338184261629614314920229465976681541590875128603472339315283643392423562754914385535696608476375585885437400875103465855567331349750929942348208697227630646409927338993405866894352683102605440410016764727807821402651972154884048365917607855241535681327992381764231282016465038425713217401066843175348399082072382543857232573657896731013726249012465809771920247246105148923136551276074241541865935209538196474032080556641887082431083407831987366958275730496606580884238557945355783266277765755126957065183502134369011382496525343345314095930500761371561486249648528668486279968255602164482664509159744666030584334455759243308373832824813414824571537786191942456919592153868395591690816359999735619261850026155663146365065215282931477739362501860664513771307049204121631624515334966718124889426384952345195309233897237463018632413901416163410582662380767783222737375475218945265605424653597066170469662541674784502453471280983582994961196388273235466644798934766250490347177402451912827421917356688743548519178199508147530959132954291642689480266151448626948464334206907383371760428977779478476331052009445542475312195519416995358204220087096686621605809676903312706837031684607218898495206427142337379749648567595097941982140947692371785322181064489467379941857734571077181004485391478324935847607178121355369553747124923206032465993196588554892281383543783502549317932445191590034044526025444677162447351626438139912396318959546317026138809489106857485711574013080333010344388555578615741908042706238561140476949872704555592642089123294988425771218596765742837898375410378128324635564970131610752275734535318596302178408309551767911571089459193761848003118220163999517372583454558)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [14814213984860685444663733061824798169011197203005855424296540463191144379336031101445,20771604043019327310904456863998554,401540073915580774049766322846918655026430864523833376766926676616,26946898260315794660601809544383240491027348276263812070961493556486103693,231611125372836758482811651215214690799621036406001197553735761629996560835223,401540073915580783550686626032164954930731465937479571652764852888,121360287701098000996132240868999025035931597464595107660980874767012568882851233120281243,26947329714908564059268807257668552729525592103843886057447767762774090397,5709671416650001142848735684060898821847704222,162180744597126237475716571027415818915,85080733846266708632088552369308885668,3367308141019678125708656042661,249912469606897050685832703600873988776,3921930668718287733072125715113,1808375734328377678251130291778185937886520838176623038236396966918265478930916011,85080896432358496339493670092348056319,295005056259504555800027904,426765720950691656703992661,3289416284712846079242921307882307908043768316183304452514098096530325,152375997271616650682297675732467190718902040683440,213351479155282403686107757792408134581,26946898263613432885075363040664224124444005270063626500000587007113192386,26946898263607607734664924200915384511859268555629483514148124383085224909,220748990575513014672363772202298674272246115769317629504909317833323784332281,696982703249649478249851419846925911843837,170161468306627844095136869459188999167]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 926824031395684760619940751671178749515007663194822653583324312399290314658278546509921034455397615051895346083929226969638604902228888202802837150512123750400262670000730469157930370376512887597360000873293408966889789756981054743663232906548274481530088896177541573187257156365652114613794585255280819650861999833668616394139404882527732874332938445099382776829077818787861463739017627837920281463788359905784148135662842455981279393650650438297547985969795513801927014944573917109853767975939251828624698654188164884888232774510514003350401033613958487359944530834602828223036237192554984052168137667373286586955070796544201608358026666714899352460753737004051109184908119662853718451220636320769404893321875830713013256766152525245361978738263925531366235408660358563223809428943538616670388851250226869376563119315274528279146557577741271886516811201811758742886116335341624981595138482165007596728699477663854177205621264970044602123607876969092729420565241051848399453521925586142028865687644709514876199587353890687391832445637126690164919419747812524879693930142667130720539471384505999414782104391701032902180803537329153557739164406002868853706320023937581005247138666839245070913735809170347506616231214630215241902702109824770538122054448910318183388655977978064916309170789152980382274091739843107229511321279151281993802969015371464525589962839424995761609823614336713838000049100007089580450350506033291830724289533817804318416900715102400949806404137688363593192545270880321144419238682328984224336925870163482673935784182743702979756172550202853493000155807205192464450303288928994618504336310877002007900081377260640225246808553608774907467676234653420508825936167113803726002852114639423480810674574560395909736036578557651345482341000858448705440270210084797455857192703610988319993435782864336611624206054987549096504495448914803380474356076850352849744843415706286073314746778442328779656585037280411197990483771088061239731649179590252073610662997380562490378526578274344446711079562880292008261934763281589725056443130302656443248769051085605853274995874032843636912395416921263321104678703530606820245847528747970596271486124663294216137303003566533530500199614299930825293670889493400408744967375937210762492152420970048833324301000247177789748197497640306441415595652102992705225517933429647698188627817612959924772445669474461333247846398030574145626802983576033235238316683632872872282962457964243573880726589306602762942747842763384516594897305561443375077502822871444201565129009200876558549218251859132381962734915269500583011164242160349417098386944957590687260483661446521866007618553236551851305029817977345088877709842770788295339382245844101912462931589696045589154217699624509825789796639909739330286661825508274000701984533589800917379621725905862607784267797223409414500177659486113050416606432101258447020359734051745726217374334291048593352963244020815423085217237048685886042456736163340277991904419730833163377769)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [401540073817405277732205258099136575877614525316552243150856807495,36011359208764097848421,696982703574168036743981425088598631244902,461828554846790351815926899,1822400080191955041698662212757,3289416291944189952881261490331794603842557486998729717694389417305494,220748990575521247819605187606059999395367443461407173312383071675051927823854,220748990575524539833056107680013231547458865875643765360491209949024147105269,220748990575521242998791054829089172769481166437919365745774090326673421919742,231611347037722310614461495513196323490168929298754368942210037840894174979583]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 83578380269609953089003273834878564142285323372709351140720986215232106005755787032517077637867866480579302158692520884692424040620154902446554390386782975182696019708882850405080615143059716218945894343657797264789520254016915551892436055998034104270377292976643223248088459295753240703466183023602358157772786694564137087395732873686234774612728262810597869327288567073788831589950011157453913556484268338263085048155222858817771315290953326442916261637856985170327924831902095210855932024094325145714378329659810099965342084464283204284464136097296740575444352731609112830966079529177659274122580942666282091495119496175097509821837787818285532793182580872397026771136332900198442921970426350737777075754913365923867156911809715552156333398387323294382267970625637372292163627194582572429639960987169894453902608072827763168134170187038175494018786085077194413555562985621943426932366209212378228412690180108858998835912609445449235858663525546472564579368661135187429914875218970822972664055587402558067121704280388634180222976636142759559387267592104041924049834481236810906435671381539377167608166888260479106845244277016134283417126007781603997741665922642156115320031844402190678011043619572886799482884908746123249310854425173576775494458851866131417805456903938992090827781614784807635979543849436439395928300559494313516015802192044382120036760805166491722468511709348717255258003434510508327722516112511829045352961253593057055365128018260399241075524635320587273888451482154166840044707106274412192672064663504429513536323296218290684336257444453522401101193983655554353885012772835708099296323510801188688597790293584804325275406397492759374989268544199359919106931049264510642154774741643530620628983076800878867050094711662359483883481912797971419730079424668125810272964039141593674145740326487183607514952994420829020030441842640441246337520948630120293101143422377466333349193914290277926179387816014670866063382335956201282209835262800218387177882274454887974187744108244397409228408904216389463811849057725390584287809080990421868095059621359866011235086511913687273107247743693046107618556627147187886753353670041305661005663495553664271938403422374614073953423085800777490751996218377678588686380143901757515554804603193992054557109026342102504938510069094514029228110325862129984050973217040605684931877229436845379464914986397195403396995568615577562427210844535076720251173714066530460687216819999343042305712525097145211281434758533826007879312449874569502276299268454402329483532801681884530150833646462545824352992574048561380253249699601950735671572148928397412964594410059595908524140940686419078694136728027175115291305815301078600499214923120352529709331112440150098677287463661601860612752893807186860817081783783595894211698964121807273820116592254513906118902562730298926498310797362765773097460323654884160607447196515286462314653872328096071280692394189)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [49016122292163730191919587170304757797560366859930692133218203,49016122292163730191919587170304757797560366841911895577225116,49016122292165191782770792555547237937715306913906112617408413,49016122378976927538589094993927913316229801998448849737639838,49016122304148043707246865581899249881156111392065103537268639,295005056259504555800553387,401540074626658714146013200317817238673659852423450143675738646470,401540074675797348138006880857188328234652500824345506528480356322,66718356811830947484408675030133838325965331778859943260156685010947058914920938053104302071113738239]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1860652018690837834735969693875624974536979428157299063838975889046519921871550055926739770878834341453651160582774589058900553595357671510774307330884672793907548136552921212018738453356334174331968831460814885676775933830449346062216679318720471646493745253316723641654307337070449125601982713363768918936466052715680891534527616434290449377013308953420548850120043808304043302814269974231508884811623872304512163707694580518076576938384400007777346164162189335700141317744566994992593710988201243872377246329068120872124745993982072555416959799948400245517177646295966776366382392261626016951203222425182376629311799781626332245834154385444740849859970607127380801971919406475245967242744700999012111978848756935806117752166173836860353223004126195612343812258689866745730585919369752150942167174209430436925061974439900637144224957481651809333694971156226113111807193783226361330326967107382047344993563584079236687131238834805066993174028172297777404601737066877056759330838638068519566025930797629719860201078929467080030231986860202896333391774974066713858530409276113326539787787362775081746966178844139551739934913464235583970013294281335795524686290499181909282684571135503536784668029699422568439942768676816267305053031390406452095685574414949733092518272347978034929757369730329920444918185898732124464936519129480179780235122893332718692862712059842213162583239641147943282203223438668481669152496270336159933474374000433211471884810169147314735128657804554627219104749419917106674138531174098936240587744624338116376916564190361410039344973770313348443048410980371681640483728026850492606238188744447663514149471259361149130281374137984859855438424104711470975934767409495786906090034000436539472683704668834963229754329943754885926447003278243103855775658266074300870803198090397171717053767435221055702428787476698572520336454828746799106730051106039984973698637104718985469078083690173313152832217190809060658713629447356722873946333913598242646733739183958502126867373859922548871911907797407737013897275830689244777813042241697552969787654795683077907355293182848164882113392011424427705907804884718632972063575907504232866089194885335017208606766628507211954447618032711363700677096647592081660758167441133700062214176663003331482216800617306163546705416051881297015271938632389930165848505106677835987706269122963327482688042533409952387344915535080284138241340034067305965329496059618145035688474089679506172885647039899604150765822858876182423702371265627901853707744728313770914952793774973226269779498145142298408596891758915700784914160912865855876640989973452897057484334162560979029921327837035156214241950871634267651911013413821545463228028443856708981935877501324825433265411871014553351780203047207753416315004840302678805309705430569331302781334397475892038941540165332728768828044361401296)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [5983413365742642845693308980750092504585005718004943972604]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 253 s44 26624 (Replay.Compact.unpack 253 26624 77812168357261691265921950350604561643525332463202852668415470100264293832036143059702334278837463417053745465849009682530804531384611761111512807619906957401480877329282602659202435258625525100450377923831875040043718109026472659390648732453112696866544385418646211097709926254363931535260534409235999056113217966453654423555275312899449728123623841731184533777810390406899188409455806047707027406673136786627120377865377062931149409354685533373443208035228302463967662568644185085675574849145789532933698446777580619792485707608545045791407823501957850125596357534329290672722611783915483470624260808858351078730874674849090864526340492608061556266316089118790898083751147061860846858124327276295164107994150548216819457026581034664609322611580007520515217563710476381098267553385936482946862568961553030846598211094435779917054646385214769145982090994528588743046240771347263449358880823322107997503456017756707643354390879986319202529408124923261178553738360582596971201745002415126746991038161508634238721210672219069882937128173455242535088362011916825647314199081836202445604969111487623753992533794190079533177996826749781035822579502125946934011890835045306942394086387409880187443081549323320426207823300217496290532512297276412451743616567232358368375912153665105802222496078731004350522475366859319520260588054080635343589550383984041027487669713761274672)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 28269553036454149297852688665740917986973294789366610426500960543542874112 := by
  have h := step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))) 26876
  rw [show get s45 26876 = 28269553036454149297852688665740917986973294789366610426500960543542874112 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have bit1 : assign z 23 = true := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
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
  have bit10 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 92 = false := by
    have eq : assign z 92 = true ↔ Seen z 27 1 := cell (x:=27) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (28269553036454149297852688665740917986973294789366610426500960543542874112 : Nat).testBit i → i=12 ∨ i=18 ∨ i=27 ∨ i=31 ∨ i=32 ∨ i=40 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=58 ∨ i=60 ∨ i=92 ∨ i=184 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553036454149297852688665740917986973294789366610426500960543542874112 : Nat) < 2^k := lt_of_lt_of_le (show (28269553036454149297852688665740917986973294789366610426500960543542874112 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553036454149297852688665740917986973294789366610426500960543542874112 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=27 ∨ i.val=31 ∨ i.val=32 ∨ i.val=40 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=58 ∨ i.val=60 ∨ i.val=92 ∨ i.val=184 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
