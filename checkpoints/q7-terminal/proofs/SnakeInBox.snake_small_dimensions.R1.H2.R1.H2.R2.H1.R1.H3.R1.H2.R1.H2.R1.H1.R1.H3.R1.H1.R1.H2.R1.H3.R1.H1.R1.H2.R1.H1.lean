import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,464033908625423,340889143185424,393665701318673,464035519238162,14765297683,46981746708,49129230357,62014132246,49129426967,62014328856,62014591001,278079800105610851337310234,107763146592283,125355332636700,90169885888541,230908448903198,107763145674783,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,525614076891180,420060423622701,384874976874542,525613539889199,420060422705200,525617834987569,525613538971698,138553229807667,406868431835188,420063108370485,406868430917686,543208410681399,420062571368504,420062570451001,3268289863133344099724308058170,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,282920816622902522117689409,239714206650434,169343313154115,459650896138308,486040249208901,521224621297734,486039175204935,521223547293768,450852653797449,521227842523210,486039173369931,521223545458764,459651433074765,490438295785550,525622667874383,459651431239760,490437758652497,525622130741330,455251237245011,525626425970772,525622128906325,208931637792854,490441517404247,486042933760088,552014168559705,486042931925082,490440978436187,512434434576476,525629111111773,543221297156190,512434433658975,525628573192288,239722258862177,244120305373282,525630184984675,521231599505508,525629647851621,525629646016614,516831405510759,33021399145,31409672298,31408623723,33021464684,31947067501,31946543214,31945494639,33020809328,33020285041,33019236466,26577834099,26576785524,22281818229,66311590006,67385331831,65774129272,65773604985,65772556410,67385397371,66311000188,66310475901,66309427326,67384742015,67384217728,67383169153,60941766786,60940718211,56645750916,302267762492004626020765829,274910391472262,266113224183943,266113223659656,266113222611081,274909317206154,274909316681867,274909315633292,257312835670157,257312834621582,257308539654287,556419732115600,547622564827281,547622564302994,547622563254419,556418657849492,556418657325205,556418656276630,538822176313495,538822175264920,538817880297625,279308438048922,560817778692251,547623101763740,547623101239453,547623100190878,560817241297055,560817240772768,560817239724193,543220759761058,543216463745187,279309511921828,274910928015525,274910927491238,274910926442663,279308972953768,560818852565161,556420268658858,556420268134571,556420267085996,560818315169965,560818314645678,560818313597103,3723878398533908750322635641009,295011697808224143180173498,398064284766400,398065358508230,19797929666750622442888318721102026,25962752079892577304330685226324172,305892473645230301950415055,468440545136853,3909592922469372118,454574999821002989960433880,468433028944094,3723878398533656493758255763679,130083280804198016664320581103066182614669075943663,3763492480381300689685440237808,16950504684325989337030410764894259761806741747,36011917996005155180791,28883389355891336869634975299932408,345287726633214,252565733509590738456048842824274841857,111413072130,102286266627,36750057930947762262279,113023029512,102285611273,696956778759917285346620280948422588240141,113558720782,99063206159,468434102685973,111950074134,102285480215,3496097431895766654288593293592,109798592793,295011403236843491831714074,3773395998924552176819246731556,696981374102783361978077160749058582122789,101212262759,3733781917667420008022474756456,236619865813851644096680911161841193324,32470161148251430588782,308312981921943310526550383,5223310567003165940015355180800712125333170857457387868596,17282603826867026243898903331508674,295005647095979992025797059,696981373615926283982748220930853237166533,5223346499117135151242571422013199221690530120830892904912,1938453072505124126963317885607733932200402,297431763849446150641553875,2416739461273719718727813075412,141579090549723696751663631712476893664,101210690017,33207976841616005435876,16771336546733791791863159814827680542777676267,1239237936830496404687966318850476083281439999691231737,2828570663971066362,2406816595784599063496856637950,1941288268605670056887944876543]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 277533201717822473323506036695090638823001866570004363564200559567546847662940480414217601515997946986108395232459200502126432813338213816894665957479872960058392864522010490045305169768535345460008617557152866687092431662106614640908592271906322498338665999234306519408667230513056448056691811746193357947683254034920772453796923737272498886548447757793494542912465753479828084421594932987545885934189381678569541087100546807099724721862570214328771715076150039128036886444566233154581087780375350906065177885900160174580108764252319648975313820681089398401457121854749389394691950255652940490966437029476527797458696313561096835635719971187368794894796056850128982665455673778095070764562843111921181508625954424060696954729526780631260557897410477408947233569848073643946385863666728421439407842790244222610064706952912392529128228680718202419880918252999835857463560087163603716229333544287884824715243214834988577077615602258340063746625924106548945594665443513548948278519747106802362702164642312014504445805028253345856122103514798049720324431250716124062763042593787462503253555481733523003232398055344186746370785312662386938836912430814206703606508421093408244282878689502893723061715128638913126596099966957297374379979444888036846013836266616343674355584990660877339161994245233185760139034109360125224806953926380408411806188603865891873782394172980065257220837686139898960732785480224149269228271531410902340222311068392162531572369184470596117154333617593299512412212737002253439943686691430992775698597819026650321690169047757474802295276202211869625658160153236638375175665734360868149571364667887346718131313986718374863720037756081320452675101091525493346952559264188664776095136020657397767603684327894213163564937066074501452812573270520786735536050761481023769403255912794571660524371001295425711804359285821460405217045992682067577927096867487612557985613570599207624851117356168505748104041584720844169827737680956098846551128597924736633367422161598971848678189179466152838406133489850472702831001318892324778860221022037815580152359983359549823728619839728995757424323343490256641279373469673884881644912265857103179371119844709379934656768630538588946853334477426188873148056232522043843136529306572204685389701049622402375144300002083272662825698443025604629580981196149583485196847943023505141555489964371105993052747967625100211802553318109807112586746921749787531853459342509494930562839438287230684104285991406324226596054091940014083860261580764668456085651749304088011978270149542303681834495757132748546701497083144619393249466261484773945139657212229644944864943155676723068778471109523734632332691008727826529861731451589223104797096765479673507550058129378583794382273950928045589423903876504839128311548736371727813149490554524472423730810975675420296966469935625530121526387025487064430922478308222682135853135902018556029370962724741509404133624565974042118240888869158315113001102731168336145960402767565694017866634265994557289360627612479815017704720641691288839294402999840269066622600547301652827739740782303953103690302698975241380285643090549834354557441210197163514100208817181035755374005950091830949805992378749002907405257399463385689408198889602598187381602227526019683032566609127387906632369097052039243317295916377917371381493430612338144908677872995522867019230681757942654296743152001626422450016844931737824541133101355252280562419307547416423904701653901851917146113728692998058048314432398344751899792142972533721295868165077064572031462774406481681725354068475560347377992939773197470931949491987675859953743728966454892021863770138408305323686075234820825798670917997664802850035509021206210082734418366025913520357378)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [101211738644,3733781915305948501027127824917,3477198968457204246,3763492480381300689685441286679,2069153403848387370242970064074012760347160,3763492480381300689674971222553,30831174205481346995383677681537565,32470107067667943395942,4053716909859476071,3909597323735077480,2047282957915789238776024747449080782426732,3050483746679072898637832458861,3909592900726428279,111412286072,3773395996563080669823899800185,696981372966780231897218115868670190162555,1911606726309908463647973577341,5223310575772666494737992315265705198526476720017825633017,3763492480381300689683561157370,3723878398533818623346989601596,4110115687248704104596461589344,4179440331810156906986159477601,309521907741522755330184034,3763492480381354750475570647907,2466237714718169757560147809124,2972668251002508134,301055737060873274921718632,3098725050708693865,114097165162,379621450422038109478523759,3369037809532736368,2416686261009979831326678324083,295012731510465797989471092,295011255230437562432754549,637613710826493975890309160443898455322212305927181182,20528215269236653302680787537269634,3603145811899356035,4107722697297138564,25962752096817538851023880478266245,295005647204097169408267142,37340047503121357411212,33207976830610420044687,162183341597344095097311435444065571735,30506011840789780536686226666984344,567352831906716,39195906976,24795162540335207420833,29517817253581004346274,29517817271175069602723,324003336069812544786797476,30107896891158669956005,30108185121534821667750,3711348761659151272,3711348765417247658,336094070185633119124132779,26861305980577678693292,31584104822205959607213,31584104822205691007918,340930363831959589640278959,32173968282603196322736,32174472690159777059761,32174472690159508329394,26566410312165588341683,33649960036470056162228,4143711926126646198,43978947499132458472376,3351060798986621882,4215751927441757116,4215778315720823742,4215778316257694656,120960507810753,129756600832962,402469848454083,411265941476292,398071264023493,411266478347206,402469310534599,411265403556808,27452034198080779260873,391706724319651455163306954,33650680691584670012363,31289353326164871091148,33650536567599693697997,33650680691583862576078,48110946202019418051536,4143764709665117138,4143782303461774292,48701314078768254817238,4215848693592888280,200133935993817,472847183614938,481643276637147,468448598135772,481643813508061,472846644646878,481642737669087,508035851195360,516831944217569,516832481088482,4215875087778288612,36011881929795208745961,2416721325024701583976386302954,4467713782164788203,20771623995146403417024153084793836,1393958758249761290440636549219833219945458,262368337657657355615900661,20771713134087215073809799312282616,2047375332365407694500056957029581749097466,36011881929813195953147,19797741476894322694630640977744895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1820310030742563396829345804226342572079065144879857503911111690810412818119611606557048126335840248178201753917593600972001388482468879760838338361702530433574717586868573266966136233032218160466569120330417795486048441427026318491245269856002589976176495684730485910205873723996647996629261488722082258553601272655031587206656146869260904597216385666901618070926156895947556193397079348109360506688302651531510182878488090960114422317452058385928408014024622105255416995799987066797199118361959839622560303692615018582332625337516483807659495538036094330125697300042724857672088894649629489054442625306016315015827161772358711772591602225869143195469676637786562947416912334815518355773776418987414257530153032017822156876732179059897167355625834002781643599038785386299202294268123190116930089668573123648364864175067521484287221916526319363441419898595378429951992376282240766124806631956390561895296402359977138450520216718409786755338337344532504265208777263805553273008571262186683643900027965674334624381686466797918562297598779484866134219787452452016719304126766154915469826177546743672430419188210930982277228963548670022204586454792450710715114350955014472725266008178184282508136123514277552816193377798019736789269261088951230229930412676930868806225536391964433652713669129949816343502341595146421421026575358066810817166170450512792794113751209150542202696083053620917249234659145192110456288101138771406034638592019425580647434449349105680491626041629473076627772525033003103535063361988705841422312183320145637802509415994807183694122572431197299873889836610275063721351599489013482564184987308837381052889159328236672434619502681512862991396944409466576817245398374079652149490732502827178353514265109025704544064904511209352757702136587426399295482234616425418025622981818688397307835007161404416447328972812372059868076861129211934708401506229364297145444539101832886702010533843286665253406571590419996232830480152094773851488351694174299025466912867389808228955251881436344268058544612667103000220041058832790883993508419673907028687162830605006369093286754115852954660097886745671539491534145992529630294786010203227054694381006526382485109782217619593184823380790130015375534641299976464654437752584793484120536210638041453638423933018092452925523968451582698128252469553219125178131593904992740912160676024645279023002220890880087805713988451690795092246178277941192460852735809323228710727434523189928144146849004588265990050161670086868785925145330206853011864484866987281929201288161696554790842107529752507150439079848408965793137253521244867866278870737264907542830390367442483700108058828124865870504614536422824048831803558977238300748753241364161666302091364301259746329592125869535742103576327493777167856347275842799475722071214950421424785711223904529203976434825544198029102984883072287891483361236016319974751625575498765492639569091097339586018911985669820848148477227285323236083822974922173177506491280907895676451329058888039072107147615112514957342082693854852121101819383637668039651549843685827717345783511307587716260396223882243308442510855570886152435206623759017305251412814505557137982352349824244171743076435872612174702862916394047892363440)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4486062474086585350,38223563444901229499518,3763488852275532137509664199807,2069153403604909313644324564816465576989824,295012731618618168333964419,2535609505025602480425011156104,2386981745581888718978416481421,899405343495322,111411238048,102284432545,3773395991840137655824617051298,475969072020529809918150894198117849936356312407905447,609134273762474,101557443197612856434627755,19798018802064361204413032713819310,401547308005922918532522605742805911272640531347332367369024083168,37635699906033354151138,20203696715578226576055978371224810,32027385062549857801457,2416692306082340262381890442482,2466271571725911845520245134579,1393966071681323238699775541481266995041534,2466271564641497293737410827520,20771713129250330392972684065051908,4169522296563682141103287571718,3773381483992414502928971339016,3050424501049752422387882792201,2466271564641623431916009690378,419653684047074223209553838654693453721373265296306092198428022039,301058098604371898172445976,2535609513438380746304740889881,4486062474087044378,301058541002038669656855836,3763492480381030438512956445982,459410703171527897864082720,3763492480381300654490598872353,2069121502376488532259658396730630276781346,75532071649228042713455764940448842670812104163481174910178613,3169357424292756897252252849462,93181881081064883518744266618621343068156102382910,2525699947904613748608421696834,11374692338253528000999674354067571808320525644,10385851615283155049269660640613713,393640733709651,3224852227480261973,249912470448704741061310285646728533335,49016833681418294042582333913208053470264154494172417231459831,2416744296976998177242364417528,2416750341606096250388237948409,35340379100193306883411514452171365354383978838035702974919528760659154431]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2215929920566038852472247526977670466722324739979319140843130038659901045495847713885970725244350669260481561967028462320962249926244344207647775225134098974193768560877274092680110755909619583119720322604430266537835890705720151407908500523428131099556044612731533078351237143772844422836500324841396702186075761194854348303143850304132422471731209921353722879946356922294293504906616444955252763495911912492609554044248149886447197617216170922807065024383487548725400810569974512241548731023235576414017846019955238868448392932000626409783705900185547487351919077897200714739514613833047593941445072145080172904359324885595394997749784099623593389034276995724499522660405559681870402730732613272211723516936544948214817233791808045163926442588231190818180311249143382357457130358483635672684264822970736885895487864934924973959553801409347109190094297140260626722925732226877468149113460542202656530105585686489247231037311418521993007879632796185560257772073470964068737662138413282630868562374947925742297354869465111046733416213444453772219349340882113036151184706429395874460645515913138061338525654911723918930639172450858075036253172033197698462205409850512898308582389588362957730355242254799953718316965695312828837277556957700827153358666518922753996369807870009995520659962893887347541989241874269435647906458952150915548440256341893132973885840775681597132426904025453167200475982307638862779763668459833742396760865216691248227970580444307559054017503640493054558847627886781366094152374161856022178291646703575960016796780695357622171131496008896459697945225030359921327541266098391035605075676919679383491805244642229278598486577722574216449692119928115199401738789859074751574423446183728893079142331988669102027044421001985674605443328179481833603362003421060424052088843622833828285030829010671662225168783872375165620294481146035448394701102963332581907951971626271805092372524834108369890642013770187742717838327825575798473716196122314957071043326241270624919896668582953265385238754407631796708977154416602818161919466360171246127852575384349544467896139406191038390621206668844327801124800995893387079834344603811667661446937456036444308306897620598165886117949977219919734590301984141230825379292961093630031856444105777041366663969231679310712249747449479073540147807465471707800524353582721811345441312570776175466558711655813743327696154544550251460933802077588819755642104187257243582770193512039648877706967131274262304959661206716846436290249897660237822144834014493559047714078699874065636119206467078399916215649922115174286354541414288662324667277549833168769102706703861910465000526726994312971173541646558999305826345008378859821568804436936158718937246640706320969145797614715868904213940142709959319575797939225958692161130215511766611689278551687253810173639644457018140083540459831496436961978402082460578163215814133714487998556723936311291680555929314302640744671123205706465733227821459784744200847888)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [547623098324493,275160580959274943604685319674409391636,295005647258146966304593541,295005647150023187554440838,2476113429001218344078231377551,272039746142385536235869842,113023686291,468448596137620,2416686261453242209024809801404,36750256177291491481282,110337496771,309522645467146318597035719,25476885445823421776092824539731664,23762234893601007638228,27894593875670116112089,2416681425749873643331191477982,4467905097188939488,2109658994280714175353414522597,1388496958548881500465190639003944322733801,5983500205251256596994913807764654964631782719266121881396,2109686799574367144643660551994,2069121502376488532262019579972065099388732,101553901350693110162790228,13737890662200313272906749523541115590641063765,3723878398533872666537954482006,2047343430893508856516154993875841633621847,10928524959863554155068269890965478886235838335,3405101791461775257,309522645683396082896181146,138856662036971860673801454674907067695233898452894,297427631472515647007332256,4587548276179316403601094480645446003952347850985674601621346369610667318693320968824376183060010832545748991]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 864710629288906818642933701771110151357263058503886132747850190457280086042207054189351162498574395674797053424384602571833711628895735173226596437635098375997350442770304525758081150336483454720057497322390497639720297029245947187193753273581322335746251534484133142826603503582952126277210869493749017268911976958901370246446625518507271491999309676668425382438315243830493612442831857582421943428006190244688338060360406820100963002438874273509757115408412339449410144284883227008950555941128943197909491747602726156796397981415567390845033148950605648338400593122353331810054573995484075808883501195881497474923802514635360302290738218445639506228997423847227952262233638131814474521695383314542442040773317254418495980085380576422195726443098430334648173093322728710512568104113170953443366582943365892632011012730084440189222020024677627793662195018933672031549768740383351217789815436113581703867742143501984020602170551534609961651386753844659957164909484928895430103039604534650311002497087834061125838522285458368018007287255730584932379310763873764980774221168286735572534770328677505913885865922004059837356421866374954164114853737315472852786041051611187513230394904397434944974966227450476518713277816762770540167183155509807579605356566019925053146053854868625428428593737220729123433608390725641857582521659307331104323189458095029549110194975038130986185331989472094283819044723469909174631008532377701810441573391579256622187752374881807699967588043819902264714627213936439769295015689923660029447036086512838000207963375182180337414675353803088282661027951749640132062124509614029986660929201376885059322626362825444812990544782347565825985738194043448914326601448482093333886200995056617718330218536152834999444367287958641367635364836192360769270069312977366706145990566362514703651543420812722842120282587394818310451990297999375553527661476668064404162534253762259077452169523523678725286528284305425822713227369569680561536130603077584591691385603611657022586565668836027141373167543603038206011980679375767840895352639888027124831135648518544677930558938566278623429592037870472446530430425088032579698314256796720968411719559440866505253695970949300883371326972703184173650432446811186802286151485784753615820431266474051314808683968263124867357426195007627848194851817507211717051351709090816320337582249224024944577624470670757685908933633665795449120853254648800515090510165524259130456266560632760343806750856883212467757732148766057339004183149970943182828312895180212852001666960577876884241400920226273155187051947366466114442467699426896506833620996621303888200714641872715389365512892761468643520435084665714800007872189209231855685231110841752380801454349129801487908106470323175753229838984706531526321358478481337199119897037998863117210002423536483279875133288459856333920654453608718096438139818598104183871242037575606840900149131537325899292626284026778206312912783949821)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4233764126655846419,4630230433353635860,88066000787961100660617647260485692011685762963484,42789531804390511021998873006850812611565370186868293927835749,297428516934245611226208358,295010370129103360006690920,2965944663624173921191395351275913243572798745359960166495714738837614,20771713134087215127826616226355311,309521907705489559727773808,101210495099,110874171516,4110115682525797128192438311038,26616099857885025129436624393524844878971909315554641386259846385142733007,2535609509748563508814213519577,86178109658,696979375635865440794415236090391373355227,102284237035,2337513710559841927693408278877,114634299742,309522350427347328759077215,115168024929,101209381218,114632464739,4228957926297193634582754236772,309517775202462680950511973,218039090035794125860393866889063237692005348217941960612315617061821609023846,218039090035794125860173136647537544383685746066541180239764906287279754058116,2535609512109710710468713060742,37783526058004213340565,114095856022,85080409446555293239122726224929233305,85080409416844732296273599627350251930,5709671402691159758836248708085084620428450209,127330230949816529743537227327413738002768206489708251301311096580174143576200080980580863]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 18877076956673057456094011980649494652238111140482444522079809070241874833133420440285165875732441503928586641181883372643176950222389950746711961184427239024488515616932632542354764872968822816332759104478012213656703304832505416858368781153734198344255950688362816700746887239514519751281129485229846999984472068146208871611672838270884177854982325121758571169470821963308981414154662027165712359971733119223809169650724002955646288297810977282423866144206165772363279952959046863973922483707043617372605074847167821408808646700483543565477118473767721352698658000957720240621050870151543587189573221235542626195596026547844276904317174500193468088875374107068712278114508782067155777488633902055893145391167989817951154912193277736464963324237694909017372596460190162886489876787591575092275993992687044373965069057841847009625289918071419628292014074950177794556440755147178776362934063166779308943140105752650692941633251701249923672649488011536574727807697959577435327047155701692774699533691822352412451693847018984134939411839470010214744772081646666373583073007904394877014160340137174109559273087357070893454699815519616037704876142917522883545379256808195387850310578941962040337038173507837937459921013470361363497539514731977481459988838649225980590811130460340525146730538645744703756873128321897464955525490456506273856356194416894174701790885702698530443412276804498086969286256225938156375525008026018946102846573486993366576430434168314973721035286145856577136379589671286292651304050715291323744172852136074089505316019546501857633377381655772659149029800345960890446960250071042387042394609925578235009551906550038389134714129510964876715344961689540667197078022354900201942499580230775717282339386159644582112710405054571352158308057039982654123393353496110113475275247655960161036066439411794867220418232540257561664385828559798462730682222897751458294412818514537093102977372915225313116061163316325709652678657050770072426869249174791008624988990818838677825540993182731082502902878498021967343193094793960058112069670610019100814953377179046221714206027340681168279294229239911452089040013722204035398011160579245154209642173022134218032482922050250781110555224481512197933389320136817157993761401822949227455310319141902008231182678617319273450022129428419670966277022944319582490845787151960180734499919593063482455564601633662661330206011949188103634281120748346728988604483360106832767973223269794673458740119068168699832319804760297999546159903054182540471581987867273972508287420291718715924054644296629965618551159965428341764813731880449190277264399397184354109932289902164257724147470122134001750363309571926411338060498684899711983371839525703353040239794502175170368639428194020269651457559382918341701385432030066530470904735356830260833353697639730801519536733022996287208150043677771944686076396830714701627557157032)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [112486947390,3733781919438559667069225146944,2525698738978848183778019121743,3525797111177821447951516572247,2047223800130499289174286087150808200256094,3249024100616246785079070490570396602549396892659575357734134929824561,169494257635361510844028435956245076786,170161711675713076072135289223885757265,2069153403604909313643881680776333404281682,33588908374265346747397268000873301,3050507925195465184623451052886,152738340438469467284614626496440655161901146315613,20771415992205140432098727211342692,26616005465158384809893634680167342904023645979109726418880102786983402434,3773381491076774974126438882243,1785930145166105063819816536892293159361483,101211872213,3535711512562530955135843834838,2416692303573204730794384956376,127329380876545278463663253444579592963100273479584610939203690239838239104035788792404991]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 33649351286756991952768640916749202097707963508076484280217045315344014159980341696839155442604144787051629522384114879855500806604554297872325652230508030449289293773309664988303611500733098552716671349585227278001823379705719620227392081028789075738643447132802345208187695487296152080175785716776388831094202879104569593424262706188188382020952415727318849541332191128140104388564773923046456330652271026770477205852720351664707897184781345351048618339120853300107337801094795481772714015941546567477881995717676473044133965148786891621793392778305877857337838183090506996308968160033994130818883711648813046038557306975961934605550234000014733305280916046625098853803905084742360581367480669529045932566592518843509145309209776415106732873304879695596914978668348374634840479440075455052221047167963025340289785806663050978768701576574277426773154172611892996803618678527567650267554062011965358877734694429345060955672397583959943000948462016357551997035487034997089270805644503308391709332942846089396704600408701403713355104122342379318740523527495572856510329846266955557095311512345071874735371248928647318497712474079867954782602108584837392005046805440439571350269826997364422723385975836315655772233465316778863081533079424122497645649176002327654117448020491604485877566286788361374903199013480758731267838427910703680522815973758103078552674962636127720345960564650984444293813885974233604455542055860410707807000514356085897395717283912079234478956470124375951595788787312321914449607438171212931844810434289564240807696812904513662048288912025787554403298691051924760356422624765548086332129051306031236932326687342951692839138475572709853858285263239778111919513317933128021048131298131023314487990763473091897300910195224475932999157793124146216621176825674246839503285666936406299951995530803062984410613542826018775164402507840710910612055242999231992608381742901061186478789436028911851847965684234500858609434098952858793572102275907524518467298631155419400876587323285025484492038768417798955005514787932631619840840285240148981271148765970675088181717100222294515976400650480532874324728440995279102676531368575248322060157754785078785177129338576965227353266260573970988016685326199989122960088613608236126205898071493748372964778599585705248584665187459385219904848548975265786971998522123686979070046487381885940642150789983213726770153053690164505269443329578812120196476621625566911021914228965401926739169869550988463981549813606075590681613648223353434628835435133910009938752966939486805605384046059473364304853629090933496760929485049343886295373648587671091571800029293405740318008227872387175803449571571207064684204390093912792832949236761792475746509855199920397741280072438374850728739436625996809434270478867196663627907905029803472131903448555116)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20771693319789193640304440762834032,2535609512109782783455913778338,261155133526665655663467685,113021459783,102284041544,696981373615926288814909220071280999537998,309522350427347328489659727,2047375331797450693488095628601432407678355,111949290900,2047375332365407694500056957029581750148561,396609386889904885826889431453173896073518958689082911287832354284,696978713942792046971073328147257774087661,275167477691614204853775309866681638389,637614075131369545742373153316903651908642598148775421,2297693557042220494635687925970424851635711]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2606170158385338340220150292020304350977009436884748950722430416114172792601000060089563127265751905916746651562762904650037652121461463487571587057879454891375326133588275859135808568996222874738647168260321880482333726265739534232113799790284174268725816488626403547330171743395594682673348829648999889711323888447203451510045236557788875558600657400725796899994997653172255763500980989276384390359253157744325133566880675953721276739971781874087089049252362710461870023025001454230777788840351988687491483261432094285707522688558611001440065685086475584208262927843868278486031857296320145201543517846472314346848517080044691601027301788225015936147565324594805250747215687324424192421280888267901862497752633875055364472632422867756541621357436655089939268866445985929459160326744275727033127502545933819326735550428321470435956921386287246573723998270490755232344557437033631724384192668866650905334920655642354773468841803830064840428374204023722825897616776233588461482734812599689001040584970730594721066819673468311246330266068141475673463689308358228633785828763173220293015318157710228030136899331106120796325947961183393656500723751948332431173303625872458712956150668867441145631381677005870726713248840103866044627227580621917382139627855411841349997311067640909758788835780262793304092299749786612643594352455983904604571174661807002938093430271061238586163296487647538939427106420847103074148491711988119342276416988028125573364712262171489060034741153568630397076601031105576143087806784145993116058015626192010413116211620785839092195847195619476693125641106952077405364532363604154173798891446592009952494280845078506494844785856984994717971930950888502009722065801385803112789912723306328792435833064677590851434009224355022372679774784783409614810693738871926493209587824945319605049296772195382618609246929221337873555974235807528120927273395173716066164570008310533944157122206609516407977030328880858271082547895709960842084920748741785060037439953926534198495814987215387877577995162990803185114344517742984925975140048782409819322911174733531483211903618143194021139620969573900622865779873700217134979266089093996520807133382305354315464967600741856357687551332430864311745360283276344329265674306584879038721611268261614499176892501509592049255152828884409313099161234756428251026872199133441422541320251209244080505498497893813040215354614974183148854148522598235060140691775849385931380673319257926856551330068258033628254689144317436464012168177461539437168610669733615363492155684438539650366903744303126390304605268326764539700563655689782273429600318893188641810489291389953676544517008237180884459220181881326874222598025315063616024352724637615501319314014023318490806272670804829658228283227247673566184451695300603075566477628471137300098306591582020001489513668)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2900663432448319178,4486062474087046859,42788575494229667541858456852424372679615071390164220817579793,30992789678531565876407676505530130,298635670749404501880971027,268413411711560619584593686,25962752079892577412441265538637591,302259202013680962824380184,276497354882991776827737572793960636187,308312096280054001072414494,301051014243997462827769631,2139420336602033732033748541220,36750112053307322605350,295011697808224134318661415,2179001774795568617424694124328,308312834257920928134242090,30506001942105612290022095569297195,3763488853161065929439659826990,301051014243997454774673199,15543196623104456148915644604727365834068586872734206258630038768037900233136708656951,110876401464,82955902777,113022508858,91545837371,309522645737434884141358908,3909566521305734973,3441099793833664318,3909566521306521407,94768897856,309522350517476503427227457,3333000191993847619,4558164037853519684,20528274693979708235415442967011143,86177914696,115169992521,91546623818,111948767052,101211348813,309521021829358088429117262,2900667845796962127,111946932049,20528264756611389824956225522442071,279293744178296237845061465,2505885650621626557101383458651,111947718492,116243079005,3441099793833467743,543216461881184,268413411711560621195206498,305890702523649436389351267,538817878433636,309522645665377284733542245,538809288499046,152736556182827011896477696010168569419336030363495,4053725690921361256,525612734586730,101210300267,4053699314453061484,2139419128709628192471013138287,5397411977226668310044062443835128524141371249,2828601454055202674,278081423725371495029710709,3060342529211794655077980970870,393664624467831,372358007887384040822153081,411048357058066173695500155,4630195248981483388,94767062909,272039746142106232361492357,115170385798,3981650504697388935,3060335275214119078536250466185,116241899402,305885389230775280165592972,309521760131528172884664205,3367337155239348846021986361230,30505942512520507894589773817061263,547622561390480,30505942512520507606339600282034069,4053730104537194390,388074043542374220093333399,2525703575124884535462131933080,36601799413621196595098,295009779743183624014012315,102285090716,3377255188124370147898277371805,85080734143377154207030520983721746335,309521021829358072054554530,116241768355,37340551996459176796069,3477198941342080934,4269795122701574056,308309292032646041167404970,393664624664491,85075865770822368599975559560033869741,85075865770813903167380887598541709231,516230216621349077870452656,696978714916476474264982386933970236350387,4110115690790947402684741459893,268405146561409287078223798,327668424646584,3377255187534002279944459919289,111409930170,309522350427347328490184635,305885979526554850129715132,479174071467806083448149348008509034864576,24989127021736596126433122361941954,2535602258555117275268959969219,3763492480381246631094869958596,3763488851832684163550658043845,2535602259293131199588933607366,2228519375481486008107172143053,301054408372735064688074703,309522350427347330101256144,4486097655238762449,3525793482629349026009961340882,116242685907,113020542932,19797543371422103634332423969349605,20528274693979708235415436524560359,3763492480381246611295070232552,301058836167914263832043497,301051014117890070554484714,229719520333741153487626219,2228553230422868340097043963897,2505891698054791874441326796794,115168157691,30830530399284500405357503316926461,2535602259293131225977212674046,2466273990020489103136084238335]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3240069004980915085418661920172691183701800749377138958417582878509260476337230768738207155882169593279198236142768528946999059693931169231776331060314755341083906751707877896330384106758796148899399261229568692057833879336383585770782513906990877771622575838580167644641465383884179846565906450615456106977340424039021882810952450261381584440069637290749534491796797434673384106214870589182177210175603159717775012814565188186218276360728631138223335815112014015308309684342176736256520730135282360950607497878997723259802540561414616148404080809742222996515003824938174682735764218756473751004146238767531671351269661246595073958863204810253612695047264779274926596502943298350895176013163763885993593966252641736648048208818984946153267378400783531818827301843903097841299931918670416510675863219126737126759920653516221454194222469086721557265947788512394746479584349055967979336024946173161537705149800301280116685498162771647113930811700722930916255851753162598149079979704125582707038192546670621661235476775985369882168996063040626508524738873577442432646005453494740590033488069494583792081044804458532480401547111097603517772237505270566418376864286485433110250808291523567702886698384966018262276691999914875812774368559726791905913315335675473727458078964038623783600036708862323866850250522864709831449944551953737759078597054955243026764000304999315252181948002421935661999118565532831200958319880909266517288391143653707211111444319248565197144957660841177772209615098876650648712840602913429320054397190402452630604568216242003953790956784801299852561578037691304807276455738653024557992795348614592594942901308045709281963925918222606090480334242304017936804610292026782943887245664850579392245838978896892554576269744147386032070080850155191507954518493438081215545939879148797718057895767566584122598305436482328221449498949615652196760033951622770376396180491110077305245962083517889882375918904791014354316482612632146633649994323452352904966016549574461503439419075190963265084091851144824584594320546062257317244668759765200921869543140880737665390652459336759593980022502763368066625657501085351916767510431497706023956776854637073450551688255697823767410667319406792640408549300935082579180670153224128511424761320337710957460962268217148968120019339390280898230478054587078428458589302780960553242963741961607851797738087702859631605446824963608004713508615869004015006219941112688216998825158074886773399231804036470267564731158154679622376132671114575421020825793967179889437646198613663180663380803954002509744639129896098468269694416998733990725898251052585769464074573500276358061374361184176299483712281464637523161405293708300555787571845883563486734899269671862699973180836813299570152194823010756247030176839122952475184129513041861014818627677602131019181008495813998984153523351937779877232660955217161790034875094381796587392524734909282693971713276623527346574962769430429049816589174786518768362712575517140119014872670103346341372284651680397889166658398027980166633854998151630628763148236190589346702495670429252444183874567743673310752328983104355248537318054060821222442592220863795227789766663299263569715436389994816275392448984614233157120393096525486666774606357251284889372394990553011692)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2466273985887697764501454626818,3733733552221550857218802982915,295010370147111160102133764,3050430546416612128104173412359,18256347678913287934654244387069963,1125508632103991030462686182256869025419969172814438416,37783417958417406107666,301054408534926234663264276,2505862676308218940559023153174,2466248598445738116050577989656,4125695326173929499,4017683700299800606,2139420337929748923379275767841,3260977809439727650,658865094681134689894542967947734140198949,455778612383807453159628838,309521760131561166825889832,115708174382,85075865770817532453831128086229950511,25962752096817538833002884093714480,2535573240645719407059767664690,2822658049934151910196073209907,305894982168248144163708980,696959437215928667055878524734971201331253,229723652836803212342009910,2228553230421985696149980946491,696981374102783336584288512231770889920573,76513321022,2505848169197843091267099697216,538817876074561,25070296340731645169339422460747848,4630261234711535689,3405119383649787978,3050435380791725033106872868939,1677039787589145493184710281564888775663701,4486062470865821782,551988664082520,305886717450398385488666716,3405132584231772253,34399838300349620723728113476444257,2436538037502888989450579157090,4630248025539616868,3367340786149004507199608332389,2047364698541441415170712255066095569477734,205376111140952779020607747143664017516,35274390528624593084528,2525669720331436369244125241460,111411503221,272040188053505202720514171,464033369694333,3405119387944755326,32470161110855148249215,305894982708768070848749696,3060342538067312797524101570689,61149356139072222536005628373580259458,253902021312825652406755460,3763492480380868238557358760070,464033369759879,227301668694507496554766472,301058098532389076026007690,252578308395567444243251493329087111308,459410703171492704633397389,305890112173789270858408078,253902021276796855387791503,2178967920740494672309856379024,276877220307995825177272472,1851340786573205404646491160347910930571418,2228553227175755047148752347292,308309292032635029942902941,2505885651211994240328923127971,261159413819881673613484197,16771385549384738427408680128539856009919471785,276872497293144161027924143,1747770664211683744557226639642155259928759,631625224633317973171051116414000811090105,4630248007016652986,3377240671420984715371491238076,4485992089236021437,301058098586432271553437887,165506411458017094789034281427580100802,29517763210385475903683,36749247195020614607046,301050276302176912354681032,4630230441943572704,2525669720921750189614031708386,8609116764865172951459555762766826943852716268,3981527350535790829,268414002115584923433705710,94768242927,5709649634588562268607797672161985380414726388,80757600544266084901756893431337685036722810921212,85080734143377154207030551772196118783,295012731600610368238526721,305894244658814945802494211,3733767402735228284338795323653,241813648884704646470443271,276875892503018377040208137,2069121502376488532259658396730630276260106,189425375231147869802389764286326645008,2900654636356608274,23762162853617411596564,85080409535711158126107503119316820245,105505988886,3723878398533908695342758240535,308313424697861878548537624,309522645521213707139391770,308311653612204229507719468,2535607095586705494855033200942,20690444804067686752259163210916235,309521317409670403855229324,2069142770024421090913625362110526580728205,275160580959274943605189786606227825039,277154422952952317414545497196648341904,78562805465716443806727869478316713512797217923481,225986204245488758729491309095874765214,85080734133502650473727616095751119265,27666474501114692461457323891499433,3169357432705607112966095774123,3369037809536082348,295011108088938316237152686,20528235079903912113953252200718770,309518217924320462598316468,2828601454054285749,170161711527160271948743985524848075192,3909592909584802233,37340479921228655141308,4125765703511384509,85080409446555291025315261403993481663,3050430545678742395942117089730,2525689064472805861817578398149,32470161148255189770695,37783490024808610931145,272041219575793519569084876,25962752079892577412441265538638285,2535607091159018465829089354193,4486128434318418387,30830500685096632955806388292821460,4594096082678391253,2756535063925170646,151276125046607164623953087647121584908412821578214,10385831803406527768505412305592816,75531605725685923809028150306692421993281724638512020432003575,10884026937243248534613395312752691284942168569,19960208737324494452344765805175292,1361289658806168202586626763520154863084031]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 17756319125956439182416496140146841879764840782521338068914886230072228307264844054079502624345596075820675718330717544257299258041001276634258640772517024584860988970219274272672706231116876112012215542856683191540955022889524990407545639415978357616069976480210875555312706420977369903372509525885791303209431483601357627645927866445624895967232767600329939689666705103763372789695362741793626481247164908078182867609525580148057333494330816860544916685239477734287573080306590220353481708435746710626581299671149585504151766060074885418018407426212326237480668592086614060888924305335835776471000494967975158903038379527412299177535770403410524392600965105356614665036152719867333044167463696113973826046187898053826622352864980923704271005325687071335438565515806251981222391907356693422235882475074145637715456946678463776693567703490463679789044851186225652119529276110202236311366376442999693774421884126270989938357763805111065177670156923713387337042680990498769420130490185652980732968440449628204243215125688614237010781244873322861928411785786986476597846216929376683752434653177056711739846501711204520165264860145001317022814178283331042719931978177373950998841427969125428010037772496743756154490552156915736138379345591172694077905531061070843016700968203977111629990633335307259354108096291768004700464156699020578232541244764403788123953478226533691610222358992691504811491379069462336602000603156010767579328379433806137392829456069991123536370142253265744031553485824197566895792019073939604760417496733584868901155970840524049911458747659801878757459956330666649660628125516843848086955777301894519920877672697519133603502834544762796689539303634573824366037231652600389800401816419068340118387993825963489161045352410131691433898986571629123784134590392450190419920709351242572916865790598451529214549861472462552317501178676327006798944132293877575866004346132137855185356831378375660570154615865723371052588575935659884179455636316420086057032614705252302144999472433004835307492756826125697815081470709770422244508654884724445448891844100727563708041293019288411849577805004954939581689646951939053943581354901696834052949356865766892688679445656027932814999619487848660881285311133028002108016769660257386116767820576164893551320430526635332992260914110911794670603809715763490314571569310964985244323630089066378773246464221919683098880820642262217159436103770957932479514624570889398104181348459092528999588505557648975070929478058192484245223320075122239754204633269281648211479316291146177890820631811739738926686837614252265483151944350963103971193344889764542107427972745885815279636983685197761364119528598740006349122076630566075147098677035639994670210070876760407118913333571506264498362502290342173838356619344789236625273900341304019014691341077980205011309155560906318145209629307139291606391175143195955563382768342681646118302875446260400124657754015405173259147164170570771365954784994227058487648021402891033898423362866777424877932324752048353858877270707211063292012519090875297582353894798512784696487307440281520504492599301992466086777360012039465341954146622550259785325428177827199771748278830882669630706635249458311079670663154102612030453177998059722477580917006166830798552424365091005339963628093468044934777563799820970637598957370428829953902298633625433368106397917782361332278887132041422)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [9318321265368873911149021615724841558600435135439221465607,2387020436816935488611519832585,291385068013400438760284682,199393368086580535796344335724540633613,2047223800130499298846135365848633000632847,1039985999959138825356941423632198549807639,1388479008453439567994210386859676434080282,2535573241531163122596215530011,2535609509748473419240485954076,2535609509748473419229479871006,37635573774458804380192,37635663831053085712935,20771713134087215055784415351218730,302259497341747723753038379,2476109802223597352983478247980,37340551996411657495144,3050424500902124420003460686442,301058541002001273374515822,35274444571820121530991,4558128829587923569,37340191303813672116851,3060309892199630209352917983865,3723878398533818651938318459514,3723869934872273547238477406843,696975387951878086046353748768245974442673,763347065630008483194252464131418957350906914885542599,3477198972749030088,15165884363526664913915083203322550568790663912,3367308141019678125708655862505,114096776000,28485213716484782498710,3410823282370988293879920001310666360560855085722263085341846213370789,757354908203175513637917530685531664127959121820132272,14274154006730355654156115582054429737834128309,864220971410359,6204251407998584770893291962781743279447929313526518064066,34076300279830657165962690926617542,416360263961305282798453614574278530480429116842134000051602531309,18733987222525320927270656802742948008827692015,62074112510435178583159488551157645290406962539186499032327157,103777901718062194161987599129788663595610034283516,467374119114126671835605848758247881018728213102805633695159034879]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17658656345906862926917561206605261835056182409024129863924978369767757135080578458035019668742137690377401610037509223115687421099701242603007837786840231565995659570602616324410975680997624675220733708172556579369464924056328333852666032692233035788641191225442416200381093219704255278580361395082670989066307814882388146513063098261101798617457039770373847521169271297266553046335893752769372417397945700018236672530360534727048039058993109586806849312133115664585013718286956918536570027842758736326376523661190735950289023268085663488355818380009206911756898035566095982867071461789202136317853647784330936571852002567501885266894993073853648406209596866808091864602863146310280172483015822160507084229243996749303151509095068935719554884269366579784367338594020422624933446757558707391973438508277775316740223288048895568400523082542045884328837528912901005570231941523296286742855948762900617413343530445942475083621141651653254005390619672503818251087465445348886191075252158163098491911301459777052536078936708434978471884501605446932868251602764544643967754673175755554368871849840226366566598164934023340432752959940784170366002099991288317147777322084060001819226811897769831704166578260646427845106427819422209538848405794633377122846911885650715786365151883298361244806896901745155471138073481699636388163353485638862513970939129384432142461421200642258290898774184590863927902326452679800992694785247347628722710169303638903402946792349819813102563609615000643455581588733510204858382431796450988496130066643682565447976435811850712497854728184380085314409564078207164487468216939328909633560573838343464675572203217704973488551992860011281871168000698101998360185499098621527768005081148273137873657775482927412914832738390784726384742928096373610420838102516260173429311684048635389164168069180973859172006455973552264978217982919047102395746482818628039992425412918837588578646017660085032201938135979927834519798298206359069405214624681942348557264158971770619977859822150209979231278987103450618681737394627433668871220935687230775504116433326102525446077492937144048431673373805650268650713138708002607505829078486993217066436413311890573700870919822346345425004853898609623035757878456306612057265472452327440218913715485753695817643778533327496114734112405968871618996056967233278516278170203535185550542730791076894119479886287642136221671185632750481922914314313331688714762307761916933937115714453446750057446536911645875424620623340829394629725647611472019264931116441631882201530120129803922753763347386659031763687343853010893402651214355618535927837019855871878533838997857071673457742086951947210428616903574088564442407997768682505375024336086569990582561742213548165663353340845985997921412930067751012496572077482891235505147469657702716874482828937377643494274327946214672052874056046900348428877561929029128147312476818067307999615731234131973398578433524054548706822195709)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [472846642586710,225993748123297664182642430146966594649,4269801720039973979,4558164054496519260,20771653705711036570010122649642080,23041728506159402222755218484405345,4486062439458415718,2535602259293131225973182375040,23041728497696921485452814261462145,2476109802223759482598521218373,27941464329175300931896478704150364174026993907041763065419642107657856394,20771653708129330787032541903136141,302259497341730100159817107,27666910216103932542079978219021719,27941464330834065646280614755383397636697541711202012716142229621513528751,500954137036009880975372828121846432441784,11419337388782780924555013006094598384403457471,2535573237251068093545682249153,3410841386134651561838345462285505720365332279763565222354913788995038,125837896960528005065484861884395414951150698345413882768421163259026467666184342427805181,279830078101016024449060881336485160447]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 108100352600124783611508590976145210947720571395592301456854470752075759957218751016816106447468890973411760040462934427695680541465917160054987015513250220179043251175910542395671094163409514148738213614368371754688067039807828355224023962318320389773328352184858294447895231948680413473030292913468479465805464444898834083556296820193005502792388681086524691214106082284187405403615584494358100055457867384685682332198859424551986780952713686421037163857597374091520899460559525548618966964064707376527288372876964263817102576977379250917706001968587240024959360786180722303026289857355046767880923998706637751176408850144291838002744964136952273770765502264604906919632800637499592222023274179919766527289364308367237083886196187213796835474574318657638322477285176850505694636201819275657860105981557908933295379086065665481840375023700462457288700670818668296680519099739297970997046397983752724093703236850063893798478267337069028644589308423938979858188743326441879720393492442422704295581635002404141130294264340631423300643002233224535600451619143341332492062045619146788577377646830687461579580044362055891702772109277258678347884814168100744698156956464751682881269135026118154534192586826701604349687573945220661076798401033126661972511400487588222262152687299569939495385410066567130449480696681262437376359751192023567512066920095590553612605762720413762401890544170354622624229882880985390302765980270910535193951720379524489416833497275370389846466391823279206206509258545407848468199421595898877853279606352265658842371798951787589104892842322022034169192786772086096649575912325832902868535501312060324880079506212203268808463175929213639275738742427870535656303241393347353841835062107469055197454825634977935775886009107057957144351387954855379815130773306070459789847419483995066997456148062563412192395705058028340429396951627906153037000293437782688727489367562904894472760591015455021093510740254522691532437788855818206921649352238010551485404852117176744453660676804194587562635875142772474734367046825932871835770180211390351936321589807094416031238540006806417296565971863815098935871716548224604185633998123138396304829371041706552587172039216117777757789560617518531938123505933411717888887021999171104267084030919076823107474153757997454722047391116960070869404763834664417764859413837355313673898998694783081603192487194682838059643099759549882011389529422451161040372241644091624814880747711129700365146559134829410009224905505949781605359431917804401747382620167290629652295682557757073391304544098759337360207304044239677154827068509481298871548588671700842619282264434868481604696609528864971410455788153127244638591880843911534539832959855458348478946891045604476644655729405216340184184566517398678109199835696919053604921052317029806702922144595491211952587996513295840452297)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2773168248785530329362929952294,22717170354137377332263135310554668,301058983327531287866418798,1393964741804221002479084519859043618006646,696978715322035523773821349377396588553850,115706865275,3050424506805154581182138689148,3152895787706754686,13738620298054461313885115237059477290586089091,691534195341890291867647561496891753113313,302259497341747719458072290,3410823282370031846050737361912998859728384294028050150674801952433988,58441194949686898075461,512428528084808,163513948826715592325604758328233830221,2535609513438380744113234323281,35274372424054317786962,35274372443847674570579,115707782996,696973397598874832533676277728823168509783,4594223630059448153,4269832506096920410,1897366487975846542962225387541532092496847363493538211766327197504514253696149339,27747218134252147844957,265991427100954327112656735,308311653612226236653709152,19797890041791246993900453969012579,10750184348441792251506789389638108271180982130,25962752079892577376412468519675763,4053716909859481460,2079954478262363281442927650677,3723877190198438995841274095478,261155133526670056931207057,2139353838155034741221621409683,3733781919438559667073520117652,221658144964200904477008111280878842997410362310252197173995579711214678321051,2535609513438380717723344643996,2047301568082127774845112225169081013053354,29856974738307892383735692444313515,3477168185889269676,296222099457449857416767409,18256278286563715567167150199842740,19878871016161662098754588254840769,6008056060540857626381962451036139587659187825364817618929,137392082499410254241254505888252918344042547193843,2476177507530002137264765741048,1242241690702397273669555308730862531654741234849425407]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 175527576524332733287801471557451732608607260718137861802794258130987244575827245105705137552480684994133232705833552349982585687712052683844451021109746754805475526468262104390105810720068396513184991618254695780743707608960743455472853261061820305647235201735903069789076080832152569620072251810863154881680097697534812970148123814317330801105521767284357074015370293545370474282258505211453542234144621778188445590853897494304278169903977348448549331394004967977159732020399166257999008061285318824246056089816410025001536955463158661701232215611258936593420733080205215006182267847897226875019821781642711629694693178239618669752353128223314499585046283658835057745485145486476833629247075727356721259414587235022963633987571129357065369991111992450493303000653043233123766615662678339205429515006956577540231176562759349129718848092484779491462071007139121116132113308281725389610082025560710436515805007171492747738952510762765484691181954073945583425119625194396511414742194125991678942198096421800711963823407259485586431232598421834865470184404696520656757212240800463873876838071884698593298763599907654529170576330617978284706805074042655176154699239945190420858164228491378889949361207032466269243546294835899849469015484137148153926277509577391869072934981830737936356293628877384629144389814034126354599936144720655998577273214844000916408129862895227407673208218733633676099958706784833944225940821045847782380103728578060752391235700439154256887850009826002262082074590150161734441922085239003913241027069584836852093054710833040170317676838494836548642788572268362412069090932700510957567882860409089487870684864081131125288554008212148245561534673778712508194921772704266451607427054849465571933986347292065692150075419075261177414337559044114494891605647913452917164016351053527763938219692352539953313367152284871012907942595131988783130315999934593237000399308104894634590651557057481184915619960403029365212391901159954289175129685767017248876633975273448197593239137054610692109782488078866121552128157376407783265005686900010106829501636447422849874644188909595735356400690444929819776807322736675261295968817489751526801435996350232398119019228346596488304098902196227246991187385521101878632036159515065299680022921294138584630222970601796360978804376179824501951349586130715003268584498466340059823641209184162028313585553924742771607213860336374414759986284740255221383706345039027110889015744689675947342297480477547416786964808356293527611489021498834216697774005360475619068849510219468173582215215310435963800851339896682289065686069319030229429451885840114507564889157010712267945413898699205275953482838272650510155586422746881477816782389671008772975546262197743891606035068118484165976447811696337961890301375122617435580598146878353883895277489482286469601028851017017539875389840038718768290826663476709215227779290810126788357322900698483014192200500578485336142919778670756606150344)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3773392363734387113647961417812,696981374102783347463882910898697907349591,5397411969250569980388095128718752897967892670,403193816899512781398361961606915360051288652516838159849843992879,4110191854149645906175587264816,3302963749648237148047448549460487392930007342878899393952399608654232,3050428136091370625695794997664,6646319050536147349901206482422322512933857708,85080409446555289696609179166680164781,2864621454982064558,403193816899315233145047218121267604379820057973637306759875013059,696981374021653717518251031100181190552015,2535609509748563508813944891856,126951659389628234818737558537022482897,4594166460014340562,85080734133502651802055275002784917972,998259539064084507311952105965296032218677341627365921238517982970442558559587772771701238242,1815823523878287345486797444795991929573223032826543216903931400305986915509873151]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 239915927241991311061741650369510267258425211737027720002135608647975682012711826452659772648994339015923624769081136001779438253440327762677715921023040626739947287927810817778524820241887985648816677868580183011215788652208738892837286101585557407258792886789923337312954929286060951265429055411909721346257186892691988918708946690649413491790876831248116610539692590658031751066324298904878924854866913301205538336173275687708212425592556803544881759115888835434227384455198902026026153107308427149824976313377572426659940629822549292829109049961907447436269171218642437868105362835261631693735502207233249434814510384507376437717373329938186124103205022461477367023501299864293994634837135919574243354341962724014042284908744884213389433104453542394525027778412991708434448236541719682961273010715476460474177039139308321942429329399103068216864818724895302335891543362899039120359396830891748431779639840974565024765275265243348674198318654731928189182625521402326298413865571007486690891765184279632684630707195457832181874078016083917463974103896834452927074919544467982489691636245566781434278243543279717401972394419533856207725444998472313170543527461498846743069533835528003479662680362908593042646763504575575656465011147218501958223316955938353106175806056313432318677291350122434380653492197873348270095533699716150599815621847164800178992350660667976113055008624412598981952916237212166015471392470506925144074780400024886552954614616332316863073006372546827610999814045481937794378703388307540233693810095895841680191682584879337890821118077792310053181658462642898372112936048444812151150434063493003828651378303277007240621552742569974023157251505417436671723829266932759926096536177403243174064830493528802294206755898836581805892231891823260695711737851570820359160463288405092983121060232280904705865431758714589895197114839769720758595950352732353533164624109624956971333268513879014932583532324798316122340156753431860608724576816421981611632431746873191816902665588898859434324330619281188765397408936045143906422231378823708360862392056010954770951193100771267801077407786275715577926663158511302758680862177059441094759071154543278417393263480236222371024333682867474820670351090472649443470658486718286566335359380740359655787693888147674458239444450193614865550559758838224315813580919714771957092427319633342977922574395550963326794265657848374281798172141297995860794601476267866951705236726107413132796340736369214401358906986218592082310035395964395111498281487748777608197719798774242012892004349721352856084095124060092929136891739595655220711536782170542895131724588619555650600771365577149356941450247501859634346839557181085254954038758756793657508853372793978686978400021342061971108564367963103349626344660744965740200650861291314752323572518331959891070845)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [49217995226955499399101373927591380632093151378568767734950519,8177742145508107304416513348660267262682300442667015567336524458881933621256143655477793674898057,151279871043618473493724145106590477321612292139664,85080409327713050205361769213288131219,2535609513438380735317409573532,560817236552356,265995560126508718927522546,20690563683795981453724519863495437,295012731618618159744035610,3525801946881099906468214352673,24340010744287881665600222415858466,3437809557915137922705420664468879399508174095082200922496112087149498,2535607095586705459666366147516,5709649635920062280537047598425715604206922686,20771713134086034446171294494174144,19473341764272217500552294321597377,2864625854103825346,278086736225526344729144259,1393966071762393449945506189550689575054276,2535609513881156660471224085448,305891440393341992135470032,3451289531248860724388861755418162449875889587528822482638697509989354,51227354388219535326697384507059351822277684572062796250786815]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 100535070218203072121942991436931486079405138144060820249673024742534244202638963730787674239611463191929903397287227371102279887463488140042347427732869087113663896073579815798846090515952975939530027801312291828144537507543088966735513516799622720675102907306253209416315392254660095700054263421336970714436252223061847211153001233640543759052979915316189649940833181355207688455881579279623225860671920101960449398037994799664591933488802756883586840712986231177399956065837817903384481881584904581354515704201358146029167542357376365716441989430348418406206650280583267906802261178490925020331956126907680139900169797583858491016922676247580754402756868829557716077417252120839165306421506074115768612206386200872861235963707540067134623226029637812856972070866060933588019382212918663493033431748130856230863940866638412856510901080561673768430517528150695973026966038593831647485290744535212194597645595738222411927693638861530138748623675133537361699253572711357187256361292999360080826575761442505459565707813683849042592935456895991923595136262916700475951886142834971864057518654603761231674470986074091158489767454731398293456574910308086112691509187876495737127190594760755939889615830055213110011630832126980516863105441263841394820787372168398956702778139443996358942068301065046564334183531972025141787109756365604351549720673996912513396897465989283529259098547243025023027034882164825349161713426415007658015905163884124812598575121693665161509931413085231122133608488183964314025116115455755801486929351450397422809768125862853847647963155700322769374243076421150370830312622571410610420332508082663253520064822097870764549066241277272058954450488347228393555198791833332031386216147931408898352860801759264564968597330210823039383502390607595676828083176579406413580369170947432854552531221946756747662534581293578364538907833745171385526447698651764851079800854641213189436166048008675606263839358248793617220154406093898331295566478163063801918952516064047203820218553519396004897027466003216109069793611799719158694290459725732417719250881925617726040594704242845192019990126264059102349615319892189463122234165285977944379950311773301259291515921051722390086754983990112152004931508424140739458001510087003445205756306145508706985519180830221526199275518990831233876446094605928842697631205569879372176314207342232519819878222079310133800217343132660258994358490428137327475923527332462290919344873157702463807032144613140049803395483375913698834244998186596217611098928421773193288477921877391536719446386941500880128010825896816051126996272755973663937487375911089581859877951197719344977026357009555473879292224693103864210239892404213157294376801688071428371778890764675103347808266665164828836718617103221450771405553704827580112198070019159936358718826889209403697039914591427402641733117166393453459699641283119907151385793272588)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [309520579431803472500272370,37635916076618324094198,37635916048028336598265,3260969004756774139,295005056854177621121871107,37635663806857926159648,37635807867068273143073,20771713134083672740419935598292369,1393966071762383533127007692584784856624533,419654487050187734705251545955673754753444469933807982764009598415,36011359356102146698712,2228553225847157128276899802585,127330230972053134337073834901008391852070552926328522682452588388653863226123074645667317,2228553225847193157073919127031,308309292032635029942906360,696981372398823212748270097951926583340543]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3223596603156923018164435745000072070805763150215511685054608733579349514777464801416237634442820587020285345776903417057080394236588305502318119868005560967226909094216816475023292410525583085158909856551766825790677540317878782278772381107427085578227605586117286906778409826777354966227549831464484578578889108205392610868330517304539981133985055025114830727060126474837846437471992808234120164505709237395536239657427550367645849051451408391612709263234879314558802096804390505312972094221559636429662339576185234258472129719910640180854175888864965658534789499424529533838170230340791408940249862767419001956336780593989768648843633526776567821923084253638360796355141067170761816096624702021698115878883911064416239085980059889175916355950752827408648887522254788229438714417975103152737381104447889549053420199195357293397119642810670649424515238030527068960918307585130533082979896970937095284928765152707985775999443046352060293717304421261477217666325718151392351835998005818777711676439577558254706321132338785131999316846956435703138588582181595603690070559841710748189216442362665230858585257533952825007102793226395318428018205944647361825417757161808784900879474641566887235597161233378717769314626590636921099012548452683034472106685061863070844228288286553982817061576246009915801594907425143264467585433661323492566864552200940883669498487941239752175211393221013508182971510812212990766358927051156542397749442379374962313371083894177363260973374421288874644466650839079079154471263077439641357538705334634125365143370932647772733299288777830951645156032610554079446274921193823498518242031586152098450398769926086915814436488580558790989182402875900488305737373825239130093574260783369515723236139658096464063860547178351920945412744442764778004844433629695610618599168881612930254929272972782664826819730212708151516078926797669937391095283931921762429990261732699315018493037078272026180386857250971360279275734919381977944120227315201840154430720613691382141848123965138962940708655763234857111387858579056543870770375168388219862182799351706772817409567888448390453874255111208855544776190206078156918435987865652096064388293948176053465966903986187764089353278434415671645443622891987108378402301920138428090514992585298681685521063276179893759986757510669252589281671506463235525457746557215937796611029284635740945212919781853942059593543002848522494296641497034678033048914516333684138041102727871097331589927247426239400566442202762442361244552452277181967780862552193339556384450952836820678166621665813577769551426113266177610723820733327445437071700131608932749307711580203690965449253288520278968323851378098928052325062606680356814235827898398356803386040740034726142791758065915748399024110920580339175092086255690705760498028054535253831871661702661545725)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8073768195720804406244718581195259221109157378,3763492480381300654496773189172,225985878875227513291427751199857487413,2864625854102318660,4594166460014341701,16771837385879624552580341709830894660703006292,1529994602086104729265390968916284338384474,26947451087342188430002908009248506342413009348126092869250544129678651050,1128513115656149547521669260328633063972963357056577237,1043089252123059276492290800751360023815223469122837888905621488866616885817835413801028169434,275160580959274943604685319674408873714,127330230831241805235359220224933251526886345856437824850063569107949344125904570353331971,231612340889211071657205602199731831240418333574321568391511357723038420447068,4053593748449210234,308313129117545159704915835,20771713103860527412232169717477247,20771713129248412454085742837116801,127330230972053134889590995049576727476482688368538866850610096525407923157905284068945843,1039011698907735435813258538724694003967605092829064460179850310386125076733526034888863657925,2525686645587860659281306333128,2525686645587860679074663116745,8544987143942413718117219994891758426525399286552694633319586829445106817028869617854321552142296,315254382300215982195379662914257525777938796792651467439362005985524150264361981973758509877562577685108017625968618,4697656368269905458480811653324750180199732874691706421669200731882827819499089065937358420915632285921357820,20690543876752105810274803052326911]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8399654133732873585377054922708457972334939531453795524011918960808372559718619887814946831523868452086125513884362286709858328358806411171999502317713077553092681223503749219928876120455985516372382202355120597903899492333300339322023681812437597249717121548711729378372805743838630471528119867743800589433604023516759128562762589111288582843938533651195147854879295566745231787552092352925236856461196433996843017006989069608920302774482745295320655897742172754667316710090344288437005303114947271921087839394423488648101898281221726295860750306076227163855278067285921491391027845240232730248629266619540574292316869301978701957491845658269931926263009263235995128781360092357875146794520949186603557575294867513352264502785646566606383267107520342896226301652988925132930959005252943001981817066530817370093457441385391999297251855231270178913564179898506856981824017125421439291291502860947878027128871665562746111992579815089338360944263173733374779767864779764840803494382718502976626438711634800856127752355292856685086717162127656947682251462598378752737233272843158722759051090901259637620073407453108764566962058938468560721506020734489276344108755310057613834365781402013431024963072785298730479114740203623978380791822646871065834318290026462407075621554108120854565459942133102289801971380437133007253132954861149111436735069864761793361331421174095214457591198938458262501045146998677028997681788192689186299162054705689674422750208609560267965723921610412505193429911602837599806891033071206304825536264398159029474416828098613973449234593423667161538529855343436344677232356461658626212210688831370071554993998699353527172827992396606488541032984021052633212939494842457159039610384369667866594555832508288157066841777180144838077949748417193772690449563093058398977757796732011991761538727655238838443502286917743106821818761928978003007852136751750424932742528885507492055226293529167768344425999900994925411547557432298178895175179576746178352939479858934097410547538254999695727407825672674661404708383810196463125594448505522000882082370920203450634378627535807735145768635255544352746077787422250840347455746288766157646683504470562973370405648333125134584326715199730035668961100507631409329800549573107005057972099084728966795213368820529171031766985923968500883977691752559879242859672004315821457854703009954232223013136561193224096436248921931355121743448747756636098591237629894807064817013882956114481092273660717697874495808169221045826539162988884556813351333157545281627673087040676020886061998660379116709293395968409071208204206736674271526478320690710184564089986905749820592668326498941470773806471255895497222917179506640501702835642046914853937242799255014144780126187474189762159976251754975221673757335475290465863155499479835670095010087315724686249687860913136207869)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [170161873994446093104884662605880504376,35569538438201992589463,37635880019229707382955,5709671415985387214280922161650049456648630445,3333000207026237615,295011697790203145453449395,20771713126829232270789476226216120,3763492480381300689676313407673,127330230831241801701314606424174444014362588510072069910343718247411806401730637260271809,4594197233455870146,20771713134087657903736380098130116,3763624253738522689202814824664,58441194852920746946777,162181069709958823165982806009686143194,231612340889211071657205335807809087017232160963173920330124966203921226936540,11419370059213399892184681947863272733923815657,295011108016880720856887534,295010370147117771401081084,2535609512847940792173610348799,250569863037253999955964889059222499590,3773381483992360453135567302978,231612340889211071657205590227110418225661627649735418779720860701639028388271,4594166460014342584,170161873717110042143558576968635265469,3405132584229155272,231612340889211071657205611179197891001485863017761180600354230489087964492275,560817236554228,1125515574058346063087565289968479732386462349697757692,3333061792829813245,87700759221214514523447908997745358100937764286975]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 595036307369052655971511945413558741203567704015598759720460150265924779301185347093237204945535449040999664215511834274845966705333240297796199509564784504489016399079693325264590429275450327398061584122280589949316888814707192954039085695266316388630461560238351357747815950972400215263069383191273603193515817155413528347209581789795615749944682078703432046000948703988621857399061532618771903755299840038057782927041585185693235318547059165033164504411247926444562200512282807585109146871190144647710096842328581204287211782225052675232144559143196046342397726524930717607386864069000157943514781566448088728384754553375730987757896184327012993406820675690960357156728889449134367649088976878636694937527477834785768964259358076311218146969594296847955692902654989699453551764358624195799286465218839177831107194560406240783839599986784810512947805858748845343026505966668652209320822494514203090537802520642376127938134379843879646491548742293047261416181497549372989591551329008192173539067319689142029376301148267450100933945780349202489500100019204858821745837022016968520367462976614954342636389218689801935358049693949612397594528000213320349641420970358238161135982676749206115615218306372458525624020115547676008561771254016052031584588033254366344696182134181136439169334254800834493704264028311689208222570135804144198131814410748709894445190679073230273926088931309562509652141910523057585103540699833654387217848914714983845370482705509968485982858893350747855666516215127381393100590357967030301718956451613200534288323544970118425577962745097755309670416953165166604696961725528231670952812894199822718353046445070899936816675031601311588988547517360464194816977270015980200746867203235891493205747635368516251506374606967278888469365749916518412153162632614702477532269848959221633221453610383100501706215402140634762575269982297960770947571738615195106039454733839605051024448651032891678371609036272003758594726528837399360347078957360023461265838942204759356517011279176857007820639735069865609387054609185677268705955568226089555338922141090260814140319503986469363737036548797419277241077806435570153962155423348410601198055599422885529418787451522813120822495792770307728459472919494861106014123533526718328232421645194555105282810701503643626499299144266055774438137852140785025528497691598526017316877675099748038716471777997297629715332591822764327049877002556954713695600139490309608750923422681744431697246184312861668301552413743296997146380078808650739847935497116514666468492291362440972122499216333718536134038746061191765988957754346564232804549557366029274233254750750917932706884440937079850752647877141607158846093473965897646977082037981043854114757774250722206853282477896272497777622023124535814523350831290196909874696786321036353312257221949210387513521591548954960916796590335566196170926332407199347374531116438931884051603474456773753189542841478814651053945624465837)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [28272990831202523395654948218726695192532816788907131770216842432448967278,1372178029283474065472492098779676416717441,37635699906023689302659,225978171401102459143261777304692011769,28272990799936128412741029652335183826042722348677153911348187620054283163,9024291647878874309072431758539341037675227607172770182084,2254131430197807832945648136591569952879558,15543241086360330572284440852189915460054631506270122081473753282992015453222391133170,28883300214535773545686455465161717,1137490388571315917745805659114979001291262270352569336,2254115479218380338013271559651699272365049,1694941262541308960070084885328760251451779287007781011343775699900849854604944603668547777535]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 18837249344431463093550047196179002976087729103621363827684931552906202033255515314837326500003188518008284727512071916789002715330655991708051223605396460648127344073385240881107284253488451168843183882687521351883343626755037988606503903102145758270028273411303413165245901232403931840880671338390527251332950836928725469868944344518524956128066576647008633198166039319332925297058187439268456770416265461156160346673202233880456680135408099751444134032365848921491817707080064799858429597072828845888896121854970673381823093037031682648683369098741504759584190911710985030327535332525001872449887457458778213604351254554651057362154484279577841863571226772804087657217294419485887693126029694913380777234852514170413303362739098426744242724032623699683299846847423056915550847951074462694248399971808780373739441082118824819280347152285047951591098507859832422204885645930732212496292898339776143108966075619271852782534879791259957246872390649507544031762634351643905348843454620496874066192355658622028287594469989792718253334182911055374233371063720013380618752503679122737886006072173516662274099720176925400733941435982739944525514399054191866297533477928273514856037494696292922003850671064930501866005065866014039644609568915288038606654163354056909678043845449782780689231531308648094528357624681409228479672308816148513535414242088783007910396875448348766258767314284301732057385570319809825106794535403810630460640487494415280032078133287911643219034680180476915925136150187050796487271964812903966995499717851916468253253481924989627644105076877938590787105865889393772391079487253210875735485327704736466051007354769875865705322574345744351579409935830041002305961320251148405231781495849862908821777806954639062353254515250757836360275796441028316827876294513524548406173232554420154378040726336588302802950804586178308470448714456363996701318039917283723046137203353832822482617686190589132201511287118651649394536463911323612237639588355866598500449234563212851988621915717908925621093696631655869486276223024491127295515929846604541251169099940026648996628017450245725287132708394396649687963710395434509889937149582524467856740938926498918090036921733551691871643898448296024961395015584190799142264067652390495361278387492974026280583245358469348526439877951312057989718911091760344227634307353817100567494073182640859151720299164652479379638954072750970487837629217563958570246288372904610941504300513697500544955519128321164832594121869186874244882979706337140676750838659788024229717025559588861419083703127663299206365641095760169923944091849988097072857887674404462482788641997397822440232370306127791786819710506758427685107920959779490341376011515857210555496618503820886464961054260762203895531561028980264577111572245874906681639386700403908983445279624)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [309521760077484973330576504,3451292822257828175352004052203457239266812279534232526762260406875312,4594166460014343345,1686777699490596218019880570128613779511604450875510189825561295986447163693853419230516622521,294999742732520198994539709,370281917947681115598485460438061144868359591611325364346403566783,8010868158327514378946419563606723861356231228139620666401004137322830967592760071615880108324058,1904751848412546163839103459686120524939449753672225254090409259567151681242281192,1889936794363941818134005153762787355969072101669739021222784692174285432365921566,5517630535910651772382718169798828264805970269570559685924,6179752432896559844318704536020516196049934271040675427627,295012141214655439283828012,2416739460829880724130621469998,295012731618552189046371641,2416677796463207175065404618046,252568654493521373645191966818897376583,26713858069393739003210,696981374021653712680776631060791145674067,275163582785617728869485053829187286464,85080734133499021925309272540271490498,733369835175393595213028307838406913532492333581219278,1245242153965332674773539573561097709093396798748276188,2179001774795802811204803114463,575684125500944011670683560480430647050836521078632486109318245503796824807477545567103704817983895516671]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5389597867931141610408644534339856911543412147398624849301994449444902314574483334523213990782366458794604978950304801684064762736975713544593715149895489834162018005784389024069517585335816896849336942386317181751038512193491895005805389440165795767409172832357558845946330210673861121337101494579526160292966415868570991117414497095478377449149785661096955521599423812859233040138203876087031905955823545037495304673367216126947533746962475603675860146978207261702273142630905322285391758117251225874333054046376804313893660698894512076485228161212669132938773891719505699131595279842117968723807526796088081498970208605195714318384749674485344812623241480100675091923677434173719523235260089359691629375344489429887213279436771225186084777556914766779093989657209657508887460439223500451389298287642764030316530107921966013221125695079425619833457819321513364950653774060763913604470698700191674620538739575105017259285058212453496877014859050544411108885776704586260644536047231314077250606265028923634022150491493077514032689243249450122750020545174592760219064118901479962623873660582747269528928461219934454418318981347671390523424893941942695012979246257205776417398184837704999146911948502092139321462143441595832551191010777934705015053235669594610765043293041009080003309893662750927521739115886005415921487924520173841393494761898697593848894479345130479005841311446418262267199729386250684260237855817343238632938058382099833902034326481806082895868497621633777883982820312389981365723124971388408926719816091493911820059362840370762138725012962269373252758545108072862939294256430187319705027978846832749142111032477767546702650084509571242295385900829812261309204302486875221033668045808826844920572805165689684586143780254276689577777579115990197472056578138085337087002061882517562147048718960220896514901809686578951990879534128879388039182347168676307678062539473347996676838290513563393404491849553770320746242874127667673439432707394826934441389493286127857934190190118571848778398561387465524367541920146132835434427185192251884588363083719270631714272409588157276639800239885699231689873755095409215806099775411817332690373393772451017318792723128617883576418828792103706404924676492240489209381237979746174768120186913897978997575568295741649381830448183740160095787849635289794357745737636015473475564259805341902982434766513932677898629826662852496831656296272794665661596231926600623780681707509121322486243535976558704839692364426301090866814852746561103843892812227473157953613603444308270801180827767644791080329282563265448977534160688555654850393905831418508085456310370195183854373898158956753657632435360288720086411315656866355268233606348017785820766229506792403968400816536554899749436697902263581855582395995235451991293670815429918166744270143418906518256724811503343735837873719057092188199527843390940000837750554)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2047282292328552606456526789704356078859856,1694929325205031355774613277988947465726139189949511690763070236056406621978092396505686029918,308309292032646025866491488,21842746550680366233189,16950417572040057576789806998971249504626456175,252571899154132694743625041960933308027,3621195402294605436,33797804233620110849661,80757600544274061323891967377606375058472657893021,327668424521571,2684411477176924005,261151591571659518334744422,265991279761195515935078255,265991279527001735822718832,230705837755278531844204666465832082864084315232261567424284641826420159559603,29856974738309073029393002677155765,538787542874039,4679270297392220920740266408660976059579859502064006477482121956718301736977976691678412679211537864637691859,28162158444373109542146321476925761727341992869568866963842925061141051354,169495880515330683609313323178800855003,45199080586466934569351257945942195486904394697040697443792886,7552775621923988969995248927992259585272303039608192022527]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 7432032940009016981415222808881022823290055317369319583302694005064694313943814023629592117397738402900244223174686370467151022888556568968588467658100731148561499032045568883474945196901303138662660441677822848195529275885656857504571447717259966447196759460459464522553497929731867496755008661138649136621820907168079036309933209560653539473763115287727273952727899129213099800994750234923528037457582267409852616588644980093350606550277463332363333444273862529658795272844838169095491922938377069507296763427566550897921300793411029612969699348929269894391367594335003212692836585337791549179840974169494106258100687865221662972113685050253160854873078394911322257316853845983095587880955508643515616089286971048510642458797995451841223400130866774307105880506445785009655258066454483662409896820317766024949502656650341588205457347866302994899187925700252406173300243106234839274093523030894825624857063235486262321535552856374056355472668928554422131558653277128531213034976886602207446777987472001784825382955731269041329004209089196338136361250119817148506031639064871506064410425255534598243377516351594456771992075208291727059556261064432607882999042846735190242179500552678511121238910999211656097118850890001226560955518709965579988548104591902376802005788755495534108558520609419706961917852276644117903687515203054904088586595056211872564875106516557554872248469532148515162771044644860090520169655290390099560170610768188284625418093690800901795337835860680143685785798159229918794286755278651340898329093326181640617444933227944826274384362507079649357918525348509167207253015591676701072904368836009057223368729011555584965512188804704338210608403910214492452284002571622371623330165323713259631959560064525626980471484621190270080381532834563345164054623398575554167925786014386104791074487223205776086735507469646736635250385810182543085851669736307558154846308226120342138006498754661254316328252399270467849551482952473299497137838228428777115116596482714281552982801411095938064188780683138842130000879306756546184629380010921573237245650620888872893902680246289997111833542280688964895549481388294176216599205394480649774868005729921353609817860629786871587095488664921190207841865390006970641547677538721634166227397164433185634984479186258539752049940688532997945033197830897750702459579375314111441708715556185528582549161605410566607508207809532914131755584833640164054453567255879508454246710844926558636221525544099865107121155393382552280590907178464112641070497817075278251219390021285028081448072941453300995954344634073867720699711374607133935641943488616594100043870688232129410742114633986128093968194521409976132548348371057272037030441098643892714111782030552915477408760389886617468146170258087332021905821705924106204664352206606574617385113821074047512)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [36602664210315654477996,3050424501049752422387882277061,299847991454552811915327686,265987294813891301225674951,2069037098021378679838680594260784024795344,85080734133488141592932745272254675228,297428516934256610372696423,28162333698840808611446406432226049629976378732619864692457835555425761674,754366503934771983299778256052975545143540426641160621,4120019202840044132796371843502,316485695103997243966407461926505494604714631503082383561284094450384483964694019243113563034920478144985866434656767]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2947585153885176031193632932387972742645169565666776234286613738107341362727361644576261032265837256591811152489799787974578989836300320681345973540544814411487974555954280068135688590817729894635432121918477461571876201281209927397285977103876128409962180232198728551827259325680632238597235489411289651010075135202243011979817321748746089083636128951607818404366011365429946184658683662672812062010875557586711533870659411138140420638732262958264284960774667055670530860330459180955531218874128028565391315969632589292681866022705774889453980065728108160149811010802549564557734591171077285953957276235480297474380296509296965045865924873390079372961940579544188898449521771435526832938105360399437391702315776384614992906688322966116551503605760028411419007018129218351489645361496672839653135181690223621551532011158159028073908054830099127441967684264154512660233401304321907477249035820312662150682794753326840813084242675159010382620622002843736042908762074864816288814726106728726255335056695559481347020170228170263733546612532315826885881907138573880043609469372967442217352323662529349074765303136951087705561145718874034743943801734510146150456693308427665174031562835999678985985424826604290761294623213689823575667794734914524651443145952386666614214992298604489517081303169304146114552430377462942528902212739049428847158263453919141674786111698147508575151358688234016590441829479417733039973508589329124529146485306647000763394988319532512796104724276736120742048822929440284281631069843282327471662832472737189754753637518924477503340865206570536331899408985766379359454744468248674236126259560176053634847581293878303603985045962086047677296829494356216654938613489800757484580520613638796378273334971519766086709980525920164156432149080509425585073207277558534803310772855225288721826800498417158751720900189859253932896669426027777601120688976984605766313742172984828017001694400492612678309753752722268278559349491971402067956938261421609308220163024578330463319302652970444320519927673645836306593019167310658521126658868726947014554114018400338734964452929390052538162389993983801172844767349442359920205273588773092211656956410817793868218245783190117869766973587506794667824309841056737969836465843885174762577937196520007952438790164284550617520294403270545865159222579645236571094198298883587007442813821008471694060535305343178555579299328051208699307808572944323550239649644079279310286040474111710617370712199821668082699472807693394159268825491777056928081520330076664497715638531038546831909796557492967771011994307788005006545042690302155168234377743423033931577235096613796716026721395341277016988165487382044602413649509701431406164415775911636042949634468882971276614578716520931639499796896078989391565284894886819137602963247867376664910107936)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [34831632655246777530910,3405101791461587487,13738544065498457930364320006780606677332408868,25962752079892577376412468519680549,332092512811566,272040188702045547884985080,85080409327713050205361769213288299257,3437763481979139150857183764025450836580041892279142260826103011752834,295011698258590702987819907,4594096082678397830,2416724952245188607386301283218,3437763481979654069358914702681859241181164396164838157171156702083999,33208084960996975360929,35569466310229545761698,249912469606897048914801152938366221219,3909313615108520869,19797870205722820133627166364711847,464029343234984,464016995138473,36011575443127452580780,295006827147071980487457710,3909313615108520881,3909335605877947316,3909313611885722551,295010368921859365391842234,3909388382436473789,3909388382434507712,3909388385120893891,481642735680452,3909335605878340551,4017487970317319113,4017421996933462988,2720464469087763407,543190959209425,3909313615106948051,3909335605876374486,3549128999011892184,3693384937729833945,3549129003306859483,30108635455094245342173,30108635386924524420064,3549129003307252706,276497354041113964032301798585996819428,3693384928871463910,327677014588392,26717674654430278853496075394380181730049746346643183494118379,538792912632813,538787543923695,464029343169520,538793987554289,4197618765568031732,4197618765567114231,3332927621004278776,3333035391398329338,3909388381899209723,3909388382436080637,3909388378676411391]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 8499361431344432895185689737668450936153900659179639233901220083533401047922610045216709166961294193523220876101527671451264568164316803278247909929788993331180272202153612648810210823209332395684894189044207012588045271031947431335243171588779975108484351319324088106281341686254048318595792466342345123323413409950789048215124845481742773589636296161651119818385166005382151856132429985785526466684816613588736759753970127015329066052684218564124233562196408153979900039378017190739768656242467691089793443255938926711182573361612356915358099633687044483502028664086350682479934511232318407366591198010285768814279027695924296870241258436483852226829786460989035026387817922008717533512886199106336892101215352952113231148329616939514329564408819821725257450794039559541527028928046712174815037516994963825329233769518721854833473692363366005285867014295958931780283770589016244559218638485880017924130771128219714749874542711933222070544796749724440812523902153110292573864655817419852224719282355987477090108056791874636308606941819422276528467021392845743982939912380582030222615932331782772827882003943503604813598027793581271226460579633178772363151696707205329623000150755018816363707451092798377666224003796703112155764712132980778840518868310367818313116496586625740792136432137244290426527745241367539085987216378370608765882859840030962129308659720231502708780765284651481827342844956730224863867469637750783881863264782888166024821111110772766611260756695866283800869491668569940204832660639209832977441634568557618476518919758096784635434790199413697320922298232503471360260560419040339902580587976638419612610708587179622047805742625769902190937690493621602222842251547637183509478383439216948069259150131828687194986450096775557748724801630051651267222772661446645922357661418408016485872511755950032572543077379755685487922567087758960952040719201591371774538959322813966072940626882050720714321954095765404135735617920540562341612589560656015152217795693357737804226663561740127264556572766885082836272503066208577226811681825967529415051126715156086004922509153058145395923793473366697031775782317725606869262399687105888137764598449413781681767631475697984291118641773059122722539758123790044037567345824465693175074729166202733149420654730489739201429013440849222659902717090290777839698462586264995153333411296880037247981074524185801455022324644763527429970428873124450420783383392269792552611005590626357007989529940172329743695759653784813047262918670025960543606590310732262847850051597706744818419644213474918270963673288811073728736829807976446713790933796458062049482554221585960319202879588035139050748690577340778225196075471176648282163290699485265408207949587507379485892815441745097409716153275401206181162817041822299187711268612612703016210957462743630522931160158751750998207167671782550063442378815002365204582556574338063494455173191654034539954950357808768196891348841362078449437706738464582692861134254284216018044231077056828609658884001307165997892371628)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [295010370038993982719671296,295010370147111172987042817,309521317409705596817259522,538793986898948,3549056431244459015,4269685152475921418,538792913157132,4269863279803907086,4269929250501573648,4269685155698981907,4197601170159844374,19797929617176841428231210399317017,4197618762345888796,253900693057180352771144733,3404994012745972768,3404994012746497059,551988125056037,309521021829358071515528230,393660598139943,2792522055609629737,2792522055609695276,3404848873453009966,3404862071351163953,3404848875600493620,3404994012746759222,393665700838455,3296967002833239097,2720464469087960123,2720363298985622590,280499716879306876570188866,297428516934245598341315651,3188794843964259397,1822441184408178196353467169864,3404994014356585547,4629973125887441998,3404994014357371985,4629964329794419796,4629973128034925654,2900529283439934553,2900529283440000092,4630107279459368029,2900458905568951392,2900458905031949411,3332927624225504357,3332804475701967974,3404862067592543336,3404862069740026987,3333066162691521645,2416674169685748197033971170416,3333066177724300402,3333066162690604148,3332927624226421879,1785908872893099743615150193175081664429177,3441027209422126202,4629977526081436797,3404862071350639744,3404994014357568643,3404862071351426182,2900529274313129097,2900384138241260684,2900458905568820366,2900529274312998033,2900659049165962386,4017487970315484309,2792522048093437080,3441091004450421913,4017551756753845402,2720464454055378077,3296967015181270175,2792359320372526242,1862040760768021310176846822566,3441027207811513511,3440890868369669290,4629977527156751533,4629977527157013679,4629977526083009714,4629977527155178677,4629977527156227256,4629977523933953210,4629977523935001788,4017487967631129790,543192569822399,543192570936512,551988661927106,543220756856003,3441027209423043782,222465965343991384744148167,261155133346521670568656072,261155133526670053709987017,295005647204031185825709258,295005647204097173703245003,27747218096864454393036,295005056800169633320156365,37783111678449780800718,309521317409705588227325135,229723652944902799149251792,20771604159083880686265386021043411,309517479982482315373722836,309521907705524752689806549,309521907705524744099871958,309517775202462693835422935,309517775202445088764476632,309517775130387494726548697,37783219778036588035290,309521907741557939702283483,309521907741557948292218076,309513052187373504032685277,309513052259448690256657630,309513052259448694551624927,309513052259431098070613216,309512757039468324679859425,3404994008987876580,4269898481625087205,4630186451814726886,3404994011135360232,3404994011135884522,3405128185109560555,3405128180814593260,3404835679313476847,3404848875601018097,265987294922175630145371378,265991427100947726281358579,265991427100947728428842228,268409573888082164520533237,268409573888073368427511030,34831632582670418066679,19797929663126354065530604550765817,267204780931709796950392060,267204780931648221076176127,30108635455098540309761,552017923554562,552013628587267,552013628652804,4630252431102328069,4522135253719858438,552017923620103,285334240503034159461448968,4269929250501967113,4269929247278513419,4269929250499738893,4269929247280348431,516831403195664,4305958048057802002,4233759698275679507,4269929244057287957,295012584026615990945004822,4269658764196855065,4630221644776750362,4269863279804300572,4269685155697147166,4269863279802072352,4269863276580846882,4269911669321383203,286545526587043738820197671,4269924866682535208,4269788517574786345,4269775323435253034,286549955228785302861954349,286549955228758911361662256,4305962459794521393,24794892168196845518132,24794892297939217595702,24794892297952102497592,24795396701117885103418,24795396701105000201532,223678138114639618760293695,223678138114762767283830082,223678138114762767284747589,280502669871779273676963142,309520136601859309996358983,280502669871783671723474248,2540322671742041417,3693261792425688394,3693261768534932812,30107626648762680130894,3981522957050461519,3981509762910928208,30107626648766975098194,223678138114762764062604629,268413411711666180753931606,297427631382417280946879831,297428516934219210062249304,297428516826132819005357401,481642737188186,3981663689977642332,3981663682459221342,3981663689977249120,3981663679237995874,3981663689975414116,3945494130235161958,3945494157615578472,481642735615337,3945494137751354731,4017692487531314541,4017692479480085871,4017692479478250865,4017692487533149555,268409573888082166668017012,268409573779986977370619253,302259497161586142177213814,285334240503047360043433335,285332469507516692287602040,227304030166014491901705593,281713661005971689616751996,281713661005989285024021887,4143764709392563584,4215875087505735041,34386910944130993798533,288967807336567047101922695,214005550966207424288570762,214005550966207418919861645,33945342142012089974159,3134881389465746833,288967807336567059718847890,4215751927169662355,309520136673969689182354836,309520136673916904034286997,302267762383909433500450198,3711348761386597783,2416686261009979831313793170841,86238320838236439354591455693865199818165680749981,23761586234516103380382,267204780931709796948557217,228496573277049315358850470,228505427714204695943626155,19797870205722967851824703669190061,538793986375086,3981454772028718512,3981632903649836466,4629973128036498869,3981454775249943990,3981454775251779001,538793985326522,262354761052221473750302143,538792911584705,538783247908290,4414040056906137027,4413934498418933188,327677015375302,327677014457800,327661982072266,252565408783059526209089332650563091915,340888605834700,3981659298641624525,464033908145614,3981632903651671504,267204779508510738827099604,3981632892912418262,3981659301863243223,4630186459330002392,3981632903652064730,3981632896133643740,4017696910007614941,4017696894975229406,3981632896135478752,3981659311526526433,3909309213839212004,3909335605878341094,3909584115639270887,3909335605341076970,3909388385120828909,3909388385120435696,3909388381897637363,464035518758388,3909388382436474358,3981659314748145143,4629946733313408506,4629973121592475132,4629977519638986239]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 284472509111052561108680599744172863101314193902395773468661282059535811626414156058008283112402610849809540829648290270523337846504860892429175956799891140311775951911785256509485103165426794113839203175017686767252726251341925978384651851546458179458797938830746316794726287347873405835411310610780715708206530162388575350479498877349078178674208189995159055774902306330504713309979345517789628533788511510801041591167861663718078112810696883540075936044253991550362510887835034705361355250639450390740536496719608347997149583787986966270696046091284449569303627858533471296033055993685232279841500344307015308181427520882846250088875810205563057085367319083399670808037540722880904439343699027072956602667351006764347069455680318363005673688337658901097224787732358550809066222099127634990853501900725355046654766963763636453768552960726649076081137540151307071313839881819126752360508333856054602051100202330636029996129082913141760488933460660997589983520456755123979499515183509489253151332537855585511182912609704320020026430920607579646437775392292414978597733322099640539101816947147922145967198030223814930525140370777114491213435688680431316623014354024860295299467331187235035002249106731372051872405898999630150719544601345438430396606687838317531725413969238543589398026142546586478603616804476843090438992755259370226717140235261143203648550636759055845688945658360104051469103463539862865852217116644972880665119948479700329787717467635826415990699210119244380066583030717771416031264248994150512696761639793840690472463718391122467922229237687224283647181942844290658665119297214930940924788279340793103024881304443453342329176585909994671508782201247092622223197129001270797433793322952035518398704798189914197646005422644298854082995328747425839511114188620345475097343771132624452675422782409442830101505149602350613535476164907166425584508616533636788750357474385183308977305426379177804921707224094398733412344802054273389193484869761760497169801362795490742670772150333827421024257966231214189427713880456987266065606510557800963659612014764286443075054366472061422688179964504977662634651236662753908641543513829621714829646733998651431118042556529175382829080275279206142558042353541638334022075558056169971778112824247398781744520896215650271464711912589267793460245825336882875702626539514725327915428281392515712240963135800955509337663782152483757791155183180286258287891256601285907778934929539982819420236326091659111349259201031131105359326570101472850560857653755308351170306570157071515567794068573929222537215349077827276486148580211790382477896757116151092313482574810269289385591512842368504211699603759114674815074607867544877598038498854900319999817209504036544329006019100051325223546804269605381458563478201577598740438987850722610646480676280700824261402575028855512800810117090686496358342638309957191646949598917544727613666174689989024572859766064985011423298193089383510753775424888849185339679972938111474296716947001566829983789067233072472212614064862963364625725260363678591690102107717875919448150385140500279747913858448203992829086808476499165714351270269684496832098704093950554267577136839817275222434670909888969379771666302904757331941090466199133869187443530107954392357758469963974963666605286137348774430262955675935705780702046100847790785488667192214180142095227492603647074241177110165752793476443834402134958752325859967330512208256325167304282677911589674183148611270556640779085410172616383450774461942825017405064803365131104015391478709440302720161168614582879040777971595459607148630282787805529512044716429251466364699543910525127865826223606778446597148658308473136232165822703176841398563973509665421943596626085191913640390089008528123555113169089539460718040064829837823439613226850531995730178731432873762438412228776127214479405435926225160511934352968520702)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4629964329795468802,4629964325499452933,4629973125888491016,4629973128035974665,3909335605339504139,3909335602118278669,3909388385118862864,4630177648204594705,3765255604858535444,3765464512067812886,3765460114021301784,3765460118317055514,26861684241140236860957,4197792511221317150,4197726519855431200,4197862859297275426,4269924863460916771,4197862857149398565,4197862859296882215,4197726517707554345,4197854075283455530,4197832090420264491,4197792495115189804,4630212836872175149,4197862857148481071,4197862859295964721,4630212839019920946,4269924875272470067,4197788097068678708,4197788104585788981,4305953663701499446,4450068853925101111,543207871757880,543207871954489,543220755545658,543207870643771,4630243625345498684,543220756659773,310712384565024142766685762,3981536154948091459,310712679785004512639499848,310712679712929322119511629,310712679785004508343483986,310712679784986916157439575,4630177654647832152,3441165780369030745,3333035391397412443,3333066177723907677,3333035376365026911,3333035391398723169,3333035376365944419,3405128181887942244,4630116081994841701,3909531336394423910,4630107283754335847,4630120480041352808,265991427100934532141825641,265991426992848141084933738,285334240503047353600982635,285334240394947768404557420,2476107382894164710101504376432,2900529273776127601,2900529283439804018,3333052994590621299,3441156977833557620,4017564951967121013,2468265085220175478,3333066177722990200,3693384924576104058,3693384928871071356,393660597943933,402469310054014,3333057393710481023,402469307432576,402469307629185,309520136673969680592420482,287759176700890805498822275,309519841453954130643533444,508035310173829,302267467199971058545213062,37783183744840985624199,3188911412866334344,2972668238117617289,3044796222642994826,3044796200899722891,2972668251002781325,3044796222643256974,3044796213784886928,2972595670350184082,2337513710559445538330243382932,4215751927169203861,288967807336567059718389398,3333066159469379224,3333035373143801497,3044734633616621211,3188920201175383709,3188920201174728351,3188920188289826465,3765464516362780323,3765464516363566757,4305900887143366310,4269872090124402343,4017688111767109288,4305962468384456361,4017666091199184555,4017666091201019565,4017688109082427054,4017666099254083248,4017666099254410930,4017666088514830004,4017666099252248246,4017630924275400375,4017630922664787640,4522139652303306425,3585298547746291386,144901349133823219849134191889670356670,3188933395314917056,4630120477893869249,3441156982128524994,3188924613448318659,3188933382429359813,3441152570391805639,3441152570390691529,3441152553747693259,3729418120178450125,4161781306925268686,4161763684406017744,4161781306925727441,35274102256442300448466,3441134978205761236,3441134978204647126,3441134961561648856,3441126189897170649,3441134978205564635,3441134961562566365,3441134959951036127,4305949251964780257,4305949273708510946,4305958076243984099,4305958076243525348,4305826106662469349,4305896488559984358,4305896475406647016,2436561007091750084027724611308,278081128469113808173678319,2436527152446596538720227442417,297427630913880183925653235,288960574339203587943448311,1862017788374426322114429468410,309521021829217316309974781,309521021829217317921046272,2535586537648440792181857599235,227302258882196275537264390,261155132968157723046756103,279293744088092273029693193,34388009956585591947019,19797097653767791632988659221413645,20284826289905448847676945359847183,222468621639056402794037010,227299897410698060177751830,227304324917506126621851417,1881862307326389657341879336736,253896560878381844193492771,253896560878381844193558310,295012731402221048802197289,309521022027578026697703211,297429992673582371053256494,215210638998255837792583474,222468621639056406016048949,2139341748600753815682359770937,261155132806010540784631613,214000090081355298722168640,261148049256180663871881028,1584749446704686358186202906440,27303343091059478249290,143569605772624238988365413941470871374,280502668286327467560157010,2139339328387931393361793924951,24352170440183073259353,1676988604602991792820275881153107396804444,155969288980203687767850847,261158970233207414619783010,295012731600467404611927908,2139414284445511014554293714792,2416724939404651450613618491242,227305210361248067991781229,261149820359863701973778289,261156904197888751336832884,2535596211121753634608466640759,1393962747637560196879402538445858148466554,403167902129895212776796564227269636408483616756973665124041768829,49214831802965724215917549344148947268733358354192787853950847,19878029173412437942420289149648768,2535562341126368820440664424327,295009779653006064391700361,355454296696336114908916681379454635643414736758779002826690543500,3195117361474388156842272329490760049640948223234348677942753473216398,267204928253599367701544849,543192569823122,421290950986945246944728417274755886203121231118720125357047562154,261146278386880552751480749,1039986664816535571641845415120086674358190,32470161141624292917168,295010370038774063212281779,19797810808792143845019493331156918,170159033932141251440337205470414127033,28041321078955369512893,287757109908769475543449536,20771623968550035493797628031811522,2535598631334360073257549316036,2535603468218824695829374123973,20771663611648611601989458031820743,2534537778635352615051217161457790458736102943691660461316497748410318,20771623995127216659456479262949332,170161468177813165923924059079623655384,1393954106114065040293544507804626042175452,2535598632218290407786259169247,2367204931050850553443844571104,35273904049691459272673,295005056259511152869818338,3441027209422127076,295010370146974803480035302,20771544684763355480449786313719790,3909335605878341616,233961733657442997672689227107002236916,269604626044585372315238389,709458575161567023363306655227714793127732428684541946,2139382852079269301783479730174,20690187283520572815458675675119615]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 13707592902594974942495444552562796309300033225475016165572971973570000009986101539050165383969954840770058054537622580368152750391385141391979965756583763783872436793117449946957276986313923003164463417171426151819745926164278042120004745859311526048216825162469225130462884491854171242594191991327065524678156847093669460921667104670322270415191543138985966387711172406070966707061661866903354315330264103418461629714962832369249918713971470037187312654345194566248639583517151818041237166733394698531094192544404821993149223197265712540447500838294654906270574923295061593763085708430676582722727196735417318626695896674964550418618021988105698789019493941289342319192877881328688603804823546498396136070641163475586187221138045162783774863486779482022158960989068451767228310708970344923964204077462512232243967038573768606065183370529827752775153626177417079852511106881265363284595869632276910562711305835542915767258847375533420348934199955740394374472255517723821545442401932703103838796141843356136940122342695314705821819783509139053730251698252202944055929754833008582860622331229706279484995523692678957464349913910644677870536026662597160047516551586734756133939854620006506777846687258269913938572292086341706940397213118476250262551562893248288469559610226365564093312469336651822802000243172823716422762634447611985531725848619576016061664716787874925336586085464093140814011965489923796855402496651503120015867798266147237267075351271882918312608615709461596752232124314777463539521684888900685869163997020618384158151647466750752425750034306352742366090326629001025182194118056395299393463650160684375293873580510973928142962740055448069674393168270367796917993900719464232839083153787169802722197767505115188169288970945675110708789647043083601771822436375926297417614399039226331303036287024982115805052424255947690010857131952142313557008501560915369317921527537264652585040225785973016991708655887672156817023850159199505176336998483826017618008208817850368941265267842203674177037823794892446259519857408696696848998509057801879041145376437444075639019516599580619614080917835891034153267405398294112201571958964964814025289299791973229030441822154542161355973992574064492052169359738559493505490818869307078879064810368171062133711143798731521616041769543000894340427342907904282330892764930610373141153041618792382755735836864232669442003440771516639618133132801831619083387579885181765538637654857262569558622818604067509782238501232540616727454504062225388270386475766809588494555762991293718133147977412487746591148832820236339177009935379937433844167911234237297184751811499394824791352929660669960913881831757580859125212095743014258777420426744235120400456823656305754925545873201329871840747319944583779511452044078859189530844659916758835397421378687405363087864041358466636473466479580989069886782616789290686557563596773259333264910925558580113585060256819642578664374866998271436797087550270979735451768176661035944628280857693713739598151764854694232204758240644138792113067153338216453743826535444528418194741806214981827626058438853140706315696324364032555182039936934484948553920574799565177374088116078170512718743848218582751353924917484243789499445803133488356790273246218536612927386448615931331642606417354840314090945309502922073776038756629018410466699900745232065947697034274277522334053784921075376483572851239613260106744039331892538281852039027725067003476565070466657842314319488808395059507467141621481728412941345743604335313286411125080549798702390699703599260891052041793856658219779011857001326427054468436874633271015732160825227176869845036435202602485032678682712665723501714697134722472831941482494)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [15497038643651601855928909075267586,2476109802223452991498623008773,309517774391616823043768328,2079954477524385385892320919563,1897363773435877300370821498046410207262320291681469694439872191523867175151616013,20771663609228546569633141534507023,34536322565486465269777,34536232504485276041235,11419342826653051267887532238575831983011676188,3909335605876375583,34977260795473318559777,34977260769088261111843,34075983291013551070379012080156708,4522067079435599909,34684058707055683256361,3441134961561649194,2535552680641041085551484878894,2535552680641041085551486451762,309520136169463166354866227,2139382852079341359376980787254,265991427100947724402311223,2436527156282906741717714354236,2792522048093438014,4449939106989621311,298632867258570470497599554,20771623995146403237001125813043269,20771663582629964478425108410548295,309521021757291681923481672,2535603467923100116571523137611,295005055701117575633977427,35124870803259837333591,2198842661361722366229431205979,20771604179638571621174652308570206,163513948826649093879038051512514003041,4017487970317320291,2535523666421370264075031691367,295012729672812405223932014,37044827386399963758705,15165454163532203924567893288196569384828420212,309517479982480116350468213,11419310151569971976482688010827401681867227256,4269801719767416953,28187777982694725468282,1125515574058329688326262593106151469583796385510867067,35273453658931121897597,309516888839801699788669056,3451228627691291668835727271712805674835848167196912919454534202441859,355448269967580237554302457933105011380964331534353648249930399878,2416657242362676021826424553607,24351954225629182443656,281707020430324315832631435,2069015164136825738992925721650736446193804,13738544065495780246155582180547462574132314254,261155133094205713235591313,2911881592912077769517797984607843657049320927520206208633671023476884,3441027209422127254,2416724952243531265129094725783,32322586938345965371546,33945288105411483811996,3441027209422127262,2911881592912077769517797984629623058814942073487621949361621536227489,42385320585955434040030205794706517104641225536025413638308002,332092513108131,2337443590205144230533671567620,7977525955953002299705207307471079712324140314177231215522225000365975016713389234768872764227926,83085188219319142924822189584050438496,287123064924724094276169424281807765859,13738544065495780246160418474175794440569504104,297428516934113639766049129,14146695820297461171379130410750444357302165954373043137687319284277537547049379185047,19148902437564278814242887327302051,14146695820297461171379130410750444357302165889034175985144560919745706602263436476877,281706577618392367849554382,10385831768338971542009828029907417,421296978794850390343549556156114617435441586253171694122119774711,73925427874054317490864505038572578825820201342311388079866362,85138180045935761513246737635941196317928337326591]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 66311854290647915211906177384938701566956048800994800400486485695987858870392407203013379847426805869158988557332863070131831497460665478811570552758275718626419562008393479854377084873081388264610072069183146378003362659132872796662998205444333122507295572547808084943226627665390068709427687494453160872258958867246091348576571532568326259206611070841868166388368204378754851779294073884094165790262905590241842636067343885563991434933951857970089060235468864833468279221153566256662274451283511061546968116844632380551602552140505178799717838535895041288788182149680873618633203269009884115417691670366599001141017941143858456860645207703005311674955814700972058279590029608406413616789228687070485548637944142049694698586624199047402255351808878034193913632343190675435483352059959215306600991603467981960729650579775453018923764369306295329818090692826943959494294019354171814213245163560351572667683279585938953433244479103524940251513723405670550266747504940966369898227751483032903198299786212359472104373348479528844205830024083086668034636405858496747070443652655446388041289272719635970585577117983823636479100457390528261989424528151396006997168592248733641839860926397651064139569289628980376127077338518820001177509009929952369737879643838623122843172675070239644809792238571463824983951748326739695571085729901724392855489254894591831517140091289007115550462518877147990157839974549030234998773066668281788089964459046485655811414514341922207803214053594890209715647216803651899464370176335140311817352320570455409373085987312568754257174726975891730060522453264129504054823681235532410785649848219858799851101936906940086223701353654864893360123998303812597662393468772313341326418578861043414726062676296473668229965002068786370866336927091601933167463127535212623514038681092554164660146305035697755070247087152027602764321698734069398893849131905670157390737119423453015980400851157139526903955274003137319209374234829187577648358810233664626105735155149946967140552692836234530098564712489032559969127218198983786861405054584358256342960589475066428767546077978888731501417317392512696792562061963138592875440316498176661917232085816743024929090670687226060288860317349878277910435827658706077654226281355401577394058745170730870110139424384120297117248506129401045511951013868051532593738728679057513253433148387451845988549939402369392014028289914275525944824001580128358481841868655506067439399199442933257533144497847806994818291139692974186303085366934146845649117990382630327013674560686161014708194436325074631280249626060899680544152696356128882569206177129617829448527950634763122199589159067590930047800447939911594803118661598505032943159539381296712497031283869426287447897862059349839266088181311324219469037567424988108316884727475920381579775453935349912646381440681649106309451074905214298266632780395864426682070318175240425586072449921531348008563276026194628508140381070190472904085397979395796324306208547847024356173674949334483885564859048022922165511349565209237364535237653224787636342321898271270862273311884925723306249306109)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2535598631332954807236491756196,35274372424055123100405,210802194778583365252303040187812512476774541870268821494945301387754424386518,2535530923371389792445954540503,2912011598217227961388146523051803344118683771638483766407601097688024,3783433712218764044866278081497,696981374021534855929304634939154931467236,1198452906013359217077702771693,275159607195621907837771331519640650737,227302996751809671010337779,27610301796323011731998258077462536471661291079469851001319528935598277629,64677023297047876141216669039899569959246707835903]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1079504455669884213578605195439373025192059721289275263073429928604538184986739940552994375849582515449469830051403130034555257001722728038466768434119494633433858003711398391427920555004570716492591812931787954080195143773908523143953954634401034955603594645108462823677967279105308632321695073974075921491503144798896289410812291631707786693767953665765175344222935224333454653706336357301727397691529561633404926864908739413201711305045966824575769240119827194616999707962155935423949899255677686925157702126290832683165982981885444143597863635294429410635203441931514421819533353691011072927862546507800068908914683175663172875351208422650212128267906637165460604733638555604986560506377864360599218275082782586686132803313247119735388444283465758994924167286376271533990121980029566984306633942239662046324421806318158198909046819900541597824430079235856576858408467699507645614160584088200873296721761727770134321675274917614751873086910363725618530234643452064405797741745099659514851168336886942269884593934418644265171298049958164539664824848272137109344870358003465203418826805319392351409636844500386411041313743192305999000893630350253574460990912087777425956518036145271612549865375207863772218138711888867677906324373039675479195007720787362333729023892897377506611439699972732540685060382722452200280510972411299506462397563943383464446889794701781444356378421443595301469028429032237747713760666169391457758527124347987119496782851563082387227439962258817042365880050005635752746917572989194150078654776516336345139431411451193886350559816392536968122134992413106521372232311407398126276669708523698089355951047030823437078268977616575353963640716833341503838233693772803699573604204084892868978903297401533645142740261678048986171889737893971847509536584604197757987267947742957944909534474108999924067741853214345223304814296802830805442969394674672518670198735403232068192021025460885414685937411897646699755952100293671796319658163285748325052427992258601368583019584206045186175838279697366040613692917618898008374097465773051979065889865010448497768777895332685301071621416117485653017389465809913340046772582911494562592180226243126472089156839421570727098766173886284036841233893266538221913359844383436598457452512181653649904396243368326388173370352271250972787695161973319920722864505459998788231148194259622585096119298232996265116512486504606494573298621314244872385670209874565283561073020554322228648475727664678439946096719847271587975461511690141817456983485027270768572961774554940858681601755383800066935958785748480139977895425854548024379567905825845689694124129839183840083466797777209525405044394382703917725460936068864950419935054665823523458254441676509301890931464587753027816598196640644607899039260070695109426194180190176209494222277905750192817487338870597666044423908457842312)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [309517479045548845933937774,3723878398829110705291095983215,1257898213499792208667982185711,1393962748367885433997987246779476648936689,10304702164991035805320445764060406,1862040760769246302469631132920,1862031088180872759231898338553,309521022117588448206275836,295012730825764712262681853,3496093804675423790061449004286,20771663611646397596335467165926655,253228318989209752806616308317693297925,1862077027363117149589393523978,227304325025605711818474764,68697178672112576322855961288889438056367640954132,2079954476638653338823041107222,215211524946524076824806679,215210639214476992512410904,2535528504486444589916928034073,2535528504485831964019036931354,156341414891034714525329659893715590242982055103059595718450890013,1465880603761299216141966263583,2179001769039679858728206484769,267203747914057069894878499,4120019207562987146795654595881,696981374183962498649080672349964708365615,1328609252161371889694249463030917960189269,178940502614072778361292119,122302606976210525231227183333777130925,215211524946524076824610223,62868275123024976572204467,3763492480381300654491941324213,227304324917462142935254455,14136461671235186442688261220340367612811421187476415665446668426599876028,295000774993570393043650005,20771663611646398244932978344478166,11414276641205933858580070882207060105796571969024505249869700369176670480206655538687]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 7692272197608133784003046353293228453410609854812438752720127267533387907432734519670395189003880416722050066288309658965019321763081374335768669843111808701355033965162658482061275610006691603476686714237797793220328982715834450114942933386370141676593463451171845200596583742039309784637615078329988575368139690581954721076452738442891476295509714496127529110501047403259321672288644928844533271729786841264879323802349933764328216695202543079453172432525486220558008339065925765103393384427650289415022431824330376010395151018403647390270941663588981507702290630005291967751563389100642773239413868442826328788350148424213180688266394605195188271774024128411941073989423621796542973240129580505458286832492419045641482126551046001085482936998462212136728963813310078063806801746850219038973261898685632566340172423862397082663541780469897365393754996750723346641922964873388875888128067534504907904984304551375303893651183132294574629685580585232427767917001711303246548200597631371435640364662515466681113788603416909243548532476076650647641064116309567350459564650909078213237480265854453981495213295051972034193712498917840209871594048227631616660839009687978766236537339672281740287443658364275819948074459374659028804943101710634294241132827299745534339193083324719153479898458861148709678737757135898716743807383918947015407016700403543432036828831047451555156708480909445700564634438142476001655344983249116100470916164845650683291246830255976605364476314866655708183311199903675733223752882247292295458082243725895732525784308918558651806163489651176331497273733196813574404854268586295402986896956422916993668415124076160810145151415496112763309816597721808580097951992142246426199003067921575603169725577083451078202309391155658267217546891856590867331541070915330398660583130439801156627924028866386963855938018987325524205112870268002421824020819868197719204472176237916735930831037824846223047481720740425521637962208302868670553722192392437129365866064093005743624690490224598876000668628430142423771334163049613285184423332113316582849656797389623415314885675628616569503251924689053348559196986750860814337668021966171679863402672942844568829876374127088000686367506419500631936694211011716593845570916385067346320634640932701825521336118339112285094003734061820355704020706570847792618326085622948851950872433550286879375239059134115683891918723275660190482995398766576614981688515552121464937325944156538086563006876682919915281882367060886500197837194744577880204984450786249478152167626895428698605365380573442747336837305673520206582539426581283224263282049919798291377391758181243435182188116658398833166785112657009232736066216592158029355422391808903894436879056464479261613756906537116726613261041121402118695105433580590250431884068473820521453654748227765467055354423205264883854385507758795700197600941697515134140276928723943432404295883034411943341997622678860664821)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2535586537500866839592181188100,2416686253778423729694073832966,3179184777706098137872320185870,696962762476675882247957647493331069978127,2307770510242852293463073572449,4209121874843481996410426246756,40980941839941634890232141584822358982396104744122491545339499,6130718568842627382186591825248397695566911414311221872241,3525789856442185996880531572411,80427462394490207673849234980856186560,297427631382437072156182210,156341414891034714525954080759274447690945055214693749840618342179,85080409446566175342656931329540638522,696978713942881193163225536401619584829243,143571390723706983691033610798794295102,13417476072424329989264371263157804243887379188115629627416837474102368140308655523750,2476107376105762890976389384103,2476175091301586310109243393960,3585247971820226473,10710053209135004633170454707226550,303463109778391991545776056,15253649722360938671041627298875324,1285031179043040876946095339225420684380095,309521907561303985727096768,605611567831868535036008148699592690417246143145771672422046255047,1584744611001624076851811731400,288967364398536516628858825,278081128271184132114958282,10973110124019380033355591736331971282519148497,60430077809175994837937391772095930812596566293113589011727178582738642082716044333313891349540521983]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1595247709928370727362107649112067683429258356592521757699402629516114031519029638918023256562422028433137543611873251886158854689852635085997689462505636994253830482818303870505379391970793339049707903010811505047676640458135169529756642452846039738513841840211049550447896964340752165206353086950944659477013080200665335523358704897154347774166453275732515267341973320286786640758625735134413328905760843268671777195909697530537622994207719094495551014832260986685501447769149657906001330880184901792301519520993140620188007755766926184988902822034658068697436832245942492359473156609240062723527938910686550426024671767783745304834534094115424907303795474511625021599819214740644687924644735127566891816343866824960560481766863077921777363335486891242091134493643442342711554862079425996723790853575554082576150067834556729501214738501917301769834861091783677382854552588198064578747735909517676102104526202837965132125295435660862657412611263759815483264063228358342467718116496962409912886398585830999057432419918773989214935824704416955834340599598451826146542110020094228266017477010595671339220647936100791002003963937086822686290707124238547302700014060670618473455746744600807609818055762148482609424430301243557014958528928924861712172128903176332925431368900755537932534723101519993933354195874319354991385673926819455438898002522804675891340462279397147997070935479108040116108619080555957049450435249189687030888502110000104502898926566582571998568339019361478580077604110309732532065262069896649407904896738093918463903202317433196112479881372587950315646068180451073887067783866653311372193753029691404297574838950963816610635766200937761807629958922907264458765741810242918619904830435721860426475310942006937445298426084939827547716638088994801361561217055388969090219601935807055479899553304495389262322571409840844873138801462038279028741114808575040228850620108394015205235433650448872641641771702978950509579209274793373930814311571598123199287857365574789982893671339887279979943426298837996892314346366096869605841894147524819170297738285421807138091860146758716272935048506277194542118172622977712750743096901344650497596999013514183383255796347963727264812483794726208080024549738930390219531350480206992005621822277912225915148134939168411108775870646948721115445545645353159401006098941987438639594382823824641540561350734582398108451673204217621997669065840562230470650292093927321658645287025775294134340631148148807011029210409639839753133033078279777765386125837779920296922902189212627857266166653798590233720070579173712456361282589107331733354753467903667915776168422013027837381326083972935372296260107549225869374597894659060590270314215455941889528441415605255410763932066019107089546611881765633196813159616934063161034915988778925182555230423566909533208299938895765137303748610056849518431119821938994746300145)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1290435816017202520108163290028941621217288,2535528505667036210634339338276,19960208737324494362259564620630142,20365975771641299059039754670262400,2535598632218290407782499502214,3496097430124626995241842919680,2535528504485741876639500749059,309521906696472113339320580,309521907741557922521401605,26122913731888301885703,1671673034778230701983880889443307939517309972499577869798562932607246,2416724941175538743136236751125,19482031767178800023835,227297536119247087384545565,282921259344760264836663590,137390788555235932468236178149551065898082968029535,12479638143868126684063435215361659879071824198973234901584187411652561341,1862006906713001397262152911294,135708542771954757619093290614147432323574619459117603742338592454436467132916,231598866671607231954238012574467106014563825510351195837514404210989527615997,15254194482478443115725906114464254,277153449189299281647127042110061169151]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 174569532477252060385951906201520285490249630504999926636981180200032799741976532715705700622981960453225681048989991822300508768070099794831885034340914940285034378401605374283162262699929263517720628107498976002383854870615231908893376458054299391843506138110211250483791871306581500482409599572794091882642138861748036355873003041467009947045499295063945389483266343736413795924197731618792663040633598128586185379246589596123854327440533374876099543606722610448079709681331741936620898798445427152257864440613752883047861499373650939547119685342998844439769267133533469492295510664546018330330370811735808692641787680557305419267617994554569829213992479232345170686036746421180908050366441149197938493210551313042796127301849067508699771160093345524298599087143284619398442350664864734837970423252985803467728775199086269206167029578248354169946352949588587696670799997760057645031947634477372753214820604705218199829592564746800911410468506430555991172566822224044167195932927619578291203346718617530811702708216426021903182521061802544778765260663282439954479065148456166000379237568080008846679824772267899735653133096992688475166117322435782085658455821571444195847585468980378765199918326176437804659273845277890033051258934924936945373404955479236257454564399368278976787064328289789983804189284000787326633566891784781632799201277172043540866350894170388117327482731334467796728969718987351946197327092644698310931945020777799555273722466396496742970721695477198503411704284422515706476783822226888483680807876315146924068200867639204880593852173136882569454365630698389412866471199256719032782123956810309839334853604894075313966581037698467217735752761091184985811361916283963722229344992802895782017733611701590664456610308214586707130255807739693096548707373894152771820493289168948141375748513718814389754461811477707967013509983768028017270690293391883753159903624627452642547766401372741594138224283617824577713469025965186980568645181759931140439956930146889748074752530260958821225472433909119598241300849290507067483632235677312357383792055427745811719037148197822765116464081697098663010931103014947039109624960791458828870646852278127757965469418106043973769104642718427393560604360173728453939763351920335209855424163568555923465552285486722155832685733098108589626181684654233410325053022075215262398146133358181276948093192268891413892066849927711242227190295578626811975698108183273170965110445703897917963319518682741525708532302475980317635276605225920119901498716455972636687575997855867064891347317981179573045822096739087246342477621286382449111773860192633430783855372415914757242456706334329242852083417350449754456056897556024059054253184274698407553121492969471203319062994219378281077198905794619600172555543541535078025886333510219670010386808533355090087062174048501484406582792562865287264975538970935810924184)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1280748870787356381396616364797861040219177289176009850343615023434411,2297853678904484611162687851181,5709671416650406949497135959607394583182625459,16771336503528364846028014775937052101930928827,17526081818172608158343801437375166,13915538389917327782064368647183277528126419206886905000083643424655428389,295009779274655323624327974,261155132914114527249058600,297427630913871382464187178,1739122272207281750020711499979184800895602709657534778774067267914595,27155877354625513442176,156341414891034714525954048090837751807018302062375970139097156493,33913100087572523981766689873873816,85080733846266708632088552369308715937,1862084287411306759111644629923,3268315253970351422439896271780,1862084287410189730055487114154,115805894037723531322842919278115614096588136412034927345532649199357959228377,17850540996659252407963183596751835,15542952017734750503517798453460924598993730545437037576320439601748070286938928729065,146231631844632595875175642670782008299,421296777657872651083784579829551367837461537987740913152478235646,288968249589845938740317183]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 9618576100116076788128151550839168158633774725456736230939514560128915937654500340967624340829922563105756126386300805869677311546696397081109402789776166392593547623932318044711165853941344823820464993186690237138668097879372843960331954894809797947610377607005086820461626800767865700379964696061281068534216905997643584294904470609823912628574190668331183505825556504382718415971404245518535437113055722198920098595758187665193756002046452716691184732504866895463110336247385131940278572385383313609435387801491166368655182182489011155801556203922496197258583537093800181029333658759395180082427922599635906978684068927458356442088368989803944629060897375389096768486393191927952711259050222909896226122998069851318357992363796336288032179665554786790354662782739638228145208761877859239494839324096770034417244042891473790072448922900262847708453775780646074352898150957198790690259105256837979330639106151370591018431843358420772679472086249787018557361013477050554176479203909309596085034417529566493137821705564544948426480195407322559104259010922181777170083520773281850673002052070529393914956906153286726901294872848770891314594625805062880975283747339921661717771343404885343000674703509644013664936349988496118931565372237981399373357901915078378016869082050362101202927811248779701732292837598390149564475602039247374170022719667208747449221390358950504558001259622521073800390925737823987716581358361111114135923522184114427902124694373890118994420366076078766580870812662335982612381013516554614082538455824327480832181174946917603689928939003721267278251670983397761951484127408459268266627498826516471517875289606841225486671723033286683370718547740384973759244104609452427772106220253942188559266799120593089849323259253843475181208723820790502314477717884049897683739030568896230066009470036454679519177766312496502005110536753083430492767581443524463035431903644210841700230801959861235387410371829849031372348331547125800534384362929220629327848677701786951946323226676913099444707736089632692267179222277052861988974124543171407239286394144758822125873543606501030803915955705178734654417511813633582316057163014141763466914525381002296011073538049434107639994327854800588894039306804162780274201104770233061338117861021734110340816385087195372187388536964121558989385210681914947082090978989164818394376666965359702317650848315116014180796054042091123789077339861295031287132110082685818353819042831339258345911408822150436993570752921358723311279398808606166473946587504039806126694574931755273402144544232091664487272293598013128816242290514015558273868297888947004934641181183562423449827061439173024414480184353900386679995880928781054158891898583849519593322833052617207116816059636403899027858053568238667941853277788951930189944715542433861463440698062668010705811730543568550809894243759437646040)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [282921554708838226303339539,13694358985813916676015416000402191177847082671658967430665981578369453189,309521907597407550073162886,15010250910854492358233816252042380,27747218061667197406441,20770772142470139824442782507388224,20771009875323865203289465878891842,2367161405736433252528250473796,766334008129285576809480287614196562318130034286054734,10602363137541093333896148128339428735775764406637488613842242890511830451,30506011840789780536712614946065844,1519307111620203794787867761869221377581369321255544081439605277523633527811362280,941267573509914815647548760024280308960705677860393235415384189521077713074540027,106350248156689607299379294258108059132,20771505126306263556753721259871743]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1089862150553340994129371668628104170940132123367740685439052742286922725112765569759768203939724993941141441076049968765404850671808729545703224401752918365031781590008412500655525008707489387368254924677694493160870383018083098203133011387577058590560923367554260536132455777008662805474532586794708407145256801951678674088849465139824312890447795271023081743564558984041448000615087704951704812189323259223220192163359155593572073199040290803304461492593491607615451313162205168832266984266000584910888422539245400753212458689623266733878056408526344476324015825768048222032108428553559183575439205691444499176114100976542764362073859933970718289835949311868115433696189602689464025358163140832040095102357652574430709134823433533035904241708507642456671702048065017241044572553696838473961892059910609043796915403712086960282766401377273295210523378199116631666316258433959608357435968449399295822846842477452859229299863772683492922121790804369550130782270028597106544251321325429329973749627473817078400530028527572291629559316333372222753848715058806226597493840096167540966729397830208775451840062481573124704197268964163611900866511051063791842471857129269267751687705081209177537675255385785237500770201995865745577594958770060303670950324993662034668262085584977563502653920891721299034900474107654626118356173015060411268169157924072045793897825006335345704418793052194534968724763168254934890261496231695828310316330813840441046171299752600272253332899070051507210475816725115068152842603600046827086628186539726676585534715904965736915040198912917435093421329758590148597896029622480755444185322964725831390425396951794531005095430610930352689280116608000576362511138106437884820081524714021497953897757131520723613261534531588710033007835294771854574558258276341096344115892977597550750190840308428851855728481867725232173755767507481247305638919724446333209524254817090431702332085332231377413911231086448032879901636293718267164507139958297273512488397582585140567271252201868025347510255279319693560247785975319952440143622077839330999968465170149654616984858290683146085503039957371444415696576091709955919012889485658066226010723251572684078691817336091887676330011087067766632872555921966625374425319136729001618187000586720197683491483757824485728509136406190279765823758629153703575472571778840148500602884945933372998236563077676412255202211335711446093799503311422971701291405033830824656982960646915994160326017051693968731956185768753984020555267911733193730683909848600361369987096066442007439775107230204695626307520547835697236334044845291827417963433121192622948281845046341597107910738754372315890316442847170424425850372433560670618658916002013803684535978099518880647581631631162048544216185495423318948802222060047800710477931803438151067249125084030667368472363791802625823741275294331761)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [309521317247553995839917616,1393963412008169172878099115097922611334708,29856974733472189069195594652208717,16414742428857332110928372556290399393195511377,204716121522546432317279392719275904618,2436547709794907636436384304747,29075095441968912060138,162184964378315542895138662998074642155,1294233781438121744860369644572680184082470872920505223533518351650617,1268695627613262038052636207407519795433282,227305210901653616742780740,309521317193286483294441358,1007320886820101421965167302425823148822451,2297839172975367025300565151670,13805110446722571504291908098379667820654384060946764102418355209273233367,231611125426809309570081457992949830103896720431952121341040229658892521590745,170090061908208835092044275544037509901815830493177233254707458340397229690867,231611788749442426261315505365040692120654138199183608054810591603847061458932,766336930418903706541214408886912371264071547400802303]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1449425718239562853528453464907674250342345822521554318214829976248091260840006272893722694193483226520411756186712675834820869031709565450364020338478888516632338620468602639215514439044289212405391324107906153713452805774808196482080119252580945589955029408130007073396452548913461972390581985516105200644733895555121571168861379778293003370704846721595342668445576490385485691483110946521321485919645330522349855514490892780796737415781303775405844934101357912088457232208795725039904096025272653488858460174774986637308863614432116165454104211608908474622131906474767004945700191674272612072975532549630776420770382039322238761315255894027859857678659102038683205162003008350663154846824890085518679605030809399774076257927215416346315620529094026685414982251828482246347701140869349188087149266596900269437880262990087002342767610359741214210593608025134898640901464440773371865651343270038496269576336157502052070922327824937129585043778688477062468286733667067183090145919295701031453522851313661846188486463895413695778153529424710007196165189929228496552255570850375696433923725446848282234517208169389288054298637719521184565164749341243274176282471797149683336648514716589077182269722605741604596481554529994291170133794695227937059966118515660175134057107283473050160193519549596871881928249892820416990059965792798404302080660842658749721709198001807441469368916016099059222209656776295305405479064575539698592284206129713983449756780674951318174738357419129419609208584195795150934989521654314225632079151738370901470774025451626362650072400560408263359446091760860133360846075091339524781305849511272435223001277196935979619298650415970110337788972004884623835724789253329905415985264576307313811510972459418529864754541969504321875956458769786471089006822765592637143820185299353463360479224883816465215161367866109588526968174365808140708155002006856607376992933020254206323689061992886286736323878264736965886106003034363004815869299202789881865089328944171050698019481500907486714645038009114020587284327905395191785261299200208222592639242752106865180238556480705781505504002910294032389703363813278778736880439915064082531745025323012744763524692312301619875340284361700487453313806791799476454676986712013282131109174440136957106560993123095031117210475618299830342512447961422965881183355672206091000072946459784179753784400260818954117039956125617613952269324599832754513536791644532592875521151185867540239625044692740271657365692243698749282146909686748314552629943213139749472889961872963245931410943287688705049881111500652407454885480673859589513645089552157787478339491762235352229431963905570425876611342964425146904859586605469897167235744837521866454209834758949224192441085121032098201152689180056434970586543518432523134434035592133832101040356663526911460746281752661797638243530194929170662867215573169190804040329023082338)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2535603468218554270910697525341,275159607076763946997125635692680597601,2198774960039219646396269219969,85080896432399607344208680686349734019,20771663597138697861373962836726067,34536322565486463111480,170159196122080137613480484889288036677,30830530401702795198805484865245513,74902000001,103975590020780489202356611,178940502614059584221761925,1056650345516787314425273733771504416367110359436677571,1280748870787356396363124506403840584167293531759944671386704420164087,3050424500902124420003460174328,2535598632220308038011507200505,5709649635920062320170476981802441039664009722,1116252455414234498560850711176633260134911]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 50387416971668672345633709277004021869503655497888674450131892230870378919717088022536078072199850737614921985439628553490954335044792301737861026299244160631128431093827953354282418211413418904661648506685869548947358114411813008798678574262122721208385395337906975245326847676361172442224376545020713818661637055961007180663751692782033879840835057887559534548446258527713104501369476707764986335801086975285777490908344555171622127110293038948819702333275852637556691985795990933478754628369922635158047364655059928800997804909226263778680368404058791685689704111997556802218726505521401664406114340158503455890065279502871028591956600483979438598916793158398528112034110628701775291663215371355830756064034034991474341559553779895347660634094501085183483012794766234959301994513863791313122572573892805106208277201378249265111811168114682701857226945100239248203421243530170146246384135633678605510920428962519735068212618198438657894444704045640270351137568188748391981387618358879519590398729753267836332123461756112148263222208748028939578315049243155216282544008412878286939673438937845175921505919589380990850599510199388949679607373864772025270806482221785979684897921198611018751499240925269586499948544203071746965153878452625296100166133059751751186329535650707939791910971240946481495505538254805829171937104616127112917328859083685119536913357231146177702215998869061000377768400808553411445665868543320941700017682938088819904061212594106893062599627159646072047267271014134003236652548550960826534931382612840946966887327661806176576695513495803006014179267311676649216282459929588575907052543768742606125054234820885221184328609936882596223275605917763330369445027724761578456653002604300236981734874910877496363185163137262547279914277247838919515586065754009233660454881434458144996413809036794298851335645814393684258541904385397651475629047069753167869486274141053739933909068603428400592487511004065336013340274987680024608436209744512081851334916552202542064087155635838152230677542740433476972345217239318254818818618669887425279797404601008751326283413481571123627979681417198392561098788067059484513085787612320894592087582759563895827166476027620542013445263961133125266088126302278493925174229300554068180027098700057330650942514604759333146345454047740071955823978250028564466795510979641159129487677543547232572525221963860048537436677888902427978705225092017442906723071275352934532302977938708517592539042604457415560824108758291980076168005132394786753407763355936324321266156788179790193342770236722838407679430251441368834449671551996257068987278202125572994944863488669099564978755059577001859768884402968369962275328953053477353017854696593173543415361392927889658428519421205853186381840364073513369248326318362277607901719388148168372861039315761531683626531590112731141574894693383669473373272067340155016928191837779000533451338124)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [309512756606876443808944649,680631866995914133150873128832839021384214,265987294922151439010517528,691536856232048346562072438830242864878107,30830520495764186554722439661015581,268409573888082134455538206,170160332115212391907878313500628931112,28964152526570973050110250131804713,2476148492572930182280358285866,691534197045810772610402836180081796764208,3050430553942991833956418376242,29074789135630457393715,866419994677812,309521317301526822622417461,82956440119,19797969284462346526698982211899960,34388009956583444468282,1197937505223938101509312914254782700900956,261155132914114519732605544,2139414281789179865741095031431,7589447141954992479799677575236651867313794566027343462398917032422006382009616847545,2416724948111604731999782228698,2965903507327992136590058022726842754284291894891009578175970588906206,253901430926938898808394464,2535586541190810320817108832996,156341414891034714525954146093488977640768454789300072529120088807,1257898213499503969488221262569,1938453072505124126963317885601132298523370,281710119789571284071142123,2139414289463565887338894283505,5136274677605137133623751422575496967041154147388236165748749943067407,5136274677603690442857166567341146019524788194441237488151738684953366,2535598623364970281461831848727,30830520495764186554687263879353112,127325920171462525530217701064821810658900455135063397421508144752449295005437133404132124,170159196122078928687156436324649292577,2367161403964789185943174796066,4103816282623949409550538404564868031792599847,37782931523471180518185,19960169128078940508553665413698367,20771326824241697713866615808119622,14246889655567556653490874649984521862189905196713040495314932429752521558,1072658424582349537143467203701044407620444,170159196122080137612975870623984702301,188994001278744982792296501992217045052669166667690761661732140348759114030042861321474926,10385792154261846948896699537216378,4120019207562987146795654599549,9318309271187322912280992314984987758006990031136153326466,5709671416650406979207696902906889940396299166,383169562539947322735280774868103245264861419214263202,23964548511848670466199010904070573699241066629528944764983766536861930447,2060125672098058715791563445205,113091575220977765062945258593438831657270676059233435924890316651931824706518,2074446389159606294991357841660612915418071,19797771156016109621097509833823195,113091575220977765062945258594900422573817586423351230335623164966712633349119]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 252754559788178290444857534043312527059351248986869171410630568469888128290631927607518189746925382640083328301875240556437238193235540433961772226176349236713023569368994548765939161816139203830245626312585169806727395471689727590566477333279889514256148521400240190959144196352419311998824133509891953326548718228177030149272448101615322312228063187468142289546515925889894845824691053447232070850444415517648748957359656513018279233225227812971264618135881991919083283751158286192407396710172647890905657651670046925077897680498468749430620253897645413729347522880516528203443350637141800601778141539172232980568808240269240494067593029548176012961265228923409426059493557985702420424684895557852126822498365485587635886853412586116137172012592573042172461923206556225657734651062574934096238655700532592932118226302270472864524505402940136639340870878077904394405893559432877608551367311964150846925618347545401298496225705512769320882865796419337737036825137442764788071564758076137198200393173819595836929681940750886736580682866968323984960045539517288146933708401766348126879423827556885255850824844615869653560335509373722118820654362291011060158225010393235376421302489663637779139619305085601581547580035923486560178446439736784333636688438133047146124888805446653375281174154913265881218369613237710853087156558228352305394598722164091911131094227770843687102306681939239414937236274391929113042452139675935610162037867226379925964205508831727247421993977587025704045516366108985917579941315931246082573607018945086476557033061125412346999438615972171895166842790024762816537620963735590313047411723435704084036786003899512054207573169195559305095452034804666127160448809357296442654581771109378364844808240286220176712634317840870709332825934598655504052535225594022774644425699825785326527592561919661868665943259035213047454062456699463263478512086623130000358852161847487498279540754725650620494848506362885591116529947356656469820026344967315526880023523611467011526122783621278615798767819279217623690717578339509361905014326937801394601946018380942847931038383616918241338348994389591316775910924881459337205595184350915654542147365591011296147240432649035202196024041217473348749059693590826734439205240186884683599178364244419973171373833255927807256636549388266341214238838389824259039090431213602497393547899653284568034342842679967338065485374836312370241891938083507907692571729862171539791723314068030874614131807868007255620216006798138125971190657686107351787990955454830850154380155039153179180545009540266452644314256766213693597891532714216590582585097515332126885045497657589121651931303728875861950671792334164604309522199271317035693913700182268627479114624966457324926903802128951835125597216342347916298615586658131772437434160553932839238114871485230762762696296940918350660118557303319289341621459718379888469378568101944129325559017810007270560045796487070685270996350481269130673469425237643011840995974472650305762601668617838913686895613912000548653011650466887178859913073159227678006340944524)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [696981374021534855929305049270319038747650,2139398573428091102713608950890,2139382853850444941256790135917,85080734133473633892297085828121547890,11151712112845340789462122867077162191831749749,5296687758795051841809182606616245000358144164794498733189,4248764971648666695385163519111,19797771156017880778713777266513051,2139382853850444941245515846879,261155132445660990427256063,295005056259517751550956811,261158970233154638063097101,1685195791832996225538550244741328330816278153362645459482431830775146,2535567196014909728527961314671,1328617233046934563349871148308126406169973,379956597583386218148523560434606258098287623569370973287525139917921446942088,309521021757291680311760265,309521021180690184077530506,23964548470711056533168859850196344135307304004960548124144269953146705294,42388365009856058952984241292279078079973869376914,1043053934948196007268256377195898323341807591469900300186582864542378582265004870191187908068,1363680734323428553524385844121946147915332202859424772009851214711236558883804671]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 45061102792700474940719012106604341508745892358345875016882403050487112958879355206917067551871248283800001663420709344282631904532909765011044670872140779101861045122073715758661028044913838710105236999936822591929507500745046706682191519334102306248829344304744557109588193531388306969145359205032855254840024991902912322454213770108376589193532088180316477686447001634029758156264277353370110045632834480875721619891593490498311999829394566250465892529257067345472655982247182071540970105671587104468778290139356581455283123898207491196479405208407237051389141892455033347085435053823964290248962615169914148109114206290099453745750401626086671112335544286050727267705596275907530024435688879068128440702893471012762793146978725449111558986036059182821943288616020036777015529132603769695721945786264408161301748707630396033113863263693673182434259146712406614424530377238751428532238959738831043074823061746514213405106052484345067346557767094811085073322064916164916626307108435531290582598671916058407044509635495543462269787706036793125117611333769711779707459043616438067155064458444408247879930063731140362754837857915107997137179760305879331450061645861699214814486931697633527949181537443670062655011643575754900302451666066374283742559691993908041958887701314117083906507430120861371541507310654660758459290753801515859793637161620639671915291932888940137508413297494515137847068600127281206763351122541851860434539746815289912154559251374995959904955131853451583485153369995517513707531539149312176571576846836787498617103058513788852233491314927347153297978112442741117396960792631925814959211424334398713609078694564732547131478312558796686065141694118695011224978384488009619673891144851163145496511346544890821122331490238505678886155493224417451529016639716282155312903357614392913209413626341813207682847760650677817696137944349651339312592001389916517523457070682017844252454056108257766402402895675692718193420168858918676490613353909066246323132080442401541719492119125052563920883307655900672393813634845476277750144527959283585145589305126599677836437446243648229778982835275427525372426839424057522550089582248672932827347256441241162192953084709734486959620175361616617905529159645529360605538401472850347616809407426793164386809303570109584106946766005106201746474169437484002816958042844292144784411526896920048210451159629235449676953803273268931800738986091655188868239912620167366853580177014359749568986345949535638810401904251003451423001814085097916907280553649585460375659732197607718116788342620916061281754089558925136810507369662607607985152285482313499805449115731639814203102560125703358324197932278334342313355961716090687095965178745030441673136271346313825546194136480851969177165969713004870171641289259354359379277086054790681594614036764017337693101747159167992541177139999337198463698412970671769725829286822)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [83085918346450797260328316356655076919,2535598632220019807642335729231,3763491271455481050865130690206,3763488851832612105955277461161,691536854203569667850731926251025759524617,205707154310523196030421679331643115976557897322213732909584635688,34977260815278487689002,658845154313809281129093467552465317058381,2535603468217977810164298766184,18596552000847584647020,309519841453951931620284345,18596551996449538070462,1608286999819187640330794071958664971655273062616375875273377088272751113277691839,5174322843515676861567346148466867138154092482,2535603466890064579184571406278,207352658867844402072576648514200466481540633187847312772933244876,49016220647280794266641809072446484107647968012066213418424286,4697631722600208961354468050300245606811768048451778675868095836828952151872060252353702774908919216079001599]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2413363153322605990477241270707141971824784461760252537022581682295429191776200996417315837406965616730990770301315966066092060482962229147877132253745363606996031866405589092406932562896750419273038233589562726913869782183377745673487276756005038980044108520782611811994022742498901878000172738435684051803115878687370690915918745859891943224795719684774708313708007811716216185963374540797290818685340626654801075729703944226475939855838469656581624242264306731956522621435649478017392049326559819022283668842765374015824758353672769296371283753966547250048744869946364292281565168442568805749622285120047864828736294096436115423110573058938193028176434735097422311819844818251849937100408148911129191359564599356221798557967713925719668065305159965764682155436078829420118282815323425660314314881884288945945675551361956860046727251324645483260820948881032600000288861956709759078814881213008596397122363470631974825946046534807900047276897881511262615586592080788844308441247440930978572000356301840580856442228060944922323770509916874219325976632249982714787279398056071597693412516787389166897127739182923100870893235322482014326678993552814135107352763429850863237545612411405979653505385970215899722435183865280330936084284759968193232641125058793648281655989900692680537486701059043800986750718075439831092492312492849642899294072850073459986790840337376319558372085544522036720694096271007600392419237335782339141470232356238625167315958469174740636214095540087078185974896847487772071280568913680115435683613648149363561073510451946543058553556978076063607661912580888332994542142529908808536987758295937497081636869119942897286246923902085014367290548719497277236930377475046643424652741287499438041874290419794754482368950587103370960910134672661013415710920471092498695516330619894373908091603201224132582419670395420506492673684802806939142109108515541310366536913879468319819659335681530553993999838893207283672672869551614846499984348804600830310565489138412283496753759235284735273876213517199366207541457255624611521783643422810747688194979462716360826577175894555750882111042509618307895115684120712700776841916557766408517810358497363371642159969076453367783583027277155288642426684965300217579070941726575829211641600641052756406787411435645436249471673033411940354200692624018533946876532541587331787473055355732893815247835606311678636040923727552465673204064573242512027581633796949469860842336238559192812202107167799384780279778272602323226241515538071607205684010956610710150958959568389075698039069523638023712341340214938999384229107852134529754658390967328175034913807569670764514486445984095797250027644014022274335371350856709810099051279062327863710975727030255374744806852209085914814444795623492985202411477892452301507036848556571084009186200486850071503491384993551924913030582774879892772700169426508240922654988495735987003804194070287784)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [288967807336604443114199062,85080409585220295445897991634620667938,20771663600763407879670537334511662,231611124564043295986398817288143034755224905220864020732422138776827122047038,24795396738501280454720,170156112542091316681658199807118727249,3733749273570877078898041575566,5397422868256819770357688302587926526751824015,4103816282623949518504978340127244362323646612,2535567194687464722361937254550,20771366446794585816978292242798825,32468539656637070858547,20771663601974991489778396503759156,15254035992299359008612283017779549,19481311094466365249886,79291995068861191350063697831878205436094499576166,84415795379338190003330245154271713646,37045277922313553992068,287123064924724095604334960205500668357,2476162995254988474420257282504,2416739460829880829690985601481,2925353338521925656093232938744231341803586796799511793613197902240202,80427462354880965514520730826349500875,261155132878006552507341267,2416720112407803767952223394263,19797969265108021131307258585831899,2535528505666423584736448109020,207352658867844402072576648514200466481540633187847312772933245410,309521021829408666232445411,2416697142818636353835506489828,124957492312844555545255583205582297575,13363075161167969614218547353637560858617023311617015840368083984967686637,20771534851374907582130056791611888,199031016451798378853876849029574388267123480568420160172035382077405941357050,170160169955086836293912956040779618813,93546988837885790580155535593033339185747030923775]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 90040543105812634609325753627755021716333285949559055151230192112857297568015165075878336653639279485582586638905627083236119587317034931835624734635582901282077938948499306246769572227223938733371361307063014086471956494632629252280836613889635549489059355393936501875789798317822721299363097050629825807918888013522909428537697234628019385998125926867774746831288317523820078142073257964461731361029493691138021134465082916512494693637446756638116573756844178248962558213316398938877828817066143118248877181557341858688244226021472681200068104349487355718395274376493241897667806418562421796203789119359624743846762641880564298382587972233504923691899792752282326816014265927742957402903426560655418245588510930149616896842013987364253315303526759239805969406201757347940778544810038649196461429158584565324314469231907319817381772067777440539829378707415805688699186471304290183235445703013177347107694025806814065587738113862042624706745335733967322551853482362782553779389542488675271645049505988752574504474639182383259750143992603644851860670751605477275551766845134854842900108233043910479060434650465589972893266860679122223406216123992711016887063137243485819292985833740905234022702463905804478305838796248941499850110864195378565796353102317443847783763879533549050192979689828487459874307715730534003152008606543436873328142253835528014538567759334502074717795391320196715015703232345711187855415778450240477725536391624369892140856261213328792456695454862247610781055914938346668545248940786795099886317120551980464447919693995579163417395217832802012130164665515235285256512920387184188062237482804133532165993691806588596752232503762763254238297009416715911800155407319280207904960189775707974975619494511787877742191944397567024965819125492218425839656641896062246100002894307923055597344254597161492039712445409765978744622869625263709180054938103262354136783379602996648121863157493579152338210754968082810755099614577237553324201442979268932692017557074518680500218300746913417311385899624546950310926573291757779087725660791283147827025752402154167799914423599061140353487815602414427691540960948197092802256148101341655263257292457817040300349087597923612064767208993313441449531025248327348652799071744265173783652992179209809676044372682272964821996353374998847406353307480640896077632856454874979030827488899311763783633759647894303243067760217312331206889533605411478600110472481865138713635592379355354349183301454471054849683400971578912589173631374292534373445440512254153994643140219310176791160652357370058288378041370901586812729975043993250405798173235172179665074610948346392706726238963321523517134782263960918992077664564854745288794001187295435375823597552813645934873247153671174360911994328477110848723815282921684542450366571998910200620736373098288895710272994428030036126275653080072109412730320910816912692019667415572066865058381422819473697175785733582166643540396846848082481960685234821165819295728)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [11419310148911515955226479741719239709822769664,84415795379343029986775805704941886111,2535528504486444453575875582628,309521022099644417903319744,17525824338742845138919611322620614,355453894250735144020266854800428205450073159244831888024853961560,199125136081238371861801802601413713956626953859679413456190200665,170160981271278016495393566037111692130,303476393019532904718556003,1860297625542056272143019242290702701993960190670503226149290950736657158752066423,1043083781081754409077299142053932664350209848636398052108145642423523150799197505683500194680,162184964378315538614845519551117319109,20771663611645807696890254180506566,149924512055947785782713317,112184078343399554340158878514469016773187062561017068933182334619902474869759]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 49930855942685072841781425075943592837002391424259554612450459628846254729209661049167459893565981428200013514998554742427897394443899147806436048496661257616235859447427366551229309659609201402569287378077629692111911077845417513134838705154588770854339391679176293750381300297503200057891870564611232977233152482043313590437167852521435850576594057478069608519703714012065840050748175193868900910484207535938596693875344520206141556499344068225904428568623103967686762251178383771333291404524915045997128580110137603891005418202941255560235673539318589074210488525012223533594021375935356222120941574987531541316665614159733146557691239079170026364537840349646743502923852547034670867877965119122419701209045665845684407085393815056827952570586690089124736414504901349966357207376601628111164174925311958278895704905868124164004826993919759185944775399545381745490507356357042239381104236926484010879011942257221029357841865206093500162392339068941578264435702600165690333376586908987790407344543413519719597625462171267612702329725655166973827950476899726277575467822304597023422964240000705445449123637705876180238807415821631741891877839566407604490771493432411441660508766021240355703453133292584049573724816763554555787819234460343832813847736444373078355690117524510797406102992780140672793547721907506087684856374560898083804559296325961495286396415877753317957396255011244299056654886623215757623183231980151488186694474720006263797957784373171280683295150282445481545662790411493428617076522543399261364660684571576615323749059287397386641744257476101642276042111565771464915472119802817669914338840866396739395176904427339933303927809194826902540226895450399892556433168134432479652792244450495374839831333792148260338678052659396517041390774313089695500382931267735900528232987817848443037488783903958305151976010266584394023702371482955202792042166530534858603726314508934704744527088064775731894881473448213962594208462068695073502328654893362476954944359818258808215431969375301340031370887072728040587350264715744915860789711000098943310560771643528159172315560996206689546946468804951247909751906125191849122696769644706055694159720486039855240625673833986887375088268487130735397449959929072700803076190122609515791451845864730769713192843118190500668307204976763740154387383232570901342435817139566699861220328445532083262198788674232953368071612248053738107152306317905142311788026780150840782843031084329687592536805817773684594735985249503240538747851754818842662256496503738698570075390799960958961772693762581966144018184196058868036948627634554513397362402316993778442560490832599170017154776317161250702849005504266029882240299540100877551499579384464150544384320374091501892915791237664819243712308602499341572402029585345653267375122438613622489252691019741569373880909774794670914773516144)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [34536322565478410050780,170161143213603510025399855116448652573,284130480582260752565329184,19084645372440761050531511974302853715914118016249991008509226,649560388979520214924232091591116441646773277192674617,5709649618637826517262840260381927740719914338,213351479155282400882202658588556287404,1128513115254093617036184036213695293619348405687967150,309521022117447692461956528,115802581132065685447047386093237156640701657272062771353380820157276302237112,116928070857639294660488827388673504237368982330811,14005837207231804223877458999441037937976761791,1608230006081279376244229600524429685026926792180667966983075820059972240104644044,28272869511441917978290598187580450916850170820056511036181950148708720090,3783299521305050712449117707739,2052709523987686738443253466806365882834401,312671580014139426371670779271831874760641912244950892186595646948,15543159560587322847178902614061522857792726091977711108977922238718075460291991330280,1608230006081292861154880365887891611875571849015270135041341058608252413613858299,170159115131029346876542067680639344127]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1568960332845191276704914140844045546297691067757333539293245092135049187421403078224870349678185235326470358359218051546939868814431570029961633546649586464399469232053818010333398000891810795865188885277202780184907391085028073958617953329277831971469218588597979650579620276743275497416841079038699128254583332124076963960620450195615343269128781933644795541610199018847139058801401613090529159198896639986141596262609828812738834245572169099255162185741920140591650009207406175258303213881812497146842211633170005370501405422344675419319192174117440523881063246246007658336770721197243809822054916823336626461175684357457103091702923629131516189426158928139944670349920604496563098825644437571585878444103251540208290670833655140672547556111570918325066303166873770685234065585786688166346001155981748829453234244652531931817948781781410304600255690864212014517130536863476507208603376854846121234943497454936857818530657675372982520368528426337737191866837693682740127837335603893236616490030042508301238708875490961272874269952690613372909672970793483434626690300685974543537875533978214880128441497866229098956178955716181172285156745763095524360356190537800619674103720246631886809875933905705950528130526726126846055569670911954692475461513624322301057858412689316604360710100618290452115823144467689102270264900235957021505696507094733170333010507622485850523263178379135508425279088976848130360736211651975358897969111401193292660689384444315366052606413078275720308837689926677983378546421413475853901482250663094361891147874857338760925262063955002897376988326729800493180953529075075934905207527387205669949346208613127601742583139680361809197520325838407129945236320907536544919779426410928696967888369186169306227375959942987999082919781262167007257035329927361852238263895025702997094790558637438806904551427534493949388244666942178874982517535899335495713359289610361146037559613599912249412145078508827197710494808068659759443838005873822780642744525524331440577394545454305513545409194666423331740770827944137550794572184478249501382075630838634951746964790631073705521874011248844784848469618128085093662365067768211437135327617450357292442181596178016992613942692065291913364255749951788468571441900729667434776682757525730977209522918766546680342460380474998844327928478682836905307194857977854694528811453705791450572582847025084964934171526675937480551309041185064664550067281457962803568606288065715377299088831040993598125890356737336795110480256495598795502460781740311994869533545879667868925046567833150991944293561267865958000447120516912231095634229697756791784522029734605212279575148794487681848185344338737360867662922659007866480794967124180359070029736992400402826632516191114937718582643224178283885164520301786379487391300021074173183317821328533058235103681656635661908140987525544926076500037013766230620181445613011175838801056)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [20771376264471721525833966216175104,613532320292354,85080896432364544363243069945636609601,3179184777706098137872320192074,13805016090200848291547337260989009722109447148714320389653148168666373708,933859594449042832417596196054343247346349697554728778651288647214465374023212634,70912124508553252337397171076184789445783140098071217285553762,28558751937016448832386526939733603,28041825482103433354854,128983229176759195554655577680254013733726623260273,23964211469731609892997920230534231443946298013507469294568179942966845113,3763491271455481086040912355002,31878207810898504998588,249912388477262264037597806777004220093,309521021829217316310245168,170158708690548393374468855187337174884,11044088388646340181640467922321465757696474743315660582158972388794064780,1339494962966751908276563427338598570975140,13804840847255899997893959601262449977938265606472660285368944285534281667,14005837207231804223877463574611881584445317060,109470753432054201675760723772020760713245144251813603088893358074695665213438,261146278368855160199471103]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 41756504336637435579377600197181867984628848659008593859380612752368966624351404029659633492338351043653539717354542681496277464184430357847264439424501392200901655409800425881704913100201786960427718458954760722559447406815290026544557184647300155857137820370158287978074616773127747311085402878692026479701711103630446239644249602088715012772361156121779931152375084128065825254662653046078510292940634607861262578109735971038246487468345503096128562232560293008302719685719846659884806841885266280440191209761424311702075624406816377990398872589160026429270127259506894354173810160222888634935258204502334447033340627811069019478562898764190144700054476774730328264821467472471626925206630746171866483886684786564683492643133204218372026317864215566941204711835921382210586599566704899504917092654996668232209100253576172453089067412178793159920535299883923653993154604670498371095542231620538331894961806322602536460677843084298896632004133421606313888736819876267255642394176314124048438221982431841403320767338502770357999096121437218293592561127216219380500094403967300331599969547060641716783346093121819486632086316381679663411708961076021421097914472379706030233924030827663640730666720694166834208827250267971126036406730180474808946392733372517562958782897964560997648493780981977216685195439910433801959901107873451839223594941381793271579692434737557823053647453310532966690655737489482782105039529386080186679250036490976001245497988841106768390884012957758737843457433244511321114344876228394111732877375713656005490874334261060248355223716289479140630619205389194391546917099924767345814657667126223095814681539274735680215115299742201383225177631671087199441773517916838679915331152722920199048333896193743878326045430522281981017520576847386789007442473610796268457371100977415938688170188187975246641279767711161742303087659912626340355885523622750377363042293093798553259587935697464932838515803124650673343245685976479231145837789674284124004211806837095978137765147569646505184091963254936757395095027920363154079947548814278844400207058649074575389349616896863701521577327727681734212362656678711870603771513733653368816449266180143858808212529262801013268092534150897792920180188108133608634973969647883622029064001742999636938838381857104178858315925430755926034514690948689431595280311271164006022535027757192135977479277145224100045167010808544248697952451261379132081620496569577179326274660456667475261680140529800119793333782346853548108661264349660307450500438095261276495764126859705550149341952318747694784707623895666998008270058133834556855442740335065706002996344737869550703749415560463599692601928262940383651134924557832153216487825045587567629222164578525515553162296363234128120295446060022241224497402912500016692485089395339196184033291244855988498843986993838008981236631835755099556222308491679037248)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [261150115291585104633815069,102314749188494259461716699865854212811683294502944,1348153674772423024447876708399073036047662131887175043895837935689829,35049202243182610560976807781359922,1631233114777504742291880366812779158120852148323851054947425843306852,13915214868911214717213326361028708345916136075738541389106582465894572391,170160981231625243708859417549986226544,12369223687230128428827941047878654644567087665972374800750177039763530207,23964157549838275591718330896504057404684950739218624213423217735746347488,10602363137541093333881181620331692562302062847321562040625587387973657066,236630168396481928783017369501388399086,49419328370123821289448042829822369410200178976375086888444407,517469310254308780928992209030840545507393510392191620217460176318944760714206358564545651199]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 10031761736039864307649268612346289534271434830425140738775496048046802953830504837350762712775894182454610409823900078566215934162885445128406370405376885710567084190900416850470629193745340607968230311338991221056765576554617658615481808578138489131898931007622942916771697679340275549578601919530401026590921532039561796592129063927023210209420469948031075811668729549823157809289552934847486608711294840178450154276400851326480569248978746793557015082686123945611272791471035884604732305187541839528313281144475360114309032752325015153250721149549573981527196733231408905979663672732221991614597503291995744222680295732875672417732576986026175662165959224381671989971926792634879633910617044468262873811588004863072741589423294960525475454855284238624282441893790879120616361681380816048746790046472472565821600320390708407218157627062407496021270588482092711320275088537660649553281333274153119367906764290340556038068488398905642525404935660685470598954132270355793157181773016787163608218169987300712225855206786942529870459092468215569024288392652071533684732962901011046849226277210993471409338590768343716629153651053249866840436709654508298581328731923967189913174203955319368075527951102225751698274131941731840066547100778992207019103575027565575912655816109981725880917945879459464513173951703190703477270842738251314959463381756643460810058947369738873790551456570437317917651782222900288464260395229999321873298996561262685335764156422258466813441024025906713822957567438983792134415883127908509047825980849863400861331553018694997114014348872342196218732297679618451867331857932045823197280365141385316554839332958827171993054054970759643462799706050482776839365172437070158038147347445076906028917636088970500816292626612833297932963291078186334191373684964127183410600763088112568018218088270009778236049622073593473429683411833482451618507325725148443389776498679205065943580627421105979076234754447840665599126986541309403148643990608822086061188487616910646048502590752534335825281624151519047115061464545623754360025814010940104301761997567620414332287873014684398036541590747016408284279064091450517802525070742607529481538835354691771729877227458399576381761789677591867731612129556234875053282956853458357883792417956218697056067844640954691029034783366337143927044994659297792106470248955827473166777712227219580227195122875323999702887620521578135614789959730645125784090991267055913442381328795795891411812597486902355956459038726115204540368553972334847368731066802505001977618184161170964272785719943022012929808482316401866446412663350435099991650337846740827092690954410739294515597114019315181591253267346244484961549397870908917805967350838717544034365380861079167541149968327180745306342600707607986170015267906069096186005101676355947321128371287568280304206618147823560790299469338662893993478983654)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [156341414891034714525954129759935365435722208547336930202755424833,156341414891034714525954129768575428577587538212567991920789447234,156341414891034714525954129764587744590232790593856570739948413508,19084645372440761050531502005092885329045071237697038905926213,185961099622668723524562049130985699948378197887832221597298745926,291288255541707065196522958438061704242559015467329819707512611399,291289460745240259439229614909630960114510907119575156802139087432,311019445979080382728339707015313548255828030838070209728179495497,156341414891034714525954146097476742757761617014693189498966270538,156341414891034714525954146093488653033080695387166717548622406219,311019445979080382728339707015314035083187000677136061097119474255,291276806108141719890809721958153773459016044770999117308561089104,311025271203062580882082665091980491262712658463092749857997349460,311019445979080382728339707015314521861017488317226235831150338645,4305953665045815894,212295198631045750726568956875159561253451923507259176583323345495,2972677039846908504,2965939708629194030414673032214997135008436954395803453032872928240217,28927161102461859160666,26947599218935568893467657820429382273656028059195347827084483262756840027,27156814112127991046748,31879504871771583701597,14759124775379198206561,14758908595999746712167,36012007788691680158312,27278276528701434020228524748744878883062229626928287264667141228630008425,19658249718905555133722776128503317514344068459966925315494618407557554794,37783183533699854131819,2965750474801461412129359204634799773441804824383100374631075811582572,3723869933544035896539967447661,41964343430781685056178323918732338274558973085979321346409884584754963054,454574852319145377717314159,178940503388830470720086640,171898319936353585032233809999816537556300619216267123857341419237214504772213,231608475560746279199771001060314392462467796111159329064690604148922473669241,265981981647278481251656319,297431761831604795537121921,309521317301383885305700994,253896560373899528607064707,166470565295028712811022931452338636958405295055881249948904190214376884691588,28271925719113517397479092781791002494939488860634758203478714675600974469,268403669200385184256385671,41964302971114826173342029917212306573378585989168596046451313172738630280,343771790957046701515236220018835957338408980206830400615413744243782619128457,372367009952535209028412042,222465965307826231103480459,2535603467923406563660082733710,3763488853161210035830299452047,2535598632217677814875058528912,2535598628087192530390775521937,3644646609242095470455102661266,1267801729533547841065360974483,3525783811222792113375952396948,25070326067007295435862680506360469,23123214749892437849155330336514710,35049202246809978369700637818118807,1685182628198345738714274567991822475843438372645791063165892038910616,26043852017422370708912691553788569,10385831803402543199727897004532378,658861771611184869495691822819581151044251,249905249039367588420074943899864195740,80427462394501091991190913708939305629,249922448552422044208484159472370606750,2047282288028295515052686263865405689586335,8385886066379031834405316965822379625117541024,205707154310523196030421679332308946928930094673174115473994965667,166468798434470797056659458609167146742919192457520750774271557702614027231921,28271710039540381133188027133448867547236388318235232674124907770573644499,295005646213179890418639582,41964302971115629642364159412350077554426298043503254989183466759447012064,855424878404322,111947932387,873017064448740,59769360522993985807078,3891376191272149735,2278359047133357973584362760823689254586717598534864533939954892563177,32468593693245193642731,32765308862096431932141,303472260372298475667940079,222464193483615634893595377,10385237520851306538986924755706610,2535582907033158461037272195828,22798696191397717548096695399408374,615302306143272260712157404348997725381367,2816197508659767076001126794009032150376128555589447765450592354868803932157797113,85080409327713050205361769213288440570,114901268596706113376637854564921578823522183738973087857295753242168430584572,948681886718012791690276981446667543912953043755528025891898278869436613546631933,2535598632218290407786259178238,170161468306616958448945092270352196354,10973219020360998240373470658198802275475710760,7847215299504239781779727933638156974327260859991584826157,2416686261895964027211686241168,2416681417779997295628741403542,156341414891034714525954048091502365804910760146419840657423229858,309521317301386068491068323,220742585700970136261182673427467017303783549029470053707781415144830277936036,295005647204031172940555195,63664963640897497161977432343614670171406201233015868986044803257789789739557177578906620,94001863283456620862626275348033271429153620484247662088304567251952789237202159933744125,2535528504485291532071268738046,231604940437558537745598610485170317445237740915647127316758459139033351218175]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1145445970379508135166696592106178447977404340671756243068481931884692724096873807735182613749313900688393976663044554031184712547937862896352100609027201592123462829669452524133243943889680197752395781830511267401998474218797207113343155560062315154748564347523155303303286001483750480753949858137232261118380714661671878589670363474156819892736632427934585385459841847356338766437504488141419820877866706642044659369349725256806025798456270933853236027032149746222366501121634755914668409182176616182942461411321289437994907626141272663609628979709500037391304170316072648012040654177793971019867556346465670142935660916183482140830810225464142060407862768913906255995041555028668224817985210233618491815374259999724495938731224211728435576747467639711945196774409888568975960061364746379672788403071279970667042476671684942056971165993446820680627982678655831687920461289195105517577506578182266693582870622847573806047454239937048082714265358935254763696279436523074427400246035521700363072345673391289243156447160905085227304465292854631131601102344871847264633555498860381645554099576275769068086255316242069489632251677319527422017910669518269297232246242450967794536847988846786235262864635390767958468579869265969714739603825596527681261020025843446849939633587649761893023803696778965649694278013135078253401266292814594384100125898050595345230362651504733015832243149839355161604653178843791516497749779318237316828598877914363750521410024629970196878064504139747479943411276967992477037054514335772145303211978810299935359641968122395281360225659398039627068937485189392689792680697095805820040061190168048065019795478782446288490381813932469388709845649408733294474505755851327802936174355262998532378133987646902834955834277070059561695463736299093512453604582271474956020620884028025583042954393783621755955269613425158600997401352422504854543306519137186454820882593403212063423582165787447195511088578629718035980637154544011589426580878262572450213410907668805003047762779282547990106796513063505074944020687652344731856731318220490263271744680621148956034843265704083788188741376781833321454074317538814561270880374744335308419408062675175225462515444453357358897594364916308355089527015521012247502683863417287945389210768468791997814858234913904470300688942384478617416754814544814529901356127456228049719871738499662532470604045693598146945605521298087034527318417540119392492595080022427165073216370568283285126614917310490776760712068383331752060940927048122521112084703452026708348871303633376949636514736247842191316400775536563518383565547212330987251270129352131538174694980891502997758943435598659621048832957339680186547901468075830000835512932977069060795500461393697629184534333902598058960022639937388772261816085338672468423074120155723453100251510364921528651698670653192711632098223691608299177215221242640699556909774513509813981121062056781324560674310354764427080413003738489893344072397948311392944482686363157040292338110510689834170812795755329768417101996150852709948061665363795691821947331373773515973955949529837441440526979194884064273983530030894804761906178766256037253838204352609964820119005021041971858576903946798558904235343654281223310952338239467953544)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2535528504485832034396907987975,170161143659307871615044882826491814935,14026033772470258612292962462391657048376083667871084177254957553486554188,35130401237668093864627041675011174,2139407028233919880201621890182,294999743326995349807457416,12369223687230128428827942509469669181500605880609101574374698737184433354,220745015061736339025160258069240055708842629655939573086598096020398464459999,10142403245063246351720633024177434,231598094013048636247841173682697478490988349718175035757308165117231361058078,33832327020620519832999479015531809,170156599924071607507735866280990696742,11419321055227220538473621234196741818489300263,340931101701722538022364485,13805002606935902901732729064943986632655825643975922302428352604616680860,231596547684834710324805446469850169220967954631278379024396600375698071381431,231611124564043295986398817288143034722554474196297720218795781683625626592706,231597541765473132153961306922065573963543668285950885096478065966880552805851,2416744296533159259623604250076,13738587661522563188406983844339266368521790944,33945450215193973843425,231596547684834710324805446469850169286302169080098564009364525002597567981055]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 3001968376259364961143366851107831014503559795582856087849912037857423566859865493074265352708949020138936358279877843534321443621612718860305550990698795426813278388444372109009570629027810411743914807934036810721788389382763938922525785555104676163342454019160742706411175305198477518959505547757667481358951819306137029186821406134974922612384201222883751983119542910695269050518062042203577028362207364955696344946663761179392990418984664823029910666894065887383399713886653787987847145948044489962827234388957319176104661054715641762045049203848968596693659787281668354676269271707490641105743815781120109497625692737290241470382405821175744190621004340366269049853656674701907912795371922935520437965770000552533316325765550470562912300610304439038405820435379844612815101707107745582325331989953563949515070256344231156596392567041375430008725418025085451507503490127668640049132855952665451028781822289787387980362705245191258215885841223546885629866648304039610590449403242280383641138461819422697364380367283186175325472562608271342583090145507513071116623208268340332952927009326290548113801485847097472040076797206730079390362061204859711327415508691668912649449907124889433228077235200322501629982087204511150241175869028323144857817405689900677014925494117770104703757713313989126478856849090337423639198825223842299068729056943267390645255280046678531313967388487323436578650837953443754928975457990907635243260552046997095110704908587160199612648615300104480252723968496764824620311632823135967261301867653375996046800607972108066274652073852497051488788370519702743794435854630661485578588067575137305893375246019786548750300194514350036385093323020120092956767576936839845117783824616142884105275610225047765391416746760538062345295771934723642919267191852291372363417774682541074596463403662652038735216245337007233072683202469548020650401786198342743506169418551890885368224496036718449587487979149680912626924789749327937290706910387531953791447708937850937142869920445769929549435916596314449412264563389652721293868421215534998192511959471596341205168652787309193481397046386377350742363028861519139065519263626305466050978433666999606767707310169878098358493022688830407037704934470689111484737125982797097188443732625457213879654241452326121950143419016885962350677707791477017213386681429047224989628837108260296757332587652343655984549765219642803892654723732954520442377610302718088936356938096197373503178761894897183017816688694665448343561950065413660148209849764313872909270705804735263629647633501375086871945823075591717299928868509378590265709915128519643399368042958049412259332703107447705070943853484103027127177727127269260662998005110141320503393105519340256806151683636674462110752168260374162292093684659642904362633959732130889571477492726103766607179972273432365738779145202176205872153212880826471741115237064623786720009766406782024360720360)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1509913354775326863217340389935727753607699635149192103304157018089055,231608033296159659714356732948669243473350201263707326646815868668121654126289,3329844691806150200620257448510844634308808954750734694316397262169811,35274372417458049738478,13252633734708669828268101224725039024101580520276102978761887070636107605,295009041476857592047626095,227296355059295987581740919,1280748870787356393369969153150151407361539306597742505743362260363153,13804773442451914931262881693707135722095130663462385884906164910362355688,10602363137541093333893154973610595912157816100375326523310753670519482352,13363061676257318848867057318521406093138259689243481145375763360039200762,23964144064927624826366842322978917188103163070497194894105400567794919419,31878243846293399005180,143573662719976568709955265971698493438,35130401237668093864627036037769215]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 695479619356014623961080972062948611929587729105759765313466225922964657451459972136802843151297804738990374831448722380591642331575049558567151663547660266151228261492412505262723276155805703835475972417719379758960838118496590798052363643877736558273318706079514479956395330368444989153674896052517122925313361059506000102537027221498255335765458998905468661344967656297696332441763274749845517650416387705151950870401420516079678384124252788785374428928870913331242318244383676403490892049207771776191808426690625417701157197340817266639625623395420426552864764539234143432661342508774022642937177179535263937331266934036431098407150414597814448018641552841027000314981517279033882070094845872842462793358226687357291578728182845466246634525937243218920077933258479961515014232894352167308825789710918858510249612161024377340152498607646151643029577278838935612630121160942747762481230412792645206340080157256604343002447115291901283418273438080129886152790363060609687018956156615934319160518670547949988715346766022353813953953649084743090262554721344610515050348743965520563648582566977459349734041336183400079415727258535904304237119256235296086393770405276907021291988032496441299321239993736901420803437726109748090423037025564233073580116116548975455582371094080313712140815368035220871245213913644882112451578022387145104038109541679559076664013999860344156258036679218804609761598319089351193542308986420600453517311388386825948972001484662996359103601722517735907979717013586542228739645620153493689358948022571384916678380018148655786248197658375054037214897233494294983325565437697223144330436077523882672235163493134825959467335127544634974704889707141157974341307645109842825539627588742250894661017065873926823850134015330420424620267693719253244686716675099996049893951001074432652141023524802201583432305057905793593328603807172130924977255613377960339340830025311171026921251570461448309350562295889555274182554208831190684275969013611913339786402974569566751942640864042703114636896597205673713344083400120690686015700071849667218534443366707575287351938234051291676102494214084260416059714460453448625575603122270537154704211535947936479008750878819256112060285674761177187791753629209094271424906883377970254718661301515467554087166899427122458406081051452704076118545027816382037815102243692238940146836628507523344080011730878610789354238742523226865644557061681838526047931511581606698809866813698151643951739430550005162178494043942728602347980516141016663154037545812409090441994921569838669124310339448834747681127476733918065471163555203517869697984834218864005982171447976563438933911293347038668240369219911449745466971325629596469577037824704253289474697974874240416569788377524177329977540788460773754259248834971980502496615959477718998287202516190945330759673684939262506978510998414456114877022682543822562587506)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [696982702843496172789981111226475985135659,50220492249573314218937067715278803500485005935317677138536541,12668108303944599452461950083371580066676500611,156341414891034715987545062628435884019547486920044362354844133522,159231792789712340101892533262782135277619824610572989661442956072915793242261,288967807390610255246846135,3763491271455138766296455211232,86599681677811512736828386115462145006839488211172,107926913895527190247794015599898705684956150606317733840605952456401392561335287280724221,91515247094004231056666401411053617961641097630005259165070641218927129159921685888133375,309521906732505307332438318,113996090476717838539905944495799096045131919270214158808575586146060849015095,28640030157249989430477396732700987,4129908220029492986305797843261,1734286885975861625160517471091425685577164006114333262346116647541630705751714116,948682788361832005529787063280620529163416881934961612442853601265654264710195572,15542240507000776943558820598430675667146867485622094047980928422097388099172581927294,948681883736134838997010316632300148789136778263206412125947043003279202888870385,149924512236096168924965364,696978713618313117067081394053792033040885,210650096445765729611501170858469082512167311727292864408695499263]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 2747380334546464183760817490988570503695759523915045104779887815935101187380895355309661238721627523610949135223940607392715997318319652318559465616747801063474084345331515458389382672507806029686356060461298817355179253231982150960826815968092686790566353784186539872709091364223761547852167829768647849628389863906534188709738395976095468561033412397176207415715204367730463606880839442193291769040220537452654022672333737574507854608731855167954142465536190554411964138077575744109909342990120700236215521188764686216493385112850440860442051530467263121680968426651371198109683941255128571651500301387600545125623286060810070288864746734257089031495605318034814436272846619417892584817043719661431200753889326727352236266706822542436596111792700597929230701966080475174985461628363551479615295794809273235257747134902950140857190213221399360659731301127569818576795672027823108723602916159927799557919082407125976486077024671986185108854110492556220188608952970560398473064973754638531461670042481053774173063094987687223926555175976696365612312307330391839386883583036791607326978061366754689766401861137032553280788789677477562992197273685378468092744966901043434823602894219398662034416484468655386861359030438432358345614592148208832598374451219044913434473151425967950025595270632517815404717272546465061110750276589486204475271083407356762686325997233376732710970152492503133344773924459498033993240277868906975612218478566900561584867148155102370390116025752226380404962399005612598575436923955155541723860137951023136278554261132937094841738919337276683399148243918036275760776767403126823525291318233157902092668957630651563243280546177696288699271810407111020713590780101570876559800679583691714045311703016230155280203813386898632683417798945590580576716408422363632531038598358693664352914853179625275429650635917742978999696148089926684526772132957180329768579319872423878252155216157826088615894029271144227551147428684607871280878597987566736641678308548374538697836639845714776363834087779033264794294484964007759992635642028021966448368625519896584309110357744404520545959678266971396012310933460332181905201356969194847286309664803697776337292421972095317704071903203688471446251581232146786732262438728908380369221065971821664911110167641498612208208956558755581885576434014754343709288165441773225630629738467819503649387260520172942360484093442282043214196041096094205284060201880201159559013890359468187452216027845483891372977782554129063058432749810755302021261566574903258502763449196602816662339627039623008500388283063953220201085200350089653545843979535181372754210388417893435292400289018074985132919422752605598968366712185335757070649496241798499252617680741327334779956351017494962047802258388058503154045088726523790488601552852060428835768441844270149217377497233533189219452850603141191528018626115832721221799875105)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [302259497341694917129955852,23123214749892438353622262155471377,309521022099574049157311123,268400128506448524370340734,1725592928112531981573214919671793708799930200414819447723901533186981,86854558822736636591154639837776801026057401378102324420325201578052060081102,113088814508954138186664921229167651977851879519190378351138355123404836858834,19797969277193147256781030802484179,1808325975939560178901552693036559272571722859551120964082499047981963772476681173,127322398698703105183786990811255541978942275336986854062063969316959004263306263600983015,1897254297491914107637729690495809465168882834099068550078443520152700399546166271]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 62787736517419281001157964933852119935590575398333345508694834931355465207895305317078505498160249846469496597131104659282190539260022852604652240658617589192384324309752906655735260957580684782330816029604961617964125799169665771589069761543921932769069337568712926851211905051228590362549970190393314132534760717817072569320661399725384635616392979341037108456464466270236828809706223791628547909795315219330768728075529494931322693401237082411236642606094387969711434216354882230694036735866166262849166835074497961130442878063642252555097838170553131990522281596434793124938464309805887074129347831213554094227913064672222182328311888607971837241159472379009980027943742980181543772506327180160281175968447301590263779321004585491223331596503194116793483640928831297360598928670154195357012970666374026702443938542273456150930024300887095440607726443656275646520801345016646855908285838824679355569474881452188250253541673774096759138818872647639027031734461295023441995745969253011472827702407796499631176153756358129766928394108955527702035893063348861656009895389645015392835190108687146409668857132180865920484336487916815226728498803889144079744801347182095090266016423102467107419583752767712201109614716045798487665621579500053731931444750042569626687951752390414354688319777802640767688922060302784666310739017086346115033973898914638920431814925018186606708821234334548059204544268988563093073483280047438544174634881473788367054765732752709420014753955841260900479316251127261568722469384888450927197734381609205374325805872014817943227480975069191084070331856681045551547058870529505926300803625196736687581250891329268175674212117061910870574433170091787195142112331011584739393291812190501749704576067115868078905384841483525407804052345883548205791990448082590493655894567937241673974119495439301186847235393417568614406581037885272642086764809058283802555862165887917744383491975352710525667930900102732509583269202210952523366405292650524592983979483054264611962557408652783945197868270619939270104462487709596924155227580113829467745729602598042296546230143951574461933719041131727662456183829264233291296138348200245792412632880758758320870178657315618629009091402479422639289183130498114251512795761317273879233842272586675607293028736520041477385906516651757728250091613989884996976274822212636933426757736991932683540970474751821315955256766637028294112811206921917163750256252083153473035684999325936437364008325120179763674982231060786814918109969468786828274049812747237776602125296687834677615623934939166635417399004434544487666349668296144425991927358503308180108899631691260372682286053866224613344124911239428001334794729149927294107752663814892810467232268499900058224688872664013367088904682432550817674802720275879379061927206209874697350796600401010695778814608526217747834581496759474147509034787401)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [116707427725561817942672113466782900907405337213548855970463767051683525454848,559522975822507974100159328433941140901595751688101692879669980283,156341414891034714525954102537345687152957372222808933270477237638,948683696300434829908439605462127249407456553100897379722669634388648085657120138,199125136081238371861801802589450256217611575257629431696634047883,20771465466279922465205423906450829,1294233781438121744858542678323035760987616012977482237777510100266396,426769706041897716916350437,13915605788137888401490349032747568132547191042502603615746402347628260844,231597983248074842762073220925716734587974348220808635436539801495387095854582,114901268340556998546096270955908273468838719969879111433106195823727646764538,49016220647273486624639789012314313572580736109782040824540671]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 11655829187758977066221482102068488206374771590756566990594057559010439028997347763993743140876991602499247061746946738826270390841082078187419478797988349229323073721397531937969943278711680673161392871271589701539326520383932972632321338987021301580885488160690449597218529584794176188288223300292422240935302816876433508542664906556129026271086463372642330011675740337934256959168669235872858700346618106987948633194672094012026873968827757355714346319672412688955607351909898059953372786821699892865872131350958172133980085208565835200300270799145004139060965516243397675161423713396157130386100985294230759967739256947722042289768574617150524930775230635464275446380269092595759213298821348545112009272922476661229925137498228376575883538281245938537823116644392746134286902797354512267712104377324496356193312979116289887153994795678422771125710001657319400498152161706268892850887752382499649079442067205864945159296023502246967866979925689621959595501545230062517375412603924509162752375357176986070200430742805893425496777562236725184145519640651181854647295037255509246128576704189466311042225207641820762738964871070087763402664115581121690692748395846368150129156159425621414633519051697834295116436003042279884565382247579119417556639224231524320780526067652465112603758479115245670877665959667243708426964926554035019351322175412110657054296845751052272806880553119640252604149776988885361739266456454592255428746877250776514037977807054711464402829722766208719879176209309759645014827296989039401646607415883315160617900418703533426950467805756160202616235736710796760179385620080033521214553652132183634026744091580906443110119580192750113223640467792571579907275933466853318432854760055630613846194078406319092480891355426298089377486999544651278987532304516265588540447070550323419795563062853042160185585138188856825807547950854882681354548857239254155599149490721979932343281690123916069756733212327188616370756754817555137319207058731945929782991246216903831650579865009873072973570184658879347926457511413648012473909619718830288887750527026565784813555226550734081574796126977906676255098725220338776400197231766037084083878189242348872304878856417669726589164332274744039437098631338986405848146100667372071518564269209182658880646457099514764048862707702697335411555199901623268266800261356119793001341060489645732273084049147316057275323501445862812472316917027350167787235346055741117646160418037346265469461198836700662951321714463973602149495725262764025649860018382456232328678328010904375592869634953907672989757695225237800462063973363830417313964824610678722880290508619346521275376454034162737783359322773686482222483452581808805002811103806200677221518093193636237831220167804166823801487428348701400521893065247876597814400860216898278529726146768925116468048085495458976616843320748)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [19084645372440761050531500010845114700535515966268231452356183,227305209928726561501769394,157987522148208220807927573037479951292433595334165296835268341550,2139382853850444941245515853629,2198811229291168968606778945421,3451078880549592416913408352817844369341491419020630816694134489903033,1363712396885787993473860974887576031360148567375667259257601887249706135855460317,1363712396775306089248156462805373267685885616938131082173655660928554019546361840,295005056475738919154774001,7725193230347258773945550585473022808445078828686565756471044262167577426770965557641478996631043636094726143]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 21130272400250161232643808244024761194133591158822921629895970850502418885973163206007643348999575216936572282893316172010547204448879828377785769143807368067167747982272805922341679626563962183534031319013149067570817885922126942278683184380639813438863268835022842691705473949763216506535319082595383482253682435034468467972658807621387923975181315174575818306373341989821975162271742758748677781615485761136201616350935984245114965403002536049211106233855309304866081906239011882841795832928146596423221060988155043143390372945224510602333614943974316925074658276044346866178763663896690140792327840582623332425684466680889711972096702870705028188671405891381446198854278571008759765802595463644660236157069813745227504081730022917356194018250357283311895389468588077814613748491962579709148260155274900280298075256892163948631162823549074318034286195139542802648255007475739394541403589371853025526434998297800582316196508515584309231539821877021110654277306768197534373403642744786524842389980271062251472027191289913014031993117298532960118620626547367948327143001719925510216987042621432283900354997099632130397172503335703703941781473407906866472729054583900567237261283050362443011717048562195988203049417338558165603868055056062354113555588396061111753150083770423264315174462322153494895877165035476817920998255515033605896174959649310520864512709817991854557181718309735163664306893987897720264796987552599050484835831635818831790980814515257129423284472913499748260676325989684183705501347885094924509079238482746353836961791194554235595771439726959322565040547092772801746770212853262269620316952728986337081108818979898047416280840816931464045643743550254489097070417662542913219909685593350301464002082612964249710478257396290583283316357254410727189584673276661825145230118011116564117496479035917176696177625022234347975728018383168606201872101237793963819631323431429767269437688261604360835229206586455821115406649505662182547352212632522458083063852608105603692684752698976218420750486753146629365191687090715669099867752296223205597523791787724782892299742755652755302840559112811139874404548046825073923273801347908073710133804093830518105285652229089051316728769189009248420172941565673839688073319736522210979766531574355768944610591743518126195461082056765293198014635753268421927877137356828385541095335608077661137914432857693775385746611471739048726385169387220207769070294360803153511194285103659520997388994313846115470111641197444001285696234084911428813830540594637903712606263664561853556016907118903984145389675332899708033510093287256195625746166722161932686151869463849797616391517461951225528468723307081187380540398870452668141340104090248185442116611658284057777968596392579318695196326522075102983065243143619261709069855655227898861465222176482813558380757495907478221180894033744395566366689788727268584)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [19084645372440761050531511974302814090952233341629953801875659,113091575234457738396520578490772339157225677739297308143328310701660622188755,261158969836807070031835350,12667324224241945682103595378206967505166168304,2198845085706867772596064841978,253896265442083553451733253,27156273680172707115297,357093774524901443596457405336261650950100489871126559818342625570,2139382852078620761446905835812,22728766788543378649415,696962762476675882247957647502127163011423,2480471434792749895823891342135569945105170002244505398308704744534404,2480514218513940099481227189808395472230834898448990171590239650476428,12008543421196725100011542805442981,7771572349696528883031844352156622746793401194983329994580918778169067876277595304374,7771602015087016065141192204994992980407168634691198278573235543267133278584316260804,2416712839667407464418580918726,1802643815333760995982570385865,36678180682893178067278570428254237377249507197858766298982895816228638344546960843864144439144504754347865960959]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 136038128555432218434249301437383700494319867973529168344880536785974807832161874039879079575537509901644626066926493913131770493575199657461515901350265136278278768101865845417147515352136315441738206534099068486985239610269076812735412433233775067353005300479161841482736222295615835389913102317875608386934326094915808810215068859962668840874016359256502149368003189748854480443326253327711009210944755810241710653504382568247445302132563372852438010853225989787561233889385832128738790250926286930265412705068868900251415952868046734487759980894009288144092157858716877707991846606963383325150966541679838220850306868132458589182513611263010278084225531668727026490385659553307008766129424679926440666040443690140439855618356331779370571528117614251079309411200917932931374655699030365634730002811270609373386992024582149887685785871658936078215716777086000511304192699494733127963933629194068387882513808175402819124944507180729508015189598451073319913403471592660284383102784863511820743173317424699468346260847113348442402239704074139034858323183724163816279744761837179846559881822039045189168664746061495597049513712839371765790640050170016758435057816089343188269771150405008530070444415690868969430657239510085183239147233926777230510060582941487457879206443646029429749104826793044513087952672289207995346398113321690871857545030426565659045358963984308603155959780857142220583577341993569379819643987958719315149131412308811119026716552793074849742164937421218287852300351429517896706842980543195605985608714956650655429902292016362985161698273306577616458607097561827433439378763560778442878354328396927635039894592062704550723642227577394040737236886569445153378697868860042887522411823957019135287938923780863218383426950148230631551461151726424847553323089451041405917941282498660958746351995442913723407095582359830585414077618434344378308324317220659929376690430318411982651857899528507414393159410861238179702237189556206584317958163686688216577194518663729816229593937427835919018397383441027946587374738213959080718379339567940268581299487106636911606244035376625106813670746763430535247583702533396209451448505899428943828434875707123141900381612246044379376772400385968645068830031515508558633584609031997066440309825137272267243629674055541052360480961657286293392287041719621473956598290773310113943906558318430328712092688943729566043556253203989270064099380298730570495378900152817927524070507530790708557875173778145842679338094564475671026634580643353480501009898849438926969401272839093669697083689572237828875519076430048770315073835103129464158691302822694720975562210930472136895018199844841743530987225712836094205387519422059239186221361587789260425704168634368901217052676397744377752686743014859892241962180272597995749892209244200532073006823456801905845727076317957202326415707005988349328770782724263178253179963947569272921652663726627047495520576300541576097647955671485412636)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [199125136081238371861801802589450256217611575257503328707507548887,2139382849865011472601759642337,6277832150430876276745770123600961868708724483912465281813,157987522148208220807927573025516493593043178616663832123792323379,156341414891034714525954129759935040828034449292651424822807655224,13738620298053406123488049383899975463304065853,289494359393202043742466312014938019500448060282928032296073960882028494877503,1904714748818856808358380896578680370935108805604463113995680074394879079672345425,19285586199732448829114500717302304693384557500397766630863718,207352658867844402072755065370805978878110909305390434817109291990,14136057267097861993059749975096547278688069329450287985848110557547361239,28383270247837605563021381469068807701802011525154204530139835698658833399,2436519893873551898576578442233,3451278016533290193521313614310274825991421361633703211754928451908607]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 53789621139270906347648333399613593890340207361212188716986031529887948844808359893548460786991787071774608847954917022932599008867575307997106133324884917875535595749539846940461740046031580476581851334758088632800896341317709039778450140485891535912633516630127565896868791808749778086296118551435137858409191454681358038073185932686301784126528048591786902372460070992781596568298773105048502370817015419191941416844432337342812152486730729156387692719682374342196712805156819237843609454701279111047690682674157002811507725333204926530593534941510677696663355656115158435865834321859464354780911533300681099129611582919000991674118714102684369234868241693272265056230319636590417168798483360585851848880722817338366654433578079181946807872309151277175435849013717924065941953364689577035786562714652908167219421883319546406113724567524282413136791943366419906175939357891515037119132629011119281088261342898032233345026076437178288577800124759730758596371834917178204896682502507150128293594004959806300856716243385885073868178794673250541152904025180520229336287681783644880702495525036874804703435250704705353709148422829586305773247885876565638537143570037227078977624183303856036898139258982284255808426439740954272418281466750807108417918276042071608345119243981262527973187160724650983965111414304542102115078133822093001624720464420649683328821831804042650398325615605990138712116127439671636813983865623349960875204742447374222591529046741079798142290280201882513768433830700289711445463548007684084162307150630795483064935871333570665683639092479257802497990233436395709423453919258448044428980788641455704121220040030031468268416073089864074006636995727269192621907757974355924210882672895430063830528469274724060326931540310140743041801136378772948218677955952288077563523224807900823688404997800782373591258170660054366191540047071390708171354241454363892432670771460186403806646793485202255756332525102640625847149260126024304929824272370597417988464865898246690991720875401192204488970459857208585083275336991165597230794213621128473742202542208390220560157368451805291837742239862921852413081465084061352434349688616277849806062894840214073552636721447250908152207290011176598479597256348890710515876992910934725305889174108191127118788958071383063819100256766664256793503129787486261777023195659830974477920789916794590120807321457683594319343181835069423976268211006454535112582524459222499674690910945156396761240719355453982953652128376019212153908931529597423532934435227015857925991837558693780200840854496410310615123106460916210785831967068969705685968648911622536463471028061064018090606204913213773852360629346400188334272289830582808449522359157450003767507202019597173460268666814044186561007767104250475316452328956938419884697658964310877705276862071692362482899548237323554247515662124)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [7847317132555608342754781127698286363026113341847342871589,10618069070441135398666672552786045367008793674755295605798,19084645372440761228948371902885239748479917818889685885416492,113090691810925349204355786842021967746973741745986773697951483217012926346303,3367308141019678125708656047247,2416724943979443842336330511537,1307713754771697064755876185871990094195169600604018943784380520363303,294995610878112840958047532,2535552680640932999160428197166,249912469606897050685832703601142429024,2290018352958083224994379491438725884912210035613068355524800199040008805660390757,1685153008111806021881214397090264923626089622519586958519831063852458,2535567187750840335532506903986,3050424501787622185336264357318,14025629325549212972448820528556369517325869200961542939344900102499235323,17849748603798913087115704056739327]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 54447301245210273296902415208059779206508647742699535486307482720266797989996977639509993925470248899098745799066807053526870320472225108973071266221896798531908163995511908634815069102168947102298444639124945406508127004894714509268209704689607877760597425258069689971075351891664717298318906941620310361307106645663850373674579868933941316700457317040484911155649321473738562796702589390872827475916062205175741006011669893623562353033999003237720714315040327982343421344418342243304110181923356062454039605696930906330327221120425744389199273042456934827274930291993181270158147274828085795171068347135663689893582333078733943337809755817550405032660692786821835032132231476030420287395196637597870027822173342912826150115508069643173160898871017808371776370274669004811544794624644164579313720838494320486635528961585022977876822130821513455232369558295219297789638445238045667674915339066990770232585328509860995642195256785424781898995100853403789877877889691753200672974716310367024764307769046951332709103755902939574031925506057032903216936574743432815097792965792698263683979348355575417714787994547371349903202288323231893857763446103610015608438446401564269289830965077815092836163876622773333133122868575616451159190497861773971426955655457601457060770109037362605527014220489551969135168680791378199192926930400511952842434361655220350610806594342210894437487578516726414402929258212783813990873508099805361250536157575821121010518993457905635667211590525034756465159722168116056086212866132300562826688643301510343487946982669446587104681701219718532285443910130180316856272114631608948048172064666423237906866294622692506802592210989724336560394856551906867501315624551864097405399587185900256046435260346728918639711772461884775993132355420970205361437451600914030700451352948010290518698015863803237218104552080767910716073930802078789558866995128797544121774804220213533232615607267467112061593267807522786912605177613631633184099479418331103727159696508092254947622096873481986946996334568879219199567800894979513932967823271711325626308196794627464992847622872972844748922406800457414263443077945803569254615846010885977991489369319235809185244730417728669278200192956815937474260776518272325538297465558727950991694055362338498345618026783125227141705194903086220952618858680531618322870235752580143235741099089744927833952142811724472224480466903895850397489224881866030865775241195575172109626446628699939232844521376473801497601293568531357560658472718140805375008139230502703971026732709045701528983038215246859353119186030247645529757425078305738483334582296630849281339829847470249111380319663066069531436601188555898204067694596491351699231412808943301542128085605769223977936828575177553042336306507093940824121999272324274248984807256819416872424055256650448587178655702708281232720342546513056511561590472499619219967677735094527850064640625097109324)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [2178967915869959563756218250760,19084645372440761050531500010845114700535368392315641775945544,1881862310573575060661037987714,205707556118606020091984683286246947137014105508193420840865527752,205712176065483264689026866427262427979496356841800546370267019257,2139353838155034785222486685690,1698634627552638515284829878055274877004430424673326593437900306806779,14026033729686537422089305126543940650089830700887760099106127755817940991]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1735834345960842956692759427002721494447529623369576215266357679532233011204943712340503622585041180566815395607017113012571869464343203310967577225008251881476060243305801240978774562033169553032200953134227476336420995744919829279566787466683860127611956313398501379757881439890559850370844868200278214578846281653222090410940544837565153565315058235291331669300762417650117864101496250451291648107944033148956265009607513272295099938752143562416309834538892331183825467779760393790628244102421915637076632990675930842331718730279261634866613324375250031978774360770919035191041799292155980312902950579479299105807043571013494083217563510833265137543829588341768952309608133970904721821530087204078246163545600725954561187028484440530487995321675560892061490147925792341775226933965317803819726858558290990147220798627807800363282491511028660103796159084123087702775130511209406336932071217517047500701746554911535070225071781500468006670966005220623726238701806999660372041270220238170602803271330539897802222095076527312685056695034478598123019938454576348767773881348662859105541557933415786099639952944622748914627001695448220253253253642817599453123175579787082019920320792118278435436042904409067864095966871338539963225994521112963298920151001596100665734518122998053397218307830881222226286919979625024943794283368391184596596251103242382514400238110972202291365024221072920090156318383665916271511664486828916175119769953948523526164037050300131261229595964948323297548395928150500295539613575515314083994326401729624055720269900367274683135657348632710294659130786198269159698147190529774169940032857477433490620853029069497217511163722038905622051693425579072409799493545988030316642758187101746479883803257595102788645223535362204805431164078111052796288497084418710031287917075849767396803606396318463468325995048444434542478173077410785396799943542800640292279021059128172397307312425073908620421663359959295884781117069802354495198872056772724358863519986431718926031793217241261254596866520361926747893510906464369122035194489903768431523638144238497387860119342834870279514266655434107526784110289373190244964069149625199896569876473722287770710473348331150360292085320532875271698401691167486155422787017413473098754445623606237658533257660666049627465687607584392760463930258776395563369014764394230155203403586387340139321228848167572861868395009864306560297482477819693557796087277194855793819678896537553855571795416599704870424052708642154339596026266588664395064828955335619306667600051519595117144124289206645323379552636102411300763382942320586632617305435852413448691452051951630660356291546976999002906514398786708236712018533157611720531853161133271786197228982015706165590230790685410921878568808268205811715295305123688150011849103620483371490135107459425661679320)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [19084645372440761050531500010845114700535368266212652649445721,19084645372440761050531500010845114700534925544354883620206938,19084645372440761050531511974302814090952233143469370637449563,24307267588041793440161352855157501979688912797140116140357980,19285586199732448829092721316591368846807028441568888530041181,19084645372440761050531509980460820413578423787758780216932702,421274478278094450454034485813844600004186646891864699378906331537,25110736610171288577932333901328083280950014294031512558008747,49214807274056142711061765286445522318783059200773405087529389,1712142574463688295684880020074880191931858993899075119605176739199486,31878243846293399009791]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 1819808081388369870709206256360015293038529462673829843425656195437594503783099691585273274493500940696760604992315059139780672873785513504197789242690828374883865357637175095704223691934812618631018038517551304790122893471829222852751833649752437569813892634585550391131794438493720265309274419740288676030529144762512118880882608706568495311204440603483654421645365660409341322066968380395418907043829078833748135904956296134707086256687626889528259720379972222993716539246595673918475546515620276907806728378792033123034763206984062435887590842394542958393027453122760609973039631067088609866972419825317568207962564778773894962790792479191192286070420693154080812215061848397898097333293148036248446615340498606820266822606352955136033491420700595111505031568396527941535519675074644273113052536768222945932780888319608303658549580893559768005357766047566061432027996200805220821463488733429889825894269353898447347342887959969758323127206252405397926803860092747006944041722996225852222224355621971197239365231982545970014432061158842089010423482747282330883747194885286554278132424209906318430839571854773688083575303368883836978164610484185841273008140594881571225405388277895009218362992784847828072635459198384609069102656875493623958573354959618718807015266712628065258267588819968817158950141680865002998455725765443174824921789552537495263644080041788691390680316479141354155287999208736897371167448105537897588647883130563937606161530245778660130347205968359347394503747530930948243074616882751495902136481915411634574089717781439944434715862762502634972883058988009829928048876343294819963377023594008556219355366174676125091801116047892087130854670634614333836390234615489505773203431280345688605354903738088329552180959135760824395426437313820133351599208301473991874289787437564090813254747229824067100454991539957951664487392237576156390486550620898926052275043564026841596120151974314966286636963179363419650193576314635696822616260991082049769125559883175871156266895717218068349161456704286805400798204678968151435229909749437431997547216404931991726823575443557375039318153898968083757972592846815487948440584757666512570841258653716209349865837718790803619812115931542592942191975849882634467589713744340500660523653433282980198704378637762506788565853363244959280964282371756127757053346475555297234002546787073453757972897313473556802460567096804079274448457818790463734652507626052760721256699801935260755348161660197455853353029170365929918083285685408099243995030432452643445604539932733971887380836341667411148412064016535083932236354114030544838963563422991348461821354281257716369915346227698551052536717326660474938449298933223217321318424973311619136005071989736276240047621083210639271463419139157652430200234780763870748580530990856062975900004857272070751785923386648901946585245758122614048)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [2329668624565522589176208497417616540592516175374506424906]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 75 s53 31232 (Replay.Compact.unpack 75 31232 886924403183429906330822213210856231782291334061210545805731759049755837694742839043642055379112522300758980177842768891711065482584767991849457910218854879955616968799965639278988729266334947854987089325175633148789835720544369816808286561119619982411384175306029408664241303494581934114890907530248624986899307810851322218436732063787876997119554142497601567061414905434179122726075500066211430897879107494028657853126297118712)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 44954208833824962091879399440 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31306
  rw [show get s54 31306 = 44954208833824962091879399440 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have bit7 : assign z 40 = false := by
    have eq : assign z 40 = true ↔ Seen z 39 0 := cell (x:=39) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 44 = false := by
    have eq : assign z 44 = true ↔ Seen z 43 0 := cell (x:=43) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 47 = true := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have bit12 : assign z 43 = false := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (44954208833824962091879399440 : Nat).testBit i → i=4 ∨ i=15 ∨ i=17 ∨ i=18 ∨ i=30 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=78 ∨ i=80 ∨ i=86 ∨ i=88 ∨ i=92 ∨ i=95 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (44954208833824962091879399440 : Nat) < 2^k := lt_of_lt_of_le (show (44954208833824962091879399440 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (44954208833824962091879399440 : Nat).testBit i.val → i.val=4 ∨ i.val=15 ∨ i.val=17 ∨ i.val=18 ∨ i.val=30 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=78 ∨ i.val=80 ∨ i.val=86 ∨ i.val=88 ∨ i.val=92 ∨ i.val=95 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
