import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
def a0 : List Nat := [39464374273,310099059052547,327691245096964,362875617185797,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,332092513292299,340888606314508,464033908625421,340889143185422,393665701318671,464034445496336,393666775060497,464035519238162,46981746707,49129230356,62014132245,49129426966,62014328855,62014591000,107763146592282,125355332636699,90169885888540,230908448903197,107763145674782,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,406868431835188,420063108370485,406868430917686,543208410681399,420062570451000,55572860985,58794086458,63089053755,58794151996,63089119293,63089512510,486040249208896,521224621297729,459650894303298,486039175204931,450852653797444,521227842523205,486039173369926,521223545458759,244113327231048,244112790097993,459651433074762,490438295785547,525622667874380,459651431239757,490437758652494,525622130741327,455251237245008,525626425970769,525622128906322,490441517404243,486042933760084,552014168559701,486042931925078,490440978436183,512434434576472,525629111111769,543221297156186,512434433658971,508035313406044,525628573192285,543220759236702,244120844341343,244120305373280,525630184984673,521231601340514,521231599505507,525629647851620,525629646016613,516831405510758,33021399144,31409672297,31408623722,33021464683,31947067500,31946543213,31945494638,33020809327,33020285040,33019236465,26577834098,26576785523,22281818228,66311590005,67385331830,65774129271,65773604984,65772556409,67385397370,66311000187,66310475900,66309427325,67384742014,67384217727,67383169152,60941766785,60940718210,56645750915,302267762492004626020765828,274910391472261,266113224183942,266113223659655,266113222611080,274909317206153,274909316681866,274909315633291,257312835670156,257312834621581,257308539654286,556419732115599,547622564827280,547622563254417,556418656276626,538822175264915,279308438048916,560817778692245,547623101763734,547623101239447,547623100190872,560817241297049,560817240772762,560817239724187,543220759761052,279309511921821,274910926442654,279308972953759,270508584964256,560818852565153,556420268658850,556420268134563,556420267085988,560818315169957,560818314645670,560818313597095,552017925607592,3723878398533908750322635641002,398064284766384,398065358508214,25962752079892577304330685226324152,454574999821002989960433850,3723878398533656513549465063612,16950504684325989337030410764894259761806741696,27585315141255268490995351576252609,28883389355891336869634975299932354,345287726633160,252565733509590738456048842822395793612,111413072077,102286266574,36750057930947762262226,113023029459,102285611220,99063206103,111950074072,102285480153,102286004442,111412809947,3773395998924552176819246731484,696981374102783361978077160749058582122717,101212262623,3733781917667420008022474756320,295005647095979992025796833,3525793483219698919142050631906,1938453072505124126963317885607733932200163,297431763849446150641553636,101210689765,2828570663971066086,101211738344,3733781915305948501027127824617,3763492480381300689685441286378,2069153403848387370242970064074012760346859,3763492480381300689674971222252,111412285677,3773395996563080669823899799790,4110115687248704104596461588719,309521907741522755330183408,3763492480381354750475570647281,2466237714718169757560147808498,2468265072334999796,114097164533,2828570663970148598,3109858921857390249244942471418,2179001770368223919152820293884,4149729770867307780388580495614,3603145811899355391,295005647204097169408266496,567352831906052,39195906312,24795162540335207420169,29517817253581004345610,29517817271173190390027,30107896891158669955340,30108185121534821667085,30108185147923100733710,3134852824983638288,3711348765417246994,26861305980577678692627,27451601799733551108372,32173968282603196322069,32174472690159508328726,33650104160455031427351,33649960036470056161560,33650104151658132017433,4143711926126645531,43978947499132458471709,3351060798986621215,4215751927441756449,4215778315720823075,4215778316257693989,129756600832294,402469848453415,411265941475624,398071264022825,411265403556138,33650680691584670011691,33650680691583862575404,4143764709665116462,4143782303461773616,4215848693592887602,481643813507379,472846644646196,481642737668405,516832481087798,4215875087778287928,2047375332365407694500056957029581749096762,2069153403604909313644324564816465576988988,2535609505025602480425011155262,2386981745581888718978416480579,111411237188,102284431685,3773395991840137655824617050438,25962752021863400093065536457969991,37635699906033354150217,2416692306082340262381890441546,3773381483992414502928971338064,3050424501049752422387882791249,3763492480381030438512956445013,459410703171527897864081751,3763492480381300654490598871384,10385851615283155049269660640612702,393640733708640,3224852227480260962,547623098323299,3773395996563116707417011786084,275160580959274943604685319674409390438,295005647258146966304592231,295005647150023187554439528,251482546378110312668205417,113023684970,3496097431305398786334775841131,696978715322273219143025261026268733772140,2416686261453242209024809800045,36750256177291491479918,309522645467146318597034355,102821302644,696982703330798930958641621352487905661302,1709724840527343379986451813412339563958653,23762234893601007636865,696982703574227489305465317472948042207621,3723878398533872666537954480524,3405101791461773709,4233764126655844750,4630230433353634191,297428516934245611226206608,3733781915305984529824146788753,309521907705489559727772050,110339330451,110874169748,4110115682525797128192438309269,2535609509748563508814213517719,696979375635865440794415236090391373353368,102284235161,2337513710559841927693408276892,114634297757,309522350427347328759075230,112487010719,115168022944,101209379233,114632462754,4228957926297193634582754234787,309517775202462680950509988,37783526058004213338534,114095853991,85080409416844732296273599627350249899,112486945196,3733781919438559667069225144750,3525797111177821447951516570031,115169595824,169494257635361510844028435956245074353,2069153403604909313643881680776333404279218,26612432974071876165585884099514809,101211869626,3535711512562530955135843832251,2416692303573204730794384953789,20771693319789193640304440762831296,2535592584787088904005767172545,261155133526665655663464898,95841587652,237277583079404843588110059891242176970,113021456843,102284038604,309522350427347328489656781,2047375331797450693488095628601432407675343,111949287888,696978713942792046971073328147257774084561,167502200840368185860295686196086313428,2900663432448315862,167502200840368185860079440819627004378,25962910554358576839116590825869788,302259202013680962824376797,308312096280054001072411104,1911588588438081488895001268706,2139403405146746744934171709924,301051014243997462827766245,461828554846755158853521895,3621230590160048616,31732021037371931005417,2139420336602033732033748537835,28640030164507824100883262134850038,36750112053307322601976,139590356330860707671598829250643498289224449200639]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1078867960745612870061088443868042349758063205400492675823189338703616473075618398468186483636621869406163116555345189134597502432483025766160558065771180851145105783952047942372497693010215698506951655773168070806002805218263633245939098010896579057465857870975941653173690426998027806452891437696870775772223020027115706761611572320703299643605868948381924929505365344951259866518740395416471715729601682362307969619960918933691339941141985907317037370951007024821011142169924935594754308705863901538708677576495168576201556232254261486337140690187792419662357069855628783700455826659912272824263002214273967255787833087883690563120520522738369757505677987400144723979726462287257071640707625486965667669617082733763599102349203257451612882001689804234151113304681255088920770422836886837878009569177484359239503846887119155217526561294111174909528873919674685388687618410145144246045669905485267985458662579458981677530953879713541581062422719835068486219000415799533626020790893045218876471277357360015130280633735695582306756383371975069041707625575606421611873853103481243714948588674258554788298609465876305641117329573716035487127065292375910461247954907022765085093694703747942071870499064788767368844127745303666422943518283928316985588884271624624392047839661835478700694289494327165956111112102191744596958110822588105870724849354526330638984063915125481625710651789192299901231929884526410972428016493923826949543704095728439757357171038279178806239308527332166605556139087453024718782129453080985136826787024274366246272380893668138036130212060493169858214498408543599251921117660456485696918665425963498113599027089770233889465095339108897785802428451727150050965001761784002463639549613030055863890273126011756112972812126614297494222032533116653394404184751431151791027320502782383192229261707918094984158573116433612501135041860657170098524635325982135934309290058116111307695928070483536264203030708080597522378183688276464358841767285580499694192250826095883319956841675942972970770391062130207061306214508339974410300137992641097874932306996273918536925910982681171728803470252274523231175439571502667504862343100423556221517906977883094224211993001938212459224192602029991162809112051512506032163385255604413387397503074705234679624563784661632553096662080506667920407459846514926607916954412012682790087200506734596400120649979510903068818337875246512580468037730670251567632552787314910946983869192518416644448693802680484219332391879722653372390820830673589339880752350155538562587416968590467612637337594421329406350077986461151438115769778370497713659835815192961376409776054839968460681640861304193500099502466343602137507137921168564478951321332963861132339796836800176040985399571133244532299401364839764690822435974616350643535362779215874685314064621896308414275330906722690308122781803197313165177190541210472283107649057302366520357293980094009644605033363562235754508035344428465973105950326985268607722131204024323530593270075599414869721960670610316483728835513879154119189763404136698565998489749325273246063435967420369802724220791538643617327372276643912010992162381148896106689149341008973936859024540059773262257152504604826698754637727390396557251274423031657811765408417086640099007732034892610852771015127817259674769932840528339032339274692392535697439361334944266794592492703848302610646941116870412054678787064924001329436966367649494946780753120649458579600028965495213687494523433425995600585819033324554475884220177145786788247526388237672571933363973432021742715445454015026027341241286341573280897239158688962907773137367795688149203311454358341191973299000309612509240929558877873319299319293117085681936115108582539298850960417446631556406234729602544191819185037353914747965046938144629940972197113461436710881559288117433785393311213216814737612576954552658416124372325599751501002021226433883088635925703959713592470946288099237308508386063702917519264495400056150421595686365250625739520580030789038116126648637284530198843865135881148017904093967633266482751272654898147884592934906515489462302592359240869241047355794745389233182204579616539494300563962808756516477791027616284674)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [15745725479536286281716625182686443431120900616,2179001774795568617424694120969,308312834257920928134238731,30506001942105612290022095569293836,3763488853161065929439659823631,301051014243997454774669840,110876398097,82955899410,113022505491,110338544149,3909566521305731606,3909566521306518039,94768894488,309522350517476503427224089,3333000191993844251,4558164037853516316,20528274693979708235415442967007775,86177911328,115169989153,91546620450,111948763685,101211345446,309521021829358088429113895,111946928680,279293744178296237845058096,111947715121,115708039730,116243075635,543216461877812,268413411711560621195203126,309522645665377284733538872,538809288495673,114634428986,102283252283,525612734583361,4053699314453058114,2828601454055199303,2079929089491877701312470159946,26043881727981985266321210938626643,3060342529211794655077980967508,393664624464469,372358007887384040822149720,411048357058066173695496794,2047372673909416101696358834950747172672093,3477168178373071454,3477168178370843231,4630195248981480032,94767059553,115170382434,84567298659,3060335275214119078536250462820,116241896037,4053699299419361894,110873252455,305885389230775280165589609,3733781915305984538622387294826,309521760131528172884660843,2386991418316611182935186608750,547622561387127,305894982708713084797325947,85078462236202976420017857306657690236,30505942512520507606339600282030717,4053730104537191044,388074043542374220093330053,36601799413621196591752,3377255188124370147898277368458,85080734143383198393100473984323555982,309521021829358072054551185,116241765010,37340551996459176792724,4269795122701570710,308309292032646041167401624,393664624661145,85075865770813903167380887598541705885,696978714916476474264982386933970236347041,4110115690790947402684741456547,327668424643237,3377255187534002279944459915945,111409926826,91545703083,309522350427347328490181292,305885979526554850129711789,479174071467806083448149348008509034861233,2535602258555117275268959965874,3763488851832684163550658040500,2228519375481486008107172139707,309522350427347330101252798,3525793482629349026009961337539,116242682564,301054408678979835053249222,113020539591,19797543371422103634332423969346264,212792345033652725940261593,20528274693979708235415436524557019,3763492480381246611295070229212,15659604967093457588579049094681310,301058836167914263832040159,301051014117890070554481376,301051013685478532941746914,2783002856490740222604595630820,2228553230422868340097043960562,165506411576917374084186690055894602486,2505891698054791874441326793463,115168154360,3188933404172620537,3763492480381408725489834431228,2535602259293131225977212670717,2466273990020489103136084235006,4238861454876626951274250375935,2466273985887697764501454623490,3733733552221550857218802979587,93547211785441432194737451414709401635160091398928,35569466286038946714387,2188929472002876404135522210581,114094936854,3050430546416612128104173409048,25963187852927376764284967647613722,28558890615315806443604149726614299,4323598591941186332,15254194488525728526929091183088414,37783417958417406104352,301054408534926234663260962,2505862676308218940559023149860,2466248598445738116050577986342,15659842680596105442085650321675055,18256308055159443653868521228505906,3260977809439724339,455778612383807453159625524,309521760131561166825886518,2505891698054629703074910245691,115708171068,2060181287704392399250813883199,25962752021863695295038106232689472,3763492480381354750471275680577,2535573240645719407059767661378,305894982168248144163705667,696959437215928667055878524734971201327940,229723652836803212342006597,696981374102783336584288512231770889917255,2060143812922481758209747194696,76513317705,85080409288095339661887417726945334090,25070296340731645169339422460744529,4630261234711532370,3405119383649784659,3050435380791725033106872865620,4486062470865818453,551988664079191,305886717450398385488663385,3405132584231768922,34399838300349620723728113476440926,4630248025539613535,3367340786149004507199608329056,2047364698541441415170712255066095569474401,205376111140952779020607747143664014183,35274390528624593081192,2525669720331436369244125238121,111411499882,19960169131705718057456368527971182,3405119387944751984,2466237714718043645774659851121,33945288105427861017459,3783299521305050677263940031348,461828554846755164491027317,305894982708768070848746358,3060342538067312797524101567351,61149356139072222536005628373580256120,3763492480380868238557358756731,464033369756540,227301668694507496554763133,459410703171492704633394046,253902021276796855387788159,1851340786573205404646491160347910930568065,25962742186043669686324902279254914,2228553227175755047148752343940,308309292032635029942899589,213350911158652800849216742856032129934,110337102735,631625224633317973171051116414000811086737,4630248007016649618,3377240671420984715371491234708,4485992089236018069,2466271568036058467073384289175,301058098586432271553434521,165507141783267514213567019254441710494,29517763210385475900319,36749247195020614603682,301050276302176912354677668,4179382293777139200836807955365,696959437215928667055878524734972811940774,3179184782133857213492353766311,696981373615767782922593417160451519026089,4630230441943569322,3763492480381300654496773182379,2525669720921750189614031705004,1377625204962054981138424988636404317819829,3981527350535787446,268414002115584923433702327,94768239544,696962762638974782829834699979537490383802,5709649634588562268607797672161985380414723007,168167706273830821572112055185643934662,508976661703661302822212552,85080734143377154207030551772196115403,277818063068330149456789276096889230286,305894244658814945802490832,3733767402735228284338795320274,241813648884704646470439892,2069121502376488532259658396730630276256725,189425375231147869802389764286326641627,2900654636356604893,696978714916545807370400921198742957757408,3723878398533908695342758237153,308313424697861878548534242,309522645521213707139388388,308311653612204229507716086,2535607095586705494855033197560,6277865082452890727866254570046553826132688766623779099647]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5706330329230385949759808496217072318872755562676015039512462249590344282298849247826521264259629400486831852914199317159021217257280313792216381819190189847095738517805044884061233038994246446184558625432153001581342110670675717743065606978405572692404236188513763483898044918132216915897186590139582938155484490774504414835887777250987795314404606108992427982055572553335049457649329722278023509023509230207282105376085762009780675391967213058762749396379908214311325837671376327607444788764397548519517847484457411252441014300513354894744875778966566128807961510294746084238709011993541012246016615534586671724496412904767970852107191097837442481524205866353332755411346169588657882493820397838766092183636359117621684556436588715674655441422453477904533061531138616669808686203598518405515164174029711089689642853549187942269711637563087616166767491102436735887323682973377003715895930498666918673330840907365802552682118556076297165136479689554646982414700581730201276934904126474769403324439674235424556714047933889811490061216600399909918069125228602623585530681105985902496806860007330910271474761134473378860752842843099145789032519117143310711896188697947755042440846947967534131871994179778200971247326745107889529021342052559435035365110474382974595119442333787040306086566080671988693411575417327279236213359772679197183663780956076166785870361503050875231327229504576571543166346367634984427805114080017908939654983427430591025936175760089931988296224915474645432998676576779992716825174617049943743071918824787051713890831722154860050485134831404833160078010318732012856883457720053527291027326436828686240547656827569940682503702282777358449218724278017602588671339632671156680264236561150451018042194838707073624357929105030451255204183382773104341588778962318027928437402399465258362739159582487023175900836809524747490794246830652638114155016790401391663580878668860550862489547731863727003924181513705783663931777333026859913165878564479072972940148031433217777947019562128074692819379983613023395448055990979935089909820211906436784157241632076916530878032601533332743098602538862162235431370217217841859868291979670228408618636162833835349492992397439582812493928722833680570236358350010389680736245796423040626153720238534338475307075241432511976480365489674103264306365077377155572111894904653972354813635088823796785981848322381223310734138613980116679748811520177461719634126818750906116801422998233189202336632851878947271133451604881418339213183352778567906333867394503056097900732667800887168671508529034443230587977313503977222572253722101990574682464831177754220442695857206138352990765611257936374131603882954039666039821228250085417984967361828604014087990927461726040380777426935256905508400547869501651016931444694373462160192068292550265182154331490074750747853348786708757150297508086780955837485512700204401692648108626229340366983053749262669484546051453052848547863866725176114038658175003425856821791867461934477090788417447655257870308136811982053446765579585395426439469124760797730128103485918458309871940935868143387019468355171634369085730188389350497799761215173311557228833137599388052569924992035934069588642125975127851838593016673733124209613985086434461115712202912783575621167826763024051392543417963780253774714573117079417243264743130371058598772844447769126818561369978237684097359637822779151454674376499647617875495078823609381172337022983296547072295905920111618796283087248004770524881133878005245627683026675373233621923200905440987474678243932675503037615736855560210959386644759334891513189817115526582308126372435489564156532944733994141369943981611433808540854787436)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [169496123834922489874507093625285907535,309521317409670403855225936,2069142770024421090913625362110526580724817,275160580959274943605189786606227821651,277154422952952317414545497196648338516,9590186214076714331875960629623246007628108894,27585275527173273435013798521607263,3367452008653097037335442003043,85080734133502650473727616095751115878,27666474501114692461457323891496046,3369037809536078959,2179001774795568617424693630064,20528235079903912113953252200715380,309518217924320462598313078,85080409446555291025315261403993478264,3050430545678742395942117086331,37783490024808610927741,4053593749522486398,4053593714894312575,1742395269847870307938294691155754139784323,2535607091159018465829089350791,4486128434318414985,30830500685096632955806379701867659,208709485307637860243042913880676045966,10385831803406527768505412305589396,9318321265368873911149021615724841558600435135439221462175,2387020436816935488611519829153,291385068013400438760281250,199393368086580535796344335724540630181,2047223800130499298846135365848633000629415,10304702164991478401066422056653994,308309292032646041163240619,93179248945156726300742228522584878462962525410490,69792279033161853150525440392375916736935342445759,2535573241531163122596215526592,2535609509748473419240485950657,2535609509748473419229479867587,37635573774458804376773,2525703571582677250773141361866,7700179592930818284975712998420560121403154125110058292429,169497097578791463902748609843068343507,6253339164198835988907020181909733256344036225579748201705,281708053610262798514525419,251480184870609704674923759,37635663831053085709552,20771713134087215055784415351215347,302259497341747723753034996,2476109802223597352983478244597,93182014847415808975674510343940259270677725254956,3098698659208009005,305893801954709855540516142,560817236546863,1053683866360211352771967644257314650049991423959242039,1393966072005891313579614427823081800897853,3050424500902124420003460683070,35274444571820121527618,82955769155,58490900147502390790198005455852803397,6253339161641119073017727117479250861518910600089608983930,170161143768255052534732516515558233470,3367345621852282965716307154303,170161873984538946456008863840242537857,3060309892199630209352917980548,6277847120962875655219191857390331367218839376512066131339,17931512164243639475483996836500876,3723878398533818651938318456205,3723869934872273547238477403534,696975387951878086046353748768245974439361,1889955793049856611004831730608072575771464244983600906126545702790373966537856490,28162535936292037717914043666312462273802501957324522477192534967563458040,421299188653489171760793112717716088953365239580712300398826001919]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 665687312439001020985564448426384346601810942031684814404703601310762995473737390668348820414366924802340233834826180687499584780194893506461820027328315877522003553173616041125433454751142904845039585856969827515654997428269472543845544516243442875993244841521322556951344656134014769624110198108902949275276450784958102507698529783404660298022571900553155392210513830770623718367632635757295710958565363472882435714883990903770336259268065894658756909663969428345945377885986049135417478134945820675024103255767458267098168109285703908870440373899969068020383191041689101115609174210552090470069522379047055299071144054331957212922973430863262389176227259859678226196122072609934993295443234178007013365665679384729276096789333993084561954448843854841249200764161094344361581763380885788479552577728460482158718145041887039501116111083529695935968818698847108527901193994850491634934962157776330640634780007199580545768991124937631893707757834894007138172731897389784521108003241248199287824934539817377859582946016255434162566844390136721466071915678055314688701426291703012587825260050193660078675796788436435666406704894775875766276660487645475463576098802766910544170925526124383098729297523598090513963778958687556404020044588772206476810642665692750254207191205704965842688192663180853400858962008675613709326063602840336030424108541890824758243327695242788797928612385527989688201414317941003759928214812016212669617232349983753587806785447701216628921640804572595772214943427981667311084589411824219397509627693770034025340993222483571750214747995626800458768713558708300288568608904924473787907064595930635563052111429754576562683631688757473855421920693680402942996655267590214230648217626284700586176037079436643635902109000184672301257118151098851655659748938180339567789188122029601302314146706820089156676905792375746572900214253477163244430038045871875573661068302460688492631641406690709720998502815706938159607428049261601133072802891058389055686462869811098249276081610596264790462901620876501819620464703017038708037797594556743069971058096456261812003105496985564239161538856212187361749826053586585125125561301289689386814038676634370445792120503350245295578563222446041334511376521586705622992819815411010312626268537438576588015393470590810138189222379075043679404087299892094001119145686609671434370970259098870619872167639749625618848920413204542731098730839179086915505127729581533677473682298555935282589323643740359773702852159034868687661273155224715375431021890171325055002651660161624701832913914404272195241009718227520303106837664133841170799938646976535299527841198944509484216588072503649454815519966519035080892573001223546515129920297330043780946965938314775757128267465081655259848189800136887978867084749917667053571201249171773077599457930903866907649771239310700602506655874489214487949633222387406333607986685992823999798084515673841584133048192475695293390275785750394253808772235927334)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [763347065630008483194739261766529226469725026105759346,8609127665863885164719243376446236039901222520,102822352506,696982703330798934589699265315005591983740,15165884363526664913915083203322550568790660739,3367308141019678125708655859332,114096772847,5174360963117194696409208404110017364249679601,2436534410725430145578361460466,28558890615315806443604134694000435,416360263961302281967942088886946504398647174146276758390749730628,6204251407998584770895950581052394563036128962602278393681,6204251408000368999291887023689195298331746117679789709141,3060342529211794655077980968791,225993748123297664182642430146966591330,4269801720039970660,4558164054496515943,20771653705711036570010122649638763,23041728506159402222755218484402028,2535602259293131225973182371710,1546371358853645528785553862443630192105345,23041728497696921485452814261458818,4697651889327333908466420130232993197864477796879280391010640940388368250861523373106829331362697002105640959]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 375809791966167852935081981187594618263129926656695297918748131862176033567540401791002962673637623599820659580092877187650561585769418788672117448951868482741555826758605707721345397792405786040620811676845999395682807633146086304729642925208401259946199130771762023886298721419368346135514555593338131961189588926568081549964483877424871503877843654333856423729516749554106809810818185788441053850506701130000013700945325769808346995337127303860019440064998278652086166503284782061797213120486985696366610477001198474650024060016952242021593831866068097339211952938088752935390960157109067657450914143579182560363341158834880365916774395777512325145797029337402625972868024929648114879166133976352290158883727078278692870741589672303473630515547916884394597976569752262452581858296504615989114430651760376363017482942170645324561599610020913540979386142252615092648534592819655977729323414242145926494854585775120335202375973266498648203856161810528227256509771410993862048122137895578887564906352172909313056068831317582960361816143539591381802531687507482227417503893790726467347469345613409116322510263657043192128129399071832877198526498928174420868164576437055201783941020264928611697918099647212159511004003688642227555458020146459596741910956075816210242765654337386835020984756893123036434099338324806986211054109905996524151149180172982547785068305123194345825453055344523903759446694401466406137782967192806985501408167360139112415630497219012095697213726883588646176419571163509159349879438181398062923127613939350200308023890007135388269732542132869673185048573938110954938968973473283382889598597489904082524398071307507264196296009060067495217213701054693289943473407497046968237095506566798374490184792370483309460417746584742714190712573870258492804678990715043735319002021726933372472444492382341815353626677296171371248820991509379905558855435775845996049838353768347542715485304232989143785327001068894206890533074058941527138282000868908120610950120868583114367688505474608639256805356369498554028927119356431474260791812660899242512922021245210877132377195061002709145535175779191579685948628513402587029695552794284754940906891946258456619961913206572325762008149045735769987433232504053139954991646596796103552517751911167324989629631008653144480606150435742287708792150320658162898618124403163326544444953050885920341603893978375562106163255459127278907768843087704850635950868538266597056160782824280276068130415361551646894746047440048910454449729756490851038719144226163291455471477162327161475792004049691464160049964108228888280197311070027735521057470819387964923328857023855113256735899505795384588363562161911790303150760728056616876911139318271218646121879720619333552433735391177332581450321934247209775637969974203688635649047831478999190813253298432616059756529107984917399312095627516604516593160339866271719298182038637)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [50825227534324405551128039152782309821283982093494323664853024,302259497341730100159813665,500954137036009880975372828121846432438351,11419337388782780924555013006094598384403454038,2436534410725430138979679410263,2773168248785530329362929948920,22717170354137377332263135310551294,301058983327531287866415426,36750364263684964391243,1393964741804221002479084519859043618003279,696978715322035523773821349377396588550483,115706861908,3050424506805154581182138685781,3152895787706751319,13738620298054461313885115237059477290586085724,27941464335771181355908791834224035177224016397045437111796127962482809343]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4234573420265457980664423201812543480087590251668713896186297455217233258188099213641381425728431141168305358890505793129376060207528398160016435272220964214775100092735863890371204996279617833843258020748883852636206504889860732600057901040361432944326873775260167114429767119868215342889169827313630190094137844461569954245695505059910232449935372363387439561435899992391091036621416134397582017117707481201708908278821884175942244114349806862704947403422556564060774251527821170307840148021946613123613718846553860982747331077273856126921316741952762820160328205847736673040119808282672870682520968090612516127743972912324614696479374595007273840732548624867938396285923895855170370754240256926602864114303980302322813041700769069818958981429482442057807653257625136952320505736589897375385579221557509995021140446558205843478951454387002028756411317570612968636771776531785459818045650226428580618489957077885356373826413550142255089622299549000233258755968449112829362351689971685330448162018054670329619769631259205421533718246855132177112623559252749174173455489199820542011508207389373075439111606059795836296168433106809376071992060563611659046038323780736627475720277387479400705551829534449658342885631842314948595934333972235457035289574046769571692774568198793287489175583506601946162386569853536777566991164499357208675760995559680261192811850033587029433393788960030648378599201609863989143103721415440019498874573179876555997333154620591095575513516990602308588624397074690171917469518322091541410647702131141821010490629309107336097956776975189282535977027324213376762051924006164663512995968847544332165989234895769522129332531802515879948470607905336438010434323094991409372669566943479236253152055784325498212182028936324495554403484326239719545824639307502515266112576567460187142028675596802544574920522338702857430940579618563504079965999864675533167895739382838982510875155731946789374129065458731092408290880099166977025606484015666700240046829864971998571267992547301850694836494556919029338442145131522072254659273991906735598276123604058169922291410392398651011567398297325491691332961995917298451492357095374927469636041702008395309813573872522391515643411328375522975839831793113447991988910497520691597832794670210795548736282822527256177841651104891074186309230721316264033302709749567196666692315350750643604214830126747728310361159450606387515020343402709780494061711643019554097795424743730191253044118987835116690569112113345751974135842012910468119498166280444123634557854285132539080918486818465099458358113298183827346455200109229420450765838564963712594154475717702602087834420329352735530350366188649913671134086382024342515539210003930604507965176281501814719872990711186200067843059193110634788759417179732805954367467089796679551189595222446266721928040840991648594466970156)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [302259497341747719458069000,6204251407998584662000939975851655786756467511948430744202,512428528081562,5040556489931438519799631004124939291076369073,2228542348023862093793804720821,5709682301696273456530777796160423771595479742,472846644157119,163513948826715592325604758328233827011,2535609513438380744113234320099,82218789905788782762706350968488053650607573998400,416360263961032876793840237782526100876331444404564076097834523553,11285489356786677635454836325847157588269603750,696973397598874853085415211177519138511786,85080409446566175637804836508893453227,4594223630059445165,4269832506096917422,4288379048182891878979671694255,3496097423040248503044232190896,3451289536271081566087060105127405686795063460025286175079560393464753,28559821553482445796168394725137331,27747218134252147841973,265991427100954327112653751,308311653612226236653706168,3723877190198438995841274092473,261155133526670056931204026,2139353838155034741221621406652,3733781919438559667073520114621,85080409416835059856608916077070031806,2535609513438380717723344640959,29856974738307892383735692444310464,3109852876785534289533020740545,3477168185889266626,3773392363734387113647961414595,696981374102783347463882910898697907346374,2179007819424666690570567654343,3050428136091370625695794994120,502932032605588156948683721,85080409446555289696609179166680161226,2525689064472805861821340195788,1388512247267268692208607853587410241461201,2535609509748563508813944888286,4594166460014336991,85080734133502651802055275002784914401,85080409327713050205361769213288127460,4594166460014336997,2525703573353618755830309886950,4594166460014336999,2535609513880561791650951240683,2535609513438380735317409569775,631625222767078766673821750665190008560627,2525703575124848464879371885562,4341964877123034107,560817236548604,1012757426645038923059542260712992066378749,24989632183487844959195421370620927]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 32582309234846490590435384266604575895449954947599170154795163179890558474134994128373047675740793530967902380104859333582925928881115706050266397080612116006276088321924449622128875826041845338607031731825088771777527447658733008995998769986100106495087736145550988424572898436825299132018449793787848903487222013984742637034788689537154773002990920175526616441744176269446288197860965356035009749384663253319473046181566138123521244097215537006071607302237564774251648962493475286002472468875728664409984078371700414178356181703793160976134818343324960913619788226611460756681907758996268418813378894927814070520542867968355650245992783630911337963232447275385321931773810468712140110418064451305984673162071778834372270794515230841984857443229271395661692607351556755250694821887054442269795271474271095868477688230648965105071960168143209674424176396693226531952975361306089458972082411102655802789280323595749150962078492736720736076763287848899252192587286124064463232361267191139823405328826152992635011016853300489609866294301244734462035812117931041580653392911672516023901081134861447923794410860327641267387212294314948813445314516353116732763892038070506348985619891037983812000406477864412802915872893246007007201902143617040319934030401706355057858218248699431249842548938981101267717571947669734495204620307091232668343087222649399332046060248099338599240336040303525372090452844963306838413291276597352001305452798323067539677346293224516403902263178477480856804297161840783528397639867120161506135516088237026616863407513231737644744362950644852134231331684226268967460581606651402640644792927352713659607266950230973003553616709480043599543540666561156982517719902132197162469829212645064474882432935847927489938175039374572890747418967742553160907220345249639645342457547728512239223230905134272846143579027236037586381867191800255756541388930620494791786341481284417879640749309607440321592212565689047922354357197185214318493095837122086323889273011430468098153288431256803730147018282131487968033462268042262347024302878325484932028931854235361063431305996571122923581763728623698727224929343738834876660714359958021066233996206453005832162795892307405276268690734617543248396772481799822649917655448217582466274726519555779534656957518383758578541212745993119035402269501007298010367827465351309767484278132026061171535826359044021822565323014641527105768000330707814084421853822408350816225702183396054943351698865132024817486660452282626883031037768912541729202393113142154165832657395268832953761654277661090895690652090855218790188333328184171710472887637302824743772251983351366924308268835451953819072585571247258106148177358361646676899556802589387113126036682576779028100608066829271581406751158663946194060552244812904243004668811577154388436772782551277423752716238498217210355774396765990894974752425469170417779117940769815508598765764089217539403935809930774427716632464458319637816596024631653665203955635890712928130635405220)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20690563683795981453724519863491689,15209739850620408682285936955627833637412150452,308313424697795897379822774,3525801946881099906468214348989,51227354376243620226756981694716850441827856082240068441808346,2535607095586705459666366143964,5709649635920062280537047598425715604206919134,20771713134086034446171294494170592,19473341764272217500552294321593825,278086736225526344729140706,2535609513881156660471224081894,51427535064794224805943504296070304776984729858389387439414770,766340952447862629702563354905920926152596737765285375]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 100935895502449418809505976209458628448122093216057410241404494876607745041722928563008726836358352493736249891833263536971695986353596185570133508917863041192190099417684070726478642955320970391439468427026118187609753544278519972163787922090628416425739378314696280160248879005882392771116755898108425797178371756731930306783918179205271448791330760156108637467037759050227817419078893206879231827503512090020770871919815707923092453413789998210966165937007238186079901637451726861211896793662862573148183308552654503197172685044288696772577653792254643744460566248294060069514486078114339523898556193332407397404832824854764793497444116504541595125364898292288421248259805906509074897997582682722372026574125181414406054377879016539121388045557697982206634284006918458840302139630688683282724750515077829096257686573700346050961900099778995807377825334452704242761554692142975797141766476743708689875759337054983579344818033498422025382274773332069560895539970891827360226149915701488924985209868939462460431356086928446937959325045990024938977879457968560957746817964395182153575157129532265238400229734394309589101794217310113931723804357437762813604421958780863101546811973491159412392902151824676097403065562587668535023983126335297517561947059390344426417342235282395438262711878052755797008453876332275749982155533234194695236631623960011480233593397067996420126199449212672238282832356398517201864871024631830571082610436256943870558387012982221777176486487345367223719995384211453539484257672282129585228359863847253564398952820462452406366670302581413498057085961964765300509703240909079426924174889532020467100109286822819681660583529448739373639046344956486424675204941532626832629135229460603391693754231068296570697764234323946509204630814218917932325092668569429551779509158137057849840581777736939941684150742330786290857318431728363900555726953274340232320498466538772770063203320543450146296073924429339446442921974682130560677149635275793378318510772122742682005533631248897585203846568324462506343610268693688280425957819047354022010053467523635911930775415606458398025964378926691000330050275740137448053904585528738814256215301978772442447128908631589386450474198910883461239211110955008769447383553115485857263619121752198155326992155572202621536472215578704821026662013285474728025893195342940024085003724875165813849710639517197920160976359160832829586451446600623306721773711456534462160214297578508352962669000737435114630885340888065471477379006562159815089916325827175785803265451370615061189932658718342884931739609450468714835278849588579848772283100967503519725767755645710636951986931577814306107899595302770374708978859636500478058263999309556763328371951927382417367921027937466232700404950170037725558889885939600219904591120864652563517914318634292881647025000027112)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [35274444560822589333092,3603145814046973702,2003732131537542069766782277191750594862856,37635916076618324090755,37635916048028336594822,3451292827882332081483505869333163493903120465963658621696314167468031]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 223283635551210661992223760308357364879454013324786307923451579205105772119857643900012854981723358365389315246071658720463041927703089641395154108252703517721759248300789613243682593988372227677932774754931628496715160469794990691715700108733737544053500438950728326968203078478083106978268901840242595723444562154030038408317696914189238316449898168652069225993651956746681059097411062815663999833167578574191998578711600532046457607998043442724823019553613517623428642857606424653706609152713451545970305746654143623220886566005349048623719746505435709074970921232021133605938782867693813812983492064021196832448036080147273292345647975754497620098361785519795156867668805636135711898533195955459054395565212866172621881084092757882788952085847305030926111230814993625967485301657600504942629930199695896363851132917179228531836813333695833493951403292596798352305227963900771064025905756168774630478066280878731815122324119524867625087315368881143999238939602848117062150618056644645225290126816729735985387856009124178046480707538489045892295013892305074587664919628927789831234567547228715843421810406110588926923769425752415177486754943394771042847762185336545604773598227552913458319660858554983264391779181204116299587554214606912061100691940967844958135415876474221872216597195045581382991715172902974738332294782805239705832695711313928776319935896710799774367688904138778089175581526359659437345264331417494476621240237839871283194326633043960873951009712045872076241494310435775058871950712764286323719121229724417255547638051530462233974601674858618723859311516445405506339784139317926402336157434220083189013678680976478888066475138745725559070216829151056444480133334257700526275046743440496349844539135521476066538565482066510553142188083813075149913014873182424954008198166282469752908845169527332718815095931335597093582404285620198194248744990969931529993037817712771103491827573413020550743243661659573857827889363135411343420294393607550859028057927740616901448339043732874883458755777979323036826829410596048179170558705705587941275172317651548427716263858485021409688513410555068217514418702717590083494331679610478243672593867335594734518553322099915882347853805088195090572066782580858535108332656659327126523805903960380893982827667626592730071869505452395977119736649001711499354222518024800684720999202640670751092900769326198822527238252830281520077662067184474665022756514049777246839733952424905324621778628549503641011207138775923172810184402128354522924180514810293429903618977211017200065392934072010668068534632336807410105706329921163825291129474564309820177292021164736133637857026924214783025018328789034103686600636829991505976581117227869378135101178114441356606031193848627614514215523814156764937728592266891088409122451208411871603158684301160)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3260969004756770819,295005056854177621121867787,37635663806857926156328,37635807867068273139753,6277865081356184566142751337950961747344009166211897368649,1393966071762452872272037522319671197081749,20771713134083672740419935598289047,1393966071762383533127007692584784856621211,6253339157256301297211545617030865531416419591256837398741,36011359356102146695390,2228553225847157128276899799263,1897368296564417099015024824455505488366338844708515523543238409771565693358514439,45200429350174212777564786311614909613507059079510468387053873,15543241085455704875137665380168800767815390453655968896706889368903499891390672216420,33751167666805282563036241944420711,30830530399283614835536776303386985,4594166460014338410,51427535064794223958634990074331132291153230403721070904123780,25962752021863695313028309848727941,2535592584787088904004961870214,4594166460014338439,1889930460990196594812344627260820824251518732819363350988118931616555740447580558,20771713135295107641551540827726226,1529994602086104729265390968916284338381209,3733781910583041524623104549294,275160580959274943604685319674408870343,680645159032284983361312445171583314174414,4594166460014338511,15543241085455704875124500538941556973184478566645240326285021708017617245546241008105,6277775276464138666825560311807999547259915820766732296702,4594166460014338559]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2424799087473437793067804094617097029649674068690923278685466053104346649478311148290820348294104126692882201093474125897601107214041090559591613475972526732687417171701222520464200246207150749192554029110609317973381752431599519098119340300143996451375642651895873574624931594258667166326837908038614509346737508087430759359347775950289854247791725004002224443645422973235067090764720768635640667304987461581248572400450830494854008336589630466693514763031529159859231730350562597353539764472993258415498552268306634628355400008615373577541822720314124130936000125027665726099264571216009896762996141428883042104108526570425422643276205471737754062156070048438057624857032091890280675112323339166793078520140839154716710020909831517617126634457961598487881856373284665628206403509253415940221132353100235978382939432712534840479198361629962897458686942042812961056301633045681425394041203535340459523130694970345746105071087969595302909717492304035500552036405081007319779534730721128553181869152911041604496053676347133784736141494943212934634958333805471726238207671576211226719348329454452097437335373197710914676869177109589985563812981313850127624629928618742695936741723501611690584066618333702995914506393380044397883620832193674312077227972222953713855392719290455028122292213861450379026143413645784707996343771038185249368870096757955450929057344013748436617342074207855561327696443691739499258754409235695629522357425288468512369868512731371754788303446379416659949491107902146546382123048245342520689831337675466911008834313675316801085307822794894680343627604754909627178098049097342511613821801218097819137311658857018847566423388245791799225402562633373372226841234043508858690930207380719603672615482794640941297129712374526905856945421985420538418062382896618914696541349772755807156652482301772591393460825946988953409400364033106247600875072405482901017844152713454491031160346832922675727963968715376902878512863634127279544227255520082411746109880432352064267076523079201897009922596242713691496426198769850015656125380919647439533733340706188186351724226329729563122619261874036457747495846914599729266494314394895285677954230988473488874842012180361897599363641897204408101366722511929555032467262151654774912487785527250971971325781486753220215315448780729047202402731091891929354005285433481212786029169464104093904667306758497672322497228518613269496331409851359118640261582042245686300575419685754068487416415216266580843494513553628968031071601133303298340481040806049929823124438922021772878435417806504815669862562683387911377639553499751553523461623342484171949542263785825663961700468063893781696663917608416355760382653786861299672650966204389199631490567926229370213792569302419293541511743362635024296444617799574172719378278185734018286653826442254633481221176856429782759921209889970515719271093868)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3451292826074526781696164640812936021216299835716459693778963989471825,20771713103860527412232169717473896,20771713129248412454085742837113450,15482480807717672524053730647633880435937986560044371970639908480309474902662216884912,2525686645587860659281306329779,2525686645587860679074663113396,15482310336431690113750589015570114464829423771136135701505368982536233954508368454338,1393966071437825365387176421834016080831257,3773395991840173693419877049114,27585225991437814779633172836819740,170161873994446093104884662605880501025,696981374102783336584288512229571866665767,3451292826074526796670710773717290497621224896298987875547432920490888,35569538438201992586121,37635880019229707379608,28272990842721055395054973741894740971600868624236961366540841491899032542,5709671415985387214280922161650049456648627167,3333000207026234337,295011697790203145453446118,20771713126829232270789476226212844,1897368294466218809726636855233886894349093028764238005304983948441430488185775103]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 24310287331995778102685802625967755434898008950671269999902011758711390865167176404490549053367384816615706603122538844491845211568311960563227867726832480656432672657698338692409240049092909402840534262817831115744541432694307738390341815385408763741618967615776756140173894356422258401220038895128542629633429561322367193380272879742249532544945636487674285190339184586324990526801011512374336551094377734492610350239174709321556375223371771075561698150293132180979265861857436576596949184946976651406813732251719229177554199224134060242590288062435146010123536314319687013269408747777645500242145819666952578698949095166983140225816032019697444266108765750700888150517789511233808527054591451814144776875312354842445680092135822103862525919276116797802687809764476568537679218238350157453811112210700269583939935219249677190616744552053662632092327340875614091345009907014298780187885540146090740355759203609464783111808728768904890435563626860238697384708218631327251118844006708482595890851682862365829014757452034783136087799480366747083131315949884873485034104756986102809591392358765688173342820889944671448616254947715131610373832074547660062969031549261024234207202844338045622517518066708124177855420158966394555683166421819483057045479431069163021934804894561520866284756488518209591171439938714877491397720902332588686489936941581477965740168852898918231285434318386360472038900005464479242293246228668733181281900674041041832295397060841781982302077973283011492450243557599462411974174605733443342932538396296562012672615165000733993097784705574491807768497739347086367673170007157555431604936045281454358168060369031956736873180378925637263828261981423739749307968438746388232778181042585761177736463520501903799565531035781841813667996379521970426032299635785587432403886287709031400041428089288314558297528324369147683825765745828364675049793302184161154762306584261038187979389157862185216225811422965955660484187907686217382603933109213318936396145325671724323539995244894157974397857512731437039506347541528465562067785726680638374705887371389820801981151614445695957687352150571513643516791394985453762290961902928240939569905241370194095776180198393297933681295531455298729264343094623228436047336905047757058902017716227130129636385253119154246645802195147290074560319551671219838737303020583026619831524025400964539176620246947980180907986052368465195350293205532640238857747463481932510920780460369439928012010620276560539066779608357240383479781097135186937245680850789234376959781640253077956380450135619929981636616463153459619768018970786638859622916975206200443516578547404357957901926352987503738435326804013985300841918171356521308732104297212605692841402124984545554725321888889786857764832596786130062979309665926573569025317819621915159117551562420007713727739753003585779053578631789809159130936874236047427577)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3763492480381300689676313404419,4100212171066924124448875193348,4594197233455866939,58441194852920746943650,162181069709958823165982806009686140067,2416724947079145512409830958253,1524614555018073516660421154983380152689841,421300393807925632531269645855849136113815021299941711917512860851,2535609512847940792173610345654,3773381483992360453135567299767,308311358410288846150575293,170161873717110042143486514976281896134,3405132584229151943,3333061792829809864,6179740461371674628867425977164086840396477243267358926051,37635699906023689299173,225978171401102459143261777304692008290,421300393342020040940359709332538126610061620851530338736338839010,419652880112143506773179311280832920263786947890587668033430824424,28883300214535773545686455465158121,1137490388571315917745805659114979001291262270352565740,275160580959274942571667651546674275822,1897368294466164876654601093700052319071364976909015921246340705738815476160996863]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 25613406200898119737357278765832667316556589603305503437748472305075827598798023222518755063014332170778836491002068899108750203187534520873963239952989836992773511650121558296849455381312540341545632303764523481975934876469966732091602231429156028993847083444638656525851755517029272390144610107887111305469361864478115888785883465870838656988890707639419950162174531625100042762222468467966819500027902405911286004113673433707150714595250059712470047135073309553981901321166916306579874104306216769770329951239990492942921308195673922648137793550177743109165502384407419453369042383076393586897492341686361208592000971248648811265084682792333444932736249644167424626438609075288575873273444868906258642730039096895858655278760737273432174854951272885232768043207758709240016997572732982122668703041048086072400961671827673082110909895618872967260649945933886043042459631983963661105113996667487052401072245051557590673414654215184154986299348398958238157791797824811663269874618727398727824996096904556313398287104690692970177955041973619781130481059563794350479533844129983668654488297247577638608513186093086917609788789006124123915222080677711670182256815884270878055473036205599286651376056977763763463043007985866387000274893138389122394792634687740905717600399236033275301311852497701825398405905408358360427482852479301776266706015919240316520333352081802690761687682049542051128562562289146412959781041959341549590282662098425376170849014557189354104485879549844482027461319207403744557062556896611316203770445184867826813772422192810431462647912975119307409883055079558108741225313704015377977587174493281489430917631829838576210172616261183320918391106212629100866513807202724074962643716020064387729718654968505481288495732532993486533874767227884312855310967376913186350001310379155409372311940346451108269388966748940245057506497220093170270367639573944077124217939540806105195096320276719822628748002789089620145642158038221849214693890940205858864369622443796970951167182887809921827025057420394686936292233814768526648362006975241156512627910372957969403791672321700776107219769685586772507905723182431401742759885014251603995599052995313862917444467991021673003055097884266172620840216521447922155067616232617238839698378776518417057113664304074707820340878855416899329337484622291740344829707930225580425322239287574387530150321123134817582801189979972444529812908972485078386912933929435395997855683298685884478716081450043770097750043673846412152594161464003927851104159307545536867218024775077442734698033468200659861216161214150844259722407272451682364191216459536838575782762111012595428782607097888009482651451836443138165320409889523844107014125051721435238736759523654347670543524117459169183622718772188158639852902684221329799740242087804863093166448889165669640373870937545071549461245841447682785721705566525987017008340003775483824)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [212694735564308584833526041604590151171,25962752079892577412450061631661578,3763488852275532122107911186060,309521760077484973330573014,51428270671633305778416937498026262014371290017575253687346958,4594166460014339855,696981374021653712680776631060793294464784,3397354828373543553939303439249015820029286486966197521197041328990000,2416677796463207175065404614468,252568654493521373645191966818897373001,236615970878133726837543396001729259339,696981374021653712680776631060791145670477,404838718928678071980592117320975815085110994573700005107373975500,696981374021534866810227721660724198385616,1245234846323363366353826460863619618834997039046109152,327693661153249,2179001774795802811204803110884,2254113484646190218856530814700524784461800,8578361950828365813041452345220388591720300772978750966661129868785827999963593847116188558501887]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 123739098559734301949889599304143251084627094816931084430818843131012214291640565661967660507788517275067996904973275773331645856986926592528985677798926175170024712459179974947596537235173402570951668356431144592558202681761726720196645595785018571942027163213164192380822134594387643245840344847572227030289886638453804636257599704306946522138561367529268759945996184596128348252025677694251713855370395772640536761426205190849895705643872771759329838239713425789696583307376757548893007172797251674241346165156757235930483552801302365380132810495155870602375720761821712760705409748156099057840093110546470678917636007317952074226598798931497063229128467778610644144223073160182838935419951569568973067657439368641879074146682158968654646065693621113136429716090997632723121642380135281481380675011662214245921350109727423003439599581193182780533043382999884205432501217589980163007536862829862571848099583570357949973957966221699562912665926255371373868943312198376732502897120442783107724808359500686439054394406762139981191193544498919099662614151871938109643854357291205523206886041140654244023132469803582235254044642972331896251948353168418965105093425389271194508397030739931379912236729748504577430666993267057132253392402689623434732710128935250204814870594882645018521211102498055778480170012578580711080883607610132968036304113786297244258660920409892092369360581393624427238017548505808119151225241079027422940128079238163679476423614390814095633929104863079507353145623951317349097686739023007808476229877050185471905868207937055569445280831150353032155791103097765417645130875794413249096652587798840856051559967840859235694809535171553248782951094183776829130303391426881389668069813869670981544503106337833055521175011710611444663060401521202778899186509478073717078448997011541483933634772406716835945926684746765294165741902239205417049550947663080728075406178940695259140142805781030494785122860922581525867064585675275787026017711156218190857744234724268084735354622204336542777293952925663847999707644731893493649507253964012246533836056343602722958149790407634269658260804527339233805236113104648558969292319853050660680812485105858092139282960905978162151152002663182208663628246103758447209168008400493649484495982772449136679815417910655909537222243918427187691259001215716293930566672233138541168360372934477959325253901411842748891716166174598895841084082089282564896859298839821306389328786428077266908083158800990700139868399706298711507845724081932386748693462130994611972920446541748489194428883193422411138259176495963808870394503517715178296518114757143994233404550074287877352530410200241908353515988749206582386730523460714273884933683617652329314513225483105990421731512503956896291570982012220536369211809427331748794934897505892235407860152533298796536707265739014073896050)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [308309292032646025866487944,16950417572040057576789808327208887007385364638,3621195402294601887,327668424517874,2684411477176920308,261151591571659518334740725,265991279761195515935074566,265991279527001735822715143,126831086305692093717757042921079832640505055671845833814831364359702931040736317358418206,169495880515330683609313323183099521316,29856974738309073029393002677152074,25962752089563983969340706750507344,295010369138117904313526714,28162333710361148906763267141784041015192730428826043165087659124979083746,1889942222118124795939106535602590785533655685364984147140282717626622685957532144,232516966532457711099650902097705212600363235065634495476202949256408050641407]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 80809630757908866436263511120713545293893884144454243041203908286862167515212068256147022061054974363441605235877630671714318066291887983470374144709530544680720925435974598841551194096044568870646954633723028466951591827909015825546989416731987968061696879559844884608265487391566408722298810938405841965485543660050452646981343337955057807916236309190130716731762331762176158093253559379679040264397850392879576611113539279243383711165016311230050367177753937501151653814308625557584018030743811985373022778062582090687735121153621390932436062246906509993321652229028724318764449328675261653365277489947858001902403677147406841983239663842318644852542055429174846622498439312227164800888463819909117190114109334386014866079312086104674549057676886532901981086786384422987594922611991354673135483625180261692212050093827647161552817152126687642372425168811285529358105194708102199078448276042051085796848620810746187428563670910800632724910170746388672724336150030026078548500937396700074666557418142201166369608190620709308120982789200066652746094998796067916946434894815622088649294224202926226829904361017927380435703869666571848327784680445672752248560251385753760648870490292106307788680759896661531606688441809453322485029438502184421956445748047140248153018609033599351650021133590847448081256517613127830731949858318873117855968600946542863466458831473207086699181740522511839935501211151583917791436086663424330473715926507020279818943249758229156102629753727628436069321243562127589303558318409008830198222416325886275049890263857575090293861362991972498414903728917368980354227000765406365076862939174213129963957164755371270190155628973975957989624338042115143190842972645324102850681434394264592394319010720681844759830202575908030813203079718813529435995937462512899845994772765372312502312728808908832823566147930379345377555018720226810855402980298812594020177915656483354271305302103449195618230563965684736145114697975760351266702583358965511477729464187593974335478621629608016858336006352219974081779629551592354352863380604447017940784435723578778759292906871613503324106257853089048029944150124506146980719109880432438191082888980481477900998698846351174536391008389846660563318103472778143477496143052380606833800301226590454462590015108245863511211983406543845883249911814821142990770477778970140166368351522578287014594823612950882185810315924317890628416829208474130905040765922229029700899159011282231445050558469377073207425151417211623022815921513924853125257053319503453487621590601798294577311375895767353164353354438261673292475663874853969895893900805862148899064822829526976985486615674603249898552841066348034561499196552231287110467517491505917533029573661074385022222779331234455001179700261652976981015338714394072172126421360042733709601464271380)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28162333698840808611643957974187086055861219117640836741336855675807410742,2525685437252084528058115992126,20690543876752105810274801710049856,36602664210315654474395,3050424501049752422387882273629,299847991454552811915324254,265987294813891301225671519,151273627123537619163955136656000814971365221247942,28162333698840808611620012731361056542449369945341613160342812877023292388,85080734133488141592878647091749596134,230705837660903904145116087052491132071101407038660488862123265104279570426873,76337404138023916223742715129783151529900389133188487164472319]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3518579977777066732716287755986255466115492278945290786233370946929110135282515569915993500503812876687528363617675909029002790416111016678691300351013353907492951864512863259107985572038956719442186808065097758758351059941365404459154237832198570252769147973588624960565257586247915058862433265422647217940721624261928974011294458709525390973751042162336128258938953852815408968742232296514006630411891799512020112048258068374539118315606895224309515030084447689308057181204727592206882690608711320983120232680875355790297913505662808190628834265799470641300584224662479335712035437773998182155542941052237386259278021852636808067537553883248289345454807059932305332025104982954285766610781457361595708323506784154816510940115594906233889888850130761994656247360119184264638887484177856977595054952635820877064909788407260433748848419921358410712061136609509832451995897471834157990240373973562674428037922451329791161784929504040571925436728629507736545961818678022980617349255431258855615986034671288400984217326495728794633238854153261359254944823101858786685735188986784758737895773350837316886841049740944137881090159343995720980891261895773562694055995937929523426605183415833503725309801477510616236640026699565790238565020988663883998558367896844049351596585192379353287161116958562326386589344037407355941856209807960883588160899763551543408027516536280047906297456170161238538371288539392695757060037013745734215499442520684899318422039097869858226835081754074142816323359440022814116396889807891573026025797439094418551721575004474082932805521155098666907137361441732540863368319477963764224016838526792657074963461823074703256378908222090484300589576915605719704910963649033892919561890208377655954547852064751406571819166129800134526088528111341755218671033317277931795079706280020814902785212501388843578035952074304773374821578139290746043726079836566353351979782570581905673110881990001821583076921689739800356501880078643327700994913993479082720100730887209301456753819308955056194285287611382681160281917803559873872037522846193381422633298209395560203290121427876655078882139163290662274155436510018567226762452272783382736036072682328047020704341520200734125330489062603377130420348482342203961075164721590558041226500259078024651713206497892432513917539947016712007834808078380628567654888935280074239982424716917733118235273489925789146309608982341864292191279065855702162255904979339322665385241111974772859740756041934018597071659435297991303526878033132213220593798840783982046434082743628987427622091714051734363163498271841125033504321186667809297737943875020887246984753247528297846175476066722428516053966270657298758897292291584807903026079540950097159057853728783886975407382412323597130261825640136749190375863731595270193129635580268)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3437784875346778394954146251831931397034767994872808692128852656729183,754366503934771983299778256052975545143540426641157250,2047343430893508856515712272018072604028159,3405101791461584128,3723965442225992714942181813515,332092512808204,433248119991565,3437763482783196941613729315018831843764976592730178584476383602748735,3437763481979139408271832790135660251043357661310143624953220353699252,26444811224899066454867453616423999617277271715307416271846654190964346840879722605383687009479203766364927270496020170485247]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 97224733638778585597769301456757894090556915042916157528745330948675682855437097968770933327542731979833520375843759035311127637411964904455140855179691290217868174047268349384705881195819260802553996891626127216736957264168060378086605293894640810363097641869015511044192723263466942471953521230839033332973518591601887955519159254796539933019756721115762286095344435154586995107845515039903360311092895515014606889120276559000320709588485902384505844058678093674312484727970448943270662158735004075368325074381898163273701657327188262430735328871698250394374727707994254889426342624566449651015540630744610683533958120525317918184633278442876092280447399901782757568167644932080209410975044000129197466316910735576799232799189279432019829371389043800612701270917591434326362898168666909306817492276421436362596311568607549789359939493861682276857526858544014193147018976425842888173783572247319395831260801581126480293010570463276927203128328217552887028563841638009319670627447466292885272837414946169699774354381474912135358817656295034188326066361291891523608353176095013149580843939802179480338592546878698476119675263092099288079235643373637983631305708613173014896921564092483362260600941433298675065262901123058776355344193826273330039409220743722824233751249502634535096052404779831775066554397595181441252990176841960858845087747945350700691884452917638073159359305646688810892390169638645165687811239701456491036700945704739636716765191483242059934168416622826081809530022603658595282736971671444825764793672726029775864926078539603220044947015898540831304101044966473605286469590743844964358884906912760684919501750961574064826709909151394532695030134915103671716046486922634924639455587677861215628517452796322913666044644614767414276469190032586228205003130340010115101442570813930170009986045771178143729389587533191198339211511924596692176274689842617793109075488540764486040839480801333472240632895850598936874792572416847062110984727338197507817049740919282150487956476008233587596327924704280201242349647620636238180760097249658483328599279299035511693983272533588548535402597139218450592817146127311710795717785589724475785303665138348722605180846833286225482651099006817700197028854605141104106979942019188809992541405694251875872943554052429695801567535747784424389806839180835763878078919871626381809673726000616801050963425255260601734210351231720072265874038765464792079858032199263106930430398455672181696635445905970053074416564265361877986332410469263558011238002856935506000783317865077154971334035774701373484016300473161416579937290174283552037227806871811229268118096639843860289293935268528254759739025815904214543127099495279367088343989741227218417778047525514659016329948828616666806197343906446382701994921229811454526296573825100132389596)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [272040188702045547884981784,10385792154261403776670171677896218,419648862546281636818462713031961104616787508601471645819276308103,208709485307637860243042913879870746249,1889944935995297201707923611607035815817774877515644596507123474513959747171331734,35569466310229545758359,696981371668339547112164735780973986852505,3119749143249679667988829712026,1388480343036021127503721462058791622815392,464029343231649,3801475731665137314,3909335605877943973,3909313611885719208,3909388382434504363,3909388385120890542,481642735677103,4017487970317315761,2720464469087760052,543190959206070,3909335605876371129,30108635386924524416700,309521022117658833593446077,538793987550910,4197618765567110849,3332927621004275394,3333035391398325956,3909388382436077254,3909388378676408008,261158675986180504375537353,309521317409705596817256138,253900693057180352771141323,3404994012745969358,3404994012746493649,551988125052627,309521021829217316309446358,309521021829358071515524823,393660598136536,2792522055609626330,3404848873453006556,3404862071351160543,3404848875600490210,3404994012746755812,26861179837974454251239,340889142701800,464034445012713,3296967015183101675,297428516934245598341312236,3188794843964255982,1822441184408178196353467166449,3404994014356582132,4629973125887438583,3404994014357368570,4629964329794416381,4629973128034922239,2900529283439931138,2900529283439537925,4630107279459364614,1584749446703605406305039691530,2900458905031945997,3332927624225500943,3332804475701964560,3404862067592539922,3188689285478362900,3404862069740023575,3333066162691518233,2416674169685748197033971167004,3333066177724296990,3333066162690600736,3332927624226418467,26612115992504192394536138495110949,4629977526081433384,3404862071350636331,3404994014357565230,3404862071351422769,4629977527156748084,4629977527157010230,4629977526083006265,4629977526082481980,4629977527155175231,4629977527156223810,4629977523933949764,4629977523934998342,543192569818951,543192570933064,551988661923658,543220756852555,3441027209423040334,222465965343991384744144719,261155133346521670568652624,261155133526670053709983569,295005647204097173703241554,27747218096864454389587,295005056800169633320152916,37783111678449780797269,309521317409705588227321686,229723652944902799149248343,20771604159083880686265386021039962,309517479982482315373719387,309521907705524752689803100,309521907705524744099868509,309517775202462693835419486,309517775202445088764473183,309517775130387494726545248,37783219778036588031841,309521317301597208548683618,309521907741557939702280035,309521907741557948292214628,309513052187373504032681829,309513052259448690256654182,309513052259448694551621479,309513052259431098070609768,309512757039468324679855977,3404994008987873132,3981597727599243117,3404994011135356783,3404994011135881073,3405128180814589810,3404835679313473397,3404848875601014647,265987294922175630145367928,265991427100947726281355129,212794558642941571084332922,265991427100947728428838779,251482546378114711788466044,30108635455098540699518,267204780931709796950388609,267204780931648221076172676,552017923551109,552013628583814,552013628649351,552017923616648,552017921388425,285334240503034159461445514,4269929250501963659,4269929247278509965,4269929250499735439,4305958048057798545,4233759698275676050,295012584026615990945001363,4630221644776746900,4269863279804297110,4269685155697143704,4269863279802068890,4269863276580843420,286545526587043738820194208,4269924866682531745,286549955228785302863785892,4269788517574782885,4269775323435249574,286549955228785302861950889,286549955228758911361658796,4269801711714316205,4305962459794517934,3188794838594629553,2540322667446677426,3188794843963338676,2179001769039697793960267755447,2468265085219909561,3765255598414245820,3765220414042156990,2900529273775861696,3765255604856696771,2139341748600321390945778544583,3693261764239568841,2900458905031684044,24794892297952102756302,24794892297939217592272,24794892297952102494162,24795396701117885362132,24795396701117885099990,24795396632935279275993,223678138114639618760290268,223678138114762767283826655,223678138114762767284744162,281713661005989285024935909,280502669871779273676959718,309520136601859309996355559,251482546053851139497537512,280502669871783671723470825,2540322671742037994,3693261792425684971,3693261768534929389,30107626648762680127471,30107626648766975487985,3981522957050458098,3981536151189991411,2540126954376933366,30107626648766975094776,135596509685301224903184765609305321468,223678138114762764062601215]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 21047540916332311314317385997413286202920969127074006324664152726501262390211120866490315804258102047903072964194040126899170379220658771692394202600908092266491485628760778965854719529009155487656001085310658849521614372211050436291698180509985500039867010964994921630414591717122936800958248015221608644239860413348191506308531906460665380432054514408108339917486403558243558531703953113066307084415494370640698868186976713900596445072488113124130915837093665840592225642705729454628065551943063688097639805973640309622549119440903027581709402163427823477577352536199425874596722496989824539408979474833244209584552723757596524893714478594195156744919876741472356212341276408380696107401378050208042115198901492308426446644352218097003977587611192138278217908910732900816438485947634117459679499395994632158435184753530764744389587118590242956434390589594440169040988858160600569047823127309842778721542053619236993722709681762368065001268629519695593917361133609235952071971908939409758825194781640224756585164190745465243305973532570251523292582750129145935361186855954149118433098953528746651175050125083223352425900964242612542694587492967011116648576336337673929480997339876362292865749574267013776516250106801301751245585494633658366724271678195254061141640873149483661391376936511177687161406215071349583563465281007997077151630027334912292753629954838192613155165232140897737393922755156837782175730912312325080351392140721438526399975481979273218209592464077670779881114247811734403457502130665715495660659919270940665443347838589999196842129494842070001242449486807142246424771055005482460654327944503468125242102949921673259396565469253735334820386062590854217006295936994319856143585916493185255440076828279779804260819477640646503700729262992858816107041449500727478772351664552397138985678614956230046738769045684893074751241153378621168783641358152672125432825744769569196583114287416384135171036363872938856759811920474661379872308190084290459588278069056160752238884935408748389000578225791947452165430695720660345661519782383144119171157585036411187864919892202364571905046173626803496958100720479401559790613317069963928835705359616020606195453330855290094634297997081084548340079956053158774596827782195921724494998416838426791757200262206041211010723046578009032559780928809572967886485453540872262079833410696518073542948993114246722293944615159701478717269503048123180591154456549296053480330287057826458519481409179610539674304042636426039563055217337954890128143674419108539834469465518504018322206580466588948996104543062337136599514794394133419056403921742709595968911884909136291768618954915498728996713267256183703568917702673646570152102270563606872800389963965210815762631527561147078681558412237730684986761534514042129589711138040383841498519693611534754172785524551673223775781798473868700047888565227944779136116583093317828777489227949041269405117321034705116729332163395149086453898558326558184457136589208230946383999831045659645612598369352351570005083122363335089947981801241228376468292111836625252243207188888699008288804530677444924567258447920718283903531328020613834260907439023942236141524952127313738316476963413878970914395949572744396046865038450577167978610052863111943673799075758652902170869700834622418191809899661315527480000740949893663405031682810055769981442246389306634240419737631898749282836454114622956150229097161080351332476450512878534556782017326334892645903006107346814518799951907246169982764680474605491767113564009011197)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [280502669871783687829598208,280501489100014571170836481,297427631382417280946876418,297428516934219210062245891,297428516826132819005353988,481642737184773,3981663689977638919,3981663682459217929,3981663689975410699,3945494157615575053,3945494137751351311,3945494157616558097,4017692479480082451,4017692487533473813,4017692487533146135,302259497161586142177210392,285334240503047360043429913,227304030166014491901702170,281713661005971689616748573,4143764709392560158,4215875087505731615,34386910944130993795107,288967807336567047101919269,214005550966207424288567336,214005550966207418919858219,33945342142012089970733,3134881389465743407,230931693140413786476228658,230931693140550125918072885,230931693140550127528685624,3711348761387053113,288967807336567059718844474,4215751927169658939,269622632606972250363506750,309520136673969689182351423,309520136673916904034283584,3134819809297477698,1709724839472539217797954163102001209880644,2416686261009979831313793167430,3188924607005864007,23761586234516103376968,32173914188796843176011,228505427822291087000514640,228505427714204695943622741,3981632903649833047,4629973128036495450,4630239236962791515,3981454775249940572,538793985323101,262354761052221473750298722,538792911581284,4414040056906133605,4413934498418929766,327661982068840,252565408783059526209089317257400299625,340888605831274,267204779508510738827096174,3981659301863239791,4630186457182515312,3981641709677195377,4630186459329998962,3981632903652061300,3981632896133640310,4017696910007611511,4017696907860127864,4017696894975225977,4630186444297613434,3909584115639267451,3909388385120432254,464035518754943,3981659314748141696,4629946733313405059,4629973121592471685,4629977519638982792,4629964329795465355,4629964325499449486,4629973125888487569,4629973128035971218,3909335602118275220,3909388385118859415,4630177648204591256,3765255604858531995,3765464512067809437,3765460114021298335,4017688098882203808,3765460118317052066,3765460114019463332,32173914188804359434407,4197726519855427753,4197862859297271979,4197832090420261036,4197832096861139117,4197814485347741870,4197862857148477616,4197862859295961266,4197726519854117044,4630212839019917493,4269924875272466614,4305953663701495991,4450068853925097656,543207871951033,4450033669553008826,543220755542203,4630243625345495228,194651372189866627919556801,194651372802360576362459334,194651372802360576362197195,3981536154948088012,310712679785004512639496401,310712679712929322119508182,310712679784986916157436123,3909531332636324060,4630177654647828701,3332995813542211806,3333017807532863711,3441165780369027296,3333035391397408994,3333066177723904228,3333035376365023462,3333035391398719720,3333035376365940970,4630116081994838251,3909531336394420460,4630107283754332397,4630190850398171374,265991427100934532141822191,265991426992848141084930288,285334240503047353600979185,285334240394947768404553970,3333017803774767347,2900529273776124148,2900529283439800565,3333052994590617846,2900379739120742649,2900529272702120188,2900458903957942527,194651372802360575288455428,3441156977833554181,3441139385647509766,3044734649991180551,3296967002833039625,2468265085220172042,2468130931916419341,3333066177722986767,3693384937729437968,393660597940497,402469307429138,309520136673969680592417043,287759176700890805498818836,309519841453954130643530005,3765460118314430743,302267467199971058545209624,37783183744840985620761,3188911412866330906,2972668238117613851,3080825021809439004,3044796222642991389,3044796200899719454,3044796222643253535,2337513710559445538330243379489,4215751927169200418,288967807336567059718385955,3333066159469375781,3333035373143798054,252695900208876776013213993,252695900208841591641125164,3044734633616617774,3188920201175380272,3188920201174724914,3188920188288905524,3188920182920196406,3188920188289823032,3765464516362776890,3765464505623523644,3765464516363563326,3765464512065974592,4197814496086470977,4305900887143362882,4269872090124398915,4017688111767105860,4305962468384452933,4017666091201016135,4017688109082423624,4017648513778921801,4017666099254079819,4017666099254407501,4522139652303302990,3188858635233538383,144901349133823219849134191889670353235,3188933395314913621,3188933395314258263,3441156982128521560,3188933377059729753,3188933382428438875,3188924613448315228,3188933382429356382,3441152570391605600,3441152570391802210,3441152553748607332,3729418120178446694,4161763684406014312,4161781306925724009,35274102256442300445034,3441134978205757804,4305931677227495789,3441126189897167214,3441134978205561200,3441134961562562930,4305949251964776820,4305958076243980661,4305958076243521910,4305958061211136375,4305826106662465912,3729365358919299449,4305896488559980922,4305896475406643580,4305949273708048765,12982267467400806311717228552008063,2079920626715704056644019040641,1584734937823747352389596230021,2436561007091750084027724607881,33945288105411482235275,34979170574622059409805,2436527152446596538720227438991,297427630913880183925649809,288960574339203587943444885,261158970269240612908380568,1862017788374426322114429464987,309521021829217316309971358,309521021829217317921042849,2535586537648440792181857595812,2188929472002606168336065114534,227302258882196275537260969,279293744088092273029689771,19797097653767791632988659221410221,20284826289905448847676945359843759,222468621639056402794033586,227299897410698060177748406,227304324917506126621847993,253896560878381844193489340,295012731402221048802193855,261153657138559822728278467,2416720103701300881718806065606,309521022027578026697699784,297429992673582371053253067,19960169120815644304629995424494031,178940503226575527728787923,215210638998255837792580055,222468621639056406016045530,2139341748600753815682359767518,2139339328978659500904604512738,214000090081355298722165221,261148049256180663871877609,27303343091059478245867,280502668286327467560153583,166828499292906827820227497280958902768,143567333845580147722294597092966445559,17931472532025100451799034669969917,2060181287704068120257170518527]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 208380225807630831980981940799507615587172354470162602962266880526400962038412341040178866620360807072784284784738788969283126889575012976728338811825850945480570095738675946537510280255355204888866286508194921182141406881955968669882633348335157877534443199473527345800288408224106593942613624278407789473253772840835701992145266566411073255032783666852243897684960232300416145813163716299062857370759523889229710810679962224911910998994234172363411728209150250875550364770261095847131953981447632103416049912392265404442547352606198309732908489838624223676321010632274978208231850830781629043505064101934297199399992680831892335636567639935480590407951260553214942152118601501788193848433948121873590288523746647486240481980395618938021796667742652073365205839663905803530945135200980244452356292066024570557467324514515929274608618029774764624143606089070265723171338224403409055053695275994742256980318960072471858185633661852585344433697444588474128558089084099566266827486802571294123086420034991949643197075062944643142613292982031568442073172162072511719396332657566559647425804088199257187642210142313826122599435254505817099372650151602549271322603267947385548520190427421639706892170999686750657025023773441258640020035102494121896100898378980769254087852925809003689016743639546053987995512729169801051718220208502415610931761885031346792985333660681732357158931968894334382389726459927719490002325674371132264911161815473526649630259981610209519538836782545525439117538399201020639309220473015029537562860090748255702743775065648847008337274988966890297337257725283057051817024111520548976613743728181100161526051341932567290277090006455158541693757969920303042980915742569731872388326594494358997542319554282785962916003727870640118284909859326496466105002698736417315271582760144864937471233455772795301720126951400465940180599273977145327260437810905453759315923983583805163457111841460347376974954648368987964533671254506402705218630237828573529635568619037190623851365503883442701763876837035812824636926114537273503530494520217590172376739282855265614828916718622837077070213893125540908598580646045339019606855689680144250889882673341063402680094410079467220577291005973330024822215467648832728607897917266945859141199654301350142706026802585123783925126777533801099066114658952000405029014425981405040348288379025986582463251000828827597709265702188267439905396090242678611074569222483457795428971626116017843509593357351708385003820422889929672992578789563192666110194182467505660895756942844539849565323205134529960057362356636484175269946784605448977247348613887023188501764756509526176413949927527366878934482046735147169280822534937439160081380903812334111868992267994477956719169987734554745163317599154365129975121719518169710657147243916316240146532228794311955287962783382283913545556849528937644859371062688089754980840099954902138257385766993492607587023940030732211191688110991650420216740220205903284145688067149944955893866555329131551955400625799354323881109328943115657340562696286946322007831859563763033178690455351425373614585325643539797234893446210418177468511187273225153697483771137442128890022605289545795985783008445761791510373428025716287111501383801031123764485254821286516040899024537615468724664681347592595010136015102703418692853275444950332235589042721911937375592962373176287393848640162629639748993050281813900283462013634768160133557231042598521546621351489662350789848647287754276545454435212428438225211762404924771259279099548804840034269370708571599159278961222229787744838015986661573723057045644934912481970403187597799545698435984429387837637682378844514661346801998050893477245786325228646969339056329249122968006597373796377186216684586571851602195079163986616166662405303879053524988343907195371135252055691936673556071422)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [17526062023222714032383129681834497,1328608592659095868902732495505557891363332,227305210361248067991777799,14929438187508089520926071361909258,33945288105393228624396,2179035627817570763241108288015,2535596211121753634608466637330,1393962747637560196879402538445858148463125,5296681772118077889846973884838150108131221985583442637336,19960307770096206695849335431410202,5811884623607575635832791460071106515298198363132609901084,267204928253599367701541407,51427118040398589714932668124197580179456183671387227595354680,4017487970317316666,69792323650986470628474871555748905861471827276347,28041321078955369509439,287757109908769475543446082,20771623968550035493797628031808068,2535598631334360073257549312582,2535603468218824695829374120519,20771663611648611601989458031817289,261146573588835516111663694,20771623995127216659456479262945876,170161468177813165923924059079623651928,1393954106114065040293544507804626042171996,2535598632218290407786259165791,170161143768267149908631502665356948067,2367204931050850553443844567652,35273904049691459269221,295005056259511152869814886,208704292347160039917607896424129573480,20771544684762912596447036462609005,3451284598551642012118139328180346111000544440045813183643589364101743,2535603468218752640433017270896,6277850110828690433699075037393116337434977442547296252533,34536322565486465266295,34536232504485276037753,297429992673586770173768316,286533720436622982919664254,390028974789371982714950138765269224334122773172156115069635605119,10571228424746867775851237815301226152680108673,2178967919116730649118830899845,1524572014448781902403053922931165847302792,4522067079435596425,34684058707055683252877,8519837540881466072062855913547922577394643598,2535552680641041085551484875410,2179035627816958242905461043862,2535552680641041085551486448282,2139382852079341359376980783773,265991427100947724402307742,1465838286044301806773513761449,2535567196014765604528758207149,1393962748205616195613820747478534190674609,4449939106989617842,298632867258570470497596085,20771663582629964478425108410544823,309521021757291681923478200,2535603467923100116571523134139,35124870803259837330111,2198842661361722366229431202499,20771604179638571621174652308566726,163513948826649093879038051512513999561,4017487970317316811,309517479477901026290971344,3451187500122290870337126951782737565180089141340526565391071351550716,2535523666421370264075031687936,295012729672812405223928583,37044827386399963755274,309517479982480116350464779,11419310151569971976482688010827401681867223822,4269801719767413519,35273453658931121894161,212693436687781860194491609760652079891,309516888839801699788665622,51427314098051403037799634898981357948358113723982486931190553,2416657242362676021826424550170,20365975776477002337445484609942301,30830530399283615339979516988207903,261155133094205713235587874,355454296132377755504626546890267705647074020477198931366924202789,208704292347160039917607896423324267303,33945288105411483808553,1039986664815961096132271329015916470612779,332092513104684,340888605995821,2337443590205144230533671564151,118874400197759304936307777576922816677882489429460745886683666589594082667515722569561023,83085188219319142924822189584050435017,287123064924724094276169424281807762380,13738544065495780246160418474175794440569500625,1726891579626154928148071757785624976498248011811624218998397418243422214112621551,13738544073474069125600190647202798552849462257,233958488471912458624851263858265830388,29856974723800044570442618959868917,19148902437564278814242887327298557,33751197348356285926523770812281855]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 10387694606679726416023040465058005452797777277499812935218236809819461110754243182617358321343099408232972627661133886628838147435565693192548151479284370797949853368052704724437235593365538232160862623212679594295499714807350122051462905392734511722108598346667656138147766956163410359283988005587339886141936232527774820985581069367641381529060803625197912929463667597207061462044528348053579311042533536722779875095432493749861953965566193804490479326959473590866946509683544382429615624379295391853794695817162663990953219345135003704787903126397145181863914914502679499542661907950720340435219979290224755204142030474650914882397192856162784680113102604972839769671070046683326952860496659071179739890647258142828506262862479458295315915256129456004627225479538023565122790221341928932380144096283010682037839317042407138525104654763230194638025670634795909168590662720017982955146898497306628620544637222974936949078401402366940524752428368520625559912738832047110377901900878840403759336367655408380439647006079357734616132514811278813340729395436838884130615381145095589568480361990866104498354289176953047686622907031145876927118619911958000573719785658922201281191735948923567697905886799811047463522262328595510743390459370705743590379830566207999556368163875728886790443500195419382582109938621626507593402003509690218024775477850119892669167028874071901875645112004852398829907011903144298095181735521437164146561639379891901078833103407076820591473900892169533553737446451327569391210512054531765364480774913292099294615786876993895586855269705794076886662246375969767949911383273432885091051918363868506688996494488851120960987563910415350226021099757342962915254817554880297112221881726268391923513781242655149560688687602661299454519231072004488266522416673790767061106870231511847432390736454342440880420563846272349432097241572777533519087296724112014625706473137644421252472106602182770580138945080868565923291497376939538222893450000814271355099532966101630931521983396509803668583515489390432832859055396749340790652716884852398190938532631974562431272294871269000772567269071281916129095183612518094672532228712838018980596812576183102630186407552709811682926347286172410290384180005263871835506024229225823591951973290491627700517382945917249759710030657718807188960101714103287279434404053524330317281360982581508025012759030337871542645626119259015103662541124724240732491122342055674311166999696153580333679574191642057895800191143034009115142474114029522837201800631907807139597303685428293244884416640283946839448112720740394487418470601016381336564878996632949578075304593041906066851408237417481870707696124692971587975568642855864019396767773129585060474639493156646693526184873470812911547824200133822791471003498401589221473740636721972535144314829728052502871003296072654484646741614341318846884205196443955052874968824098601037627953674841745366395631444345122765260779307662703083798382043322092498674783966690444950809544141684737227317374401057575820542545987106196535728038610550528852387273556587598733382386842860764122009539258601945450343134731762106779081309703774014225644788734)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [281706577618392367849550889,10385831768338971542009828029903923,2535598631332954807236491752652,28558900509164714169729300489090253,35274372424055123096867,3723878399419406515654096598501,25732689792307539703668233123207464463982457999526233612338385730497099249,2297877871589615669211180840434,28558900509164714133691718383449595,3181655505565999856004070903084504285714412725640854207537278782027263]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 35644099579516688817689761724841972863607881210849008541954825143316313151109365299724663004881488288885186347073926462897124833686455444999894908768052235900693055470866536945617432979480325670115600719676531880594305968238823470570914906404919415590207602311807437235553146330779034575975392049407175293138591702497889184471107504478659156431394223817435179116727965840796841227488263133257725183864894960796629134357736951319077458476489501535173616149106920680529961032998037417484067985435466121952602983373864262176877829021136429979273020988692972688115580923794643483102917669111793168272285793431807257528096368352853357430257094712453139099182720175087230281231850591032081264243432097482723799843878924150348101354624381780375326806054267233077378116923849582465437356273262114352033849706592088600735578738041722124139414766900573641465979136198940684010101135277691195250803662889692822531872194615632933673553315229391721491661060275670126374847090720460581812315381058744240486565517953024346071034789479447178964387478316251349382600184580731169180156939833399532088472527915923513626470191113586885831946771627630345414798469981487110630930118101256037719869575530163500958899799682386654680764916552175250853445604147085639596118633812524357279826293250222602058854938217548589173321185374821453410236479183079802212872507411057904588094428451267075616445111833731931319422695081216267366930800013537733340420188601360702847571595969853860155314502333974206864336611314295427029391457112146131613405229675984314889142003471787531878627387786594041829751965382427785430800018822256711391716857207229669306126694944185896619007290958036143055555262786817445949864219036361103337511568186422260953939924297469999025588106855244507128755482639783711474996933275462161970009776587240354493003021292882055928260254218108987530239425676226009344213295823912058812554410758979647365614683126381690867983883200707121790882990481325360680068519811043333817452506903022515518257748711656046686917189497807160326742216089256854909548551306906807303869307326904017444887216050940980299709602520062610936713084018149764658091466126432872857750212658824422413982222874924697951244737141867999138873728191357183203817808367591329547127985022805501549041316517478981291471159508098627805645489411019653217863587997735695741095159752582208659702612529067019932961091229243097248589153888451514338747762229712203108267791199579720123396524128243976974261172817014253142334560232636905096712163712834521117658143114703352116242728897142922648543978005290715465476028811397893345538392744096711370270341497370716254892139374603015244157963113582134793100841860549199534498607319501588001034384449522844074969898387522694395767377447269323615895148157796114797531225699667104971269036603676720943390217460765350622510515076326235497101242029007255119059275718)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [13418076396514625422042429351781318482107720584811819449869200236308260897089661646342,17850550866327872476104103329412619,2060125674460034647933258839564,36454964027177931060750,3783433712218764044866278077967,28558900489821163078004112812979728,696981374021534855929304634939154931463741,2047364698541481035298369606952691020641858,571739446144317656791329214364063210917186983810643576,2254113484646101083546334440602290145605244,28558900489821163078004112812979837,2535528504486714880682568463998,1203363411144443282389293368076417704146563,227302996751809671010334341,4215789310565004934,309517479045548845933934227,3723878398829110705291095979668,680645161547729667905055652140372305393309,1203383350537975331182300942282685817435825,2535530924107241687664913036990,1393954103679779698685740509165739033638656,303475654573278418782074625,1393950118429958826380440399029102621767429,88401856744210458505897465629551507264,1257898213499792208667982182321,231604941327348685129212423033277066430118445912328941487905687608959513278463]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 25306564852314145561795785424957058344442387709066908375224816031415538453513864274644075022858220066055555529736521981674635633040637866019833559925521582042062608757260215931570979723753928484364431071478649724091564610492826529685188762725743171324454189048992866235541971319586825878842721292580765696383208741780102538023710262964450170053281842635549513736002613393723520122016802518450103942494114731655725105380041598207597805740375934487581768596882864047593383651701200851963812026033079469606175400097896442549716993539852611884716503192003024634998759483953949704891959439479708797449709496876643977389702616513520951686199216306055628047692253940027631693264783083165151584849489073192095034271589542245288060570103333972464783245858338125277894957788778944659988180934877270206054444027416756771610813256126599363623152605949590857256288279794264949249541730155176973240363145064370480600688615358626169667800325182004759574293828548745637893855057512736629810949492447426999208678271958943783026474647333880350568538444207027445694411912726960214985781557353965529584328673215581136990454653035854409780573386278553746692820856660476953000570919739292361061953071625363013827775053576903490270476841815836125222775194541244248511637394747174305141769828140040500450627644910558158656369938808795082455633160431705299232780213798767899922440792915868857505423620526461315965894540425991735554432430607116736344844523692087839099855526036118751816523843327101366844949484050032495269488212606138666075489873051004315699318871652849803799614213567800389619357114888253635093092598604620818724546659524242044900487294493449887406686399497116669301525346337143047748615922737442798525726765031077891072335129504790430301855114719947504513198178598506499534557654746720910296673266033571246815894978313786231586281256638891322016501465025301895062704496768382094791608825453684014558246737717457090958797964569054469935532262071251412534856590311904654881488149306509160400823215442189026086464120248294730838318153836261266229642037620137910382868728076723883394796812926499510784672822500315126651035976594274380026344899939803651917196979771240951630419831694581476252314715027151608151425042568190172203271680608261125774865134438968547443290648260039180320119925898340560332363269986174130851831338564806672963524562558482131675743996597690116389163990584181725115149275236492818584176198927344712067193435036649449065768387386157373014593637365460753825118052629842167387588634410645911573621475535699457975855778975200265372056701212684509707050702383904804911384738852582656792415829471370719648968360745472595706152006625931405470355449267740003621695032533115886824707799008565378504329427475885442634850292085298929094831620755259432793875568266811127348344797413474740333996988149642347400)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [98373581998796530719427882799723067474,1393962748367885433997987246779476648933486,1361635294012241133765170878357017942282774647427358296885308066052486,10304702164991035805320445764057483,17038771241278911402116750635217791651627547021,3783299521305050677263940303246,562761441630642946116176415578398347573819622910900636,14929616412183102225111127906204062,15461623939639070869910979184349871199418276680100265597471093233052760522,15461273448813665143089673844284512921056523217018306235219556993574844886,3451274714676657119517429182023148175376110386302347003672324960434673,6275215701406944070106032492471179099318980876921582723085369928404965369105020399060287687703039]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 672318493915395134045891390526990008912071400818872607754636780506542752539685876056524285462177240322125611551173721532669927778404057092422472373077943245504747614738570789926829154916854979466402751809521618170543498473398657601391568847037360160240096474216374599046989018504551142534380683873134580266921131091367109204905809905472081320336975663244209954007009957438108722980481489712369281531358477916039334052411196435717402557440636585742851147491682437863041131807779395464566282856152632000946247096683683822600928019246448599694443802194922331813245191834428657244763077994381692860606620180785566540747576408581110361380289069273743148613356926122614197771950157599915383410006138424166749590964754861773220297498041497931157962364062331682878914630779936635225747170585150408443194971303907418268850946360626887158729350391081248508807067430872172773479810976828521215429646593760924135335233850357634234607485153715763251946531245113627228313769871176457766518937624821058077524666948615249668559666194892810853359188073443497652466446719445618642664446816431258872111438580659724017670919813681604866187358654921638709699008250669740121995334400199028701596844754937629801770459861471085738377600874178039640233644039742588407888853745320252785278918768542718537647114540216927362448863945567724396187568676046500095466223050008450804939468796538849396937852305380513990668691645118817939289436849717662270130001425544960943638723598983268559850891842953493548540348469008108904604261390369178137190328151432704198542251827023389666377573774232154086970256370545784805369479246419236347554729284631479292597745346934491897761405519352845058296517367867136322935700449845999894403965719086114146804496256196906875264856090414571351178234687089761941937348547737124247574150321523711497473010393778982362257468459091438205817943715753585479524243193449988772736267995528241336476593233820493117956583466271423576570509758820027685887733374011117550653632268883649109058305775932285957331052721155856566502532067231149842660755738695165655067294669721661811200450156230886557373261426436622454260644553010008997531434818410089365311127855253630660741873458225976727174518292095697521168412952920236647590191028082396005837914779164060037069480673454009914429747515488547623508179582217569671574222978075957901673519833378368981809796429008875350507155324723483622518258351282502370585774345324098406014195297809614835380838302025960882224302338834351208489904817991432095333834584762237283320601695427723622634413325654325161705932504550354606771039781909925903764996498853896761588941711480081415317226187132426216720208379609681885841039200890254259603220697659714279887280096108164312043090936505317840795074374914777421878965328272197494335062657223316)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [309521022117588448206273036,295012730825764712262679053,3496093804675423790061449001554,3451187498515377259206747679876112425397044048296116501876392191670884,253228318989209752806616308317693295210,1862077027363117149589393521338,227304325025605711818472124,68697178672112576322855961288889438056367640951498,1393376888489997740321417292913052632139014096724830718726427904042961302859954904,691536856150730518290133063330027249908461,166214843920430164697391308439380016623767768387554488892491512667,2188933102911955516578702474076,85080734083956028926717007268005559137,8014457862317739800196613400778175367350159601809910156834629462810738741892243471289,9410780774094146395737847299335694383659430362938318617361908086902164645469307222992,2265004514635143648297930482963120938236885,272148366297929045569043316929938965508349413922982128725632340300960689973304076604955783981267266779720723634600959]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 37767516930997690920836383874608913926741593276754305405996768510307451016831764299858675064217438753919138925578362419524086297021167497679554188151488733646610356486644460239647436863145977596502433961718485536560907974143141950465958092186289224942209026941383663048030250523131824701465754429750546354684802317905548922995382703955132103789243856878249704649179898231694431368664563912242865983740567860749114924818284732869728328852314333700965658024433582438131078191482177103536616281274300570489207222290852651018293343146848788722483778628988515944014983264181312057717027224888093807449192574531480888570447575284156000978722138354611364444481832216085514810958699811989339171540339851537545253417509278960537099896469064257019496321751159538829209031827524006176553212719717378318205402578795899368998766145892991108205694927184926064869609630538267528982047435439511740990755611579394493428904658062188842234673541390584383582082244555378917911686065724004067503862475164082873852795060990699535413002520835369982455057331505392258200690142531325728672950712258319360029984795396042558832732159200778803490194951829829350156047897258693098538842173986458450211813086688598276662925991922865909363682468805171313704048071242710983850192930933488529745959233609374264423760966912632778440038504735693487726025950284238110179011354321855408034721025130264593232752891117011713453044508867907572158672816536107233271448635531515964259255359335648800595279541085243673663443358638909633487346086276359736400864202909260731565355702187652086301689037270900023760424446979356249038371189230479784450783298907095727137049212663043563549620817349215348756186766816425120337444478642992204367681237751774974758662527100798595465610371683852158148474619228601080653624251212996931198240348744618069120400716190056514163867394649493952855000978560291335715244179596321403698246314601453069751669448961031892136044517893808195559575637489978033877218577749527470850903151297402215002623294417831079348958862479576188693319330634854516705162576895716955328002207584125108450299603244966421814204357424027310743929937877168079969082502371472640811941280238150958726902591796583851208154357985414136813485985264360311728923798526627886329802450253621315138281362792507276799140584397313615605102021945888486070355360821352689394781896808841256093804788519135075996025868339324772000281065983538472783899938654321504980473392440942738206899320318670719535630178313779466277900767388895065894523369169326812045428765581477723046547932115797091535628534466409154811914398548398811089873781040584129737829156929027265560712331894237444204895083467431543221230544542511322127274267499659955647216019913758716538051051873194969556961267680018100755595789966210420060171849466381077618568653134948638300388675417786169754051567353081149889570816540)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [85080734153315734698410127704976276593,14136461681109218270012733092239429440056814677825373737856919344213605596,2786536641301138179437971793920804281874075833701053683777962926784682337396800764,285334240286808576361905427,18743006656268116523824427928141084,14688641868265376943698280068601253368121496552202560349831451054317190558,2534490069650331931581373384698886665224114530779630030211687895612838,148374075972770481306538215515106558217220963873609058319199039163906080062912,3515148513262270129401225077182260143174875714535682125133082468093144633548820963245462929810240371533151702527565755078620055353108133761871681364611184410111]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 673636242259751425929030939010546193861605428172175109820883545684608018189682163310721192020012683577981914496441001564816098728813616938904803028356657964684079515391662788976793274550302595202626171616124984359392293449273307398133033587680320866426678801810775202556189191438610262331869896467248657189939028201033065419009474427138777105599185313570467737651591659459768416302442540290260393490292034238264730189686418717561307768713318348566280449044139617736730238906897080805669788979022247578604174138550692442581395770380448885287240881160179330830764975097885699340189186385768360671228370949731319934337781728315868922514368870546413181267221670956309263454899612582308304064274723491890111824943770271858626473706899576025145673501594237808164442621655771590612801674790243380731490496814419934521945044951157753903299236811500961135148441981146522073980519651058344894890678201213778371978228209189584920542016056168003569536778618877001472996491518663237638921860462361860725098813318113766487779040764421954647837142549150102419094092407051137229858284705146323500465302446323066711933889519131757894034243143302864488465309971270843201804160702871808146030370814407800620013844906703318337858269265541690867209685533146422668281662939072118030962790578983551400478396710186686669180504605184335754254239347402755408946771907253938469721352973977516660609930824936113002471795357144030307792520800506134403623905141501250360640442847434342272765237254554029183140141156971946169919612767104470815924013831483383699258365157916316636108315743938627865064574385325306690839179606567193399913404380662442441449672902583057333381172048003532513744503022051482364930845505241852669547604212352738152131819837065466606136748932007484188672534204013800985319185570584404329383404954363265344496765929949703994424632583529716590703014627018603309729756258287712598670333714684880769213252997545109458432298668822009028550258313003711540128861109636692252556071794525566483095313052486077810557557248788797519971078436602016835585898950191473573979936693526541143607806628887502513856026110229752904647255875067805586848683006972125907643957915653216119460643775432852085039393346716124878732100922398248933674770674084061631678151132021938193073075122276761801157882015008151205778998805408573144687735072904217401411935035985387152734096679430185684052208486259329409855541555733542364328626882651697148259556320045230757996262913261407833436391845004138109527683406255242341075532302404592958870521394806710836853015570190583954461658804250682060775053349095121117331208149753956906557228974666948970472525021412353098553236728318013703660383320318061336956923944613741898111706970946079281318621249648237320166598490259075980560830147675807350307756)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [122302606976210525231227183333777129049,215211524946524076824608361,62868275123024976572202605,3763492480381300654491941322354,345590870478627390864116119888803753870590429048922216530692156389383572242180,295000774993570393043648473,205708359563090260904710173948942423882180935163806808875016339423,49017397615842321802759203726192851828189039650815526505594855,1023681027345100561486728711528213392539631,2535586537500866839592181186548,421296576422686460468202248410237650511230633617024986424162172927]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1066747443780124896268429468115989777988667481321566760530561153128229127431238243470177721321275126695235569157939796677142083765190783898117424641953290731143395058960119673974707673930865583710698238293335120084065097745612624921010030312122487849048288869104518829017575865315206624889560095696991426176728023614729584667053055656109059726334425003230836040626608159349642882781250724954487018151340099266491583218808706375053537521739036189780590238190661368933418214627548019110836941842132166950710912906341478954383572528148241326010295843617806382142710950507608909911001017737411349622228726532035007089646728335747997935929623917726989606065114326859928921531775133218894224964606202944432867669156035725711098947023618067357926446662403057622055307991689901272892871426626353882160273253581913076805649811132666864429041650200015047043971244495485936604468044309409637310524607888289177126846178088140542030657240087489645155769475830940985639656436992135856815123462336283319687267053797229586708269628253418197937222534134810869753829202816638783567606407146211802952550712282733010779656882929192852594425900813668258149909457988529317373133334244750197137414174359103014270825537789606838867525364903944469715242917031573344237682822720773129133208583395959384992033847814072398278233303921308974898467550679541474968138058774261870693981151636276706066658230665406478881428384161019140604277271576690902031621589413356342060586912994581407697366637471960489711240912266175681675469041175257335966241015276296922982720319193641286615178609879893624526420809965399547294576508790799400892156948036970648345550534590600636834073324664480901409544432755611396467947335176621292572426702917089347159568744306604602341130128446517770906059715804136313287116444848613992585689535341855444044642677748180763563057272366147345784446397168630561690191715826119387011067786745804934065463884307289868457122531993231241275044365002205127972528039021561005465222967636050674957747325599386223726997589374436762537745225194207608723549364129286397997891001188526144632300221446116035040394090890076390561786385296152072454791825519973335204474154058688603234961233587771957151514643329275633348312532521511911531940655039572056802933247923061483254961043720162943004517510446391796556876661536947130403113810288246445555360231199727299863730139974442845918278488198595969751842472207230274885965032504666625177943554940814666143265212101676996208442759490631618791301563965370224071636008562189093543289785030891836331599478284688680621334617322444879407480344923290563892484243512881199020486329430350495547470276257039351696621791912399508817393216155784172179546140880460247073671964576774606331852218769556038956186854925089517150546493436345363945134085743972888261113504430819930565741880875736575014256866)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2416686253778423729694073831493,696978714916476474264982386881187235283026,17007264630493345336148438743052459878076946964387788220662883462513049794,2307770510242852293463073571015,93547078084425386124579238983620977641053162782921,4209121874843481996410426245322,3525789856442185996880531570920,3733781910583041515824864051472,80427462394490207673849234980856185108,114633654595,2436519902286258062873483034951,297427631382437072156180826,11154489355437374744168844508112185240899231415957493698061674974627906021,1808349496207416907641371027789650128596798235305305953520845178318785651117867519]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 26208390538062469664974867106489401413646047147168407435408780645076921135661211922597037147314804057548799886400204516594072657066874219822396518445168392423531408932707103247528643435569842463380839589759763771705159245300480584400971677811956781605394713468574554150069749455064407710364107463737909825324244535767322344841363861838093715562561555452865371435950347701633848078622263713954434265278849254426469563949343440484247081541675686527151516536305725176000545176143030596211437926653455025470383187622675235563683884677734964747901289567900077511519925541139787685822812147116653853059056846304508175460064056747711481973941062548517111919266843251122418457632462887126350011279165480343082096150149258641753050606823161669548809405446738631390477809139403544690048643552741421481227837397086609628395618129149072970434361777494451718231518087239565364588407079661207295437923948135853727516701719091769467403945074606672996850784902470680832555702191219505258474143962048210152863140222746196211144651262389035262194136491570983794731954368359797173919509910069862782477007394520512308547650554914166895456646484346100686241120399212621244376701609966805820519010320684532239822848940566459689244065888283315306651060062683532778076248007194822575926291770969959690503490710261887340097737059516333661528463887030473920884957866500077935387106422920740647682551563896151990498640163828786500740983039305295406926532449076645721130762850233115758238103306971366081320566670347439119500032743223175150507555842480732998810154287040818122441767430686951567994874256903309069267480034963939341330996529132855792924866357224149487537159719663164517386706816750925534530129351482905982944246980039553895932559221925801677972075872168000493191447771176840513805279664506458266369972305804086089033824104532889375513147578105852104979948387029707239119725236861275117652603683191938274116192008381549141472521111708218140276336261609037253887018836119127689716712428880884014885213484127282126535162774502499811256319580079165644966548593484509771816257622311821243374998194137810670846515234712884300221336777406396088617519363076155252879281626844927274524362679354507355824980512843252643863809645671725312671791924934007703198100992958854505841345379570375131935393934889946530866366687170659323180992627337191352868219416637074105964485841582032810438653671139470956865581624567256968489155469177262353766418960043165980089910422364266000022463818714755885491518035137703446883711666011561183935703462586939410956018905999948598409081610706864083041305601613335486165918477836788056954340963153107168822062758354058483442202064519293864059919619401769579364424416127351082333681904281326449891115571502444818927660779365261158721036322083013041017802780918402830200214266096397715140)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3367337156862788469287586775562,1361632001396163909200298401869163237414456959955748742423775071584844,85080409446566175342656931329540637261,2476175091301586310109243392590,288967364398536516628857423,85080409585234804917150802399112741457,20365975771641299059039754670260821,2535598632218290407782499500631,297427631166138928536863320,20771049441046023515519247469789801,99064267450,3496097430124626995241842918075,37782823236946188092093,261155131941134673973363392,1637875497011763535974583232138540488793521716939327542538087123720890347027579694,28641307718628366613326958031061807,696982703249649489134464017534816590250803,5709682305021128614989529231645237304041161524,263574018381736817709794157,250273620558495683493512079,1637875494913538273572679340523451250857893442623977249504841676796632508141814757,2535528504485741876639500747752,20771524928510009045533165497107434,269621304405304169116255211,11463258232688417329015930090931848074054616044,5709649632595450709099009840358612287110038516,9220259501280559213208430327558982507622117693742705427450,70711551701713370247977574966339508719524589180898335441601535]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 488401623677772312688592085889162564679946688924026579826647859900853283036097965984518980945593300671277620585355264527576787432083686003689614467874180007068369920600271257445673394616381242544820068626672383092954600253453236024706422249326176669476302917002808182991349519066066131592987514512678420543166959053408663381877814671879423311344899331551374612154488312345561337972299548811124826632180584518963405113097471828186773688791548933197698939495084802857964535077614296374679145460058637767834309626377021699179418100286236231459294131832878996276949061071971583948361780388119603654498207730952839674778819789139501510543837993143954920137509949150113020499828943260668361248842597107285766162143044113454445235451998252075891246240360721852955374350818741788593642285569509918878604157726518453480481506163671830869342949862589803549856732572170321449435596555224941196556932681775067822307589198144111848345906444196481693081614897841473763159322430015128915916129224743490781061583947172060830103039222994991441157875435559741975516463643607616291885854585419887605106475271156348819089976415170677182298056195688795185690224452441174850997043550497270942004040460927083276490225368760424420717218212260933211566981491336266079627492550968380873798259120590347980009217939714691343890168074103744196235827029156746260291904380249628174107076760946525134800470930717840832889922443399464821534677965869589994966727352066414643384951947653198417977341196877227985745608016382977789854825587529731027499902472596424705002512883284303634003160049901252874464449901838560868950139021085547675659706271828014133818029509235353463794187540621323959869809328615848175403052250828637889654395406257423162102835600416196860600820411408579826804985707528993400852429541658863340979005474849840650403736831367042993625334664339504913000346123917474710777218760307937842699350558398129412817776957936430123447163171313692940352328778732909935998059520176756039603248320673757988236571031908220803944856521033006478713776000997272755629214349624561899438648668042896220777862642646785874107259378965283642613606394478062179907474382448718252779773977418146372689245155792158184259992181633423021757380277317429677259103327896955130730688762251788113043644587549276597289156455023020243523430922703626469456598227908718295327233901992965162325543784082663570698862501642433133615087520803955287409038425267649887812224303030327742819274305240748053480183879886253789004578484322824999063604062177111706844790365419057169516492240825705413377002324361668143050983282620066341434634392387151544104033364497154799379411376481799948502028258828045943953982881089983357200459579945279330761466949711341015388341633722439431753066492543463973551615495028258983627621455699581239513489797328542803013910751510726599992656813023742890184045956791062065827371034938450534531849)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [696962762638974782829834699970739249890360,26122913731888301884474,696982703249649497592664569709794021098846,13694426384033874718179755928891867827487733539686490570508860925879141811,109418458564401557084695643164131198095165559560471981241272843498565691089013637644436929,60182972403677679710605900436383932950175456344060694369162224293980072816316700447360461,288967364488604090190808526,170157735154665437418877463789403129307,19482031767178800023009,227297536119247087384544739,5787265937636072498590420732476262641796494549793285096938,342303117311635448520443713998672284664382210692221349849398789613,21646087502724713550705264173246852152800683773398632093868706744630822399]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2875304497185583102077177582860461620734251983276535638767618649808397960173671931458246937246500508451418032791402655851448141641433316967191595774062912750971974778806744859979229541233497194941618506446744571027504424652108180554214375211216334392196630335391137116956001651762692349930759312623523556222109858327560811485380704867048177318406760631832320096250643323356220426613917084922086919439258809373939746436545529206057128740788201527128845764285970240747784956060788532499319778529136426523600979282455132740434122338372941129285226724935491074046336269662696397461313967260427535336732052761176598291702482080913934214386187820201577613367899682305773090781967229986030235078362853450889137717241264169347116366499395196085341896904175841795332095476316733944902504801373113832261021352060514706791977107145041169318708123032145451111390533717459386276709105257546985459170272745506438864903621869004091381060260397350705858992300407572080274497123356390578423449747177302342668613210553133679405838546631332299385859527182555112311122246197629234982490793369199170076190166564781672724903786806438482233380276511629220479423033419337218515976689986514688410614281289907199219099513119690508956358489463173411102585315020997278228628986587711085306589712903910112013596401555276169416818304375745630698213476486335387188494960544339284921390623947902548795514946635928400264780545087471810393014439515100021293326213572465118865988300376089857647256012470926232513219279088053989992761801597691288346738241710321412851477902890660867717494004250468262503804751557072535693804214129557546376198879446201266799844067229936717832377120726194275372617660036838232491945701704786527553243504030330966605194556534868468200707354789943771284792123794973740516081191707255415401955113226008738477578518248493411849685236410739239134225735018508132333831914422135544386163475102398299607788146743429014602481846732649513561361569772331093785689047635674814875240123772248817222385446607443280718395362607201525708477593836368957843910279133323402698453144354464052915315715997646393140274437184567085402692330172967148243330955773804627010841352018975055777748700157506072839680097272457345442022291662406531953567908125158838900021616106092734904066238072495362487536403839389535311559750655102853654015464653777107225271588442347111015038359817048211928972147982148388104247390112425092277637826304259745134994777550046337962930609674426309902297908858007472538076362173269860947458216754943543352448969880289474891630250550372293220654328719045897074125369071569050904744878644306460892615245049493826876669718911160582437092574367475333700715957275233049242242658044734071088727887947715332667774239026694855390423304163469884820806790505276573141573516356383885913499376828)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [282921259344760264836662852,253228318989209753544558128860113290821,843988009397500809115655253593214241556058,137390788555235932468236178149551065898082968028770,11154489355437374744174834472572785946509489218244381383999720415645812716,9317956058027144309593307006031153003287824964503813670902,1251290939539995905657999620433440448271728076664784895]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2208686743228750292208902651651929561664499334906278524787569308863950454691246386737265015728050982506832577712270220370001675125914554016353145309562641613491780396983312475816247705244712937352042991624089476792900751127704602228954587473653395863275946186443977954603644880020544111953881547573198093396224817297743454523884881120447598958796380498394375559242393305237847857009324642023784602298785077493326602368653728792320238375811742563990448084944804305301671861176683931854734521428329694617501581406821488077643836964064838540353400522291956362232622069085592051252647665614704620441342744162878555437656001829677612935484716311517894361201788210425525550403901346082702361294295127466023236617623941949991191626649994301321873142861544442114647701623340436792190961820462469771948697335194030647801305927202926451827291435104678767424226267308978181339038147138981068409033430866340219930256419057216476902764335971301854921960973058916737603411529497055077838805991881242144336519751597156443842621383132142424021060837721623168199815328811115844904297292505523104042908814409328332711822918671356142180486378093222446654848337029250812603215663513259528493266666978462722563410168587530905754816216601835398168322108045168854883498599124272927187239723905819499477529673806433961091650594200208560506793431658754963863965601045170265761843397659572105961477928741073994190856457375227730783449589737584157930255977247201485713734914984959537400231419142322683776983566214347470609493385626341950335403860188689319421219752068258996883505416390637300683034227300803051253914427580643448776596959758693905857049612228914659182129637501998871005519486318489541093359025748033666099740549622914627014160977349973694223744610323748230985669972370466169851934468739998013310544804398073082586225774096995718980025319151156549202166744347942804358129188115453581983737655420819778646336411583441945596667711718558813768781679967867207703444229143685308791236670591133460884830779386415093889038816538148588014643756331623414582117506894738247295231960563744694463406567836736704208529611855412067805753120289866828230080864521481805083825902335731467685245166529594588466795021947887947629754502364044821885369105341190012052082100122580437186070255586295773468930215465671798822416166145933987002191840919207232473916177457326892190971394004955558948434797823549943143986866195546442385751798505666533269291606842347614289106455725204284723203509911262982841425160051207764289519089554269202112077906278195551321625177211294759301423472177712019546653961199069515688496138482061823710409052987183271301689239867364786676212150406797592392323487151942912227983888526995752647772472409572351268292388896646347585797580408769567422701462404805984925044295003082781753782486384)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1698674120867315855097632063394094320244128980319694082629003093952597,28558900489821163023960917284538462,2188925842863928054217504737376,295009779274655323624327265,309516889110017677432473698,261155132914114527249057891,25914941313973499470624544267581998478607029425500315653196026,170158709047117440191325819968521390333,1361632001396163909200298134249329824733338900443645066412865861339634,696981373615767788967665741560503438690803,33913100087572523981766689873873397,85080733846266708632088552369308715518,2535528505667324441010491967999]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 22427824405968057225916947094882934311275424739507484413913956042043028364994451341903353836601782092838171579595763488362314566935226631324533268688062296675439604367509430954465433587662604495314993821795152885100939794459952219146108125632366160038701568765785354156822550094625066051785825342823570716419423032054835390577614886797181320017193634025436449858084368953330694064581126963731869144543676922121963147075692533437419754162190171080065022535723596191678250223558370930124533587934781390699411307443241654835299873383209329611193343530121316277596266816169953543630431547400887405037051347689299533085974784719012347881744317974483198716202157021869822734061590778722250926412463096872063891672824431515711336225355498158599655506253412857379066929376247478416411354836311305239560212727235702898030554312458346789159618504469808598002127097005340955531648248083956749181855781927704111122491398813774483448920258281263833562169908795354308607823508242056405661061273681253567763705540245734118973625338335252679822364949401884311701078050166054267469334839386017199492479474349271373412709719856252348599717780488689429926412774149798328039428629046164825136984052391398444081847207168591830916278315763044811045734090827283216476088448978778965601988835978800213595756726345096809944159370995636085957598196516435370596314641368413052684445327695828672082411202084789084026976012083326051511181784407980235565884804500858393082801511645217532143998924729005564037179347265897832093275421107468051268080111028496023943849831060836883022904347059155155246913674333991308908552840047388927524293061812090114395847348616168099200276854060897265772127200874538987168047513337975016379098504565450430024543122035899815309545462199261840010596859222383646415927783591226691432322945527160596406363780775533412379666435599349967019188990717802040559547227640032265697757910513265229543532157444487440447042950978854570976451718782607383663495964228673740052310636904589050893317933334181343496622525993808685037970095758705078093133118665275488140444084888327821518630021666363304180390599189984083863751280395943862744653112638885323299262878838220960173787215186536285833405302145867083007511297415872431960288425974886534601272545595354467016623337076207469897441889236621471562593950329599868184273964775584277610834928831065212226380193086467155680108398978847383298599186032878950718289332155481393634252360244213426307731209995274271725091083119060132422560435650196750348296593007642326166347582636637751276182004973804883304107464720685156292619261332701220992925139294182513798137406719787945898528861947245471022970623513077779247809500401312231445974731953401859642360080615672357660022871415331038487939668283742146847870595790069836795630861416928849173052721687828826718306049404)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1862084287411306759111644629504,2060145019929407421476946594305,115803243767124718241742180273166227595425791434936335004483870604543125506584,17850540996659252407963183596751386,1897333009977386536073950129128628927624074459242951856763551034382564094279895592,146231631844632595875175642670782007850,1393962747637243261255917841398660347644495,9947330288072729101806140964998766930301012569,19229903306032594525466783772101244,135591316833763334302910348138618866330,1671682908609190788882676766646364208929405615000038096657153043942117,1023675710514405512932405553099498145336052,1007320886982410251457752455051406848183034,117877992291874292492059383395147145909180482085748308898655572073073511203162751634656138,11463263663912385315330188843906920062320004002,831173845741959681748896030509770965738995070817457291528038624624313958509690170452142607299,20770772142470139824442782507387860,1393918876865766270613911727824380323843039,288959394504172196780887008,2367161405736433252528250473441,766334008129285576809480287614196562318130034286054379,93547078051767582522187787124387058048439151381490,20771366460083619310846365433482228,15543122494452241201901517326274013407991825956515127602217592025610763543156907101183]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1117319091547043096336104556735387058854881684133071694298845246571530507632412699814643295186575578916895574980709589992075661464669353226922982168172829751104920606408357186937031335654924046546062296341219496242710419159166146895000576014704610573401508013810549370620816101754361752565671340828062172649484976904383882121175156667776201687891288004378133598542578146461704229022583389046111344536561568265368378369544546498129956392490588215513806976468922938570172680348468866207277211616590975985630484278764038645832180212320582009064033504909942977380714536365753954173027509393351744360148996108094048932642940244521013079569999929067444012393545604190673063078603106893298539988824556689271630522360444317575003335845348906226624079101498699015985700913667509026623868453048594126739483104189686960030393825820180673406866529626095807528684479309653663995317500489256925264957564077565993413303572749980109857367985443070780671491413342858269653117001750709524859557567581943968686087988768686184158970967541543817092658805995839548306313532392504096013900819908328012381058953545280176580668055742001664447851712515482144234997651328395534049538995432804830374189003392855637146941804678655705861474925238031354112524388747235971042530779958989024711541937464258422093479978353499883655570077767136656030063764299004374681412189181411109295893369389696248166351642679467299771792033889334874074540835442999399123054418655386899083827015379808663937955212059612611482673098791293842822211959302821292775626317844967923806696363456497450459684343667661885843677807861873968168226805367451058807657688118923598882273919664423766725364579353005551980443904319736056351355005421109536913008563508554578406434594337759502912868595014829561002123210569136815576200236960075462846307919066096539659169650012465189495928188268668978919689248818627927242114224500634355541916085735243457014038943406040019062396354578137972830037496239818084422721516946607698918334457064765282006916518949172012112432544227562832189782914419780580777590082665028929891994278689294360376732564891395428412890780080596042457171930896736932151952151757422669346991548256334991081488863153379347799280705809175056198163244412012382214682035242557134026071943170177530987422320725379170572564440005969890056750557075409716329945734247111598193097267928277300513357930593878158696804700683341390115249127717052304946681016078913025686950540526636408480398151257485601071059947461978040616097556474811734212294265301431191713597517368004268385103222577073008289906089173414499123886842601732604970779995244900300720152844621425038430671941152020935687120425527199709787832623767930725512959398569334379453501108624945908891002202125993459228387164950470118174779233710290717876987700476417121634597970398179479291566420182935802436482507872823707396169503171837849764674720)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [30506011840789780536712614140759105,1125484878598530002393701526003539062490792356303752266,20771505126306263556753721259871309,282921554708838226305174606,18012364437589522808855196717829204,309521317247553995839917142,3060294170850303987673142152283,309521907597321788165475452,29856974733472189069180194777517187,134469569977220532463045815274796621343597138562185,204716121522546432317279392719275904164,236611995357477056886263443175060720920,1938403226779879984111465297202994679827738,1007320222206103540388153522864312408263974,91377797763477377809410962752971232508068685506749145140354546887798728838482,154870071730134526719767997043048893784,227305210901653616742780250,302267613945190943207280002,309521317193286483294440850,28558900489821163023976310447590803,1007320886820101421965167302425823148821956,926445280136678912632380580345123930152151951970068785255656558008320948357451207,421298182894696421090582634965946200011610651581403675781071588809,20762947010279398962081350871908435580296772757824406686463888449104989664,421299389471537190295680613276169839883116047037648875565535940065,2486006059537184721839781072355,889374622919469005313640657884506734527075491383483924446298547032081397553712627,697449047531612249055030399476088058323979187077565947,357098595854015585868952142932817919212288423262003479227736313343]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 191925666433751932765341162537810238004587305046397919545979188746970949676644877516326099422478934609943414153936479504625155278399035262475587787869535115766799376255260795316108040596802043666844068029990381708763745031475158099323973104660683020617436801874585762545540391449002245047732739771573981709281832219676033945011184668965079740823805876096913277704260103743433692100397684356773480655022832389145983345457200543288921743414302975932708213965233182169516901860416972125987320686295203282067199655626918353131012017712310336115506609892067314624847314868936560293091127550869708762278503714560720653078050702252618948996806121107431327612669493518754470505151015191600446514159794197255275303768365658221996887010766356367267498820585141603984266827358760914413472159086228300934741655072392970112918244525202108879696357963462719065019000493098169073091175380655344909728196042977586959483807464886965223331443690847073440433641444368503041760602137124105297689176081932431479361937385896365278834413614099886283217587546743528987368675544833863450828759327241411686572548103272033341109262438177478070050482013176206710414166277691429973682448914522216864404735502739094662858178590472169118913369722149221054220695393181595426477319485606940684660225545998062502031609285507415128713722402906279216526068920211932373124716381748617110625150349238318563914952744764062656801847897313238620088129940221973776590378435469460352184577837544854674661741717986708291391192705191895803446719064041719361436545386015205687958567440877757298510202346634614915610482099077383140334204874413828640638421735594171710304705122835452371897558378018947682096504558008046306721908309192764462926789316095763647714059680538923351864132184785950139788669912290950047808189699416482035931852662916952016998722730032245468263284171201169605241200181585277869501847225017139601573407250629138733839689328836028496104307062038956332922342002130769872954751978416627552689470897899787361257539442321499914600428403318790006907578621386906846509030174028628990014973367633956357889907867581236796953007631021138276858122349567386246964391675815637563584575428730696827759235919532927187747231363107273778430713851733176010404583474033066716031086867028927620526159663117963867165256149006782306816005348002494326750209418360558600530889074919181730075530700754642773019832174057605197223053424084295994275582611898636321329649250236725628748286635784013102905906161979541862096383954527626685650575058456664597465749591638959162681044577607883418152423975786740693933091086328530704777099944638860843104484481834178907943520430879781299466122386660195713157473452869144254873533813801200114063636388978758614510838184837906272799922177204777517987782577801140719177324828278407427458025710280229582881112982925639390398572539313118182355347232798295368562346619896895814278768520383557)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [108566238149349243812700275620667325992074644944272939995885945015911237963321,275159607076763946997125635692680597061,85080896432399607344208680686349733512,20771663597138697861373962836725501,2832589371556780384488814104318,309521907597427358463643391,20771663597139435731136911218790202,3644784427818549212905823817531,748565109806075581365131859604005660130275540360974004055330178080817904802221885,30830530401702795198805484865244991,106350248156693229353967225722731286340,1822441187802613235924190646085,7710893594112337660399463626078927947602092264374655213873069426272764948096886132579,20771663611641675229852597520715663,1185802371366998465597982747311669743202452634545596719003899007875578608648081348,7650177780536572438696723333315457347707985447357675325788468352081256969753466130400,220749433042225192885086073190937698304095896936519999591749889310708550422506,11231988371965182789677495441107401443882128275418094770088694533108114758481163210742,748565109806075581365533961919989814597678409771874062145844304211957852619821047,9318339225760398266942419313034536895844378078809897226239]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 12593486676249245303439890025030295346415962114515293669646067881571949026363799014085852097073895268348540326481820832359595370124288241931968406924085538912322201936364168171978310161559073595753349366043862638935071188040556967942933886951541188557235491983831020664808008610001609666426220364070514233278898066375586114209299754010477880176266408437493425017447913591272178300889543547252567473194262571295683960535733819221273086567101738854133804915621226246940207580990866526286724813120636555243231856522389327278263255670156178313594623865368173018845575261953039109053906304701468227856042423962509981152639832185159702407377519860493797890343010621235470929786503389792456817531695921426271471815984064588012750280873547472861326188302204882646608425251537869082468052814760337698507664644013453537636939494056868637478889462004927989205476160988371072777595568027743039011624424520670380152523958915971486474299996775615378147407307695229661315862902706157418538309846023889926536934118562634496933822685009862957087601984862635959208236008571223838109499564301137584399047326955600372382146227857304682121634019144972790649873137740888527681000624703210992422514359301671371913741257984897279855804740557775669074736257790960265739923088143584679680969022813521127157796519416386910075064264854101370863240148070828679214280978793519453827178219220113049571815615821896943535847555954929871681058664042966384311363244147787732955407877785144681254148697272025998439749948486876744400285825838082530416726238215964230475236007590631912178989638625912044591409618962654111049509039335861180701756829700848289176696144629706182759001567657735237653084103208614035388400625604143190851291742999498841641344792088097660289662536146272421994409603633784609254542102625554436877183296495182013342447058805297678351972075054486968058264368428257770939894566150229498487040748519123463595458135295037224692526615787858110759718606102995720495541684700550878182971557259813844610767857530059523725974218348322001175068832376843498061866292267160640244412237496652900606151109844586287480829887251669518072494903553977448269939880566958001718626178174575802491076477444920716556182965423841862467829724524971597108767152390694647162522596803699575556266391379729969897378165141198628428705563320184223681460950387335212018058779603503834313712930823083367871469245651435882104181942902718451633778945409709896246756083903650239780216517921210695390720438306106342601113564107150068876547157329849164617058306765670167636082329498941717581577436609855810970199032790582085825672628926141797364924691242964488128804021811595336680877582082438867905996853512512622025340454627951283294681283084481473795722038068803237846404725913093634697189249647556412567997187757753109207107191492958985870460990062529035750003008754007474222636332009585374592555946548)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [91377576880624460615860822705566784967991569437343239853347634548161135136820,3050424500902124420003460173893,2535598632220308038011507200204,941249479229097445456015039409983830220730668280090715561165685671148345201152286,7710878772724915203044962697780073055648529694370758290530287226780595942277333012801,696978715322273232442685178436080498790736,7710886183418626391281469806323113611674632303649776891526385752065972448717629968752,7710863951337492826571948480693991943596324475812721088538090176209842929396739101160,28272518989350921693992408615658064736966703869912067208909080548052881914,4159592180176083088292421521915,6866346349780026180912024913130704984703074222884845277695]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2968869171426947588927676012609920962173688697735892893336755250518730368339874636213693954102907236222071709217812357923566606462163014005570366306449523812629796902216362559684273376397141426471233063752303422266239578891195762950973491564901529709889986696827784092002745328510461713277656469816075638753549971490722122577501431326643348595402087526777831238664992241899769399337315726097122246642718248781588938914779268405975615168168373766311702795913792535817625034804060011258750914844926096283029363997209378883258093977764922479219778082302183339752414832653979777228224048680557389291215336012999560120875647118484529290007810856333566483315540440208951648428577033522045910698165287421768578976909807099254348815686240544579253183819810124267485840934087981157424788055255120746793440988943329801030774974009533588787197469051673445541387842210622793121186075146721805788553098772387685161351725862021129081854802972731285938380478137022636550853007181919916534329765002736770491577183832219382035813464349840290477029604893970329564994576471158250513071253926427469957007269018458362369132358589222210769111793310682429664515285256832665905145717551281078580652167523972166140897660231669738228210384835037687988345892901286734384618384750685881518547328752790502739475926986233279437584302652444014007426062050182077586901049532762028080756962661560373856770198287415280248863193568898673245930581716459976241273780137443445623734095358254302387781982621695458651652185125869753763990483483629251391590668603873754000317619991220614043589207114141260324451380641880406617140733920563301357719120256749772709249261954939869335462130834940574402996282977239537947577988565682429047510375801126294918884039799014926496376807753685751236796226575388655806224644674914157203861470781695519683796207722212826421345932737721730852864406630231128597851874930959570471533629578179252973670472139066884618016059739958806922286766816660052263803833376025445507201176679265754973033070177693312312979246253884722284639039243686495876789721287594598003109241068992214501339637318697914157901088353796097701888445944003307917304282643527280349161317179065738835245712887642735925249788753097846165018996370454909570352845296333938288789048219116315445903564020044476950542485699608573028816599073548950293083640985299242015274190658498609851222143581528407593460626770732795837963843806694643688829156973913064041025917174252169248231480774179189624463372276089980200371513220360528322019568967522119496927045573441220553114365420703077018539124871582479267875105622764208536036275207575832977266109611357760009025441484700648158866949932937769407424676369967035414395868480126935759420896899441227896085052159485928523091383227046304897230536625394856681739343390523704935802084660)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [93545918293216596827508197420268712624887538700881,680631866995914133150873128832839021384286,691536856232048346562072438830242864878244,30830520495764186554722439661015718,28964152526570973050110250131804839,2179035620733156281831045223119,3763491271455481086040643916527,2178972751277585727135343858416,3050430553942991833956418376528,3549146580727157621,2178967913803419855137935217526,17850105160760309445463618707542904,114898618029505100021568511522780106364557340270393506929697206983585165366154,919017397985104794386040389689359658116470423985069983710863644659028636729496501,1393962748367875472442148667154574142264250,866419994678203,3316465117754026587580627452458690791502005877890894520999288572367817,11535515564988361891320239761174931823941203509703302695159901772654285822430235743231]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 45662627617758466566998506509378366841456281827188510716476643342468950751232654774283109406440542893296980949476452887236013548235157272881507827842474062419097896999365963731519691679019182968788219530434018394786971321067786966324005277668188851724445110896955449498551893906360057983003018159379943697259863352333615784992024314866704061484562035476725711540591453000591767833311985782394838353662080644136291746864823496666227153953160582429319950665140332217610483645664222631386291097581622044488576463439157523066749774575869340012019294265862846554998918328852416530446208728409217278990276840966852611820796771028891482445787041288936966688253058535620093972631941181660364374786995127194991746203867726753275520576751545591485701127324677669207193799333047515994772528624022448702961932662726867281423182951353052442638879972232042852984707239041313968394768296771102791973209561399143903884943422883917444996442873541822276500938093687102741072625197884010684456200368292062042121166369427720764856301913726082962695502145046986439652007114781029245013959099704679128471701305504296541937315707367082617352705938258605795078595089260238461357095995635326500111562749021575458269178677748145829857253924796821195667327371879195818772291753633038631875028674875237184067079446518603660675221275392327470494428323500086646468933642093292802771386257510258657374831469475020126462093561916944346876265406102454882922698835796540131571645186545555282954634759032062933877915260593669812720039539809005504958154181713369942236921005665110660601904120174238535758853380574590856890695410214971200450705381808964019499248708864480446229905987829651803645253864567225581691665480910837249907445468265128012061088528978519366362293698944881500936479526396031586011305179162142570636205848567960729574862397853072678930655168706846205645626711357638082799606134793257159076980701983987710225568669296367473938643825768802143553759202760081392422163257526259167973682672411784749502301840778715402943376835636059464261392420473347729728119756657895560983792509100473713824137065876358907156564528990328587837484866860092566186343407665684407633460101812532686602269609791846292706116780513335267445562810424945454456307103281165875276058806540021337605828484515376465806705363905219756381768213882625664803920510893875090586021377235650280761189747783335224124044106306636961376229671041048612915983810279884503907201554263545371251124730386520240187142469247378189268419746625724102485888492389447436508418234897540658629717560759993495357588895812742036413451352527720422550780662660429297996291865367472128348759249879001572017770949394610124704371085270957253147161938648979783649338630958397389290419890852066884514739633955157634210587791788979184398473925074592131317360581624064447713296672364146400453281186588)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [309521317301526822622417996,79291638120818421708112513891869014325796335572165,20771544757308350255089959535924553,5174360963117194666684139023187884317865039207,11154489355437374744174834472572791391027359953259796797885350733857052044,1307417024586530142936145745294,20771544740387521481586836091721104,19482031696802539787665,2139382847946568092348486047124,2416724948111604731999782229398,2535586541190810320817108833687,1257898213499503969488221263264,2535569614457565370476894115233,10304702164989264683620815498302889,2179025949326851566380538418603,80426083071792500688739696532995462592,62172751016538978085797992761671175541982465360673070899216902309165526729009493843269101,56872958201736509502422516723221886331071563409610443992832431031569171242757001305711688370698212860,3773387536443688758234442388991]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 85855662352572320029637263278858497460620810402995958759996910168950984111457986950468896078256512522180001305117254986457360831058107671565849438955472636589227447263650328855567734853964493455588272980041540693099945111593220953716613263821117631344543574839529960024378677239442721975611416001225124670778400688305097689882843033422311102425169525672493626325067420251005117627366836005344838262846067469982710902724641996785112832300191029388740393075371886823524901802036309250181898328108069426237946041070387303535620832187554609688144660410534513155707035647205797988150748255433836742991834409208210849725045942224176114172063118275182059643590444710491366631333184408016649920423655009878079486816020878548719067521668550227429506430350091949291963404318569979185301103902218586995977681195423863709607788338224032619090727507457185557254500174712597989506967333206818139325486651518182131292046838437287059487331736597438079149639039909328299800839850919575510034148741501953677126305137093199546060677136163062177633838177954389124210351433195534705216881169423609489385818158927261435435837380939826473027075320243139004305197379297021341175555443035469806438860397207345548150480852075461821741896982368896015868409052873283457675893112132345791295979123237446963348639110106335293089635439294001326203742158107364350198310340979920332139887809104086873392838155849617428735890528507251515819801507456157593388027007868243853449977233869993479804255461858492962720395905356901140961832939046852874935798258109166820232618959167261594842886219454676941405158494840065370968163184229373186194012262496751964519978170041531283185281738297739355459658925445404565017757906842499539526246270104041726471390180179019868810294787674247509457495190294962976593533804436265074340423570525406474177538239592022549336617655330633687286164485213855723648434233481565293983080410189710772026977171644297169047044943015491833011246403877337277155992690348189010728597857932885737696917677274861571500582565956351202214497919517005338179907660753818901258248791431995570088312941598805948052792720958107767243779916875271664321049250174869455522132021938245274706433872935587190172955149547293361991246896873011241730416902220641022260169711369259532851200876532224298534806171471717524215084932544716972530221446381218048111382676025816622012784911504498181547095313834805509378020240860295829151378263777749249350764981877472685520916022169291323362501241613227309685955655446484889475450426076063433519964405354307496353866770928592179909109562110586978554395984934246534479955281196799487231311500067260041588331905166086823781361623175811837821679601889671035626608526288320528532550536869753533598935486152212089605703430393430037767106903238681656174807679297154660002530748615437558076818038086760937851027374720273790272062491806587015745237)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1584742191379025358923307439626,7589447145573384759639482111517522011200735445586467394985229110305807482587598444070,80425515134611825473651598651313116711,2060145019929353439854069306922,1393934830117289168279579051821067371828806,9817567765455545101764111163217725,113089366635172034468075214882019625418739556184373809671206924517582661900149,1938453072505124126963317885601132298524534,1938453072505124126963317885601134714443639,12008493895127065119208363073755081,189491567348766297540211725871077665078122012735746767417080837881949597645137561285449704,253228075402195085529418194936757114868,2535528504486714880661361874933,378175617373324367829491265480358046531376985640712201924248897227553963005944,936272364141363348287500331718821643722752768253372262250842884850879427297468622484222411523035616139263]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 102580039678798379960505464907935410130841859977145015362110953535658774644333471561778899156507143414343239625809535255203877356058511664818688339327660868974844472102740736118575207613903168912609934267294113839695774388710228929750177312877187081357970434759452217007511303953678714503761414630595300192291334371692040726247106974638160036319339324991743134890150255286001910406572533454810917441481405959555755840977178343985854248054081121973769982749107663891365697437010453876541069817045572331829560293051147497096849573736266318782257615822089556792694484173378033181959905889018710887052507244461518781176463465865453929016502620521654712937828280094641524664087622456355371985564961918284806497416196162683543122046539902050533110468894759295445667005685009483065320044210999912023350239587063479981331310453732817847976898083425312054706144881937737380828344903740153024916719247314488427448182044584003960499462310566601920651323310396353945760576612120645338058453855421998762715028102877812974512169936908049675004395079495569490779700856511434893138190097471916283447351122536008188926406123892049178561580973594122876993129562846045250056013460941808144048184982351952236047105257239836630269357208518841677542003305013183824912668579533073585544897217663874110062434913147776192301361910576851521668864538307258856810797659728040353080243360293349526349485782485543223933830982735304053714441472878073746163569073614941248923280775351420801868842365508441111469053114835623111392496820730777721229276374654311236943403278763150751273666674368414184426579512161611183924417667756601449537256070291916250515693565125362608168431274754844233401443316390527593399000448610648310915838951652128161955064451131039315459908562482098562809862280630030862518770900877558409717825556282904432074217461365031794646555955979316986010766236702658306899209665932204028713781685886789898883356436523783639751100522087577628713947524519349296923499122079686767031019649925839798191013957005137844838599312536713965382284270181251616908329000978625086889004382110775809317919762517639543931311277443861960368165758777043798259750069424021700024825526004906001273679159898549139483053929817269806897042473757608679612076752945668655679814088416737503866786542037511614411754943324513389533357449865349189019538192298447042001292504437619642486504248006183215939528197519066689834129525736282303343557919023560041307791837765985319962110466880975237644876750705491011452744193113814023378035089395272523566254576935386495949946997201040911327825451830776548605319185660553692741764471394342239568823628341423274091190625144761340331681012108264420374861970371210980909255935156884515994622241405295220674076966144819613901893898260833369719678009070144762619379377056297817061196447985519158052538945431867286053697234683229)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [30911630298118483628291263470295083,34388009956585592346822,30830520495764186554687263879354567,13804854325582523738778712754152753638226317963866317519113852810896234698,1043053938044621009143543488006150881725240332879673256548613988656407326368889980618681768142,208704292347160042721549028824925952270,571738715348848478348411919590113496237515107640072474,1339510256959229231974047556741453926684963,116710520058419297534426640582844640257401606645309512447570078205277785708895,2816176701826818253624387977379996028178186458494993660090356172311620303523567973,1267796893830737765706001865107,5709671416650406979207696902906889940396300714,46773628239739663582093355789062899774199843051951,50310939020857353761869029372860668260163972175146284898143893419836658664839220020215551246989416890,1916577303737940581727798485243998382086624,696981374021416008849387202072283873696225,196317581409074181888131692776317576906524721102937400224697167210718062336489,18824235340775347997534425465772528,265995558306801545015482867,2060125672098058715791563446772,63664963707598263801612291775581357471279039012418142181651274351046672687695288516893183]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 159553742038644353678204055069600362734623526784175339933580728173448883652448942461789029885891425641791967415170913961737422802617834234889671361917980220745144350419759950858536850169255861757049544392058268808096301339820616842019942495664361965255078792734788864908230009059751144912028850488000047475169362583675237145299483446875516308268434351437815295881637678819313319248007336856584693941563677054402681061059638315654739382610966429931024848166238798662162109594723425436125961470075551907954466531041487795847914800064247007072299039151301099536851213119640079509194319006324074862831830128330689274588424552885243916219694302870784097548328205386069678696768779651965617820886199887509857163173484119140395326472555465057631068020931648153942490312184456708272169789651324361528246810802221568152959282184874426491722172568228593985510539415190298136430927116750416839747625037036391065148137294661867609807852151252442681808593974072957044586087119318639937499626831456506060006799360421055059603064727786213112094561956167723147535530907389654266602029567302948931667940543028264816680489458963165667412928594703431833621875643669033836750022460598481930689371038207662559554646461208451798899296558674059776342198877626484969105957810148894011731908425534418956141034552381445611913223361331514593691067933580973989670866939064751459758556272814297518326247589223133231473792684644409797402133175947684368768653513969456706788821023403061564048304248431727151157274583577212557540162441282254678099689430897078984061627440974162903830323559668174029393506575018742938614459777826238860109100943750543644930567806984250587806708608841193934400247363652993394265038221129356245395442870246700629032012152105478801143604414709710610043938444490695515127247093923070305247583599848044104833388003913530535168296744226017218119970951993929776907996039621685614088740095769404357070176868452721451480545916962265112652571129325550166208952935072678003432560107827954566974075984665219467410782696397906401786384403196492992720066859716646319596857699557479893386853398904556514573893700570457905860209177448963286003769563407300438321856060729844099892020180516695387982948487509794849314267525994216301379369339427559480402674320780231869262466832701327864187535814912484817773826549953013721608927289154972904228804941906278435429606383136777777529609168265750746716394220355462487494199083258886536500409830805160125766259429015820869148754473872778755244038254560778419916994175381994532250170199348672780361809451798232283855241792122335819427601849432577603965920939042756601409218749933437030864915512958099209563858530007408245994321930577083525509175881331281451874221169384649786175236133941393828740604564439922820090957632321743094749591559414863019421757030870197680925212385999749853730374663549852707797707472388652)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [696981374021534855929305049270319038749189,2139382853850444941256790137419,143571552982918521759669971539892656725,2297877869816926798284115696214,1053669613641259913170790741251963410240296709643852428,295005647204031174551427757,295005056259517751550958254,13805123936569334109007253776358124027950224468631501554231822302834744027,13804854325583929834105332437338026808480491916982809813697729374187576028,309521021757291680311761654,309521021180690184077531895,5174360963117194696409209141979780315047680769,170161468306616958448945057085981219667,277818063226809448945831058095985023829,13804854328875139816003276895432407918856735572273596820339111949989206960,295012141034357510748789689,261145687928841642823146426,3763491271455481050865130691523,3763488851832612105955277462472,23964548478938378305390803739660079533219604149955155644576020167487806410,13804854325582523738778716042620727726502876780548989188008281892532149239,6277835137377523688430341090205694134110531366179610188799]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 45712595183860932464055098886635135935420374281261159131423928610519490467654245820137450799623324024596174820373904954416956275116843984821061039624640149320976104773251045653444249415429669974425124828585012648792422211972820312195417057775045197799155956770009372194941944010937235829249429262546009777333924602358931403924765198633481410130486440425523090547805674911661725802912969321718560688710896613277303226923652458099167303950653491143148625229440435591304482294296609192316543864108416399250640288552461375758046295301890144110511853235147230266591353493348257020424511809823779793112456428574559483375958716742868556439691641835965445264405335009877056443544707894626791750210400863564864620596439622885872856118033484175705221078984007161933349127767988094661024150899365050786059882452082396765301394181952188580022973619747629426714950241637088560037669813131033840463755806687631444098698912325861299792993256326127676874705021182070397228726636563793754257989411890980753484968375219904216604980866171328425803417001353711975918721752208177371277742564962724080938412576539244476662614866247942119389414931106759097795266477202646377420227669505373505587540404581046004781309793544237659209926353049133444781919522534204888267384891937732747900537547775293488245722095624208386750983483869786733521428527704542692701146615686287790981117666898133554362763793760617070549053918540159028586324967758459545873309512762865077725961908401226357665763536782469966645399240402277917485163472537445688261702074568201929253961213777596333355360496146063994018105444248220835808303931654871239553044113553443782828962070563238613434475263885077150906033559185993692593124309628356377905463878196824209329105894326556222969189641185761764876319230728551681346487562278699854155888581555855314374255356170133411260508085053324207384676345242427720617082625157862415363687131105170641394809151261206736446572646452306912433751432452765556855431836712172179610701455108531959273704234033948029958435879368770313726784642549769750054216407606463476393275651395913280604012379312070668859233775670986356146804522894277217177232851416818812394449512312085436802988376867636201257364521611982136220070079700309550272504510734807503045534218689403152470053220370244826582280289976352212995089394106665421056260398927715233372631898841872317137463084538581255190480455737665528531637744411671203841495559110365399800079826980939854036062531704072323514212905950721484921036910566026439224450031452976477782342918738743621759493617583781450037328774955046272174810877206458108900154519749424480415225234810542661780863947256585592939643504954874972185218142321678964607374396171434373583603538043095987800960323722334288420322910904374308914337956647815728519400381778106147986145659868856340155209929294979376143676780013551682682204801268755881215359194249071979656090136540683345177788113705)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [1685162881540835417331385834247162309353798579573525051736062456650837,309521021829358086281649238,309519841453951931620285527,2535528505667036179848013306969,4512044055195634851394043020302097326135695214932287839403,5174322843515676861567346148466867138154093742,2535603466890064579184571407538,571738714947331618935316737749576668665710993759624383,6277760298260504773680053803215665878498676887528040717683,69999366141505301335393415249561498758854624668495624942800869842229662134931931944526459402528644470,691494980519578966802372150090267045027195,5174322840856977451371709639765039052998991230,85080409585220295445897991634620669335,84415795537805400529972387965500186015,139583219716643022757180117654748524502697732758973,1608286999819268523461402879474499320568750720185378818020878095456789261772283368,1608286999819268526754018956699060173380430912539237609745485727787619319229341161,3451284597145473191568124715118028115986886509514720012776004276510199,6277850114117916709369285306512331933640334888129493655034,51428148107914478842326087745359990554989978578529411925466623]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 958759456712544368011626447131457262014412550461199891539677590561312209351965348312234803465874470491785647002331300884424889106519272814783645045446928072428048934602434609864038885431211742478366679256919087435186875925917740224869994793078735052909647053009618012450882648721620775231078983663033885338853142029157344536534505066630907234776366405561492927745176253753367065488439772329178224588546982242658808922424185968157552181082748390018919247154879324671944732925683881135749305836674801363586425444056112365074526967130524474467640755387963374619256553996059729025676539058677707912253472849971821368188706423483117126211960690563188658806062942106343032129067706031985794657283674129698204050256606806397150547342425113997178754227097562159014834674157589140833488766943387588831374339967904197043059482250508151349078773236468141999451092940012374796461746314912796032458906027634262023442498040158879771999257827489547560024181661907547259304207672141165164513326241982982998978503176613754591904353410845937978631843388204419801348313831771096757340483626874012340753261771215664314859203438458935018179784621669880411961974941784202241928912694192879983668321526753112016405150175444505196802734970896842561288907303728623494855233145503749210127495087134798670215796343017897602051416119298398030329628822541781500622551579873753302864267772593203268339497410939696464504699700349155923907040259060756579517409175212680514023648085057177950942759445751757681780851446819965006759676741825912733566612095004210153080663779927415282629140920695284435257478515513203204470279979331149648674367455181014529693639370788075278860477951299568546129654058530497464867933594218142407192569626633760234236781366607393554092394041900548336605455057553218321467141807870066818945100069923776216233286508914150366088420085871929838136764849147137033920828353733648670053233247194911500385083917430275489247739934407917184540893779243848900921905495451686209833755700788956150766388101906816608820446659481602242260769524523633303308016992247057600177933254419942697768738666734604386027562261381458596213120720516055223608756895120662536640991480905001959802718172301945038677003739296787971567625490348720720543755147530422985914781646360947052915027937557946615813574484884314537065991224378874543131730209607217299993782727734549840631904632348621104027665545127537603033201375516052690656195194580838105698113012649487976713746037332410322991584817234116645169806864978983570291686098226033794986030124606582045681273389087461051021699917648548802793968928271177986253747016490272635766890453212871222132812300763933696063931970720579086037637383635766582289508428289890026311642265461600902766650347076979947811003895396501888701654944212608432793646039784568571058131419757844268732863755635289277340295101257685785584013)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [10223562592828984331006665210486290,421298181325352142112802926445208416321863718935115590395345985077,696982703006072403377599915781830193733176,24795396738501280456249,20284756968898734161355306425998906,5709682303025745128464462364084436661137497665,170156112542091316681658199807118728776,1862084285050087471287615643231,196324096657625552180347031185851566418551834949807129069605240633585328873091,34536232504480978460307,3733749273570877078898041577129,5397422868256819770357688302587926526751825578,80427868042687119805151450560694214316,4103816282623949518504978340127244362323648174,85080409535697858171204295729114799827,32468539656637070859990,658539489663877395575044701153540193057489586592702231,15254035992299359008612283017781036,302266581756288517379809069,196317139427697000481679068410920185839173812488474087636966748692002650611523,84415795379338193840325076679113236408,196317139427697000481679068410920185806506040325458416136070092792265477087168,1608230006191720801056819552051706813522738495003762234100184875843949856387391453,287123064924724095604334960205500669919,1941288267277288304173486989280,1608234531528832864560351573871917258860504707223577199640297716239035676135415802,236621812202202102685812492783981355006,93546988837865845020018218739885440895633495711743]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 38959030861735069104464761910383666899525794054754693784620834293214885554844141530351499455548222018986162929093390189119472208485758329690229657554224545469294815256535393796469454995389779425547738194852205652487465852064997737458763439302180774800360980340613193721458477887561276586587528843165540818523414508219384521586666317627008546123500076583933766608087867816254796166027701107719500819831658401072711820995034744968820929406851328584371097427797738561481057232155168406200499358937561991775505137899498728355372625091052605874065783071382833754195995060015688704466787075583624517547841354907934067070183761721145501458226831599797143632586405378253246394237371723643479741703017970998758179932193689582764055581641558237210500948804240972899791791597243385837283234259990404869332693346725558459417518090777953415221793190807629473922019273039713452764188965473174004927753881721351156176192579837517343928066330919324259097467211272296809952731063303631101770520142531844560143939262445669578955874516775084798152002696835658773153934282847276977564391747503628707548078755948029598335866809144960995037238994220037029339509279212469443949378102012260509501986166686827094575138441255824828782139477999478770675635898119051996053338473281077300460334061220002236190381614068049896181072952051137127107332757310244026720972908503669592671624854933223446506348542688471721122325429147969292397936796588820790924005319336581683201438935436995422198868916717145630044896178009615690226896010492620098438873458170136008602485491660004405843557679687141229909642771094989338640231972789903955012183937434203782574252222834696326968448124880947605523869946408368228812989586877261953576870632480422190546354022726001385449324080179670006625997030033069254828206747830484727825693188876585643656770697417274587148162327689483126553891760538401267367466415165896554167505549810323560432900156902772304847688035834097460821128000315179634576091943406707350339083598897529665868249442165680611650572122730585859685476346714285670576615983133110664873119683150651144768652996921213060876660682905146824848869077422087931608655434362725086895187869924271939545364840472976347533109069822303898874835280267217345371219110541693749432419567159865400680242777543498799906721882234322625418039067590837068206397282481343371424634404698815179145402319389196361913789958637418690300056298185582385901275745842115244146470837173139337309891395634289429790081829124067513220783721851245864209697632954647676608645668645727559349973277584065026946801914982399845521386320326629591195123508553135135415688906214717065204547739160942546887066417547282793819277221169749026405561653356889461350332640244920275380775298838436918749434486834094060827566084527319914196851108652551842972490009355760198453437119814083762823639150544735770319771899338352550692886943739382637512)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [23964494559045044004111214405629905493958256875666310563431057960267309236,1198462580962195445604309557430,1862084279737208899713297310010,20771534832029731627527569276625212,2139382853850444941243904975236,13915551878117983129606209870154556435189442212186227739114422690415534536,102314928117172765154336683786472114413281030595018,20771505123888708074341511910154699,1393954107412178885941734163055877221474767,20771534851374907582130056791613906,896356011831039664870082706874338792658035198286411105295612826306588562191876092302301749746,11419310148911515955226479741719239709822771704,25512986039737767040774729148282782724145512936704899522388479]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 208585580155663936539445444408166547589885516989633715173240682652318330291318820180783247669744857336955693188382479944705866265765744328198157071018410045357072650027658194985650899715130880788538153398772858427391475358327173387116426229024358277606085699026076908467428555427376382505952660848670654378201695713531521370019216035755885441350451576519758517265071844485931125811043918420032701878950066779480386310888033753192078632245074579216970589749218549724304382451144693668500280465280385729640243926351572707007714446607607798137098021022069626565996164165119909534832857436357479615308396793084486720837072924562241879764936139692456778042195526507830744844350084037591858143380757515530254375738913921449397997609439530117896673477159251057958703339071196318691851956390753903039159130833531416346687613834172428540486732927932965651306590949570852128823009242024179073925671641970801877422790303770824229125800967240610666154948336258473356977283851037440419464965451100885216364035158425655475436266268747835335083637408515391464994411911945583791012452031186618250695055521891384832531200379299470565938625295532426978191605450582475451981944213894319635173405369946732978012301561241078020053422599136230574870984037158836576810176667579924933505105793529324506741124422505314512808113473807044654721527426118746468869267587689821210924981879003157552400351238312675855421529132880789717815661884763281547612968792564326702857526155164367841717192774630456897655433586053814990027908742942505538700923492257197947302234333419876269008564675732649183331340008452313119668494109606436547500877129954570898141273783123067134128080219331829662824622204856230161700421524916206144815452063438634645633637885117824797535377918501439872023438109742052964552574579707250555471004894489999387842804910593965942435687829917717790627874323671689083211671741473432143117285552364911435603779911191517458813845011590081831423469703140852422090374065627183453546343956631847208167082119468235469081687474171428403229159390128488045998814972067926668599840936031048502576990676076767100376943097432183909630899888280147938828863589541361890854974133271853893734695849306990419531428113555698901427337010973266692532520623052531176538682328715505651123143448784788980422574370977110197726604037982088182641083540660455821197387264946711569484805175382524563194716180289753379307260669317473246429650090116588295513721051578012741968396639831973398959345619306928851690450220172155273469952495974564636072765283257797692899068959394243648274625399128736959048607732449210229820751334559945079079350402731990061921887465628193923500124875793123918237876974290690344506123329289386199565943994290424516941074076709762248142714461196340968330235573137993556881711990150366525176784)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [170160413363811540364402269794306056760,261151591103100416586179228,3109858921414632362678894289576,13363142559387927656382888378967024009269446989647412927157403850249495492,13363142562680543733607452520246678289899864598054692080808710399666054113,355454497563666482378137465129558545785824343519881494948487914479,5082305407884152269114161369089186833100384401319773352575139670680575]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 46751450526725463426347760013654262458117884666457661750273001925096115721298700809498678870262239969288654367368656187142605656751327961127579415531027615675699488273716835035664913644963514323307369132939140875802095510439639492625841357710483226049102257737658555774044197717834596995101115197437232021312837962440998443377122321948266585218086625927646892637863914233185767421995882220765532986240075885785088179595514931590949456694903605622409558400146725986746062437035380871827204189496110014601060437091263308642978952296722730249841239123079968572600656462321084727367511250567242809046327157605830209496639031552489990797755303174696103792335288498673305127400316095179103227366089759095265110835277437579494856474045402355909772720928611125592433428386024563120260643259863151550310109874017517761968623202808253213049099866826211716420908971653115361613902356703433933881926650638891114131294242781894615761650752205940197275861888318211783753901325431159828309300520280900045827117372197107242300619381821434529547603075034947858211088549448437490472494964895571913374180627925550030699366209028030739974398407791493289637171992214377657613521206532889941578227867822251189564586838299443094363574142820945137895714920085293229123062403288489577966879016649326702270281712555972313351944770831406021670356235169854410089595767808081436733387081526425169007995988684474171285180107625143190030478321890910330095287427858886170923937572450781582500165933819494308723725053330382460882107398584297468379479717570928002105315119354519081413609100163353656577929754101136152595532238315106524063661641449468327998116095222461714470768765949336509663728991619026885498537549851537377929980655380089235046609758964125247820033903904430861004871456285906042960002934743090214245437815982141404590713998994861352085302495848083258194747204308322193316579377602165501820500618291605394486382032329563941333485891793823514894290069917347037701573478444129103567568763617992952601910865364023742556256481995182619290698806402497299915105523183599006164969326692943781004319217196134337019690748447908235668554500625366927380072571209228323426120247012463466206020181459909860061666399215163993414968433350829074713362685269926916526267224004509798151083555258593380959674822127764366109151519450268214004685723287699395900594153446345887691250262340218801493310400205807995631537513120110458843047624621319635678881874480223315763620201334618759512218489201772791873349511866596438827448392538725280135415430893128086187982345846328891918470420157754281034407921043653167219872623294383300900970311332306040225048233079663973887153638169128947996514900375395597204377992914826532745284349054025865117730215913868748215276481975265017809084717643803316953171935905199355337720506705248201517773625576)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [309521022099644417903715396,20771604159091850724716283287856197,2060182498991701489093278458958,479170747667531012628397372091110835774585,94768063610,3367319021942404517527900808328,46773717312050034802692597759863117974975927870820,284130480582260752565331406,166214843920430164697391308435392251477053164739271667086816077272,9679204061322215362434156348064100547985991145,309521022117447692461958635,2812770241374834219821772203500,696978713618273499355357021874203723982317,85080896432359708217188662077546980849,696982703006042657753380574843540115318258,837499767272462137647705565907612543751559251488372585928535669900519562687964666,3496053900972332122110742390269,3763491271455481086040912356862,309521021829217316310246911]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1116395567724769588306387339174185444603601252007259758711457843238580296463907528428169450553042039783342443644374862066430491499022778041428021306258649658119581666279115093576256121597022989696956156983616595928628344210562200057054951742901629219504167477539931128342783922657909314495348589947422308526516487195659847274098749931815305872978192873173081476814721136428203309903533769474896128798289086662531725608383991312112701828431229568684344664271196364142665010982405128671950877017348147737034779617887283998845018606622545584137254113594193941657849258314933271688026246145012044704524023322076319676534284801312448824596832948422284626244507173221587519432188762134357080429997990141227825020398515541802651175580998968076128758149645199133514096434034941754587954016558369753171136712079094623623244793254221209777223263182245115618064593308703609702162658221898925808884382861118285918629460870403577030880417881229586027693120149491363747479724280893895293150877762622987099978311988764970220888926469889285031233486419509194018197167169064883021176324981208889783762589023637771395060620108364044220013448920915105274402820014113095923654411568534888753964596326600469097157562012979621713128428974247419380254480404958875546130509357546084660337678948819053246555013889999224563396564954104080317400393400800991337508597050531309240697064665311536777000528981844895977145596867747971514974416199752790441465651099214714752861385975979672585575909727530589716744837179463551479349295762659772209156869683717805338844779020909725423425777750662421962653721791584245291063367159077948090838476653821260243213430737276731039523960282520164891499064050611173729640403484662416037676218680643189439886474018798562442518570363693328992710573016694362678822131920017090280197776889532001570539176425709795245962007828950677672151369938176794419425295965768497130749081869570419829156634128502038716168886407812866589054912441947443322978505042971213971741356440262979949178276413416172140498102134133535550283157214484342254289291145811579089767370420092915263945145787186990977644018127846582198949662199091437674690010584869596552361953589869663351987741076219707663764488848978719976867875858865316486818731621310231866137402531777360462609470657751789121856163766013856042281370689675693678553649103977392715877443084772727659886681001674778711221240164607672775136705742032337923076420808393447795301868729893561890522170257623056344071736115221011899226383310450698517161172002555424744213798579953450926299213926506710898131271550868867948495908147825652655668252383985844608655343816748338451664889572348650043505955721837454874667839971172487631082154428966369333292069470160650471709691306631919419667024224270688270093593008956729756476224556204490947738809209264541012547910994857223392265606369580328354442123686652151436091999308005168)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [135591479132673592309624908148512712238,13363142559387927656382887647502576050287951044038936355692407699112355440,6277832145681129781673587693916780504422616856521111267063,236630168396481928782963299904695985916,11154516328548279367804279104036210356426912080083356306609197188470957856,343771569777608037687465140456564914745074511798138682333234925332741539129125,933860498191154701942856225142389639048466500448116900073906431985698415967364922,16714448743360997212434284463810363,11749232539855908923041878005420075415808029889264539203903922964450373489452037561821278614611784,1361632001396163909200298803282577475579671400056761675950401995827017,1361632001396163909200298803353356872837832179465556287882497209034570,1685162881540835417331385745038736997360570998015237967423708141348683,1361632001396163909200298803320689765613422086973072325569047460734796,1361632001396163909200298268064692710844716003199080266414569723946829,1523403201537931578563383654451284998869927946495026607910186983253838,2386233390602916845154790364030114462344407936676861965668814017423183,2386243263630260772391043293845209806447437833092055767147994109077328,2547881174889655890760730317031790490585579514544199555496031023163217,1361632001396163909201029598735401095938427510494829203021343186118482,1361632001396163909201029598702730664913851302833815920108078601758547,2547881174889655890760730317031794478675304194257048764248347830806359,2386139596843149536410387530786708693365623920732520851616603146708824,2547919022900741229650895480939017165613506580098151889461584991512412,2386121494886752051992728226509672706543756648008660828584643886475101,2547881174889655890760730317031798466359291549004667475669528671840094,4305962470803564383,4305953665045817184,3163444977673460665786345196221819738995871333350174582625,14246889655568761906057939524273016475501447955621474688625186589508790114,220754732801520181580539619929831788091303163050292771367972169513374738179939,27156814112127991048036,31878297830102413666151,34241048387993196062568,223463641323122148698964641806592336315558766293161011240649303569807733581673,161040381697284181084486377494870614239848512097885336894482065735456586360682,37783183533699854133099,37782895303323702421356,17710892081741086615405,343771901384963563779345568023205404097128084292846749422527354300573453281134,454574852319145377717315439,1408191036918608576811783074413930291802352372079888941408412353770671165019416436,1897336631793633519205729293253160377341041698723806588179913925270597775002855288,265981981647278481251657598,302267466641313578116736895,297431761831604795537123200,261150114426746624975333249,253904972629681872006571906,1363726870896875225221328883853008285400418519001053035866133076387916184490764163,2816176700943394721235195959710914549206789644469343464392951890878008611429312388,2816178511520126578814020366961369036804740991129030532077522933844061330302199685,1363679828814375252822374974846319504089972536177529250854814109687818941328680838,222465965307826231103481735,2371537792149192025468892835554175938319959699458862853760889248749379391720679304,1257898213499540007081870256009,289494359231440717029728038102024471662388660053701532035191197547916020574090,25475914770254169506596976461703051,3763488853161210035821708502924,2535598632217677814875058530189,1267801729533547841065360975758,3525783811222792113375952398223,3248549315490802066600730978192,25070326067007295435862680506361745,23123214749892437849155330336515986,26043812374326155910078478030628755,1040019230171691080839106987120461500540820,19960198763676741543545741379397525,28558890605644399886687116328986518,236621487644023482079281198804541826967,1039986664815961096131680979109585678395288,21370669623073143865100557428968109515508937143888651680453063932981096397795540232089,35049202246809978369700637818120090,10385792185695836846416494389258139,249923746626636680276862799100389779356,5665020908974968165121436013098051984715048861,85080733846231645060448782714455877534,84415795567524419673373689532724045727,236627572248052661368698637317915699104,80427462394501091991190860925938231201,249922448552422044208484159472370608034,69792323650963870831602246492302092579593207474083,5709682289068607763996931078269480923042736036,9679046147041581437201932101735478486203164581,11419310151569972006240404144317350303599650726,8385886066379031834405316965822379625117542311,128621779008942860494481291656733814726587713349544,1685162881540835417331385878848662675706142887928615057281526576342955,1363712396775184779361583314321747437555156366515283826628751329097216895679096764,231601848643923029966779213710429264073772246818171550431996897774146750146525,295005646213179890418640872,34536322565486464952298,111947933675,873017064450028,18664317323989897548998549908104824715477664403482320212187851224973993966,32765308862096431933424,139328702060627249070196396041489109834967519440746205919150842634171939186674,3109858921414614335079802824691,303472260372298475667941365,1822363807399419796633300789239,286547592640418585009416185,2535582907033158461037272197115,2476158156303965974915583076349,22798696191397717548096695399409663]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 62293110150065789856331689899178538870861082259451298028950034341886398090955488606849200926111969729988848506074119646634344529393910869835055258506716564354556520370637210972870708417845358363494718828083232186540847353379447786119247434647988804520366481981261081463519880117243115985425236517914270649724316526326642906745852459212944406315310853869316195551485778947110006539572970340651026642445772902214962847883527287776088554283434783953692646577517273545361315976084209879614447112516644224911776839958017106935623089880586103285618634751593205032670930833178051848081324149305180730426960197006080595704211575665938488021189137668679202566643133001938136065295199682991241345335567605749490942218574213807248335831730283228803191093460560754614270802690090469225603253535158261430165639696603139111589158287716253892797870324947000581932961856959792835138542777610953319662019385616759134479230987583192848877415073281275339283349138504169576637995874158938316811568145942382343188055418442153104451938940008523303040457889878993261912648839616560975460911406273981499960325400442502132172635266447267460645314987608482852657920866789739502215905917879913318814435015876983118652764963086745532409189634613132266670068848579483772686022505815841548284462909890614480246622786976011195138177914832853811047385552083930928528988966740049220691295599708579761315593409305716191663426990049815073517555175854810496879577512148857140113867772790495987116893686216745231249780691507407981529422450895336448307494741513420629909398053188698015764095304709225357753120309996668705211679059832492284894727880611824313437512623689499084141628693347648304825597430616001158848858787275248092311160627678197945248570620707295584878626682770091315222297025282819119649020107819943702757382051966081404081816174564107403875463550887501187670132721898266760427053159013658458330777893565662246713754035679037456388903068982095185570429854439766227101817564475188908537782873374927229145516624485188883440437188465220181290506525524965101079048523953294339477063861447078366793769431862163081537128387705470314763766551090982449609016784045895169424272086233498384735772301628090114249394868653687011630924250238766024534959743202594652514100590924055824588931247461364624743162510035716599765571915928859489535100977163573887408305185907910491359585566965764659941384632836108140969016894449647675869894265183631929790333444389780308438394178491054389323135572835213080501005063756117074455874164724821947273621279473671102240713434145400028439770662334886186075694319852889604052668232192206777331392893434532535848838512592640815480498078659997989496252542449024828322662513529967412486508106323078856941724921755663879753397021430111607359846945576283642974354691094210078660579724019839130389865753058869114935591949990196658373503214067563184754921103059119652114967156764683256630216607344564353787691823733136898578567425655998826311134164027013485468988982472707927765828031595990518819027907175692800661516031998192684421094814905115265606037563687377730832681228619317376264821285361254034665482862304618803230961440006298090183788661937887886128338407334794351852146069204405983322)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [75110144792879912424015157257841469440,343771569939379237829379932386921924294132770115094182696561164921785171470337,30507794482909274384905731513837571,83086161735366037685848232791871875077,10385792185696870026214208710010887,19229903342308632714966078421952520,10385792160306032874743317551573002,63167640434145864995399630751977446231822433661373054866166757769623961011386046637828108,7771602015993960870409880846046699411457545982628946615892738924017816334250430064653,6132245375912868373881968613839963846147378277234960178783663289991799222862543480847,2535598632218290407786259179536,3109921794411725509774216620090,295005056259649692946294844,28558900509164714133658722028546109,1361632001396163909200298134254774342604073917067984897760801836918856,1808323262062347366125037490113259977189757175552692516258855303018190381946923082,155538499742175933069696183466681722956,295005647204031172940556367,20771604154251276929176833787717715,28883785502748979957204058613377109,696982703330798930958641621352487905683542,294999743326995349807458392,294995610878104042180208729,1808343163385824972424721641631018949600743693760723827068113286948087992850475099,1897251586154894438015743924204107915235338902794563729208578438792100054879594591,33832327020620519832999479015532642,573409107201881550745064819273914108768621702961851895690943046832516967520278171617165370474507098286183,421298181325352142112802926443878863757996662731693257520507742312,27278087715277187696048213892489344757238952321799987111922551242390399082,4129922732009881355041239885931,696975387951878086046796524675807601911918,525619979151472,12668108303944599452461950083371580066676500594,10304702164987346168193954175969395,100367099473929917360499226163857221782,288967807390610255246846103,10304702164986902995967419068770514,261155132878085723250518250,3763491271455138766296455211247,86599681677814171598507762100464953156627178612980,550787358582311615879880514846855232581210924779366651,309521906732505307332438304,933855973847867139266260765083339406950428987695583244370839429872390626888280361,28640030157249989430477396732700973,4129916686052077215054167697712,14207278169914258500716471697300348122876327572066811290543619663634453785705407736119,69996295656067093256650678469615910299071670277928525906779336683521929508134603288770099551597128062,149924512236096168924965305,948660172608894015883797789435174311507393999121349653521988657271799606807783894,23123214749892438353622262155471326,948681884398729444944361584400064857800443076570586107597351098413234500065716717,295010369642523277441133039,19797810774929528022666693011991030,60153667410849774115226937595688061351179550445715479853154231804946301202495728785652531292669110783]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 10302057668561465627594967481688721316888301683971878523108011550355267440866711463178957198774175795158997426238184180853043804110239881058976585906131071518219572291474637715046696967344090994987479781046894765703687393810152756512080322021455101213072580446800971170972854964252264332185285382969078647613013570651121974308788530033368264973069428339137960651142155769449083950791802555597207743754781534891243809571022342970115729151873616484167690598508391054032470324714990038503703243378126976977872562269188556455211625387999721846299430379497067419822352401269418152949275068181258886629838549240785667493446948855566379253962113362628554546026886295627749963824809416897099114633735807602712299702179423299535499258661327688866112955546746158139132120259004614533349741391763490707726128273998037117252166753688782735409182132447840843905455033394829159944447419420334112253413664349106828971211352008938507404031774016707037923448329157662677346140538760598346722138426306642238068342221643552417084693195255159568478149600810475684458420332451835302786339151156342608435583913047433858245729963006002990229043122241243498029586588860963694924429248707835724944679848044437443300655753758398687760453619481975791151767568607126916946647095978764805411527691571476841047778128538720117024233839518886169946240232164984418907267623379672568344963472437651652189529910096295328169471698113739681432359000248044336538035157800835232811592058937532783395303381544959047286137655688834788044434271751619150110863531742526526003418407618491511668233097306114673227718053259303346054960437533397097588511560087099875459291429093473119694192951309362966566437426745251982770364030495512042992129815587410595151391254228724205177664704754208099642569113988557770359487042836895960387333396377007444330250738487660348127090576394971251905161729577571975370238476231490854017847299449396189452457211389907474475141221996443660679479567105725845887697174722888810822154628478889764574258343795782749567744486842230439546885530832765074939009206165510970646004989223211243594290597135423454472876055808107432864615253744284345958579664006518136698616461720997772748044087506680840686428945972169450751031223094599816397383673652911097545789523065645486132975088935055093179472155024987237872032392345078722339405101464830458849197684084717961794205676541481635857997761907380477325722043235950285292698468075736673206596743860705185176505044061951767122396941004399750110802441929729087627650948991612143773942927107846510712409386378103961561445474972623273506495681277116280988892910714313541910251428060378478292082534177117964527173435100745262498522251967107630438128016043785249528219225757416889110845738332141933195264388879434765278107577336867769821471588476105228078994979476453846356197913316469943940668972340622037798453487026822757483095868865368760803388359326524909520164781588546288406399835787248477238312883644698228941227085150801420329494153519427428272059598188532798870330537718394130117294543924836410840964029253840554)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [309521022099574049157311034,6277838097646458456327155951748501883903071156113007864554,143572526677257799496838896751829084912,20771623995146403237001118296861426,14136138150228470800575580304523623249450958446768149429317296550588869535,2535453542820334128420680788899,748566919278325797527983394098559704865542947260346757277273160794250409683348459,926428091696293030893148932732908840018353740668635324194130583052194183049800687,14813806394896877039484704406456883776244401125093718156854474812637009607627875970033,70000167409619027407894935839816741716752176760040911084799159983919964582109148306541606551949569023]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 66942649766166673943782063045452193356526121153432520802542086853074491015027514715161939739541303477068796983112498619598785836303906192371402057748373708407765627480887373709936199341810615277698015530046942298841940902007745078920481254693581635515803167964259518272389645260734813060650889360747861794865779152737148930685271525411965114921230901249744582455402317438099464713545574249439036695999766956341494741708656009164157947158057915533590700465438953241822375721149094371097431263148044189560384017343710209324932175790718815230474588564327704799209485340857733298391065521724399415334679744516759560906414296718683645794477617764861018745756219971655413749411740381166353436324145776760105014974520356469403288092667418324968024606543256325722801963868143612063037756630427846825503084155572228617236649115201171934195347450301249974181348728117303673999316557573673297800216516864663538566228505522072256386372062019289653256253043453949412003028663618919222618281387371769335858960830441167719369141734025519894742631375541359890244124763648526379380430832302852599434667429257518872170257342424987807638473995156712496134758164028744235827926874331889136393522179414418031533123063767459953117831736347375536103179470183504661029712238064126760530061550437661709618431563463694498886781749878055423360917285957941567789969214382908384215314190454781108131902848684332871944468723562726627005897622734964744540489066575782170734500189945932406524981925213378171026922364611276310057370443295462296175303880143484842562173194067010711447258285195147536050763735579858563091551537696962795577293979986423375856135167098832865064945610873688992303042710204437850185339905230309233401780661589221024873272314866152710119382531190923109089869702223158606768598648694225944388901130584337737664279536420556571448246548371457401178777662683442935900031864871225265116119040379014797595444219837447453226583637850221287734362510357754458073198501350896274903312755583023724454491962991926117003023548893070214667847097684975170172000334086837638169154460507072003605861239963240010264565338393274799159465194755911461578031636808871942790006439861134610901847128308527314913230312865387050420948194992182397799897599541717116411602716707914720270223627091553304621411001628727853270284936692561951055077885291917069656182806832608944510089569535198755971479222478197455387857869038340870376850255143559694607786777871989543832413539741375078738516538518037738731324637931396705565196933741402082967280573434823712197886279892635917355338061856445133026474879900511995578603311253895357916747598005116938188040846575309137621276521974484641722129597816026038081063738086606375395671815452556273225747157641663230103495317018442704813735702415947033849220282027410037794210108207391756790799637593544230619843166571092503575210993588)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [1043025090139775841284306700231689262063466329919056407567192175336891392960952898068649503746,956070866651473918470232125491095882693563613217530920473269215635378089922554921,1393942807675823516741776102833343121747190,1361632001396163909200298580275122831087271763197764344446940247911928,85080733806648996907644262403961318907,1631242988206534137742051714783026643827497677428719618071742436765180,933838785407481267400257475770471710589303368922510188622967174623258381450898942,166172404342808842633237416267086851583]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 569161615428065235736284893183664864293439706552557612734944711693168754605852017437062512730133432572033813782518529415560555851106306384438996900727482327337375361733559591201034028396824600986595776466751163263860421575920073649732803812605240342637250149814164557387380852004007664103739987093879153352880939438291577722136663648049257411866590566228688994260110190964991520288592672205213052931151424133921895192402397930786023911820477062467016441140487018482781881930429956248299306751210976757096086564320425860138700026936581359134702416250169406844109317992569505091804163754267802591861037549747703393019030079373797086990877692553849589003770121309716956278117337730188111767186766873451721357242033040327281406958910507619483703620761606723233842360463381066692471393183246629373987304338641648355472273501304225572415820380418306033533804103885583549769731454165896859066678156883127267782882011836506292691486237624812991552201837556220150654849708624122834336670803679075968365572393523121937156573989230492012010622214953787975868175869053416611411191221372573623235574943183622579656739111625396304909010361090662704223455646091224856471870831549089002087538999753976808679804047118264199208723329816258100317287650095782702655473643754979635726705001771206921846716278833697537680236418442639508923122052290327067436737298702133000362364685475014284759831490362479315077354447939691981559472547893231072325478541911073472574904755657211695048766199264059921216740807452446672191296988283247682358464669634659283158387110386550424281398479733471114692860490954301143274004618552869029260838961176074186081826045638696615392816771402878605607954909758867983186378768716382547907835497097690773559296233733259095151342652849222351936285540133911725406298539984839268828408275025056347314043774706991423385458952062110456989812062720240578500889705391201916423905090808060673102325080401954084332071513939798195922816355581882880919466279989796466032543351390118784192826078591657956637325483661802579242923700555159906287297055869731916972917894660938969670735627635197809243272012294532224838264725549168322574884505838128872009173559737488706428675515893544006308738496415158221402788265779517236073618795000520798858897067620997854674786360670527492906792220323370644115285691766701448317211501517990258736887504960753343609976065125818240168186481104683432050776503629627564574756443830939962743734177897394524470944608206391069845363843855243464462476035047873904751837782679694606071887776617482000440930350689894379396853176210760562781574582247526553964163259449314836842753256924936221138920282437974071354134575456670585647256150631957087423871153808091814529453580613982802176282128166650765997991002085731114759820200013204060022782831467868)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [421298182894702415805235810986579816599168144110309453303825002190,166214843920430164697302018338988072450439865014982964974016687901,13804854328875139816003276895432407918856410964587046344097429192704159715,227305209928726561501769701,13915282270423788836602232989228840326095628708141772528980029580284948457,11154516328549685463130899518685931485662257371121774548842434555937976306,93547077964642003823870119361052698744842958041082,11171657935271661638919860387650812353406862145674052590593470159711802328217106411516,30506011848043778176238358417960957,3733738388515125134891374243839]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 119116482235606365396226190452832655079527611245513759946216369195111294437432566509834588122072461762716938142831766957802115829289614738567860590464036592511086401078909716091977949514605386527609667256649088317465826971095677081282560904537154786091772456152713933742018258146197663563161609129067167391697219440604948238205415200181356730049460849593526536756951871450241065426708751829139849242945636616237053137525768562164055815759739015493105648829642538435115471741393785582179015993910483517162654356179697010220140869872052230809618764849914209216102351167923991843244447534573860160315374568177842273525907621718985948821911788265382974877616553804870874125467943443215003289427356412245280098500520911904010081590169904248626301805475489369321457670765144955093727368804225428935767360941514773387306295418825860917706231961705305761846570349016839258669545940407473243916603380132021890819383764856192195808530308160290932824396622465468593361695464893879685388479702365047372870709168109803490031258545023873736524519046326290338262884161758744481905545428363748153143372658932622927345331726479045724735356572510396649405029890086034118876013040934624118755558666301275336236889615413310314949696847364012640922711366328543105984142096056232858452506915975737098284714738883441618931069618726526054166391598979232934109903557919688443894172830901420981715116490057793843156964994265382989760109364124406233502413890029565288713876222974136227559635274313531493683669272553470126167354441734976698118601256502401829207917654967439351908967924627981861603147203035837140586274478366221874646972432357947110414692316346906686928304673308929436920803311331433732448998630160439636480147479665442679940430566987759222365376958832603180854038983059352120776276180793800423918004472641589532548025556331569052162622997786533821888504965864037702097585956659648229768543700113894797127235203416114133533380325055776079589749614295572567902590963251659968615137676902551858738220187881653488847973064695557767543497569012718257441427374895281336319327965695485578018235184552986098586300947958654880365118656762389808120098884867793227728973957485938544108863895805248270944192622584277938400858565289106751593012754802785083343974427778011650532742176037304239590472792100175951374960141641695681668538553545241283634866364951518680968192820767704132658963221442870989181295095540780378147756648177313128502711678977089633377460786357494717416292558388016177941072407164784197983680124159217638739804719070944979532081061248574046871591581535523494234936029846896212400458371998955157752697889555019681674475677786209146158169447525423322254718324456128214851160091563840853948621824446109993328166156439035838075140733372539759122020271764338138730305293829560590401865403109288513315170682071199267838369050785263059544808924620625973396176)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [1361635294012241133765170878357013954193020246273233772380745105567935,13252714617839278635783932285170624269802067654077636719931133876508979544,1685162881540835417331385834247162309029190893023048810053305171603859,226183370381072074711345807233691530513972788443746173363872629127382518886881,1631242988206534137742051804073123047681916604177967665091097951105532,383170293157064976792724314787740946746256694031577597,70000367894755027016691024633882719274332524855575291286759695471003917733722007772382744504762003967]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 6983955044638224721510840378960654855037472858987829926096117661145951728643406181629780800663601559830217417434177393065685006205587347425975263753383133761030026508818565653036934158104055120019745755187466978068794139031961567888051020364449238795515509297064410122833706771458541371517123942467803612500481421448313907158945170480857038202948656185323548048959730619527365567941484733598948257000503232104024505935264322885043405670409837527328361754147474491531960725774059707161356432111519500651831908126103032448969779122284607703443763100436987456005442148040016816390608328008496646682495862508899471316279438567390390683464605070078976418101246869854706874787659590047831077883734952549873367671019188336908763041505184029663894130392946993063833501497644630968509676135841332175583186658854429089688671194961871140085109668908764058573312712426736399942627774792893005536045369661852120103505707473975404041750218947050909229257057653527750226191399642911190473707967932463318050043353286960393360203204619530193316547233486732255558304765169294878038682350924868760161458483212527330097499748948598807314817221657241898397814737728795379395556767612603152552664502324592864679904967714003582777559579972739919741321861185002722964744501374202249794126594555609324475507373106086986703326374109326761653061995702605857211302280155982120652698493715752929406852724032337897420425378154928257099269441972615506902242990751813133016294026845209349585173987178813094249900249062230213858026975468463903573927540275787992461110985240049465452052185698189010554138498943834132378068443735231200944531622404561094454805958900754829979065120303249910277822463208925709435225036299306450444059151752637805601191179631392424243393167256873181045031829116630988380506747979083025699225062523431717740268266459394873642072423591270259861775414532591660135786082782233843450679021356674246497420994096763656925578702290213974323058716499277197350664724493776689126205816131772194479945356621176127515263168164903356493351093510187917062041503322896697415122970740944985217221486495815551589282979682457903300975406860916432360253953661437661023416762191510627233529689893285244578041414865568214116440307434932913477061512010622271496202438259743345489078967852960169123440042094358259283500968431375723998147179919013441581068181907429494251631566555625448999446468481102363345447991689501900608030235067716567250072061529626764927374724935306387538833170756911011171143174759184328392784376028836698610324428228866125351153271454831846670820991233466579078478272020351690742612064240754767163549096236481908343766744290515711887262965076332329180454843179119517353028864651201076810361651708404251445860062409385785026205110004360585953967794162024081823154346860468528255740451869681631221)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [166214843920430164697391308435391926869366614263029984329531028030,2297877869817215028660267414079,295012731402225464567689793,18600150104160302142755070527573319864303678022,2198847497065253061516075758152,27156273680172707115594,2139382852078620761445294961229,696962762476675882247957647502127163011736,85080734133484514815473901388221543067,20320102876952815954117121557346878177263482893454625200488638696749429425,232502498598186250114684022658557736688395732162262397312853877963196677124836,2416686261009979848927722762982,199126341333805436736090297214724932107848837576747984858661417959,7710826897868936885389412937929740325961604622094477375606331155101812911002460779500,41964302985925170633717125109332519875102127485153932483549780978350322671,28270914671748161514466525182675795841221105527535879550690297436849730547,114901268394475245170563115400330667937308995110967572971423004083974022788089,20771604043019327310904456864003068,15165900697749029342459000643894867216302765055]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 451409042985768336681071867932933668148059028770889973455671634961419753734512143160701386996409620122682468933220910488288028564493475853634387631910645468975405996907909541277955545125603969244825841452550253101747922706732155536255825126409665102797433540459284270700674285100704336531664120691220841049251793681769708365724004884585304199230203151494059842555698781285017322622310521302209694313732164281810922288773484484480634458429620589939550322088648227617445418407185738637874465153787725195751528046126651792807134421330937065547367780945001453193897551175875793128817995030051316583469949164220086087041236539161994353138732828432400783512571180012244365336572234928496525864070418191109340459740795731111391932926786537516542464939928036968812637277123353705814018168097301255190239926161426798122887051470796186882427406616281301651925133831069975105266957285641572029183765207642182079411127989359264904949168119116828153029894550468117661493269493983978230759922007027243532991399157699855973189900325006265222600461664738432465943418362526588836655563137076353533296545044275250078164839106053555930291326180617069939719258317894803702757276055097609245824961402787479664681632155876551784745709345035372505713212015422648929276750875000573856279877926945064227044471534931525346304027876928437446373071866022620799908058174110690359835775992631265971020078069213273429358103990440766977211452254585265778313437070896177488404218491022639229245546774363996456912648624476953790497553342748012903100719554199881548478739135858899500752438695997615040782252091903840930205995589398818284414378572910491652183780444613396370726475677239754358976977543714056610950879640386591928811553636555869442937140611754304847670417785517097535968300864406829625472671763809632631548413287103022309966128022265581302309647684968776688951443573517997404340027658146868201894348736018594741554029732838443213407262155544877305318428045300239757046620261787795215573507616057286967063542831547555887581195776275063567246521102490078321762365841808794568666740601962494440846324512166576761986642367882422168260601125635065137271091622447195218641250657463264104285319559402943981497947470116215208929230588894146361266259467489548732310467742164909486226540489980657352001422205458276396556049783521215828712792571290505853869167609012697515645637393019593564161958201324941964084842455008304390767048901181606630656088372334566417538738362852206354019720057446327420274917181368955551522480828929638361487144384033916825400835463459433564810313535770299100584000739066378881174189381573896606270611493717984821795463571898348095391129433855244145302827963076342369533958682346666393011978221879637315455225737076849428427874012558553549724502304558029992809824352678642565022154622232264434056929424282286662332982191232391961500260595818386910231289630988850011439054324385353)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [766336932425644071433388163539757647185888242937000972,166215245851103654024068699837270208781567543887205273346167174273,166214843920430164697302100010079933641785055975945671975215723654,13738620298053406123488049383899975463304066186,162180744597126237475716571027415823503,7771601996994391693868988021164030250207596896331874356962117924891868694975762035858,294996496465969952686634132,3367308141019678125708656047257,85077488393303639970873769544018359453,7710893607683821370119803848688706568117265801143280725717323084481782814170362836132,16815458861066192483496878400008019041416180911,249912469606897050685832703601142428849,3050424501787622185336264357042,115805894091646716067944309491625405940276989144861536116149847161340539598003,3050435389646270299072333771956,5040518369665793692715454110888896775879980218,94502829394617441100444872362800700004116999600178034928538010602360102189161436221174974,128620351630573748646313157450943194881917008508095,181356583113603409152341201,144754027138963282665249970652057239394953994242023122289577128873930545853651,295005056259504555800032471,222464194294377922935289049,19797493822388461071114506871928027,1822441187802396988364280460516,1047100156738917633030127902376295522156311881330565203540159788761821527591979183575570478312,213351479155282403686107757792408139171,14136461681108615472083711391688305192525045946970016539898254532314035645,115805341951937327318283993505114268809056241133468449496703383786784731330003,87497372326835576369226463403434599474309248624942496882461114201827353650110229264824504097070806487,14051311262060454321048951255341987675398923599083981387976621023515148969165614692116128256390655]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 477990187154368064826856753010949505682964161129066050787464089632643369257923247025475450160747373028686897979401209652020862106572802334650904215855422769118206788255711005417899459675707546209516142746353075993137290678918694315733480090264586893510033190345440239960518605021405197899425110772696790224498486276813511391335307414974917596241137542613836129759401011977560318822829294648146617542150644861609365592881902346874453720031593025927562931758266734481707943696583547998072261432218052647645265229715122182104512292771672491326022298053387884533315599578742258126935398802751091483460658207587548470717622607555064654630468788687019298949633590073855972004405878050685166086036006246746279927301070603859953811306604761793938351339579296605640469532701729158103106883967670064186005302592407720395635434987031343512222407057808271508166409589840992298590781867987636551407915129866513401741018242662218645693377898768720984839802393185207192732915276742703783799692477842235384386171428244337145064376817582296124869719860956447804055307567980922033394143644218422633341295145827047599868137542322006566687062312174607070846232013620976195087530621397871809471209449645414385655705169442844014490428639299579706343919217639725553303113427493136157013058017126892596603968512285389423750429951171670741731341943864562254550868108942505089332730438841868969552673550405455306731159568625946941312220093505044843809350767169999435201496758629780058276896374154116938033667103347431405320725066375554815834117285465349156686539498140665809007733607016115274274846391152051745320262536714552905039208659927998147220464284012137889893940810618852731755458597143845738873997963364793380803191932974369519888742108374489116596345613897859478436617446189443091469569087457021588151865935366945031494646599117119229953955330333337771703956147563633169974195788343774286366035141305313103696704605954701096646354351004728239366492666549707859048287586689499363123188586261681162426441089798866494670032776564659092498903873104637107425156468110454536304108800312808263122252918161620264489938863599843656630663233021532461501190417889052172577918909576427997652224887751103574264831383846880576880035952966772059932206804634370277090813022313710171054930680040630719025109017000084955284772432039644006280326910156943608146448748939388122278247388253463369131274538550296926951715286358146155390795938138280639796294369028176739789670216325025249441878861915631421931059430979883700529335851264583462622025135891473441111441455211519161028233702863963819074931868978166178459971945674405606700058653956137114435096683468527336690537672690122554785555655893657015427353299386688791072155463529939261763352791239279649679131143449853763094631610557574721240207265317245144761242892298339277940825574877255322249401407931481058519450364852941183268953618992434587192056248668724)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [696982703249649478249851455884525466318525,2159119771468162565584593778430,3783299521305104720459468764984,166214843920430164697302018338988072450438656089145335946332501945,36011359208764097853384,948681886496954710638881553239715314413848046407711033321043019645478473811785716,63664963700201140028061714087607316099652249316992218698395274481286548835302691355916287]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 861056237259205932363760515193146358314207575371952293455019313345871037472776655519522692192336917938038971300650114072784981087959998944720609510064277567486930739651235162128320219639072130056418935397847986031598421716861735577569766596218977291445558314504537038862858655594192896641949510693861206944484039971654524937351436720455284918187622903668260667279290043383592753863913773837458538937758476781751266701800622953275377991602429932016211602672626217026550595337912696753533812414903203380642993724480832119634254442775144812603403145029677358590253384515624290038545957464294259306581735794534618899295012634453398626932336345380900381086687621316868606370648733975547263789383378539857802673208549438887425282311347069930248566080409578745062162652710381241648170396120469636160482480072860575100789832888160802837011752737274379379390907230061361965711669661528369032956021762050221478468089608834841002145924550082070403724967030690198535078258110585972853790531859868305090163882987334183016114641075932140344162696421725457792141974248290977563046068397271410331470816981879708820200693182770615925882463533424538383398743060018925794083376739327790367309203137650566371116600092537613152393307443095636148203517666626949455586173331594289832854715056233192910129522654735791771491527390557787915602806067952410109876603698674697664185190692569522152614993187682284110045191791323153483903753840971269745219177645625584075134382417574598625956863063104051680404303392293104107681298998507220358365189972268638526447817231077754000713230798223977424377253778475724151992358735854226002265267760023198919998343326783907692740195320665057364240863704224362342584185880943596665722891260229653369541098117652830380510240402039463832131071680670260672920218148924219050212365801709544773857690545964275994757262980037644114365403492273390462169273031874050300942927439868523238847133338028120310173482398883502694759947246330395357883899766018237429075613821444986781181453525834043990327312516084927983727659621619359070923628213352768456965604523433121072276801595281219709208997615097595759706701967448267546640698286073617803687247341065456951342099969664331619860969941071726451424885258912261633078401180733474803264824693987734005503478577207235229505944530955018442216394553665213952033176938779220508210337964978678103133241757347700866363826024962210406326165737133649510994161588105061215596977055995977893418129994770589856532678079452689688151407310638722710593972627931334878171766276794413577323747162307678710366210363028109770316381888645472720131484746500712067369549339098444396776637959949422151165132468644492000943663199350731968082876394521718624979031085014983342962755115543391578024785725014617347503329417309864540473147811599401556514352882370018304848140391428002525)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [461828554846790351815931947,14136394281241947595484224724284479230249277519319989651323044289822488754,109422708619530382336525864438199024332749990084591866742923845981968463402242099126630585,1897307679022302586943609964697628665606576199736529335832866193341921691391129820,7209697813870289856066307036959970798355263328545932465528211663783829524252437860992768234649864,1393963410872017459767019475234355477379381,696973397598874857924070202857415923792326,14136488672321275478777572055336701905335228736541884554865852095228180988,2535598614804131599459704207871]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 637422476508557173436910024114360558092158120049453098399222557577757296698092421429108710781231457251550911813682734419032409117011549984169643381894583929896218677197648281077000960947239776180617080732264662082284122316963748264091612319064141312549928065913827350232082002506460675530201996195467191556066565696673002514899035868664806615887615814007787185945169366095874991795914371240111014368224513632503706638093619077112995787653135651385094715063203681271152383171088416996942617493972633778326460278555455015575637395615175265552784555618704093556799312792633705711200814117356113455596789401938796715607530842498464136027014214328947009768117483336255422867893228783254874940866082619280465372856681175078467114454907454211822501719372482920421669267116758815069931941149402322425940348233863879752338372225770047612319492286192187643263403653140894722814455795889365722749920203609454777456922096058953174906035096304993739122094403389667331461497271125484300127414536092448686606757691377275132018411993131096002664648271512633554249736965271419646695046160059793463959589128315581942245248861701156928828429137715386608397729666951307757711974929886278670728412329014323836497747221826405682900865055345352277505998783941628485096803319117538069718418480380638830871807551137959556440948432606129879991774021131204582767052340826088830069278405348665398931589761641208610877922835169560121516358743851035948892424424482337328407909351192873335268489827986012016837847296222830383919063368749865378090378864141230600231095576580600787021831984772724827477113423246838368555156036399458245240377278394617757324703187599857673269480152736085091503293376496206606582979156380672703287657515630411904859950855379546284854235217991455041510970568510433044427274718240577990726802685818430168070301234915068672310931522995608075350562488769818380715545290286810327644779988914944241679943879783281033205168126327571941127764661914096772948489000643324240485085200349380282123534488844602281549314210527805624144898412778416385054411077405799464234535562245080802544913302947868717213030107905203138166753394482292806974928653419405689966654473755456230870923468536499371803221999495203090179574939299501415931793858060100834580411559977067953782344525312266522226053183191114861657486242770565876991322734947235362615114335955849065866004765637222259477041698609417614564352430884758047678340701924976271799337549291692822740239460221225810304333946412314143242059963507723224911399891899958320576431616796450819798819120836449855523474434262445958060133979651752049908595437515163579476633145319382761942687751882938928364141872109986358596274739697992495081522841809050692830236198033605378359500427336711220666818206650169120959331363865265808884213971754232088415541428084689)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [152342363875325427274578433,421286932808151038562137125051197297031084139928032234192215964163,166171350073457306536847184107223808685,210644873235053879031175081492626385642727988488609091312425270217,1630465707926434237200795134089157255352059658171017688083442033516849213160455136,113091464860437728988044048543973279860332026783532709806491452654115801431011,315249121014308020298501663422635620030072457053706820705763463027045945067003609656657378577426593523245149629611007]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 19494983175572380742900963346824700881886235974577367818728562265589296563245061852087155907197608403911076509001907208713458379532920415572371633351833568566100902105728735998681315980846264965748823062886372834347691739222691401189875678491326728586239549832172160069892421710713183532166306022965899773582624448139765004823841139081123066470659634748453915870623238274326485807240737032485754412720183541026296172550341292916193152895060806317437555727426150201321666589918434659157572149821217765492153022514271067330270247280267078537001733391693436761521786874911661821323587098933943999389998989842656021510864576000709889305277190777359198246691266382920065101805394998665088523422354637086130232239390680966023082442317164808824050315014940661186368156806368322461050973572772230268890165133660842113731982794938793137403570037965407775714157062031344474027217631995335934119571124969108840730107009640951820262002977034787071479251521761431163040973346684930544748544023177783038976438378172488578364910395600957536487205872605044139494800002417695722099636351553542098940473992675712416780810021734092534596875815396853233935747263810404015297682750777267452624174429524463589559871022704903578505612513116363439986837441938913768023243237356597843929377148292534314277319996128222182216325450910665121355039400209973530581573375962491120007328964849366926536765410743233477345776233470375945206500837685869166862355311138460949441886939813734971555315660859660901554755817359199135302066081828431794247260250803957831973603874701527129165002060626468819645706085676244423226456729702513701137619929575003426709499810305393405741902275938603961256749023516358745017986720015871415187396654531668865459537320514385620539190271002978400125319764245046334275808713535864096888081908552317817841158934294412195841704488819058580591392397366549270542464196195258600462589944966936129864592612003076112570319689140901448984849559139802417695845287910161465084631702338808113653630157851554533534162309852369660043645459628434338089007875266059899735242578260974179138517067722053113834556587131286024556668563759127634808879654936614161925034132787513485899815634882924739809839444091141728522101526486983587337967368678782274133649805697738720174807856593594939705521365675043690726143529531845598017740575056386955729695641811702966199028802516508195030764323802361789383665832086468687988288263204873022448937344139073082083196662152785137665325102944480433011196583585922416379745911002758714932797617543514858625004165556662041132987730258321516527855724991560732627485833892213369356944233402905869532034744105791709528689492043665749260916856947888778419093426360320937859129830157198030959559388933709365612078303207694754277660770618855165313798295411068523366051789984)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [205708359563090260904710173944954334127779780891708351722379443426,197480836776484230693935328032167581602866101563540452405636398495,166214843920430164697435909925788988115649685552001328462866578890,4697506272832752787999111937133203729425254803595652750029332163224138102699580292844339788952164620260507135]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 512 s54 31744 (Replay.Compact.unpack 512 31744 38939437443504273523028184563737346792137114717690228158190587176070042912215083514445078898759945556179952536292831419927987999265945876518104622907068730515051850502679349214410351014443372749366833798090091586397443016581695873380124679867779806805313836485718020681850696210235573406917021776070722441268806814068769363961659808411638666761251093547855456636194614779698796407971141258565717035758630258014846828325211755226321793313251713547046730307043813192103321903503618319741070488060495073075221169707510384964586326554087279339315350670441302495894922333533329475943226430787854781385380570527180507632661498380426634297553057241095149823784804131082338821899371326430086428217504518330129985715121599865678982500312639662493134457483548783569569702001697539249276571168027944030325518068720108978922064843455856131965485125627234870637209036389838274506322833109525546749513775136811517459093809108252724098992692744119549070451441150476471608729492060664080715460175578601244496247604359884710508261105315423733464710995015211765052832515538385300552139731535231047610120385611567007654339225251520785966144680462404947338918119863595489474374244840765965478284552161437824448531641225057730016285315621630033037517631235536060539202823047835715527176376275723142652984323117138885755887806685424878673957563699026041941154395766980178454634030704430108843583198835845773293721210685537483573643957025685372860206121747225025139459887885624518024525783626513355372535521974437316341925508764454181163188072277024937509845729873251818198416630666844617690195846159944025621139472117505566879032146079919182161186928515059636439716091982063857204968259212424271278534196993848413312944036498537726141317496017750117155215682961213366095784616025126786350182632252075673337212299913434892995814985866819762802705637548842396467776184609947417011811302539475659238519645437644952620354778882391557860429420391870804818092602547118596592395198383985908929342178491455674257406057758579295235392108956251165369189040441518620241814910720391508441088035024976341040405916535018400092674971462112673241520902695377602840500423923122380501321624624940443289415716464698204103451392205377302103583189793346222998283313512942947983331126385377431355470867875692794109334496906452203998619815819986226233604888910583597990871755153805093207011170754969608356587561400367687380040425253249359589273216222673764152711142026142917249272668816253058507020547649758748871565608032293956287424901494560358642975070298886358671157081340715278379787357060781338714634625180947326187681555934337030197758667904500670692297381789412633604626458682310972795265448763678594857666416915082260261055445246396439274680715467769349242495326308441194929733606752)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
def a55 : List Nat := [2476794182068559001345962559267700798070970729838822981439]
def s56 := carry s55 a55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok55 : fits (run 320 s55 32256 (Replay.Compact.unpack 320 32256 37977423979619623856519043194392095386881978721646116347452074919057552248660664476291492789058050574274915217541750930997419824576430869512788850989326891421141236276880877404768404098802636220866453410365576807804886661831317141128818239552393652509211468664411531468809496041531896847799184970733940419064313764847789051931343880583548787838321327880694863161656745563912924972534942541841170345559110954484934477181814771886341287434912714305548747684429578182430169935365583475655504303634866813651300049092021316847819446055249681555032195938712617393931385928398456528559159533964468944938184518572567807586438741171916985992645425487988784582601821035224959219809780243232266079643242263263565346161779580609174429135061467540274408377189374294983083805931143281300245103288116465573056418458615302028575062132496549008611880319824424288302196671151577279761925028745362080865353511027213736051780426519060448693539921499110225379717362581017884657568720021290764919794559316814768158384357354401906026470371213580677093609461021748877806150389807944812172985874763365540599464141132297074305563792325261808932499972379739653630165439610902013465564319032465948348108336097506736903073751870390202635857984594191469660045983432819719467343394005960247031606858138999362826570039718942700694142396061961332858094163851732621337182681762647695900746335870459334443955239207189415849638495411726833713362653201528644013018417863397691500184584587438752012838106846799781320659567606027739035209223471880782623872310366278858391333170070753993227723939266915463858485877491019060672826856712924547853836702288131199385281818646952224258224040382413131325320580968495559519186882079473850438855834142740924532640346507034605160235195265870785578719336356612396575878625624224)) a55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step55 {f : Nat → Bool} (h : Good f s55) : Good f s56 := splice h ok55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2555224902431229457699856203792 := by
  have h := step55 (step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32575
  rw [show get s56 32575 = 2555224902431229457699856203792 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have bit4 : assign z 39 = true := by
    have eq : assign z 39 = true ↔ Seen z 38 0 := cell (x:=38) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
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
  have bit13 : assign z 43 = false := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (2555224902431229457699856203792 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=62 ∨ i=79 ∨ i=85 ∨ i=86 ∨ i=94 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2555224902431229457699856203792 : Nat) < 2^k := lt_of_lt_of_le (show (2555224902431229457699856203792 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2555224902431229457699856203792 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=62 ∨ i.val=79 ∨ i.val=85 ∨ i.val=86 ∨ i.val=94 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
