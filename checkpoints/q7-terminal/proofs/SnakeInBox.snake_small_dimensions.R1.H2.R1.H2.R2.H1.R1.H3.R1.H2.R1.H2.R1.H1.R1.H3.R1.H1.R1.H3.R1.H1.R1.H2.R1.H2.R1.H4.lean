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
def a0 : List Nat := [39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,464035519238164,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,107763146592284,230908448903197,107763145674782,230912744001567,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,525613539889199,420060422705200,525617834987569,525613538971698,406868431835187,420063108370484,406868430917685,543208410681398,420062570450999,55572860984,58794086457,63089053754,58794151995,63089119292,63089512509,169343313154111,486040249208896,521224621297729,459650894303298,486039175204931,521223547293764,450852653797445,521227842523206,486039173369927,521223545458760,178142092431433,244113327231050,244112790097995,459651433074764,490438295785549,525622667874382,459651431239759,490437758652496,525622130741329,455251237245010,525626425970771,525622128906324,490441517404245,486042933760086,552014168559703,486042931925080,552014705430617,490440978436186,512434434576475,525629111111772,543221297156189,512434433658974,525628573192287,244120844341344,525630184984673,521231601340514,521231599505507,525629647851620,525629646016613,516831405510758,31947657319,33021399144,31409672297,31408623722,33021464683,31947067500,31946543213,31945494638,33020809327,33020285040,33019236465,26577834098,26576785523,22281818228,3664450022650534889795930886261,66311590006,67385331831,65774129272,65773604985,65772556410,67385397371,66311000188,66310475901,66309427326,67384742015,67384217728,67383169153,60941766786,60940718211,302267762492004626020765828,274910391472261,266113224183942,266113223659655,266113222611080,274909317206153,274909316681866,274909315633291,257312835670156,257312834621581,257308539654286,556419732115599,547622564827280,547622563254417,556418656276626,538822175264915,279308438048916,266113760596117,279307900129430,560817778692247,547623101763736,547623101239449,547623100190874,560817241297051,560817240772764,560817239724189,279309511921822,274910926442655,279308972953760,270508584964257,560818852565154,556420268658851,556420268134564,556420267085989,560818315169958,560818314645671,560818313597096,552017925607593,3723878398533908750322635641003,295011697808224143180173492,398064284766394,398065358508224,25962752079892577304330685226324162,454574999821002989960433860,468433028944074,16950504684325989337030410764894259761806741710,27585315141255268490995351576252623,28883389355891336869634975299932368,345287726633174,252565733509590738456048842822395793626,111413072091,102286266588,36750057930947762262240,113023029473,99063206119,111950074088,102285480169,102286004458,111412809963,3773395998924552176819246731500,101212262638,3733781917667420008022474756335,32470161148251430588657,295005647095979992025796850,277153449228916991009379161167478526199,250568889313218673551303019961871634680,3723878398533872666546276143353,3723878398533872686337485443322,30506576413988409151515739703447805,101210689790,2828570663971066111,101211738369,28558900489821458297997672529563918,2069153403848387370242970064074012760346896,110875087121,94768959762,5709633288407771148861822819547954363815989525,27747505066844585657975377033466134,3763492480381300689674971222295,111412285720,3773395996563080669823899799833,696982703574168056091517517974264265314588,11151728447728343269381986394721140575955849501,309521907741522755330183454,3763492480381354750475570647327,696980042846328713859728990309549167382817,2466237714718169757560147808546,2468265072334999844,114097164581,2828570663970148646,3109858921857390249244942471466,2179001770368223919152820293932,4149729770867307780388580495662,3603145811899355439,295005647204097169408266544,3783299521305122734864689205553,567352831906101,39195906361,24795162540335207420218,29517817253581004345659,324003336069786156507730236,30107896891158669955389,30108185121534821667134,3134852824983638336,3711313577287061826,3711348765417247044,31584104822205959606597,31584104822205691007302,32173968282603196322119,32174472690159508328776,33650104160455031427401,33649960036470056161610,33650104151658132017483,4143711926126645581,43978947499132458471759,3351060798986621265,4215751927441756499,4215778315720823125,4215778316257694039,129756600832344,402469848453465,411265941475674,398071264022875,402469310533980,411265403556189,27452034198080779260254,33650680691583862575455,3855534333513404769,4143782301851160931,4143782303461773669,4215848693592887655,191337842970984,481643276636521,468448598135146,481642737668459,32174977212080062009708,508035851194733,516831944216942,516832481087855,4215875087778287985,2047375332365407694500056957029581749096819,2436561010782828160068721873273,2069153403604909313644324564816465576989051,2535609505025602480425011155325,2386981745581888718978416480642,27747505066844585657975389919940995,101211410820,111411237253,102284431750,5709469936918560072515004448829761915332366728,5709469946223156062821293514314445933764678027,25962752021863400093065536457970060,4060585995976298829747195679117,37635699906033354150287,92082573713,2416692306082340262381890441618,2466271564641497293737410826644,3773381483992414502928971338136,3050424501049752422387882791321,2466271564641623431916009689498,28558900489821458297997672529564060,3763492480381030438512956445086,459410703171527897864081824,3763492480381300654490598871457,10385851615283155049269660640612775,393640733708713,3224852227480261035,547623098323372,4060598090105047969224826229165,3773395996563116707417011786158,275160580959274943604685319674409390512,295005647150023187554439602,251482546378110312668205491,113023685044,3496097431305398786334775841205,696978715322273219143025261026268733772214,2416686261453242209024809800119,36750256177291491479992,110337495481,309522645467146318597034429,102821302718,3793203032468739777818262507967,696982703330798930958641621352487905661376,1709724840527343379986451813412339563958727,22717170354137377332263135847420360,23762234893601007636940,27894593875670116110800,102823268818,696982703574227489305465317472948042207700,3405101791461773785,4233764126655844826,4630230433353634267,3733781915305984529824146788828,309521907705489559727772125,110339330526,3119755196439147967406891864544,110874169825,2535609509748563508814213517796,696979375635865440794415236090391373353445,102284235238,2337513710559841927693408276969,114634297834,309522350427347328759075307,112487010796,115168023021,101209379310,114632462831,309517775202462680950510064,37783526058004213338610,114095854067,85080409416844732296273599627350249975,112486945272,3733781919438559667069225144826,3525797111177821447951516570107,115169595900,169494257635361510844028435956245074429,26611551483382469358255062714454527]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 609210986804343188874135839603393610586131518389857123440683746474357540596058456599755711240697429206417863209169694985511619964607458018658656387485364418769379601941004460714979377635407272776767679540784524234008190380195165888230354898466544351424412382465737838032364641320796110609203546245912298600035801871199875586478950587400643502292425304403073181964732444046365758053335190356815753684336956859514409002530250170083123193166931627789717778784377041631310100414025674553972937124372349275501217829215191414607764387302672453248818496592295448612598363651502357476759052214822524681108387826107682896842217087458197285356804746758475703078515065998073841847690531832080086838495639499941349618391742413177951020548306581701011629230110531685022406703877207175785625704264992793011409909845300527297759215826641001030086997644713792546473868151348452987071789058349609866088498275615797863517948793069117330054791549868088473673725216823355677999910977383369803990261718533790013583629560605215062266679515565748114406375373241623795718376319622657034110136979134496987267705812361181068365176539675926146446828830249054789847455455656471090494925022861825438810558028703654561125169266081686552639530240858846415711930862696492164950957342008201677537231895633158290210096440349084803427285221306272900025996067062491128371078387226728103548452139643313602612342312551068285566380190115449954999215305429235121513056340769505225475506999677336253485897207893531075991608165485346272201549667354611279214282741949172294225723342489534824272944159237834795550506487805999573756833108023501816166199563913766024178894183914300552411104522748993707496282569451057656572468905030588711166502377867819778552762247820676807078889293752300743865300575222481885841242712203796315073337385314463307516923713687059300542305266007638186509870541901092929843856527788841849689920549237995137382377304223271494488414426864385369096932566322741338088627224762447330453211405913413593482329784034620503610834757112080427800388305117268330362007746413477491058557785063452320695781213874226475915359476478662932726105335024474299710809662630474531068549225736869333358010330387653597963628472711746490836568602088626272789028909701716160566158189025289502437919329458987736196467839973284810955775824599123649360176665779539509851596021614918975619729437067688920582474158338671155527737526077756911356531199347208441517966155351388433928023835910347146733163282639657177788028014369855839333085594920486687940049005268985858611759649047077086705974348787583929350705995073216445870766418824475478978217507085640228949307278927786824948187822209812962381804738410049693168222125065492105541233673591625604340861041808789324422324586316775520093654069914286400789698930882708053137345747803197731571487729827679191615343567410668599318342295809018030954679585653137621722545993298555391786915621094962946335195964523267543917984357887036366727681881785204126732106315528450057845567111969815882821083732144627347654564037928932384793316551733559408395732876048881268531909374034222167222220215593241250629494552259351650490087770850014186611262773802839169448125982311640208852698156275395191758202934831497579408192729860667057850343366383279499964506131329675678296746653236314165815342956249657682549174537189956494166442305197013535108551185393278076511193808270781013750392630183364620114585911044661140242977019493925001770019037575467697387232970489274226797434267453929943934269589220352474711070310773127894189804823473513900382270987383569533551324711339290525794109416762703696726466117727092035054700305237750941691575255883365972345855477811081691464519695207436238739065044468016457495890120222052835995710874522646486574371873967740670955230891993503568556156837106651746458750811787259414676803745258517788906709712893798763277334805838535145201516869281530614007952840669049856708074977949915378940054332485155828704106709135508855170047210697881043002546559838350016171178672984634516847526769047433240631869789796326101325202787355513382557161619364394323091500973318664952535688588925777974930560820414890658486026242)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [26612432974071876165585884099514884,101211869701,3535711512562530955135843832326,2416692303573204730794384953864,20771693319789193640304440762831371,2535592584787088904005767172620,261155133526665655663464973,95841587727,309522350427347328489656850,3783299521305122734864689205779,30992779768962932714081447766331924,2047375331797450693488095628601432407675414,111949287959,696978713942792046971073328147257774084632,2900663432448315933,167502200840368185860079440819627004449,37339615071783410504229,25962910554358576839116590825869863,302259202013680962824376872,308312096280054001072411179,1911588588438081488895001268781,2139403405146746744934171709999,301051014243997462827766320,461828554846755158853521970,3367377053923592946074851545651,3621230590160048692,28640030164507824100883262134850111,36750112053307322602049,2179001774795568617424694121026,308312834257920928134238788,30506001942105612290022095569293893,3763488853161065929439659823688,301051014243997454774669897,110876398154,82955899467,92084539981,113022505550,91545834063,110338544208,3909566521305731666,4149686241715012907255869084244,86177124949,3909566521306518102,94768894551,309522350517476503427224152,3333000191993844314,4558164037853516379,20528274693979708235415442967007838,86177911391,115169989216,91546620513,111948763746,101211345507,309521021829358088429113956,111946928741,111947715181,115708039790,116243075695,680641835962463888170527536750125757370993,413470488450011326327755380,4169536812676609585301170164342,309522645665377284733538936,538809288495737,114634429050,102283252347,2822658050524519784743469716092,3367343204000553657863777161854,4053725690921357953,525612734583427,101210296964,2139419128709628192471013134984,3733769825604958437173826884233,3367337156567550485514051785355,2828601454055199373,2079929089491877701312470160016,3060342529211794655077980967569,393664624464530,3367337155829644656380692009619,372358007887384040822149781,411048357058066173695496855,3477168178373071512,3477168178370843289,4630195248981480090,1916638458125018507984374061391177277510302,115170382496,3723869932510838033847187837602,84567298723,3060335275214119078536250462884,116241896101,4053699299419361958,110873252519,305885389230775280165589673,309521760131528172884660907,2386991418316611182935186608816,30505942512520507894589773817057974,547622561387191,305894982708713084797326011,85078462236202976420017857306657690300,30505942512520507606339600282030781,388074043542374220093330116,2525703575124884535462131929797,102285087430,3377255188124370147898277368519,85080734143383198393100473984323556043,309521021829358072054551246,116241765071,3377206820907361338047855203025,4269795122701570771,393664624661204,696978714916476474264982386933970236347097,327668424643291,2337496786336146917072230191840,3377255187534002279944459916001,111409926882,91545703139,80425352865410924354663676568450765543,309522350427347328490181352,305885979526554850129711849,24989127021736596126433122361938667,2535602258555117275268959965932,3763488851832684163550658040558,3723874771756413820453822173938,3783299521305176830838654833395,2228519375481486008107172139770,309522350427347330101252861,658851137543780115003681457103326474277643,116242682640,301054408678979835053249298,113020539667,19797543371422103634332423969346340,20528274693979708235415436524557094,3763492480381246611295070229287,15659604967093457588579049094681385,301058836167914263832040234,301051014117890070554481451,301051013685478532941746989,20284875799048671740443613452079934,308313424553731295431004992,165506411576917374084186690055894602564,2505891698054791874441326793541,115168154438,3188933404172620615,3763492480381408725489834431306,2535602259293131225977212670795,2466273990020489103136084235084,4238861454876626951274250376013,3733733552221550857218802979662,696978715159736631650144885105955707687759,2188929472002876404135522210642,114094936915,658849143133859179823835915022408790709079,3050430546416612128104173409113,28558890615315806443604149726614362,15254194488525728526929091183088476,18256347678913287934654244387066719,37783417958417406104417,301054408534926234663261028,20771544739177414800245473228100455,2505862676308218940559023149929,3855518929074492269,3367302095947641991225313727343,15659842680596105442085650321675129,18256308055159443653868521228505980,3723878398533872664338930373501,22717170371062338806881139238245246,3260977809439724415,455778612383807453159625600,309521760131561166825886594,2505891698054629703074910245767,2060181287704392399250813883274,25962752021863695295038106232689547,3763492480381354750471275680652,305894982168248144163705741,229723652836803212342006670,111947453327,86177649552,696981374102783336584288512231770889917330,2060143812922481758209747194771,4630261234711532436,3405119383649784725,14686049306118177408229581032952727,3050435380791725033106872865688,85080409288097755299539031581388313499,3387150241382492785279350117276,551988664079262,3387186512698874105117072888735,305886717450398385488663457,3405132584231768994,34399838300349620723728113476440998,4630248025539613607,301054408372735060392055720,3367340786149004507199608329129,2047364698541441415170712255066095569474474,205376111140952779020607747143664014256,2466237714718043650172706362290,35274390528624593081267,85080409565408419409273415886410093492,3723878398533872664343494792117,3723869935315049426208776000439,111411499960,3773395996563116707419159270329,16815404409903687393688016553646282997443990464,10385792148216774912810595511833539,3405119387944752068,3367343204000643734258934485958,2466237714718043645774659851207,33945288105427861017545,1938453072505084509250413354152988680786891,3783299521305050677263940031436,461828554846755164491027405,305894982708768070848746446,3060342538067312797524101567439,3763492480380868238557358756818,227301668694507496554763219,252578308395567444243251493329087108053,459410703171492704633394134,253902021276796855387788247,3367337155829698736959615800280,1851340786573205404646491160347910930568153,25962742186043669686324902279255002,2228553227175755047148752344028,213350911158652800849216742856032130021,110337102822,92083491815,631625224633317973171051116414000811086825,115706926058,4630248007016649707,3109856503562993133419739550700,3377240671420984715371491234798,4485992089236018159,2466271568036058467073384289265,301058098586432271553434611,165507141783267514213567019254441710584,165506411458017094789034281427580097531,29517763210385475900412,36749247195020614603775]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2669314760282961169459109842260602215495144774961616014405840405579970289505432981687549616911883534557347910109064070368919748285870170720340006772950730081650658994078128723584819387145940102075380941847756234186404207121651952912648419293544885254520758473753333779021830746755760610309510080055164762388694322650824030054363874652396185954415356028771283306796203482189243504245461728171965328403924211463298526457886980528413167745524527467278482838651006572665426248733406780154280747271809586325018564319959905753989547676689456817186080951294983676816724781873616528049182713479597133933185451840883833022163109575602794335775461552870724179313949435779992333683320178404376705772017588514535721818615858354921252661140910321480231833585575461270466600515150440289693270174281537497128890634571271214039323984447428407649255836991894024094408822990475805540846240177036082729281524929535428203343441257566398256740864348750508013805740455908301565264008527974542724688769041428115253191039465285255914602890871366760114401068594886832608662819452927087697836308110385866111742730469804754394385419826733393514972870652970248935874110188891584399064963449319939796350566997738001098181304001529705438042649699559549702390080219504189178647452010295055804420807517677272964238891075713368871449882014850487266171461524928628456816187339910383378347406654777806862578107595137620903627989230120468215827779900012812393955509906875881812647797027217746604411555218455250273574253254550437820285857607966893774672774090205189550474519510424575915724008233794794485571326464090419384398733153238861809505770262969815850358226869875532500328142495101440084681541745656459742881908431030569501954842555743495123129485714282147930092787810120063022804836760650727796623843665317493959832810335669082234051597339685120497181509527917910245893026814442673102883996966142784588176129035373602968424162474676196805246651017870556266240372983722516842943281048872365486750330458707129373554127498885124113184126243527987126358149642130090068891440081120631684488500450512491104380926816955212707386251151668330450986448541412673482788343718452713229370710025282334849762435979683256582647066592415164249376227299254893608621489128758660550554721573141083706251003271239330234036273600829547988341701085795337732272748743455666373148818345607116443008650638581957845619244856341668694687175887588187127679775229048140213070757141162118991146929480404758433656629858307309833966637064309504535675879609819048282525319089545537638881258072231755675745399455856657186094039624933550654425204223884034928086581416510466132121143091543137742872995588855976726085387627361707666828875778543001693985201580156353127639637938195281787511710130693498600693095514564584668265193945306900661686399045075247067349478331417153175181175507143260102482975522286873266911909690591643460229045570706722884264039641114991391327806238708821902926739363634814817932198659577011256293511642032374872851481406741520262725067325818110671825434366985227765799961910150785350638595499999824220489617720907818829483888107683280917419882337375807553874128152643106359723068687659686204932481759959077000776011409971576225353847862776492333820183918474610894626107784719778769502984776558444127513812841964377870909701661535191528041579024801699209794287646825028747933905733114030320391861997479199257338544057667347296057329231468109309298265436392664110327126533293848679408542981047080690152455032097903597300920406477329199386222621149976341615340436083979748214139676968562180371506093256122214371579878710347639232942171150178165165742950517979846226524709428437220579596292199167588538926321813964825802786220847748747716)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [301050276302176912354677761,80427705743798627776626941007800308738,696981373615767782922593417160451519026180,4630230441943569413,15745023091536398202709564798879574753651921933,2525669720921750189614031705102,3733767407458171298338079642639,1377625204962054981138424988636404317819928,17850659854619059009275737274323993,3981527350535787546,146892432085930503468685570847589274661,94768239654,696962762638974782829834699979537490383912,5709649634588562268607797672161985380414723117,168167706273830821572112055185643934772,541818489569212424795082836066104000171110267589760067,508976661703661302822212677,85080734143377154207030551772196115528,277818063068330149456789276096889230411,305894244658814945802490957,3733767402735228284338795320399,4228943418449380394298445010001,5174273838200919420804549104320636114019161170,241813648884704646470440020,2069121502376488532259658396730630276256853,2900654636356605015,23762162853617411593305,696978714916545807370400921198742957757532,3723878398533908695342758237277,308313424697861878548534366,2535607095586705494855033197664,309521317409670403855225953,2069142770024421090913625362110526580724834,275160580959274943605189786606227821668,277154422952952317414545497196648338533,27585275527173273435013798521607270,85080734133502650473727616095751115881,27666474501114692461457323891496049,3369037809536078962,2179001774795568617424693630067,9817686608908242480069699531576440,20528274693987530789730627412202620,20528235079903912113953252200715392,309518217924320462598313090,85080409446555291025315261403993478276,3050430545678742395942117086343,37783490024808610927753,4053593749522486410,4053593714894312587,1742395269847870307938294691155754139784335,2535607091159018465829089350803,4486128434318414997,30830500685096632955806379701867671,208709485307637860243042913880676045978,4209126706414113260082641114268,9318321265368873911149021615724841558600435135439221462183,1393964077190173596047091837218573157536938,291385068013400438760281259,199393368086580535796344335724540630190,3119722547176363657377157420209,10304702164991478401066422056654004,93179248945156726300742228522584878462962525410499,3367337155829698741366789117124,37635573774458804376774,93179248923375994982606774208737742302361298998486,162184477164676966329528653120705008856,7700179592930818284975712998420560121403154125110058292443,1393966072005891313583303992896390014178528,251480184870609704674923745,37635663831053085709538,20771713134087215055784415351215333,27747505066844585657975377033467110,302259497341747723753034983,305893801954709855540516074,3050424500902124420003460682987,25962603507745050052967617268815086,51428270743479997838819843187676236007865879743506146632537338,3179184777706134175467579643131,35274444571820121527548,82955769085,58490900147502390790198005455852803327,3367345621852282965716307154176,170161873984538946456008863840242537730,3723878398533818651938318456067,3723869934872273547238477403396,696975387951878086046353748768245974439173,8609127665863885164719243376446236039901222155,102822352140,696982703330798934589699265315005591983374,3367308141019678125708655858959,114096772368,5174360963117194696409208404110017364249679122,28558890615315806443604134693999891,225993748123297664182642430146966590742,4269801720039970072,4558164054496515353,20771653705711036570010122649638173,23041728506159402222755218484401438,23041728497696921485452814261458207,302259497341730100159812896,561168482194639171564014613900504782129155650406860550497356092719,500954137036009880975372828121846432437560,22717170354137377332263135310550329,186110175648617515027247293419416589629,22717170371062338806881139238245694,301058983327531287866414400,696978715322035523773821349377396588549447,115706860872,3050424506805154581182138684745,27747594198527414205355169770411338,3152895787706750284,1203339478387165780421049212428347832603991,302259497341747719458067800,3603101826064487781,5040556489931438519799631004124939291076367740,5709682301696273456530777796160423771595478410,230707494403581055309907016794616800055670833175944163093158336290363020023208,2535609513438380744113234318762,35274372424054317782443,35274372443847674566060,1897366487975913969163596370081114201299187016543363911387091367458495557599368625,4035421002550384050,125837897012417338589069254869397292775635502808812777491416531104046214624961314308101631]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 53413043445427251576441274894389055167389824799707208750925623674874381205780762617301945761208855364638943590058781332990189469182768028049842538576073760735413295228867835358954343314203188174205779841109638522012692478249290203705169642242465106535138736510698731820653376367253871276113402523635575470303918626911359897823628796518643445690138449678099365686413976202396487398472032883401130500472339446865163051645304369828396815399266423790012548962885114169969317724947979829518481996907033291183105642380041794653656739559047896521411958751112648638296429009421707768460178924291051473959393260284878336162254870332372804141886330027905372956102524887090645859829740072737643752218190897907331612782678564713632698462105178201532745223676315937827943160073234401247951800565508065909737723217884281334066286806009076764061692174900570097256104424508188433729331110919468196730561069220207249462804167773773598864267126903147019431621270161922095312340230118519379315709814512044868255369871270935375803940408068313370666083184471521556373587518188017600832340603589970916480228936548959345391619223385305447838037292479900070710342816212939944673568920660712636415356059277187476029453275121553091601748585685113641390962587002708542574406946722477157231599563613897609352373570705291735132030070532426852048900105245278963275653677049611671406627426240850068412149808462947984018895066793669457034828706496525319356129575748661587362345420323633758368945531335615741420325896225219123320882806470112410827008635186171278005821255347136573496179566179931160883048170935905917873812892977374667809498847069056361277440489511018469843428357913996673854412837530016670404823920499109234364957879729355361969271284658512020038169973699380143428509694841613432783391924779752842755130267027090189940065806076785157990207999301070173858867152861817614319199286218844742329728718803438287924955991884696224775168053271361596743433661671374870016916072272313138890569174293698637579203865697425946600976245931117525990011282517594098589978019416209168104180882733632281233388960465997585964647953576869065593513193803158648712574517053853870092190256715091518448471220566534458910782704999767948557678502241845494316052064492606045778628827731839376480388294720377969784619871827981879014458694837097929493532077018835511265503612197807502731974612480565743097517678271331918245940910635252727446390685714551867950852697114218255362274208399609159931771703691760184298472756521971659937091582164245586140699236518175312187834998242538170983081433980834406174942369957833965750966689942774167939970697799336026684618016379232582315672067211666948179971676416335199024015225917961641632019846784947336054647471189215984173357663800346591613394494628809986641611379130534232245854846581062982493970275218677234923916825083407101278250342090791366298627391634242312640194496703181440565064659231065849485112024183051639250264275065507322245445718210413955306347030760739182861171483830673505229836849201294445552181583259987821203061754670023823194876308214209626858897870568974834235715218404549084810115308954114250723517675794024003399339420019930360615421493194)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [82218789905788782762706350968488053650607573997075,50825227534305771092998076565801266065838239723945043335714325,11285489356786677635454836325847157588269602330,4100168644276659283843026130460,5397422866262004092265109251983708565042501151,696973397598874832533676277728827463964193,85080409446566175637804836508893451810,4594223630059443748,4269832506096916005,4288379048182891878979671692838,3496097423040248503044232189479,28559821553482445796168394725135913,27747218134252147840555,3387150244924393752633693902381,265991427100954327112652335,308311653612226236653704752,3723877190198438995841274091057,261155133526670056931202610,2139353838155034741221621405236,3733781919438559667073520113205,85080409416835059856608916077070030390,29856974738307892383735692444309047,3109852876785534289533020739128,3477168185889265209,2179007819424666690570567652922,82218076064157726863610773826065719025020347127370,3050428136091370625695794992715,502932032605588156948682316,10385792148212051807656014795904590,85080409446555289696609179166680159823,696981374021653717518251031100181190547035,2535609509748563508813944886876,85080734133502651802055275002784912990,85080409327713050205361769213288126049,20771415989786255937234159414187624,6253339164564211523470308352444917083373526588303827015341,3733781910583041524623105070766,62074235298668063604331726877470099095511453312637556250089151,2525703573353618755830309885632,419654487050208731008144762465168014896875533010680853008300873499,2535609513880561791650951239455,2535609513438380735317409568559,631625222767078766673821750665190008559411,419654487638749878251977839709850721273143677412345669036307978206,4341964877123033055,93182014901860987682717673502520278633763070187515,1012757426645038923059542260712992066377724,1677079666863205304759796480046396863027199]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 157492786530996512784052479507107127768773299909288265295591773564736110399090947969957020070297963860245740178023599382698817813955977126782211334786667140415073267640009055248654695465732181547296016426975077640490445675490919984532887003803609802729682205991741115432584587193246680196321803968064463259512872655604353956228503635410553765121010238986328052363040681451260409669416537047386142216973724162097255869527581011557582153990814287223389725206739794218820734843477295715870630030103699891819610423968152861620188561757351185399596979595875158291970764458172348864045769734807557552631843324298161596616170017526117160240862696711025762808708846219289192974228630806200514460333655053359160651728229887153236395043037636385994031871116041349306105891021990692256223914260206381427183846603301924612445932360876487705504978085787237234829774994821459427859638961841128933269393211012789661671241006255566077685264725798451198098264191741301186890569693029509251831519268516650122826941941569022650154080310313150353662991533606411261963252307734735682441872060200245248589054917870797196444352515548037005304501951931247871683110770857669213511948379279623971848014615269890065843428259521102967930879605538275020106841816064766709764604402703299367698216955931346792748018409028268711082624594374250082894425212952792473427622491273694592739232200428208846433617692301023437389692574879702402669530654045975210032626472829270207291910694490443002870724038248159885300008196996002496936489493288594809489772910159039032125055975726398522107201469614525523304466350191682852921885601536239719616943973267498274940402610870480891245030976712865955891194754627997130309917444986140413173068253207172723902221084242381426650284107334250324476663809097021898556152052935195218771270672163227025614787119492341554782465283968267587919115039510412477124428669495209291283809356399337588199538046339671733888525912378499782942326461381102743562657669604715064001003830381973442931239644054434758176145236653134880777634485171068633711589181881566521420634753481271180233136841413333234870363388056870609632750956611381524784514945927635871597279877616557774432510126085160360493330093427929955489348522697375884140852926431646608085255063023106697202657447122596307072904042300395791516453513377204304814158036388250219167757582527321415675467775621577159050780138878970181702348337529708987073571034151132360175056909955770149455665204058328407704069074488402141522912611260412711313519582798735193491398247940224236683090104862134737734269340951829838324231657856769071669611072543102804086255380301560035489930045106048868211499071233247188675185693972192286698343396616885483282834450493668440167848064495269220429886153843028305235908392320461259916581223533231552742005423652211032578905137354681400696783762832118665812755881933317451874284524168263600415310596725237905206023841910316)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20690563683795981453724519863490694,169497097697633707674127224990917892234,10036386238300503480278954014842997435781781780,80425352617804778330648790246408100117,15209739850620408682285936955627833637412149639,308313424697795897379821961,5397281291516832871669747691206351211077638540,80425758533430588870506290833515157907,6253339164198836114071116111283878273049544937479447845338,20690563677750319049715484291537375,28162535918188675421319307699067020494896027406926422115134287097700686331,3525801946881099906468214348284,230707494349641414915992995051495175442934198284326948132115795767985705720319]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1960718337490628253013816589062147674327528395562125013952127515645894160448391282417328255036022652678236744090534189282466919615683603852668598790927948356579836893483050351567273949499033250646665048238614303460357985794144766461498304522301870261262549374718172987604194225018072328202840210772518581130141879350281078367473321695536766241802247060304681181565894486088415991178607726007993500445649696085223457166274060029199647557350226548996590926384696133169219571583929818658690407767785564890406781209866403208704854308017713758394760350151475839388515876561538009282332799736887182711398758185153182405835033115763755257329703179792650284597623253536716658484927054092276977373464228307030684487877891597322543590318945185577204177585502483174509132935551444572513490790155857526957231386858403773503252701439696744777989538469058898646406210285997374269732299879191354386081783508893467976311801332100278691185217988978823429007775637824629626856708314748504680161841337871802350659816386072265119977362154754334552475045201951456541524589741248555220440826085539842457240402618414085544423822231394530767535889614529075120352774662359690988471943754187551597779811749010136851593311136924210906902573200918698811660649095633060363772178448498482056354364616480847982110379821655772596505022245607526565119803876976432218125901632614252174781618038114032511725733885131904849614916682939108664084205060450644734590942628170424308647411056588404813133284058805818781565021006962405774083711397871491403796484860581117989271323678881317448596277705060749558918024101643224228477579619132322152967857126623991266832956051626425637286068873430565725891374954865742557424143969368551878299674950541196126206699465596543034570860742378632612763905712909114444163921252005446482352754309500450319631283216912102017101812003167115368482953709660526634328788385376535416549749571891655047991558331298915695325995647022266311376802749603230297346380192680531451847278046683662746125350228439650992733092932705483477845291644880277644290021225563224150917268341290184838335604937096333013091317751975369451965039683065121870311143344780308287352895839166422502362191451693909757785147906816290110720013010348159735585379338108975858579049217881031845376684648573021441273006272011365632470346878678045454935453849031029801499690278291874838618548341111136895583332201662939926556952273401203223721537634494664355104962028862756481565771084559874510710635332197977474897340517396874870242742870627697954769799487578941165057990210214169758560093243634584760808785551522713986496266278860320546768260908566642469134638668928080084671623547830695460876824657358292995753796202979221997967772902453361440080408276640636989628130801541649095493402792231185390813974876)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [24340010744287881665600222415854092,6253339157256301297211545698160503947056371158953076005823,2535607095586705459666366143425,5709649635920062280537047598425715604206918595,20771713134086034446171294494170053,3377255186353266526451082468295,1393966071762393449945506189550689575050185,2535609513881156660471224081357,6277775276464138770256775427063502656328342266783483206616,1039014184916855696148804477289591925150724420036994822525420097012532901214514763597651713022,1377620553881152984829863604093790236679167]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1927171219490619212541102187261976503217940783297942814197761880434239178610579081319596690449990150258708932864587134344051381503398637477401970661546956680198218571819039184987774291887081847219021408950078914429704117997622319188292001812821441336683178492773275004442822085348605421944187576501557970293435147804545672134155707253038617990530085880441591823378001761914238700023979796295887490447704570947349498848452458910415720991256428804739686563323541867530719987793895862034169633648176041713191131275312652371575233359963001028115857967327130310018230953084357533916036456792378445320652416947372183569961277137115800920291363716875881076652716740097390213899970621516292013940081227899457167074159589331803004382375627974188422225370949420468333143877781414640798925281142851200777624262250705477941776708702927645353160230709253915512952192069999872295525335712689348552839466016248940571732013905991982587808892837623025022608395418338551651489997380183460127411679832922961980777732630761817757994656333736818083213593863666234484192900583464834022240545571519445180534811593010336392859320556630319910784814488029589534195328240038029673640645775624598433793110370962376058267335295893769612450456566492684487569588434064833514646137632195753285858715446488897027339918178776119565600713688923555309419297267734628940442569532158624673319498702389309547580567526984357415566681597050560528389723404173995573401351133588826116440413569239748621914632018237198018483670190816620161137208659175889087149588870211866377855140949602154654725301725597661083481018958883107181877616989310393399744607110378821815580407101676785237567459031142054071678708843430968358964898950445897545589269519665398607888885239696237363581797395939121755589048990339065942313890642753139885089776310774464215121503909567761537620063918984472642042735472842555236135310080444670178618017271592082071329561443547214797052621345197198186634188687821208073816668116322798332171622156687075595216338925715597623450315549917975080873286332899237768889242199019245967917976954998379526541185056306006727595074969320941006216363891746943033693198082773347479024917934012169280555349753414522534591768514002390646144740136712378259801149256806722734254888818500441872975466173251175459126940213385343202668521428393707707875431373077510894527225528633425863769056086034460929810965930295962356407372025762509786128355431882613818074941677831334017342753729517780035670030786501188682791025609302591413921968668672072066168017193471847502028872322514269234961940543580228292296258831491097425446497382758638200757489318879438422835249076824577559685008182337558309485697465624451566496047957762948200888256993597550740889059825858704158503786656355648919406642965455587120)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [51227354376243622813681541666438750176221405818144459286453401,631625224633337783838457141342288332070043,3603145814046973265,3723878398533872664346716020050,5983425371983990952780851251877195226846735028251647614292,309520579431803472500268374,3437809557915138201072157163360357567859267941624146354012797450460599,169497097677846010301360746454853230026,419654487442533575779894402122999492245946598320686436081508097495,126832786178026258571887529110401801565193735749635947648082334740108199467576649753370086,69727061670401812979529244927853422264183981455551665921311545648260690250415531001722982386191113727]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6369962662812686054279474346219825021578673603958104773427195963633492341517325427553516753537902731186790219412855443475307659262084414352911398082734348638636396197080226650432998582788530482860009071000468287854844723083258194433808615132741397870802242218503447366767495021322942583894595055568279505447363213100184266600141052618526244243657648346137057349537233109312572049525378841251894395612238303090316433336720372719768551994899648089056134566038198275113010540373290644089621446675026642854061709347957291118338473558215262466461438808401924183970907431484776322926837152747519319736869838022051622839303115974810999172476163754364545946137716542189964847590008520942414156699157096301120264890164760111711392371806574187027086524030129212817905881405567102505826228879729709072718411143886608050308885815594851148317353859246385659648529569263960357529493917460638298612440724571679320019883286698006991153697513858526489689354721691975196815632136446018147141580280746119272776551648609332487934625582174699459312666641668523396666564861248693192891682388307157897548065632500743499204593428981919067433064419758425980676399263967103712149464195967264381652047095579400150824059115645560418508785068829934967487673767955543922646982925342999185266880499409522240828202164720099639184107597667224333125833669611094516360113097121525277039111275073197281670374267655128601519699728670992225721829080814466347657830066828910102739751726870256141030240854754325066124679943220629216243133228705143878999743398548045942976749551127849218872084930898802785087792825332056112757723831137533550942741712651173392854915129099981122072842083329481039107615777541593394949017121492277891579151213462219109251111620898200040973781577476285991174710336137942231378861749146149687499603903269451910314008851968131766543710084542007201151770448014506979855190615229791502728401513648855276096121314776189042595690528884952707962094200607013104753128088946943043010471710327051629852567621754926080030706221184931877686458683800412575066357516345980049977219787420791328161341999131934949568460597461047684114989861317858358108798876594288406277778848502593821359405478296870022934840190472307866214344331014945985582168259673223818680245623252760207233956985263726620166506854084997331383627910773139450460780215986199075408135715351479366138198533040934353147751070758938526486373324540316193253455600367628770042925270240475321168851445861984166390845050234642023688028665774762063696729283459626129006044548554688863084982440012144412624637612459389717337664040820693408226533553393732497950363053223284702615379511703052749873794786651920777487354516275681056717649139916650078520696190827591638222012135059604481526464375067943425273982717878142862317727551972001318165)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [143573987109859426783292477270082625173,3437809557915137940665083490202733032438119268088784926161379315031898,3260969004756770651,295005056854177621121867619,28162535898440812069856794196179258416649556365762626402162822024966315902,37635663806857926156160,37635807867068273139585,20690563658399831297598829084123031,6277865081356184566142751337950961747344009166211897368481,3437809557915138081345943033212790508613267790177212323134868954423234,28162535898440810009928363951740805336616724590927116348271725860586921955,1393966071762452872272037522319671197081577,20771713134083672740419935598288875,1393966071762383533127007692584784856621039,230707494080027133880915490919793431187853450505649225771047267698478262919153,28272990846017086607951432746499801210227266842311773914361691190445645823]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 63120449653851024934142995088745629281901598665667010173684470068483375479315836028807047138328437546572288530894087936192984059809505955375592106381941298514421001789741848112905440509323010995972290019941161703899935542941297989875486885602070462956733608150609321095832012234269026880539480496977392513810203097121874620662102030735891082779011935962268338937957482623532954470690825583572892841901680042194313107434107890416902875907939566494008035836030375005263075911548500395446808923882187112036676272218703496230604069416077400975240753960023375886467153063466482886976128630035392906266281518746797868584008898031776601371983991423192919595879504328017586267037030361102867906232765394827369648097929125473287648034864841939514080019179436319380122616542234985894724761832511609863692255427889762386285946114077079798539015038122651955826150489306466138643376888923420032982779812176235191769519848910594713827810282601577069890116490699832183270603936903641489517374580987288188849048682291136243805177827381899360804223074043470504440228102172083229837881140737683567718208623250164562259423610826297271165802606954187869691799640926758366188349429275054477773744958706364350279728803535883344587834513616195752456646539342099616283357437379935840805997594044868413919272118336088833205682089498956362905877492449165685269525515914841294367156409948633331070580327026704470228563699873203169345419432605461362669580509471934599271600601733308406277867182651013852675554147037118804769888430292282473925583629368561070200944752694298297031737979505685451141371047590559708413869087032756465176688710232842441580120609396377635766788117552605911532507369392860617737394386565791214981010589793450757333837523772204283538105077041233490090395221310884214709714620078639787052661706862465777063157458123741707671448462752507090906107956488884620871925989840398157411670245824715826133299514586424266271490359190913315433794350986976647874534054076986542537625144751761301818263121027160252244145567727968164543961377629631405639810955780948552587673896960203876580811311123863990450530475779296231911822635339678045620586145646705736882259343965012832922426675979651682968969033094508387740799044790058836216961855704343321080081317487405094253067239372853844128663181759757683527994120126816360276139536303655229999101099708169840188517235112877030312958684798372415678246578044751138774621976879055432201355474080926400124474741527002419280006036391459976517184374741921256040829563483808478754579576463119505821522333652533052585311150037925918558899006997418591891657588904448213710478592579749135533425982080840458936630158705401910718697733108384609076525408341679998772826167147577829967407720896382805907564468811782174065293715456584)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [419654487050187736897593199487638309485138525610624991044372144169,36011359356102146695218,2228553225847157128276899799091,45200429350174212777564786311614909613507059079510468387053670,85080409565404791598616691709624230041,25962752021863695313028309848727706,2535592584787088904004961869979,10142403239017879329867730445279390,3733781910583041524623104549041,275160580959274943604685319674408870075,10385792183276952099447111194190018,231612340889211071657205602201924172893950298129053262447188174731318782992664,6179683552318950485295546797474670566534580480058157310277,2525686645587860659281306329416,2525686645587860679074663113033,1897368296564417107248172090196264901787646960917719870406682354288423731476963706,631625224389730959715061641844788397154698,2466273990020489103136080011665,3377386961038708142478320345493,38483200973347375219317397757956714740722714642607125627143610173051578557676014064977959152362828730495630713254,308311358410295443220341192,27585225991437814779633172836819401,27585225991437814761618774327337418,170161873994446093104884662605880500687,4697656368543311799082666911924854270297192552995804367262290374452296422425090783792112690092098866508866047]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 296230934961085690754300963900963003700101294827201985193997024421046780371385407274981892026361451069123693286499466168359880762782003085636566113119008915065692828191706964026857982475304941684996340451912048473317710050853480462670543613808628757472694947406285007737073858754238959084556443791830327174836271619733196012071217750917823391411504224663053812719516056533194867246436168013728820191032083259484710719178924530680008720730818689340348028748085069472628600126645367831985616691263516337308520653200474457616436275239884828946117558742840446686193537539124457657423322305141777901286255709281893803911073033694042814098743394872569134383772504219518199663572685894010575891797889039984318212451021527433620264885364598933585931815126472322033620969054736924998563657839504680503765072050874920335813928742108429613293075070700047452047544881480163017219277566625271007469285092013619234049158211326900442195869014420879203999764235097908474041145037168717277922680529783570409882728679897187498126869598058947461726571466384998112540610066713109159738555578783965652562845006123627544292532494276197427141213295717634956205726783623061145923923505642052831504740218339614646791892424539459809199281836137345355464366596031121696272339230636625651219580169388025674375763660231564816252890124801568670914099386973902233785512588388827964521669683866229373313877386518440313633650554015941025794358741499270099448344555566697832355996622692766703878169852132413147562967401650505716486663058869761778362868280666838447782919431232994590941169547027138783759839196173178605805257421022475594692002258954098839713426669231121719505905809858312575673773845381623817910224249051534339373197994624844372755534672613526043046967919517568995932575241489431516638714735168983501317544503607987277178182754977226320590218275505353209572756383282333044191543156207380216613769323409669968141271889950326487181066048871978051860553017609030427827205943620321053017770535470146042605103847538582098087146928021785946305135233794411760804206035483739179660412815853393165327943888258637993048690185424495096038929839919445361114524668478707253671298268455914180549424677234205766595163468915943342496521631702204589706096115662085518536755464402720235254650244002025452935585053084403658141296388026037415503579732542883651675838248326025410481816315127223247973961701737232473143106863395549370597758723238998589901755578526674262669769262148539276516439857899964648192478867507979122002025838755756990681574245149345780800899387538219599425078122314954812786634315082831128411776981239167136138180802553636578881796554257914913301387409776667910122559289397590463583389580898270588066262488025233619785071535133107947992179218763291150351421048903872994868611286312638544646846936575006437312281712442873577262546915165693)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [696981374102783336584288512229571866665481,231612340889211072662130382096728422458799622949877906973655635711281592410800,35569538438201992585905,797419128750067044649264125334756735178911422148162765602170151157063786523981810800124677028318139261664,37635880019229707379426,849427873996278895956614790465977597108964,15543241091790183007558659706419693108209302947917918870602664438497341360262338454354,3333000207026234197,8544987143942656559218156064482910030059786899152198334079422864828251044625091789022987185955710,295011697790203145453446017,127330230972053134779163068323325649305255410192366035283606463128214004080556891141448627,1043089252123059280110903855663535659906674032409102115954465950478343042319214391563028407256,3763492480381300689676313404377,4100212171066924124448875193306,83086161636322370733574441553447658460,231612340970122178053640453494118252079218619025513889294265957363864306492415]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 514250822047995795389998811900754597403507689791018333967843785130779267301470712374143330463722337446701333757208527806979790925521568142534703116683073969235030346096640629760805206804937328432672614910237022405481749214071052303985395227401572042583441865576457929260454169985075378065969978483942055702445846881453091153061584012414518080138107958480106228561975821473633946789494626490994621603748303309559087910900647186484896830440843859313484938423100495200202865019366054275608164187702421222680697116506931829255895342677457297340951079656941521891401032226566149561738605001937957923038039419404137918600330881728768024530932382950393566216566388322762080717071562496446534925778810914817225631341181185359840256013057779171072415669819987341811128460142998911680313286388813399871234993988787134622679234051776828186331666436636461201383443717955362272985164935791192266608539218539014339036374041224342752443533632833783558792778103143175817591952344840135948598076245072454118312709515285126740423491867935638690256290806954885969454635970795855679719528645599675113113553594207373647141255279778590613876872690006867025006903158108174307986746973086476563356245345282748777702275162551383528796876252800279077647546127535926981024270789476275348226231699148032815160025566496892175443640387813513314366537211703826273207306037349893793390182100720971857984254198903126316078280965087809506058743414244894012627686484123310195931125729888250323860041804294271693003534434274293863454346295099046269665142861224070753865483999992033443223227426875928497699136672168987994126623108986349670523584183106835523168605264221045723498212327350698368600853745739531615529942755152663408438427787820656928313144947789269180082170196902924387119563645136771908213920840589212619883635024240965545925170645162502298016360683781193634170630164158645508770816893928020200910890367632781326511875704632642082622137043251259972102627800930551057934394147492453400277246089368292576539387507750893300914590894713875966438450658375669215216367456264791384865724794673746053476438754132794011670883716349283022333785983916106098190762084444307998317162057047098173891695408367755540293134228130299678090090282851773770698515016337599951479432110274931102801913015193600785673783542417850312140650249395191526925685890639960697001011384775661539790266860617487153851400901246558573344343595764958983614172990287307051924710544989099185945397842217119684496814274426719447638647550432188970866765786450508386212721302007313837684762483746687343443334951241310875189846564384507376336512671693625008846878351611734092461325161352531105324838254823595801845034821237153813945094417921622632091149450280700054912150101947803466746762071439851106127622118085066781206455622139592806773528027634714611818493)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4594197233455866894,1889930460988929396683841479246059206467514054102645506368713575565536940448162892,309522645683371894986712144,347240370191310103189750564331380771676998660984022129,162181069709958823165982806009686140024,2416724947079145512409830958210,1524614555018073516660421154983380152689798,84369642360467171517422278235083732143950259862784110381311127,1897368296564417099015826258063129909256960141171530485487856437795430470477030773,2535609512847940792173610345848,309520136169443359844509050,170161873717110042143558576968635262335,170161873717110042143486514976281896329,3333061792829810058,6179740461371674628867425977164086840396477243267358926245,37635699906023689299367,173312929583766206792590722290844278669318691013293471468656894327192233130981251227623731999618824902181100257104175069988529663]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 73714049363488996233848898364217972299057958135644659279462964981522169408925205142961963793267300694149000350622693724450184473598066352046599131851608089913628072428977856520014686020364527056890788881980343165885664246270164503305163356106688386370348510515691026261645938073803404621897479031549932297464206995789646850622580954518422887576040217896157964684889331955530482253314255852808117514095677208868980057851447849848785485472828308878170327083270787132692506416389103023168460946288771372799489339072178278240900250567893075078706037182087240192984928077203407264920396286741587404723694513309474969092427327340355357106468173784596735871794249251164298259851693606080257696408285212408179971556384643232100056999698227588522828800279330319843569264795039446453848042932929553899146409117851020396552000686429387942064530767908026934624669284132054794004895536981180350832324328352830834398485681426089376892486108493711213889581054927917626974075416497509402239025820628081663540006660051041013254916348728611401779157667002845803860974684850085457895642687779097316134255183294944343560310567338089092127250121925391818813212454777645430573959582457925000014927902662384100932351883759704271692969357821533075175185004226752930656265497839506562345962066293197191750256523520962093112707173511639915405841789469645759798353557765467407597736238214190128024758423666596596126157990550158914011822112811029687356038041908841675891293902541664482096827434707303601820101014166100641625065156780732266448922266928411127559728426452140602522229830737304472503928934249182874968694229204185645870684001051660584511171132775981073664378111488269613865052668904418475811119575053883103186516007802419140729517660146724679267579871709558722532382519526812728484440158827144756773478802822197161734711207159965770653415477478728352474564645970504582126029371223576947572761278449621962925858717005905620042677447413476880867422863683851295978976134020799295914079691686220399705305025301208491318365895877927231516109124795330471018544280241442138746315616644941860592008452474512515308035837095494140206506921315110018087951077298640158790351023038191012747837063900350190167905350133067929273958082317339168958466380512582620266700029068938469498224239106133906117306007089166183717476547901668378764933464809650367658507965510168183662214429429329423101698262707709524374657129946812480266648364963169001125959836419416500033759046427246505014819025876041656477413710589448660356934554993558145052735590964361278123204871666731598304018084347456934461357354928861875340071209791248048506362570203618641140849769467167076791912383620365102433341362812212294051589016135865793492423565272770241045732324730729154953636503602958188414497929072602720078194785310771844405872761807645591426311675565006205231101)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [225978171401102459143261777304692008666,1897368294466164850337173773284087002208722236034980772634028688127490079680767906,28162428058654143344524369248359087697223193145990830588166957544652285864,22717160465124173262914251028998058,28883300214535773545686455465158571,275160580959274942571667651546674276272,1524614555018756861981729211601640303339442,8544987156376101786583595621066882761407038360133493004297992566070666788603773613349249977821138,3367337157157936372267916502995,33751197382201928690612565766580181,3525801946881099906468215400406,3644784443315543669867396900828,8042910785271527951138697206226613798312846347565571549153,25962752079892577412450061631662050,6958529483315170118623469566826547301078542310,2534764858187553097347413275938329062601360303855614424924326216743744533315954676,421299188310126353851658001200295568508184536112710045032711366655]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 16234474405038791413539856910895837014005888249786243733583767124574992188750157726071736183013506637368273279594690897571633209429310775143927891072112554008920500710842971649924427243793628835806262074333567277282689710194013743279977921622225479716559270097265203446070731058138226768032361749991802532265240591753833510891937426673188720853568603735684058078055765281309982902923416423741392121758654663803396546275876984811871847267926869688736071799110607205360127262795695271328179593394979462608281905684766249182038172861364755571593825952631542432888980232304754134059121753598162243875430204151975841907455335253795780230693817508652868632831577635708582299926746004849628729817503128835549443070217906500823319301218227698708955373042894495581665463104191339522389312361922020947330584847582700982074719956761897343302400206767741467107020401299146971978554900261946619221453543213339418211958844754458496665821293042156030454134703859127839901777448298991208307126243097780124079899816513849262830569250781857970216545692825332516165094915190262703179389120488959285895429455158616683658545511612394283039624073526496693018458268372073418208416378791130344915538805860722702063009917920537030535637574389793935562174440146284454448837014300028758762120111174850309853859610333297870019508725826943374434799335135309609057054374458035230569168121679072821141853518454409105633201685303257661464774925129724729617209400317216915875177295263774530475891518903607513846853735507834562617565754900795547569391098987701058334385024602676665986844522534349723172359505164449359835561552314844638899858839260728990392951725342550649023258087769188164994543232018988896514332835774086032921445153812634438813573702575681292744177764812159532447203960587193005508141697846259555355638230947893550524021963736766555920298365336642000301079839416105493226966087595340382755582261383452791586132855162064248405859755087986907427076236784510691238868595617380773626787753404590238585630990408349364166343367891440112700414641641451383852941454314983111194494848840790854202376411298267558920177056193291440572417941176877921909247407487293262477790860413454652193491792836755462846989839151485496076950908843632065880829397376507014174456086079384946310789529747112906716049365135897393830377879774529160006883748165101532167636934326260678320519365527967269886663785186317801020835263140215502032817753081937925970322658248252653252190774866759418719011966332931152337016641674822529707810618047709268095648539821465838094041279431883381898801987717982961535980181244335962058256394736519452090478227980873868558886987059075060556334566974255221576563921410162323304975316825949184454420144702626741531584269891194238486318128376043583593668573852043539028716907790958071754060723981118021459014404892244404492994385287597)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3763488852275532122107911186672,309521760077484973330573633,1290433822012900027748731151259301368965456,15543241092692710452469910920026346779676011733650739620627705729637266388151617858047]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2304183342701396499083728214133122081080066781899153010193185212720919621622524096020575864742224912976930634628483254128220341442944654473753494038562061462150703862964663584123656030017812752220111622938240938074256877503106485511859081693078567065373183330994104551549622345685001957992053253939938931636431762624130477999693643613032308121799587216527428459959531030361816400843955805044030177106438815982520326386235929037804225254425911958268858650638094219472828445610661412212790240904704703196109795876127766449984710958094258343040019977131347831617744625626578425674354979968459273287221778447108696159599389884116094852373412872357619064889365205158050413517936616351848907518068246887349942916180318419872407522092464330665104030352383500843782702065123514622872518080329692243953218121286130437391217676465424578859328222416893943879044019933507413090625010984757578491541568117459483600268640340540688960564268153367946046987001565840889168567769782545468475811637467355393861665817512633934489506660028406119196169818244972032332720468545845147950040264350309430973680884432387604054019016583297928154448769693861915985513103051749467515037932111378705489352236908841217922496980340991970086494371582466088080570097116398255360587979131019074129290256822800487933457534441608003171344836095578153136092430516287753926898944912910320951666060826441431799994426268851136139134307276824016534896182466377254990211522659258533387497849516168762587246295530545063748625537380761440186505089514449984873850720644162178076598254094619893236167490642283847670482009614575516112597304979722233014999341725202696160073147077142597978829372375440245579539130898024214953859679901103288749016726834864458090075708858189623908166127252178394221157846560787431527323465456716574564219556154745395087351887840400134790070786329974174097668884891502758657830386245113326064252070584593829183122965890996195120844911017130209213262386807007071684857124421851319586832972214075692629947718981656600050539501486337213836608435518493820096673707174292699984052376951976885146372316503985414758963464300720138508961974951993953642452324249028104274525803702655756318360953861833546219298546304270308590784927510380247075577731087809600518933467881227026076384544948645865398707753396046859260990104978225550539752382273746288980649780238946861413275931556043954369293313612505752774594990789080196368490528735736537637930665862283376361044187427646328449568733309135703861234118934319972195890874741152577374569060685137884415554915488261978770949219140236090214781123135125487699999600414794260675178072578358692236177763736390632081773036239237648023583599481652307934766888737065547074551153336605016607113828524354128915145681721935534932)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [231612340633076763955212917624639124021295712825863684277973380761079666321921,691195078513733810633897800689387654422647931349475066992523029003,1889930461763205734733395237492964079058637176150590597663845595132530331943578170,2416677796463207175065404615278,252568654493521373645191966818897373811,236615970878133726837543396001729260149,696981374021653712680776631060791145671287,1889942222118124782756790985119041211517143338361843688893083222308606910782385032,3621195402294602636,1889930461542349851636097196310018399250501082495611832874745424864209921808411578,327668424518588,2684411477176921022,261151591571659518334741439,1889930460989886474790525449564401658000767901865377326577141811174859905739926482,230704401976304501317202798701021714479058018780014524687705569415044115082198,265991279761195515935075287,265991279527001735822715864,69726127078284927602297291051488940927116260807734821284502044815145586276257045114732462962221657067,169495880515330683609313323183099522033,5517642509628190971564840776511966481843791491969173171199]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 38794719857243848667923567529478253290692129331202910019053052110116977262291097639790453693158326544137786671000419897218720928118991936509935562263482355802582833315653945839365268500531761559009758892963869809760479982359832372867820592321920079454319999450060252537852727299375892689109781835363758544472678917755617267669421634413260226423466498244558241440487523801212342735377766355688697680248589221414576778653411857502738370866870010878275407949942168895519718082971353345302234354728053167405452544377826283574826030302131272355804961499320289556351769427834779018451587476378106940963992985139324567711596506382544073388374812085744420784339133551534564391152585625237084814770654561560794645742564420239889461078797487941931222607422619503637765907619015986950226604435331442685755688322140826920780788589416943469298055933386460281971020247902801210472688394196879778139385634884705599555247639934625241305647725786607195339571014164189853974104137763975163072056089124507130489974707352437802565124735756122405769369690064018923116297843313353332749318674379314599705695085343498756393959872469990487518598603340826727113411917517953344628701907551916399627081901716392803443434194334329210175120877925692597478250109244187492027298708058288561703482389333129002861954025224827427851067469644142609557710984317504305233647052552629895590145760496701096094219366697243925317078783940429504690212068769956793544921162865855501130941959891433111554776109772510226816311505893295379208052068025995625254326504482092069703383757926448988559371723062461347475559617086565710259990137010142221886344451970617409913212647237686729624533991142845044670757726870467984212082584704357045267003392751879649766676032490985233259524898462637809960974407799065589286370986442568701659144582847011727186389804215687790278343786696781098450014220925618375159723165011932693464296201423789955488448241582417374670962868571200492748828333958008365745256964886491177802044233984748121935949427595001680958598604642118976190932842396140199397723909593855131239887869863706772492343667248603092639257523634417286001514170348460083752412305521075115870699874030606548243235280860426541336449341279835940412008027956829022574860914518571167905116580544146850878076992341136290360102722563595108016105490688754050125356113879655908998595689929594856267275989783834417538156786253806979412820598302641650088686081066232619125183052766140235019590487773982618140521276850178370578972595482350490923564147663097900023710550873328472508476450167442956567370130504189459651524622557593520316943352741703175325577888092698631579062830185300265198616227149344714498071222093053552931816574745409564247649677046620291959598465506360603494481374958186113344686945072594401904247183573287751789604227620797040757016912101540)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [29856974738309073029393002677152787,1889942222891241732867724774813654291234400212862478161345205443367343328248081566,116242427039,1889942222118124782768843192111437034054496289365688464641786404806150606333029605,2525685437252084528058115992813,281711595204945775912856910,1039006724521889455629915698055800817492224171054315825120724665706718756047519856201860001161,265991279526981916695604618,1039006724521889451104136793346262687936088752232747068220655958855526470845876925520958074366,3050424501049752422387882274303]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 188785728632908173890650304013754323290461668789778436583844438475048505199540894261131494049175461617568381592918708596401283592621158781088189282418014971646227355667155374872057811878812072821423439825692349344211308795242094640542251331317391949273478185737092458871125475758573602550765091010212748720630716690445279941133563041818216253216967920594503427501416880048832054021804608021273890241168342068864308086542903078209104636197536889050933093060360661124290821001104624767106359929237743733543645198611649305673390412993781466238648358232759728466036797600247160415963367800681997988655151576983892749729360842314967947644125045490424721504981207045542620853848762918932929311131907125559664580305733336330212583965294576053232098488668210190866054869238795024681216858107426757930041415803681236655717008567079252076044241404652133258898485161662661713575492230833706319086644178402630392014370803088841202448596428033335592163775667132605415815851679216185562004360990183271711239540383347318475775355397273713607361485113410875531711238325516505152839060252922763655620838487269999918548741014737889613929399487840599191487120876132569470584502171702632746861981884372144236441247454852991433772637253111576667725003968620136215728676957716162706738394620640547183425332141094881577531246005231291791563936393246818588786394121230018470195194064317127676886159641533175437601376179355331201669415057293191374122219698258364273756874935239860195734275568167684271082579705707520291040807272478949538946736037480575169973408739631754772333296111613633200907976435490801807481021371421747883013813455350767814993826017652122193352790026225300922317689830803247456258298034323492636219721019150555574711407945966599693922988372806972742128744080411694099221627304714409111550335090275600292012652254036212398701729840195915206072869172612981997397956328679480637768658584008739367101709035118704007012767323797890953833481630749307899976482736439780074786019008553066309114439133116992511696319930716415851556434937378895254799164392343185165407107596714410329825387557572352906864386152484301019457956863830916562853671903413680886006025098840758853715128334337624524055265226961152817549886022884579352048959219087844361918380770651905987974285037815804642427810430191577333785342249742300911767122084309739848028778704724005119948014543745034713945795537567554161352816646677119877363232999954553540191804810726402243459413964147424446671107895412057189359074154933926789237415732306012376893186101762028915880415739326448653341479154028760653876467316783643382115549850874230414897627379983577332546001711610395458409287729541924996603659905068128084751729974759751579283280744788194291999407085741002027485482208829870608323853577251315523395325)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [265987294813891301225672192,85080734133488141592878647091749596805,3405101791461584799,25962752079892577376412468519677858,332092512808875,28162158444373108070947607263308314755743494582556199058212745253407043577,37192869922289237241851,37192617700917553016829,272040188702045547884982270,85080409327713050205361769213288296447]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 64533357764325727463529990779640236197278665578055110899156148878249942153324506114062792661106687749529507953886582204801881469537113402780727047697187006815801329856511278243296375117426712643784578746183166530440541535443896772821455129598915735249716258625014707240708505363420422403682420000869655209562102827936031579498466384461089945309711594040862175781463635390232721956583501795828254698470078142331448420651877149983128891642533256198484593281484575653496067115863600170496707524958394454683111841343974237714841804212289519419697237589133447194228359734777686975152189687921841966417073800820356246858064641372591983222591128597869546862989601201491904667939133631197156753781740259041884619908997157839483891278102870067113741011278396394523285336314219649831707353350632631609614289108126599136267056341771649742431570715851506893794239447655689341607975469769130890135655442090117661573651656843962851555089615804550843952932934564862937237223387984244487194042844062332847534221182952651563044052125505588730968126440998829795026521150668847298323874274287855497410967087301131757128668533547533580877117460042274276501016800104361799936071240804139053613557607697511290014206368459841450324041014058097657317158326029370334039828140714158247063766494413921818866099282332592494988856133798428623393625576482210959610614218715771635545943034783724607394467718720075539958257124129430879204898868467562060045243577551909887077822908267805970013624228545996477674137804956096990004103186003791281134699045048508253251497225387873747097696445970507356272048503149558986761421647064301223275658400536634518512209612186063260952894285321662939299147497924463813341157630325800613476165324655069972200769765571629665443140670934406866022504932898725150142082657891299883871913372235887210729362903565973387799997399136540951068547203557921684314839523752626148508755889014520727674963584566189724721603404973968334616420254296491436364411116658815269049479163822746511971394155379745808761709173297773362873139492586436316471149652777195681938583439783035342383651955466676761106089826077329254788032534813534094700485922301217635914372524083914375566925974317822849418096936530797763708770208922456887806894583849110658513891495623329015862463600490837263761972914143871694406547214993974165333977083605810200986952075459905078693748084456231072482127724526093844452219485440535853347488172225176451685614050871639042772766240318025211808523705331021286842813115308090204257875213489410464218561562390041891135121564015148808984038982137624052444182452506386849330049745289972403658155549779735680647477485800116428825716901507771014665395429159214562523094259989683517248494946904480036797654591393536094420924306681672223321749059129227449055513792181488997591418366)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10385792154261403776670171677896704,3723878398533872701730648797186,208709485307637860243042913879870746628,126832057677197104548997613373725388006844468413223383825060975203572969845158199529975825,35569466310229545758738,696981371668339547112164735780973986852884,3119749143249679667988829712405,309521022117658833593446422,538793987551255,4197618765567111194,3332927621004275739,3333035391398326301,3909388378676408351,261158675986180504375537696,2436561007091605847881825431585,309521317409705596817256482,253900693057180352771141667,3404994012745969702,3404994012746493993,551988125052971,309521021829217316309446702,309521021829358071515525167,393660598136880,2792522055609626674,3404848873453006900,3404862071351160887,3404848875600490554,3404994012746756156,26861179837989486833727,340889142702144,3188794843964256322,1822441184408178196353467166789,3404994014356582472,4629973125887438923,3404994014357368910,4629964329794416721,4629973128034922579,2900529283439931478,2900529283439538265,4630107279459364954,1584749446703605406305039691870,2900458905031946337,3332927624225501283,3332804475701964900,3404862067592540262,3188689285478363240,3404862069740023915,3333066162691518573,2416674169685748197033971167344,3333066177724297330,3333066162690601076,3332927624226418807,26612115992504192394536138495111289,4629977526081433724,3404862071350636671,3404994014357565570,3404862071351423109,4629977527156748424,4629977527157010570,4629977526083006605,4629977526082482320,4629977527155175571,4629977527156224150,4629977523933950104,4629977523934998682,543192570933403,551988661923997,543220756852894,3441027209423040673,222465965343991384744145058,261155133346521670568652963,261155133526670053709983908,295005647204097173703241893,27747218096864454389926,295005056800169633320153255,37783111678449780797608,309521317409705588227322025,229723652944902799149248682,20771604159083880686265386021040301,309517479982482315373719726,309521907705524752689803439,309521907705524744099868848,309517775202462693835419825,309517775202445088764473522,309517775130387494726545587,37783219778036588032180,309521907741557939702280373,309521907741557948292214966,309513052187373504032682167,309513052259448690256654520,309513052259448694551621817,309513052259431098070610106,309512757039468324679856315,3404994008987873470,4269898481625084095,3981597727599243456,3981597729209856193,4630186451814723778,3404994011135357124,3404994011135881414,3405128185109557447,3405128180814590152,3404835679313473739,27893656907024627019981,265987294922175630145368270,265991427100947726281355471,212794558642941571084333264,265991427100947728428839121,251482546378114711788466386,30108635455098540699860,267204780931709796950388951,267204780931648221076173018,552017923551451,552013628584156,552013628649693,552017923616990,552017921388767,4522104459341279456,285334240503034159461445857,4269929250501964002,4269929247278510308,4269929250499735782,4305958048057798888,4233759698275676393,295012584026615990945001706,4630221644776747243,4269863279804297453,4269685155697144047,4269863279802069233,4269863276580843763,4269788524017234164,286545526587043738820194552,4269924866682532089,286549955228785302863786236,4269788517574783229,4269775323435249918,286549955228785302861951233,286549955228758911361659140,4269801711714316549,4305962459794518278,3188794838594629897,2540322667446677770,3188794843963339020,2179001769039697793960267755791,2468265085219909905,3765255598414246164,3765220414042157334,2900529273775862040,3765255604856697115,2139341748600321390945778544927,3693261764239569185,2900458905031684388,24794892297939217592614,24794892297952102494504,24795396701117885362474,24795396701117885100332,24795396632935279276335,223678138114762767283826994,223678138114762767284744501,281713661005989285024936248,281713661005989281802793275,280502669871779273676960060,309520136601859309996355901,251482546053851139497537854,251482546378114710714724671,280502669871783671723471168,2540322671742038337,3693261792425685314,3693261768534929732,30107626648762680127814,3981522957050458439,3981536151189991752,2540126954376933707,30107626648766975095117,223678138114762764062601552,26861179736819384496467,280502669871783687829598548,280502669691635288582140245,280501489100014571170836822,481642737185111,3981663689977639257,3981663682459218267,3981663689975411037,3945494157615575391,3945494137751351649,4017692487533474147,302259497161586142177210724,285334240503047360043430245,227304030166014491901702502,281713661005971689616748905,4143749286165000555,4215875087505731948,4143764709393019245,214005550966207418919858544,214005550966101865803592051,33945342142012089971061,3134881389465743735,230931693140413786476228986,230931693140550125918073213,230931693140550127528685952,3711348761387053441,4215751927169659266,269622632606906276981485957,269622632606972247679152520,309520136673969689182351753,309520136673916904034283914,3134819809297478028,1709724839472539217797954163102001209880974,2416686261009979831313793167760,23761586234516103377297,32173914188796843176340,228505427822291087000514969,228505427714204695943623070,262354761052225875018035619,262351219097215336421568936,3981632903649833386,4629973128036495789,4630239236962791854,3981454775249940911,538793985323440,262354761052225875019608501,262354761052221473750299066,262354760872077488655479231,538792911581633,4413934498418930114,327661982069188,252565408783059526209089317257400299973,340888605831622,267204779508510738827096522,3981659301863240139,4630186457182515660,3981641709677195725,4630186459329999310,3981632903652061648,3981632896133640658,4017696910007611859,4017696907860128212,4017696894975226325,4630186444297613782,3909584115639267799,3909388385120432602,464035518755291,3981659314748142044,4629946733313405407,4629973121592472033,4629977519638983140,4629964329795465703,4629964325499449834,4629973125888487917,4629973128035971566,3909335602118275568,3909388385118859763,4630177648204591604,3765255604858532343,3765464512067809785,3765460114021298683,4017688098882204156,3765460118317052414,3765460127175422463]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 557813829616097912494514074279228391908018497237599958209750834472837900753828804071108884460884899437189121809798451373488525536442032530038629058496066362899865355071871189296310906293264584363449512465697403410572172753095062279223013287392163524247619700274324505871990007662959677430396021316547929690595955465567799598589385519752311097617725960273793100355299909913951963418435865042686647263251307017714407490093770541474514609586827211712973838069206958018847627330398541195462603384207209894822070280997334914569583160610282650712459513048746475173672872914325238730892658407247387305332148567315976165840915984743963077894490434150618466559883439654028736929498624767489918151420287690898884418289045937492505500097611164025548988889213563500645347982467087674994317776252866521372632891502795431505937546667956198875691879350411961963355537316610910570859766465573364039904917400606714954927707484944497246774499637629389695010099832006462620100116873027995783420172800555225610098745068857635967477891161872526029189041526575628674610617531655956413099515432963311764240149217423422871075441260640056145584070446617084797350901224320971714725359286538676821838209926653957318315600643598715928146119352636001347363138544159214269747496611348785058437090284458710449132980530152283571373588491874860256182343688991465280409540301548845376768469958925185234203245946252458262772109932787652451982368436496861526231346714943909185040819266667155559038102244698621290892426112160668835651082697355065257199488839192901374772721286933903244885994404758240502095637240258901106821632359042302368491270818876862981546021671874309809839952756299323853579978793885052278084827469755213714825362696590946910011007977354996825405697384946558089172327647683227407878836711057281837098604148056701984310588537847231414435582803623492923244136781365772859754605056094940261253525379350306359283193368125216595167272276763533654961679951579300460360221383463130274535367019807200742560703602856440587595280248460201325896239200257950107570540371741118583381403759568460426882465941694436610799116933867605393394069831298664297187448876247311996218230030580133378732651999450236533389224265258532496577964974765357377822280547143905516957769250774417941292505376489660492342024536284596662304661017776654759288092856339698717437660347584328316428803534926363461304522973200934686257035862182697156491004597932626740035400889681873685649230924337680268991655855617828382980345915277664057294019301866229584982263183638304118687644153210152159170807479987023729517851535411115795765072326573053568787477323502990224644731430681278772024946459088490620209692024730985830553806833168457012436374271701744295603375308115687584874062784348482015531010503970079445986683437760184709172113346920513215135918382681612950262470021263258253538531642552782168477339190241943440600193754809944813069610469399113422522818874465209868005648186478563198630605686461223155865000953490598399009881965358109774407702416734016658037113432780693618057200395274016655118659450920822435215021037514071196021611237380211965317572586144260913021201184859064040671052652462456179269260769674623098135852579098252796402934234922444252912735345962436950845416536072612482831024447414133096082321007886777915801108347354649220598166974015799475722387416263459417086932750646688223573690799493039027418127671372129726228684809382245628384476067069305634238673278318146370468504682790080118690182502609990615907591276899712183239371694186839822369100832702268501175452794412858211133516491542640833473738044796119993944057064719794237146972410205150497272764240634623888756223748472885841736484977697164161531928626245831751426820617712232999424226367683712765456789659358776352982888443571742419289843855459861929668)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3765460114019463680,32173914188804359434755,4197726519855428101,4197862859297272327,4197832090420261384,4197832094176784905,4197814485347742218,4197862857148477964,4197862859295961614,4197726517706633744,4630212839019917841,4269924875272466962,4305962474826904083,4305953663701496340,543207871754773,543207871951382,4630243625345495575,543220756656664,3981536154948088345,310712679785004512639496734,310712679712929322119508515,269622631183768794732409383,28188912916191249412653,3909531332636324398,3909531339078775343,30506576349909879917184437866738225,3333017807532864050,3441165780369027635,3333035391397409333,3333066177723904567,3333035376365023801,3333035376365941307,4630116081994838588,3909531336394420797,4630107283754332734,4630120480041349695,265991427100934532141822528,265991426992848141084930625,285334240503047353600979522,285334240394947768404554307,3333017803774767684,2900529273776124485,2900529283439800902,3333052994590618183,2900379739120742986,2900529272702120525,2900458903957942864,194651372802360575288455765,3441156977833554518,3441139385647510103,3044734649991180888,3296967015181070938,2468265085220172379,2468130931916419678,3333066177722987104,3909456565845635681,393660597940834,402469310050915,402469307429476,309520136673969680592417381,287759176700890805498819174,309519841453954130643530343,3765460118314431081,302267467199971058545209962,37783183744840985621099,3188911412866331244,2972668238117614189,3080825021809439342,3044796200899719791,3044796222643253872,4215745300034663026,2337513710559445538330243379828,4215751927169200757,288967807336567059718386294,3333066159469376120,3333035373143798393,252695900208876776013214332,252695900208841591641125503,3044734633616618113,3188920201175380611,3044734620731454085,3188920188288905863,3188920188289823369,3765464516362777227,3765464505623523981,3765464516363563663,3765464512065974929,3765319387536962194,3765398552374162067,4197814496086471316,4269872090124399253,4017688111767106198,4305962468384453271,4017666099254407833,4450082058265375386,3188858635233538715,144901349133823219849134191889670353567,3188933395314913953,3188933395314258595,3441156982128521892,3188933377059730085,3188933382428439207,3188924613448315560,3188933382429356714,3441152570391605932,3441152570391802542,3441152553748607664,35274102256442300445361,3441134978205758131,4305931677227496116,3441126189897167541,3441134961562563255,4305949251964777145,4305958076243980986,4305958076243522235,4305958061211136700,4305826106662466237,3729365358919299774,4305896488559981247,4305896475406643905,4305949273708049090,12982267467400806311717228552008388,1584734937823747352389596230344,2436561007091750084027724608204,297427630913880183925650126,288960574339203587943445202,1862017788374426322114429465301,1916636463795692325614072309806430837289686,309521021829217317921043161,2139411874859382312565744087771,2535586537648440792181857596126,2188929472002606168336065114848,227302258882196275537261283,19797097653767791632988659221410533,20284826289905448847676945359844071,222468621639056402794033898,227299897410698060177748718,227304324917506126621848305,253896560878381844193489652,295012731402221048802194167,261153657138559822728278779,2416720103701300881718806065918,309521022027578026697700096,297429992673582371053253379,178940503226575527728788231,215210638998255837792580363,222468621639056406016045838,2139341748600753815682359767826,2139339328978659500904604513046,214000090081355298722165529,261148049256180663871877917,27303343091059478246175,143569605772624238988365413941470868259,280502668286327467560153895,23761730499256014091048,166828499292906827820227497280958903081,143567333845580147722294597092966445872,17931472532025100451799034669970230,2060181287704068120257170518840,17526062023222714032383129681834810,1328608592659095868902732495505557891363645,227305210361248067991778112,14929438187508089520926071361909571,33945288105393228624709,2179035627817570763241108288328,1393962747637560196879402538445858148463435,355454296696351081051147556693672948353189766278363513286377485134,1203300930207360714111237269054331110077263,267204928253599367701541714,80425758533430589018134332803845337943,69792323650986470628474871555748905861471827276632,162183503628755323419111549355014140766,287757109908769475543446369,2535598631334360073257549312867,2535603468218824695829374120804,20771663611648611601989458031817574,261146573588835516111663979,170161468177813165923924059079623652207,288967954964510066754925424,170161143768267149908631502665356948340,2367204931050850553443844567925,35273904049691459269494,295005056259511152869815159,208704292347160039917607896424129573753,20771544684762912596447036462609278,1203300930207360714111237269054331110077311,2535603468218752640433017271168,6277850110828690433699075037393116337434977442547296252805,34536322565486465266567,34536232504485276038025,297429992673586770173768588,286533720436622982919664526,47610958836593259608758562525608776253556907786395243405521807,10571228424746867775851237815301226152680108945,2178967919116730649118830900117,1524572014448781902403053922931165847303062,4522067079435596695,8519837540881466072062855913547922577394643864,309520136169463166354863001,1393950783449644545547652123200559959683997,265991427100947724402307998,1465838286044301806773513761705,2535567196014765604528758207405,1393962748205616195613820747478534190674865,4449939106989618098,298632867258570470497596341,20771663582629964478425108410545079,309521021757291681923478456,2535603467923100116571523134395,20771604179638571621174652308566974,309517479477901026290971587,2535523666421370264075031688135,295012729672812405223928782,37044827386399963755473,309521907543375366842168274,309517479982480116350464979,4269801719767413716,35273453658931121894358,2535588959633141468272687068123,309516888839801699788665822,231608032608649754311932758244837217558611007334865803040048840529520577623009,2416657242362676021826424550370,30830530399283615339979516988208100,34683860315545277477863,32617572777710674949098,261155133094205713235588077,23854134017363464790788227461401852071038003584674961133672513694318343152,208704292347160039917607896423324267506,33945288105411483808756,332092513104885,340888605996022,2337443590205144230533671564279,5575817935492411302319475596573313309963072511]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2708222227628777840052321203755630492997796219663778009470658654758310710717076852237405617567553000586078697797924074208714249003017136432357078752286719500444839564572278245040937722372976575751510865761072192247504469395695452391340586213444340873845083153520066856041940033582170836785437548105340049735650601550074427826171600391469064363401288767403621244692292650263206342910883687167180778353916122988274507304551916146473547680213431722031342108632237471082933043779718206950062378611878420414103587749217884404217090888085921677527861178015888397471485876701075475050560138315339323089346227893922219471032820659596686239004796919671611965295462146929942990089391494396676024838042428977662522153281528549994175981246182653425280661608192476785797008674204830785714888077255150155259428559682710099155002616043424998537792394621504589167658990996943233577143331345495776478168052512590218807781379672377239501553766613644637816140879781558453185318079478082356762533329986375470006403614533992556762963016335866470076251356668336186070791703223359768514319364785247349035143826749185673925698225852822573161131500356814215956341229303958952998140165022277072459082218679915843836435531897337320692190349943396000121531157294890365279400531445765077372125499602201896425200758010833722828059475573088279578334551945265536353011527899533234631199682287702526312402280691732014337113857226111720792163135537166020758084156240123777400553264996826987464467127813209439848319350533222717227061046328891280703539798734463645518423479805665065024994655451674342932353927265777142278915181512724264062874295895446314513591705634657615292994803692797631405660963668592560449881258060999960817032373667073551115778714773296472465223208395823377561874463366859704802281272526522659736090562809051501848387158365030168734589007359480012619491657451282232142222022022251824378717779067839341337921682997894232411843326644730667895973658157021207608222844267675671912897461678272653399573572145590335407898561940790363553140538057388791018763816685418269038765336394860505812598548818552076755653070018326151241110202074281358806837545762530678607786781991672542127815925700129120212191528449226635084769602684768121357187835312832370441713491067124289582442578642445870452528504805029879626741353567047830790958236925076995185679212280486137075613590238646742908423404077489142277321987625824656599635616210578058607002763435577399311551711091659347384402020933790270778927405588814229061516969132608558985061309836164964136743258342975936642965720092370207088584073223061431445222953116671685508159915235322437339234482297289973367556334914056051520331825989049972408634297773187977135899064599698126546486908898027476060710925366397211801499804630376206336796406019289765345067781299199386478713872053004845168503723415906209202138799204191537148961039976347559970598868935209330564729910612539224242737810360889157900120354150314889078228521667638510505078886452064344899690949820701962250763502153687325229818394535924953508018367724123503156773118773528662053852081467590551374693082247630874111732957440712103614327234712533764879961846660208196469297717291021157145058583484706624082579002194911773585102207674437160684506777125865785251305746954193488286814882886469988314413509497076700682865801029547584410686115267969669806375489605565381728733153650663374149026745706961145047457449544717969827789676585372041739323117069351285829126969996889061806291759767791775105203246304517838907574082419030585147556085304553813380116827929492017096826389905247601231989883428198540671118381338051357895856825888442508458852852650409331547359881469885878434615133476605)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [83085188219319142924822189584050435073,287123064924724094276169424281807762436,233958488471912458624851263858265830439,29856974723800044570442618959868968,20771544757314549063708646326678569,281706577618392367849550940,19148654818123022965204587353257062,2535598631332954807236491752597,16877005108871725987103547402499297,3723878399419406515654096598414,1726891579626154928148071757788618131851485361452399222460048397591733708888618394,28558900509164714133691718383449499,3367337155829680722555200910749,17850550866327872476104103329412514,5397422868256819770352848466716333960263546281,2069153403604909313644324564816467725268397,3222080611204478827562522638115817867473696649669619968077394799375814,529834174849459761480064846577373738261121424417437137,15543003910688212439756163129859687580765933273780526513353076129677572816372996257241,28272559427623810949241277056460358462814448303558469832140485671636448737,24628396901788248386258508531275138198599055570214633466833699592232252927]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 4257275436941411824575206381286137837133350432595340784805905522584848803256278651514908987173231792086495484348834139958575484977323986482562213354358001153442562500246543704293707348071151580078452993572370081253696499593986532834668840615857856540932776060760585319680022172604108468550577636655427755169017633671877201972569499481039659770084794353106953334684806151886312935474516116818955443367613279331007360748638148714370113130255168000383747313351802803110972410423560705428411458307310851950222504932552491291197764770839148303622724358087528141724934377245344739567546633485126209001716963602935949332487528710992246460854969818707981197607456153395694539779476214980741615729524420459983806199729763384493630992785865679491041471054157523332636967451047820959628489099051429298057278940790846943685945208278759480984008840189964294127464335618383591989581205706365630500778801935030857535150570085720032830514020214003404600445431143180828807532024825942274200569560432708456779490521085567718498641337281102898230489725784225003877950539100266339467274153526202449696315739079225856241844945008141526669952216965571720558993801917120777728829329569635796372531064154595706445768046369033797394196455276756442056505600580579513521417251801271690244164873193101165729718204294222116436371813027696982934398157781060051022232895439895945188321300029539438534305061272877115883213539892406621258521739127437349709600741574906005615635448311123898388072894766048939872622256644600209551803023073484192786722610408353659086953780984668443419606554085118798799410287697937298323476604098736512544401255536064070670588119324408929374178204804417353059417182197027178769981689578213943343311071532207639610335876733247198216131269912580851417950989365348054100109427171698549132560496941436200234908018436128901456166557798058803281151472074715259803821361210521487775711221818964447336368329212024744541023976914960474530523253156568058388438164217533187818056498294528734833280299001508286762520016612739465986294943981847245052913825344879659981965428104169234683948393875169848134029656226033308907559563045495245204428832995622693796813500525639156850193438159631361441967415755231578578348988714744895792064788551848557785140555828473402619936986154895776025655516143333628221680857732028301323930819694362184591316762223445879811801987603679715780148999961894498577081507243068396945373387167617585803520058182825078737128197739298880278976924851894787268645300465997438665901865452915963894561805091972007004021169766491980984046622159568622983288846964522395181008969916934693182266084421929621067673223633569523278924378907634261451940535196443386976571746053411760264956456030880543420196006895160225802122498729501238192421161032411476555686718119640247746642991898676017186843290471841736854596271664130058214405319590732287780516437175361874393237525249265466980265479126549798196)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2060145021258005555851467175504,696981374021505145368362236227499430131283,6277724386609967177909765338104595199871036449278501860998,3733781919438541619676507977401,8544844542968906833144986771115661110088537203353098725329466352397247789904298464351641518880527,28558900489821163078004112812979984,696981374021534855929304634939154931463997,571739446144317656791329214364063210917186983810643832,2254113484646101083546334440602290145605500,28558900489821163078004112812980093,2535528504486714880682568464254,227302996751809671010334592,4215789310565005185,309517479045548845933934478,680645161547729667905055652140372305393560,1203383350537975331182300942282685817436076,2535530924107241687664913037241,724188010692050148396173874384311799396336,93909866286049974149907647263672397996089828325366,1393954103679779698685740509165739033638907,303475654573278418782074876,1393960087639927213249487177582054724351999]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 32384084667224576861664879054050879661225226653692260942609645233888704606124481478852587661316496955322750920135057657505148742406350690044260552208538084133691572100715899802350969298721874337774577197520933721130615254189371688112232394073027656398795837469383430724504228038523037512938959249251447551091813615492971731681526556227231039079150639430275375614543134123710598759377585441855975797383358335844589833397647575015437154240182518621176942083175537762831334009043149187335171348607990487530519014444884944459834334284315032496814667007749981778065968498989648389642350088514007636753324390961490703361728319661639916410312817503429122671086009091158139277329292091562081831969118297046070514213715205303714639048501346158383498895852545517608512296247183644739522339063425482851215653462823711363709577508129958670581937093822926329972818066418815356466589008863266570039628985301419504227656230540512507202517885902550986293150284465264677948398584434991428062279467626012343178336735970769600551035915286418523056172156353975953245896564015591123505410345853607454158259560334410509118982367666014450986880772039483193852232751726922236798669958968352079345528202438714048007090005224659527594413976116587688219435770757991768432569685701380888644141301256156981315670434674273195388540570929291469628574079654820672049109391228047175192258878651587567162709493208644859046886460770850724113489939628851225309058074693829244389715001201049382936745275609170043439507490695807258157579257914503783328532560726253491835755625455485985013401660216580776624198874860142313358843226502116196085005571768965600049444906617026477535176811004282469630137979324862444048691931865381749952433213769221813973192041530785233933886881578061216771141862841502626005655919331988965124526433549057029914895791435271370073286246730081125379267116359286780649535467643378982681017604735150220537382561925171896340184702083455965088819445382510151089729728027106817935069185007696490346009882631703262874294201824285324349229799190798673365162571026905311453024260949555136593474766640133488358459866616078320113296025494280625003725145160292002408673045019512297902718486972963346543855684964076683068291710005349418211102833442130624842430886096621890810507487083137768830853443530397862888549157449836120665122448709458224269490526281812891347374327857268276554547155997436855780371276961184197571290289673534049129825710450713615834868238436942306762528123188720998504859262345965187270542734603607857939373829711880666006943839129000523220705681860223249667471785390941781095470309062059838072050559894140332068020827050574253292204544270847218049773736658788726169589196751525774440206466049400782489290676717820104501461129273884412380050733416463624955784718434280281616625807657159323267401932859515878304242583777206897961033451280)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [88401856744210458505897465629551507515,3397021115976288838954561255486,1257898213499792208667982182474,1393962748367885433997987246779476648933548,91377797763469150085609981618463815503397130707355520560813396190494254578117,10304702164991035805320445764057546,3783299521305050677263940303309,562761441630642946116176415578398347573819622910900699,14929616412183102225111127906204125,51405332072857075139798370578112867108646713491726939737722673700840497418921816341067447118457879039]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 630777335082648551560550965355680453181158133285850919780176114980997950729442110675993563615174840649962471164411846327237601252147182428340547753434299695784035852173982537761228561383432915238067373932233698386330188082808168490785892331050654192331022493686309824927285509795472519890918518473890320788062401850572865144123609172377493470045374735024828677864563938579043225620963563944563616687349742257815696565033579015160880087977998849296940074488748664366910921485033625184968995333457772167692103833551962409982460569022045099165280292202678079619528248221479767467504261748029244872912172136056429474017899391315476429892990971931130347405115407374850676799109498628912810878259071343181245793984760429006682739757444127440037874939247697088893793450608502521404511245614564924380959698651480322890962714005756629342245963589805760024987850315175886553441463336202568234664839040775096930910213896085933383271581201976651167776380905928231318737966270599675085022353721998996443452423498554945730238660446904748907545586791337261433280265978960556146777285551484020399115949126365177528581812885814896093974063719436800398661414631226857499575958531414845413085327679373149388495038374425209475525386884627713857724093798044109117196763668746235622623158008332658413050331510257380402951077445236326616562899678865823695431258076923710000834725703707134597392749862763532240556438919513052724404036102504077667436713836365330476888895166246199739769337499343268034127508622868495931338220367742569062295419496980754442243168435080595659385180393464312452302247112976788791658849691836795783617635090722598787821578729199933418387241066215520007379901855293261054589130055267794844746195603384229491032687451179075763454167101637669134828669113110243385380552742650428914807506839888608305814630759978181650356147272221700324798396527954896552962730615246771867309057130638783400677854999332046590987051824794861354017697513115643978666603156344637286733346498786557152026890057958683372641706544857204548521829371698433355874027414124825849055791832293235927066311251300808499602384479875779462808325702504183704292131578346313041344656316691407403814402905386645204599365273846801584862327462524900690439033052454977408826979168365387658219754649488666957218171895021033206519906542683573509159079592964606844480418037978719745529496299423784844940403147740463898597445253978882686915610320266911555579075255776353621361566424181025853434087041155356290100305192263027538358017090986343642771907765485928840619705642457260175653711288386709038003731674500539982483515792994827485814334004758469375849786044425634579191571558054562826149232989472665934089480472722465218253824975859576329104505029895047972863828295631269612071409426377479336804984)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [309521022117588448206273093,295012730825764712262679110,3496093804675423790061449001561,20771663611646397596335467165923935,3451187498515377259206747679876112425397044048296116501876392191670892,253228318989209752806616308317693295218,1862077027363117149589393521346,227304325025605711818472132,68697178672112576322855961288889438056367640951500,11154489357082879301496040514995374962479520841286629353309311188204665643,2188933102911955516578702474028,85080734083956028926717007268005559085,85080734153315734698410127704976276305,948681884398769898028800650610927699514811673748929467248326927104030648291179454,8075166265197585180455603416376971727728585065069754582638518083209159178216383069145,3723878399124258546697969089498,1018610002316110485996706860300651950604990993783421205334697122849817568411668106096438033392,64282132007875171815958339826539538560715824765474096880303092,957879508130336285693155052103478050378414264287247351,7376718482565246680172362774807381941477990437825444486793713418442803375517711059281781385739257,37767065727474026740581440659738285029218120957466307650927615]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 341540340190661063290542237998812748129021890560156914004835145127272348870925444002348493852909072438272852124792596223769701109974750952116796038597436708003478911966502170850050908542539221643468085591058164555271572064973305978341622722261944065089073654137112103937567144733170780046129057918674110570340158022157604797275990384925376124881105838455060092384913482734424461168981882498707420393671069162965710718952172510426682837262833598714174616554253561194532404317601833375870347014633660652312278890309998668275785071182598114125069320503865198221337002538300648004175150685606379561341344933201187714389539726522511778009711939544084557935917800448387293279128961826185259092863198101353466483786222347167304623737900687678744527908224402752577044099560480256769059434811591548612896299085886925454233982155695947013608172358900453785077610749542216417362650994954832542898173617334652655337133886211006342758991010308456821668895647370998258532187884671308779435566753783951240358597000217031885443030932395735261012573196271829964751311123524023718804577954359386114588076941158251373373412092267933798281786474269589719813068029489180519560821843638342243162841165818413872247785676909935647969086585028552171100283469849038169410393407438406329781225859405124648920210061462945887387216587469905883163014953051043699922781112052727336361282860068260713599859912106011075745490267043693494761909312358196546203902658739625382640335550004469693196274506237097620771474986946888786416781387620763637300472950221507545836608387287909697285888724388629664760418043295212017024322539123424647336584986557105406785345404573990249715512666106344491361575020724144016452802540132917295756425075667120859897939691414640191363313408625302811495938085141645186079157537990818271494421061666549557090333230076531616669571013624465029754260347746982263038049943755993699677492221830907033757763720204571009279866451189615613324304603903676279231984558418839962600094163662345825519097423107682090742926323614735064534170914571195762924154638534999583923484796196757996888734263352700806306122919736288641902254885763420513354939726375566995019701691428427180068535090320712372618508287875404825615657144748353530107790219524705927759151818130549818783068280277658374493479428005652766216811889972341124962525838280642562209374089405248095969723140356942431993096877542006613229585567527905090291290293549907709465650394770922993938924397371802332267922609434678817198400245998833612696598966949464397455686346385764604732815417947982777791318989497867206174204211437698325843910860276244787341711369846532008176293032778768844280675149110792446768224612562675676942110626862734054809189474491790143852634150677020340789315408309335244218546846499957498045160449505880864684137411961261427022810186940082125879698700703120839503684267153324)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [985738069482127097223584401413204556295250192859773168293946547101059544399363155,1037612925460444752773344202697096739013515145989980140983623544736604626478054671,948681884398729446589866141721271265330821593848238333830338873696733004268977460,62868275123024976572202296,9350042725720719883246500292729906007654769068035228355485512007743143820075208949074,3763492480381300654491941322068,9957319435294278568526115136275799277646785095194465440501901577451892156467328990601,115388340889796221699931928070355164839248689308302758109331220796844117076841365854371263,93545382966399599776966800296087115121455751118280,9350042725720719883246500292729926963396263557020133700138545422270897167573186657781,46274120168754641336886320982730664439719648971948528648049864718564998655]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2295057416286100357450691537728225887875000523251625863508362926685193656872766307798275112521119505928869955276129963411999489862008872212496338434942035508599401295636498690956028422565817976715974045287987585266298716866334642746859694563899633958062998775232643672493075593514221022202247793557791115922313766934504838411455909673284400388489516209055339726530465669476132529420544374628561138706741863603875831848704949113630637707639082519265257636023317782491622924634891976423206343423194476411075232105523753285305682697539814749959968976720740249526839272537197701688041278328675190826084386480246648305520106489566659824938144873819697054511990597974479028802756523109707542644183545487847553304413413638428846960559674761546785335633706497416651170348837752317341173098760105459201478258397098296635350168262470638234757775889900279652092479302588592867298520236405319905119209513518034200908347622204921857181879192881842743322096145231621045162629574996598554308660443460515530826181478816862172222591378363302069928761199994433793013333268109342040221048865727177619739686485023757802799300346469219393056003976054974931840795536243717724089238880022630818818849146311775771252286961491660887305079953332556732221131173517271907659294824062034560504801817972722154434790373186487511858486796665422261565811125305264583541322205356816702077247440021931991904083771830333259517762160699788388829691992341458922711766341595088490712457725959782232526563266953218396937907732678592900741519497285170147977674147358498031606648565924060593794369843330799645727880800697262552131152933821960489161034122885970326252477426522571209829788020186840703250126377962815098874491109514376345517310086606731515132493330549851154157195119538656468112413629992426475773568185923344701905323158967712987360331506039181251353424329680946394346913506873189843979890649843535420470420067405154830545959262870733000142836915087237665354933875764414607215953543452203309605024989961789995679667450296854781615784871961932360016626739875603086381965714158048585964206528373667382067743094659207358759685610530345925340628658165713603079161172578437951132152732450834585117977894705586241622880111749589252871745590206611302067844213852931265181136064472602407596369270287811737751713537447686974502264844808619460357090279580453155316110589786027525257448342172260118969176595464979031217296410201951127235104905670866791889248369075421301997979273349650308570677644053247460431844380688292521901903577294551463029861114300169322564763346938578103163782804645520975866554608752923321629077574908036696251675981166009655329746398510316568292181031482958619392954958542576558739140468092339475103035742780755220233919060064510797953867436478870055263355531733719304327196645)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [295000774993570393043648192,13804854325582724606034244396740362813401175046626044134441695071774588667,2535586537500866839592181186337,2416686253778423729694073831283,696978714916476474264982386881187235282812,139326935213562470886734068275630954525629526000100312737401025657305324208055,304451289282458030719942084815872651373327122245196098785289322430,15254204377536866687000707178315715,124345623701843685306855380021333432391207662450226130778564624420363444773967049507258324,1756504496189943990840299273899980813519961241036903344642029083595644284405170175]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 29859252325171353757297467389690773855914361292778808332061402201031952087929877227961430246284484582099539763127382605038077735019047075509716529484424327584116778851422606121504236911534352528986543740848637999039016415706812753555158738670915501717568631603267678273386356130641915750016200393573342175519405742271193143677382543463511371079542792017558799199837959497784823611454246047909230828516420559259145917181918928001040523911960449751426077442337558807995026441854524881462406834279697993589614101822920547131444920582514039118805359844852104714504032702056413303842759425350417311154602533474363696904834729856540664122978778176734956092499444739590938394917585918646345554704659683777881494189397400011010759245809066482045259382253498255322660664746740144908072387561275687611091102862080697132061672161264841708683777345008237495118466860181173910047677091532108722499372255591269423847555475718491152034532766628862290753504330402630741976017969296971878235290746638118411663216657891244055685949473281146570289568640578411624826587549056879810666038831754750245841278789781987117924307345172913319632672539023766307744192287722720245952021402767495630759732575658176664110522555980921001220586219965063758978901757360440406051751503946086298418412431679312204410184174224996417794181055977184410420099492681120778068921343100849377095973549904405772217941160652898295515874531545464075675784102751104805627609031769277048258448667753409838255364411918363139209393879593985238822468661696531479742840759110624528683674117281453668417918195939939241197756536126738971648797318742239948451306050856061388891974750492177822335873559311719094121913040179709487422449713722861160043615581540834965096826103589670280106041916932967235816560774019628669633051312827286707730126244668155024221916293772527958907901046815557764777118897609307785202395008509413089701453799794465113234589573471465043427429848117030903966897193439459611760206070412466566662393614865670069628527819333811770593653832452390824976261024140118917306077160142910809200137309134706910026506565290070093212475927629309907615444715288371667628982644261056657099057509942918777024556363491174313090277249096284522800013444366233586902584617515284358415801162537353069989783531519296403212859295965836648020044528601454720806078120565091533310749959568904504191703668657071383767951774526392769007094953268305746127252141786213904565838862632946161504787470950948494927066381112779316180669225742165153606999307237731821702513307558617703287985351280891672284556954023969959508163846244289791206156832655833939905649477328350161100593208272121891833784132243677517872180495153023500586559580525808725108958685922819469520091377469390093311852857818919869151980194419141459076091434316411841216914479399493469769139095997)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [4209121874843481996410426245143,696982703330590957036026642619962600996889,3525789856442185996880531570762,3733781910583041515824864051298,114633654421,113022582934,102822035607,1361632001597031164732672186311908498957102285271024116646624175997272,2476175091301586310109243392345,85080409585234804917150802399112741211,157523903292698228546997120399262105948,2060145019929479540642561933661,2535598632218290407782499500383,3397062224620361103849827090784,2281419161134938358446809888973286359974242,20771049441046023515519247469789541,99064267183,3496097430124626995241842917808,37782823236946188091826,261155131941134673973363125,15542989013302844330891670038687545326001832676879317040202362680310329394837799977454,290622566307934993018862929080291984518358298475455200034847181861734065751217545539884715471977635824412065544684028,11463759186161326287206869916196236770996142591]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 431176521431126211394507739445154813232422484375107906047033913819199116969902148111433897746285053996094569979103741835558098887522544345686460829059005623108510141327319138628658251612834590633034520675683962281749411349571997449036266289994201779041309402320082793221654262620068014668583287527776433567132974207558447105042898051285021447214029187457342660613775003211206666655812384872481818804927765523857055056964905399903909330644823072880322830846014573594173623384504663652319256135522558431721152407224480194150618610461186752090520926473239169830193259066601001017001548734860588034203625775683972714095638838904425186292616996636525975128103958948718056494432498179641959278553590696629773179359979611182351095256296575806889741875719335671287609304927867394788322352429018493137600443160954070503691181941247078156092932868910675666115476636392001150663515434219946500681501374063085298396836776316087119788824461041598076741438725197694109851431844693683248080993565854997570249172558691916897215220990973343809899404335610599808912095830416430992746566108687414317329011787094830279198713187752571697152892879896148115620965461650792288541226976186076122773229563640818522296454545463884231194739035830258498015452900160480021305215220427477412170176694983608608513115096014840255659273731713584560941313570441540608448632393470975421351638375601875672544075163840319053440152041048511860684020549988390812407856665979765864756213643018643168463938707118995593027269933068161198981272627562297310722960480640108668330619076948973116978890385324941274723831912875442163408904995152414124800730231585225702678056590896103731759843905402143821693445429382530007111042953478201421988367027468206695104457217874782126937221870640962050738484728968190559526461335107676105174954944167856688129522929753885015808692897132043951629065603414816462259768589001208341392513256362495460775242544372319784314627675190197656458970997688214238853993996456751426268941281461935790417759580625811741930948094322342108612741604024469698918855958837702001827765538896245527939719242373641048870933122626681957939455438909605629296148276149721425959793435385800212556766181136713799694558751454613345207850588956849934082210756521446569600891801442361227814978312890802465512093707613848028687660752524514133858851975549202113335262658505083187721629178707520780622547454476016897938237622437467078709742087899711131757736231065086403076942906977218107100307213595533464305678989644818649264076864535173301346228797916936673860467943032886977434418849731780111567559927205703644889515322736418748416720838929627955399864483345675881638070209192719709461102218948867995226410620155876206793148976110325292921979296396249167839700034317282955260273639364837814680131929574689877635090674705962119247054178676910700565625413481538756264466581734188)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [28641307718628366613326958031061540,263574018381736817709793874,250273620558495683493511796,2535528504485741876639500747430,20771524928510009045533165497107112,696962762638974782829834699970739249890030,26122913731888301884144,13694426384034075585435288302676310572749276185011805845883083774983554018,109418458564401557084695644809635755416371601715441163798623348481301556722593500993045488,60182972403677679710619380409717508270072789851604204184499042866191343102557252252484604,288967364488604090190808061,20771663611647726158273919973344255]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 30695216382449646654523466728630645232197224298380990223916900674102201473222367828591111245004209637509382060191664072316539882856449188369519369169361326613458506197023475390977445621296021175331310102973151435957244837427322580586093992292491750829346113228306490613681683718415405282195980437500528390316391717302997750762634211900003150690356598099027064987601127367509642945224264507871169555902714419132551512525794876240945799063563445054015877936698629643058598399702054382310245624240943202779883387293185430731887337194558708669437965957345866294593809804604768136395937334526986541572641525710800702559774585514488898378177424056080215556189253428313446585941003203770574534069052576328483420944535493254269382564417352836328216515921255657080428046361663600830104359195639799813650913265329283980751343393399568670271379309566421653127320135027836595907923060415422005200791866075517262308035147788402861262312221190830778208150549189606238768645479155890857311868571990291476305061142824962667033801518369442396726875022919792394568057229545480357426189856486150114489996363734291620674705686982662895738276542015320949274961018600820287820463693582960066975701227743834026620547532460755186581737977083604813095401060743791741977969070613427887588155670141110894650571562308253794455959320245010223226740685878609141477255416888312498237078768657264421561714487995695451740496270318381284055604881881051059614583840432730250620834880196098772284176827927706951686739362172679483713879700014789041705894044580885042778044159769377974642184713222304976195871649862446755375810157366808794085604361498903613511368727694300928358210971226085198422622992751401733522018895613642595464054876561972529352220750357349334869059022782532857553665955709074463333959838176115424723316405488717575675926880772467423162652384666776418080215732684088000608688785027826289642107462358380062373351953190323022063228926281958134991921919428977583448882975185113488584710116338749246552383642512328047794299898814068111509506689498867994050521952842716839056343219429607941191652277452462404652593860775770327309011213922711537815230714041798056669976827661642642294568457812156518273068215437835480498431954776808397479005418844725658746381775588938541135732561176857587841134852706126757680728654521369891840979401443607945038230670712550420254466138876181015675759310552338859118963261778730576765719919097728008015253140493557363485880588155255674316284289735431700364876091146257700073667769267467512968612165908055194069056516449977511301007922432441992685189695993694258292139478678661499717381789120722402773568527999169430674298774541339509867964378875995289082849048130687295229113240706576723283497100179106988856025587308969656570107740014211658191806268205866379984880093886620124546039168104735766386672271419115187733029603381)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [227297536119247087384544268,253228318989209753544558128860113290359,102233858269175286651672756243497021406843975177359037558333281682264804181318,1862006906713001397262152910151,120326372212505942186605722651104507008917410281365375689498529183501230687660,232499958661156006503190114378270917741772707926204672102723063691167075026400,1630467515079441538309405594755054564835369679471969305149812931786349995633034746,84416120135583594398266681052395914751]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 239858628726412365799862903127758778603015291255793421772593622651829141668418930224803210145181065971628775040073696057903481992979900317712461029167501997034231230813356641088037198523854635292362166436681029889825262842462715223503386299409864426754173050898785694090735873717808528413578858651245803383458939689011732308093656314941631335994375386120343742130682468651427896738568588804671479916956685119411860896477423384830240142654783353983241545707312300262220073278414518507026952833656626119598570864069303837243364935765925890686232557243823712167629074020784166614152284240751259135090313573995961466174258771351996331216579155161370728043061125896761250530432903950602856654179725969936405524013975316314463209579274110092436315363538162084203645615251069703852686993434860850014360864760769572683089918968573692163641830241376694149055585998089840788213759293263213395810946910301702219609475303345606856454868637439178048665056975071720448746387706222481188761262664884324482781513408168032932001382611138672776511240440483190485282022324651665091262254145511612851402916353725067935859580524178102422011266833536015991309151120894880387853902859342874383998567166988772770635230727229436924930788902785013346416076179755893948444327498845721519526667867319098401576204992988202637783771201310315519170099762015554436162603734724262978912475486468260438429883272928341003936862975134203725452693342254732144989305227466529088950774957852447958149671749249495056044980548700197139247047478066287911555840924344892292988171890296787196879108710463567760055750713903157379273086044036723472141187398578889768130748649452700051921561184935931418143049669265932495680356410740202352126575483007437399344921073924325366103110855811894316631501303140126237008654574128094137259557349535239028900528942130744691786540092106893412982508569494963422016964580121657401852979280588436410038014970142319271488532749649447237930153837650508464612638117297578835317622964533803921234315762005405827358205399887811710901592813005473819211114282531977850663708038022686787410534054489610582321223044423925515801183460980395545518661630411275021937780782652362576184548319554493847732950971694968971524117013492165465278366765366294620619401291180074999046930240649282899830126679746371368490773470755815912468422035175113092041698101491527221761884194438838263349810371979007838199151976733179643900987721218907691456004709577889253600652703925468046094166138577604100801728973832106005121889708467996036446202561175328887115619987409757530509049962197778897423506902423374125284071610436592789827449085544810466132625786613478450450604367126045052093718663876261338363429840656954821930848206783800638913084696726678876104174500824308504247164232106490720593899620643341945855638435346628565713528)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [85080734133473633745173506402570389001,11154489357082879301496040514727755129066839723227117249633300278994421281,113996090557604261764815216793007508362169432091167431659692430921156188587565,2188925842863928054217504736815,295009779274655323624326719,309516889110017677432473152,261155132914114527249057345,116710520044939324200875840614165031537115921597563941703755237518080596919893,170158709047117440191325819968521389656,3783299521305122734864689219161,28558900489821458297997686756886342,1361632001597031164732671918692075086275984225758920440635714965751635,696981373615767788967665741560503438690132,33913100087572523981766689873872726,85080733846266708632088552369308714847,1862084287411306759111644628833,115803243767124718241766700201820081817159524987370739951421770430498063140715,17850540996659252407963183596750701,127327862929283076124817813158475597213383011364462488291303949713720612585758521429215099,146231631844632595875175642670782007165,1393962747637243261255917841398660347643820,9947330288072729101806140964998766930301011894,9679176833416923408444497949905246373416683452,35626730939153659711703126325229160330387455185135469854570633576702126874669952309358806624692896071178931816447]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1383581672913610561354001259478531964094527988778889623142253177231532865029936826853865158742285174498487643910823426958422095438597360991635425451556302469969260421363643112679881295752179819750915357455294474038907953710809262253612858339499944353399292462035697361790581923850052208468435629299340129441958758000767690202182293029656691569386498301146978240529933031766071701147193880160383379364707431147323007601291877958000451787865805972949051803571010832211971362746362237779455707737936542149366880350937994206339472415056826072504869111591643691579730924969923002368150424723173005183421438315724847703870125858665214070535772268110936610022029145687063796897547287244942574702887452163047191429506221407900414626784379774363340872981100055388132595879227806672236997366945433048611112706269901510327466199718472602262618988555299191921500647341233085504634534528756123788158358274536422847113406372154549563827302012367398114634824976347379991998169512192785482630137011750290586724509074188483725234949034369188344747659279738908967750995464316130970003936067792441286458703384959018800857705073173548523869643777944122922395293756298493394033499483164355665497954564637054935742250693023826776900307833214519694630446270326154641234118779912007094436580499433219877738907980658405769382433371243072803665947722768994294711807908016768539414839134713924877284834919451065105013644211697836142383728205446444947770267096972467145338962645370591597725691598146559027139582940834856055994325245581054864432499452720937850209987641714515193942211545350481877505899170830768589152461440685092986929485604462667608243587236289064915761525415773989655127030902946080676557199561982753429188956592066598471110825395782535529993567940032781375493283159914827891901633624307540353682278865933574668345375535880660535329817838854566546261737281378248068404370216254205397157057939637313210635248019284184025337521096444980944994721872945677878540344749567142146893021754496561559559744154367847797986918283342619006395092651497005082932502189453653950147448288211107602035995271715654230804173398748109695967269567848529826356933559796481888230720292899520285858729783543370531644586704943382055680801473276129873163804821508866986692674804086635426403091629637406810871821434495244840875283469805166333546948328739990351896638879550285888427566142452117852906698593318856553132209697216965134510941904795378670298028768610700316845164179115320301641670229416634985169654421180738623367130210414497111222957538061640622783584550724900423778741863058806840010063315942618578150943293725437138860481907721746508893227423642331979717993139733614980014171386160957553515206844290089616810467249884895315571220498149320605724960623371527574781642850690291557455518603266722788880437810876803573138302392658875126719424531147069093723940)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [19229903306032594525466783772100617,135591316833763334302910348138618865702,80427056746302973590760540080161867824,112184740964978613801204787017484446013244801300484974449168825269520171157624,1023675710514405512932405553099498145335430,170815939663535137702992525245644458279,20770772142470139824442782507387225,1393918876865766270613911727824380323842404,288959394504172196780886373,2367161405736433252528250472806,766334008129285576809480287614196562318130034286053744,170161143778169461150926210684360345970,93547078051767582522187787124387058048439151380855,3451261556666706437808812592851895491977269278437978566177288734263688,91377797763477378010278218285345284565203506473775407010256163394769777740255,30506011840789780536712614140758497,30506011840789780536692823468722658,20771505126306263556753721259870702,941267572184779515418255930992671658354551369148361388536440736854462252420581874,309521317247553995839916532,1393963412008169172878099115097922611333624,80425758533430589018134332803845507577,658863765047480833564429114803056401861115,3060338907747538595755506059775]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 11191311806083697640975481487612912205339956693538511976237064065418655454899183809914158050914975302234898827276396854097528408868390156642605475560177586250583759400677197719407781555079258653549065728953612371516015767070755691021791846998682024145148429818027660438555021086726578182923857590289389821961735373348860802111968829304205641269351075237726461030176456351569209407960472929323803586596895164190961300418052129174313216374525321129901712038242559637776528312233752561188032701241692018947888485073244226667845865197579406816143872118548578385366810915892468833088273534426798991663524257008234726027031983778571940552226527648183687616730780971484357793087886178619154654457670338569358487063372528464903954930727210933929077173204737582746190674604064450419995482369021545818308435350361018887167329674965919521063530644480540260867485347886886139900796899715998558866103999525227162455980666724764267164495185728498853937475824417021347969199127063386035174211681835270789223154192833854974703981013576259721171314145307226868895134367482762389099642888779630291961414946933377232499135853617373288408949115546940329611767072902651073877498937997258596345175307105507752362772329247920897994151088797520676220983633402494853568886214207810751216893126329150103799727534346505619336854651022315068259332321191215026889375021277004705668987416546721105109261494082101858533285004716969089427389352636112719221593269889418198364225067103331111571945689103477569803627154267596983131746601215375723929954616438620622028670255551971760498886026111350340672514318894492140406326988196945872517267284087337270516440944117193379355115772294454783947517741105195326093238471795469708340701928970509520380011070604939676772825976602295283285532844934655374778328140031708470438603932041309633805816057944780894566720275756059447495423413754430823733144238209688078270751814008062787692886793701672892947877807009526103222792596944190823334066640858380710581802746777150892531869995957817048416128237583370638505930849114030236270501024385084183918961992556385495629491183843221448953003597299005782351260904772971787914064450899975349480536426775603373948789746830383518960824139250271422915046108104253173365505660651617830026010892618850324714178614807066662248950481041364510206537366372987910125949707689484876784408486291029918183987711790076910026094504967217840028420831207393834469334720312694548117371070772324215329068156820097313583137089401346862352402677542716850160571312061538589238994078063782200561312439582891443516517200107597398456168548066344676012160707259982670627779945997088954795717899842516889687844294088387056994847356914753383592993330020972543661394878434714137416966671625769546220056216695747648898389307721910135885945152916616820228516273323424358977159048795124004191232585437453174694647294221816042036)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [4197832094177282607,309521907597321788165474885,3168001092075796836018831978025465296839937337227590511801685685193350,29856974733472189069180194777516679,1279545450722970522794575584202046189521645,204716121522546432317279392719275903728,225986365603534355321372511958849997555,8251945478917522665645625362517447894324890359,236611995357477056886263443175060720465,1938403226779879984111465297202994679827283,8251967260312400202859753954830678987793419102,748566919278406680660199531998468343432073836646712452589110244983403185369664390,154870071730134526719767997043048893324,227305210901653616742779790,222460799715027451334511505,83085918415786321121067889502779394966,115883903523215167295856349925428368124770096290547721942540376553955163847685219463351221,309521317193286483294440407,28558900489821163023976310447590360,509318679672080383864027905251577298080919231954269365446872710076241936868503021623632350204,46606500138887309129524503372263732201272245423981024056986623]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 26596230017537144591667398204082232546671565441665726890683911132048354928557155485651264883400680324216978876970965373281714338807043997020508228653144687128861095168103042902524391758940796232343188692883707133433926946496571260230448838113206801992122533910402134822125649816055507065757062850211972145593191220643766031995472896247549972623093218388480515839501659861304461744697758323350021709112212359274964907746009669491058320437958128998565839386264333110526867371809699466867263600255304634262213502865200829917441373584315125383535901114811699811897264377657888409812939125207245224591801202040297394621663841975718287831041546803637205193763916942596035537225991253960132881660461804148806214419757079730559630411891651724444259455444535870156189272751375664397663105449355416361171508216768384709670013227920981020824662539524479780538563043567100171075302758215854604505504045668567411585552417693115737102460692443255907469738882639586948091244399002131787756325043161093616747190040363213052717642296228074908419429142176684656076630684807356489034901986779139657329517468333570176734419908602608626588952538436889102192428839561554227461179516589377699022726470805873583707718419188098525204857707447192786935708863840256565269368443769934861942260198164612887883754750239365612596587609412458854812854807738281741962735003572538451091122251509785017132209628602073859544355658050798049958975140915057035148698807504832621791315410287526579766104623727408341637189114816244599070341043181594487974333857333573941168508226153363608085398565596335725065517670271415524003502511406378054025880516401503206077392558765198631852654469022677812367821289446557995587279654693498424337884291444742340319195935056514622325435528941152070895975421864632090607184921618295552629666912447196438504116493869911533503693202991259228822138151195479388724396575624160308987218143811234728196033735505009814846180321630817115716220857319015953445421416047681974128559505515476800040308827242034210529232740504429203503069246808651923160195789506068741566377905933771029573308610051232696308774603176816778661182415859264166189463616552576052648548383759984820523692525100153820308124517087865890002922336249903827916193024401707348600380994524854908623251503755120075783412415848898408932043531143643679140542995561661354595565833509624273900422713341370273151489994099526359725651657927182242773490810954386074647075632369261005626616829425090770096769105766651267550220279653604942510493199699694735644748009687056229226779089049971282863263358659365664534315077757495513600406985481878784541365515088361587435903959713288892314807272287164752789558117023078669658370729688749697470286976699062260231121952675329557586233828824751339577971687474948410425081557490730986086613646277588479717026730130785460493825548482)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1007320886820101421965167302425823148821522,6277832133988982715199031736616527247079344074900238027798,6277850113384979818692331980632228194852077585091017886757,91717435091947194907922924723065134522287717403709,34643504541972847946087474830396506,889374622919469006959145583010634741253050656358907380045623458448900860118453421,166172891338591739148200365719557688508,85080896432399607344208680686349733116,2832589371556780384488814103902,309521907597427358463642975,413474916154993170077896090,3644784427818549212905823817115,748565109806089061338465434923902993637819050176310822627541448367058456607346077,106350248156693229353967225722731285922,1862147413749195516107245573085619169283492,63167640322968270114005886001185210987387439018308654180996454408492924255921518214794690,9714285710607543141259818439501889060136005510870186720611797349150605871968239635935,36963498583723183121759468381207769111455488236660886432435692,10142423081118832566475847034228205,20771663611641675229852597520715246,3496093804527903871868522483186,68902765574813969740660211755667698673283147908511424668454399]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 150217261282713087624622288532958562655052624030609541796490323512019145682225736445775466091495802465036339293221956140112967885052801514740302895875085072788079534779171166052807271839780515613550716708982809990396248062705919005236705268904379620602443046348147874177312419232199701290405614162647745293443492433973631372106508248881358685444048568182825848452875934260308682844970829711964176942845214664135439178694105145503124886709104693867058956085593331653807905129803935765325388707161720840158749663702286698246172994156854083315547539609890842232924101742728479860376705407873222095622156015651963342539911116178478438420470064143694202769884260483946076238325721342254645806690265047411817506169271652089752461542227622880104540168647942303488002513474320137176628997706474418241675866705292211822882297876021740582442602112201976905172853032945815956240640135149723749314896562149145388052526830648471563346657624411461136085492216577605440598372010523616983094093687378463376462983891270530183747630477998186451413122854170710062588339760239622395640622403191988427254346257225107726338514834165366661571920761945906223845859714409284947876392135522315843738363316767329371969562999409411576883392738097015769618932377484696525772832460497445135491002418327365407092007748777047212525921341271560260342294135028947256501178164186359245201467960012012318336086396599629417276340305591324995118613644991420209837761472930943207645640980701535321171883897901219426058242233119620418102087614205084150524146627272136739645295295583494325458235276884090977976873480475726854569553040998122465407157380409442554010484561605296315746005593248640494632660504038408706719842901598535337162213104026454744917110569928181415867630879048528913364241622063683991260087542372601559788943917726680008553411711965516094994952668608925026843437430722122286185335606924901219629847708004471723947318994241482901710126648270971664544717687739116238264680299490149017055925953232182673371764202243308119992092090824626175285144309897485755139910887863514155838105881496211562864023924615722810273197095376943662139684879334945915540604257156709671641621643280722217090655852909338658289918366796515140408986669338291178874911507655113119307952244013022069667285698135596564863407616687058161967671018089826057667461951843406505979542154305873115995890940153458996162953666581922090675025908189455394497810967030371528509877631199253885743735863748792708191007409741110809922003780468177768177582912285689620208787135370820402293154482535020507414737878968080331689718141557441283620563742136447415849892951688988341703549454464948189551120601350993147304279369316951809493179466764624764339302944150435779962160943717512001539178051859088129815651580388408347697382608540060007745714088935716427210968016743667637722317416046165065251395810961155700717189781307516)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [91377576880626106120418143911608939937174126787848222589213268128024483745445,3050424500902124420003460173494,941249479229097447101519596731189872375699850837441220543901551304728208549760924,7710878772724915216524936031355392952982037237880573627348859438050882182829138137031,697738128421795773665060330140338492932569301758182966822601379785,766328160159933071083741560898122299812813824335007695,696978715322273232442685178436080498790353,7710886183418626404761443139898433509008139847159592228344957963336258689269435092983,28272680752316308325823117954666026200268508265926619870381507025249914879]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 673264425082547317094382061230713358079988155562934894423727361046724470223895750996802124438818797483640594225279149256750048000067624301013330465850408398601023066443321343631375941253885539539309259002895137141374418586975358607763240602459476703870379356610612079462999989115295939306539798598488693011187875065444446926884705194439351245157782377155645504012136911326191622564129545331743934057531520988872579457211415375195254998039871103084382429151375955531035377999095517064699749015707899491788419139938748413645815737000599591944469819691697183268047872996940052926843861445690348182774809612028118759580871677815456258942544148205425221504986920005821339380222531425802404800503985005304590853783004546499768322214501477204872796437377547453029427014752890737415815786770111202262975682475854687794010606455160334618257266078550220323358376906215837713805691142555785736389583024154884350411166486796534311109536585298002684478008392788910445282420101871749470867070337883935276347425076373533463245534896250091803166243353440894072626512015582169404477964695697872320371358693575477087815298667493421874584819976044355629617364508521277406664071108266246980095926281043283587503155866580749631589051413657028456200263575453503450706164290951907697265399934295495794799477189114671288073159731528354686675053562219784854520557965283955372264728486590039915804804557403552784285290830487383212027673630861541440638873752860877796098619001494108793397373451211599760262419167927566511956915800494113227630543818275289188147851841258222553614942740938030044603471959590920821298984459542017793940951590098307460400170855680827199966473316029921108547064390922708631221681981212041454741532744290273349483890571362109779699126860991762991816192381559332800624159810981733625680730126787491071837986976871667666384649838424578703483292416695265859377896743093263972143893434578220865782751092819217740227426543385720249261495759174563291914946292797420898557433012868699682983005978120970852746961852836670759706523831194254920237193021487953441095718832839500698905754614609754276484819829844691293615043380846517383257777657878449337915219675932328837363057217849390941756054552900684945227944845528055965818691574046301671240624419433196476610119737478511845918724975757711044635488472223156571077944976214853847282280971825452440828871020996886502748216011440946586678848081226119282184110309252895438332881865973595983223356854879440706272625613846253092919320917696866544598722311736632718287715467732055522883795384070805592200383743619065694295065093069363591173717566587928368592957303829951225563822002244834651257080279663392167305572944535368621271707439344953577140826801862468687880583975368861779159125489726220168700441550516498618835161968561104054166951713445792)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [27747594198527414205361766840193035,79292128867887865149875098062666531811225795874918,9679214949693342913803112556856152690820436072,93545918293216596827508197420268712624887538700433,680631866995914133150873128832839021383838,83084944671924604485621699283029643424,265987294922151439010517219,30830520495764186554722439661015269,28964152526570973050110250131804390,2179035620733156281831045222679,3763491271455481086040643916087,2178967913803419855137935217100,114898618029506745526125832728822261333739897620898489665562840563448513974750,4697645166536788815710733430131623131547149291970157971899229770914081883413106923057346665753229865242481151]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 41678157678971689239692750654502281638314828440068205579606993512750657084628483301825715251171888501309369185664062456107615285707376907739273793464400951078502786560750905310914163684681785333115848957026985315674430616109757727274965845640340498741595288371037367413099105382439233082993609234025330643929960675859173222420247888701324621937664030197458910086094495414798870501911658460308614663831623037095730647709206135939224224614443388645220008945553314349519257196682098370606361305431294046197543731032487488082500010685807617081478543308901375577540645283541926161706611021201843396728940965939925255994835990044938265890075375999656068665156816218289541313701970144801569775967098368160633045638664882480672731587096316243457291661521293575926131593034558500109748328051043254797809621610890766644518788735310310827087054483526331385896060526636458352826847886573673518147017195626212517722969929786916338581758837844396766851904485691196068484651385976895016832557500085400911534309047796398463947392448475059689758416384391351218120659095678808539771839628976356480976416609162556024034449027684823762479451770908456127150180243789415972530631222639383197914887575768808255335069149258920873772722227390699651427575526955685663834744397814555197761922077049079095423916675008281560679672160667598239714419906959027687381580410286929777473037800182885322191649317976279184338552632459767097067367049731604526350589556805063184569787494528275802196735213229775687536594309496019809191172765494173335419665260700858127350599243402133454703618512178756651397279578580917377683074785631655935065804257487540751876088710143401384796829916836651614663173335632258024918165903011873852031987591183222758536106558668792839698877944914475692314415595930271628460637347452839082280718653277887047718297880473981501118529266574372882132539656520137237843763118176400216931387916777279833535430393612809253282340322194146440053181712488124299784970041824416857218563802308140430300610089852761243607532495444644848317304139068122669839261494236186932898673162203495584455855295907332287722536350442046695650417279633215363137810072228343825158350130011275182317240297872646602011080365218536447443336043503323383367740899636066908980749578090414986326811461790400583862859567089555897754307719888922540424686702333485790288851097411407850529329916192752469256769671132917834059557122098961278692687472701365707986992700986981618862857204335030988275263956331675210817577341309949545805821208098833100775894207248630543800163648248886360087377365058016167402286021515844172990665337624138271591254182613845638899622715250756596754344024451146965964293974448693296423946865517627044726633146137320358839003836802635280539544017245850672040837365751051662374927866827329964831633725259133545387108417715485359932)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1393962748367875472442148667154574142263822,14936031058554062850741966722986206572454313619242853323137527473956043614590436528675,112184740938007147195885887767681138493428882355297538945888053438263049998974,7553036052384052405337149813215043434320528370988997300866,309521317301526822622417562,1756504490337168717429632371992050211410819191283124193171458251077468569993368310,1408201885911321601595530849085916984588183077408877376540769838381665876036440909,631621901319691976196587732371290186371922,1771325877759545190443849458073162263616037749320326185368508821830481450587280269,1393301795280201686283643947188431749402242532249589821605831374654190056370230182,1393362405975001797925778830038397324897362445936571378005588102381151759016023038,32173914223988731532287]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 584527723982175614522219260885388435967653903790234426199104511851581602794791763170884747852598305434123830489087622189872753236814310747033730588493747889376686124295991956962428571074428635503699191959281335288397601034134173620329103801251267430652797526585666488803159816133096586193051986188901622326124406483615180989562911687122529243366203834328202921581186353370966917703996997251421142996113305999846965673176807347937416174771499765123373723584408101928807167411261654784474722880391464905236152049707075375463481225551905602320413182479316149702518113270324453527516824214723292106597804237606996999404684836956335470983608046603380479682886900143972368233080965284299932580237233859523175226314619265634325840723863088531636204582923298986288962538713709099339728804434200950040186342695124606126104039688585967746772599479552211722756000580535031327148076791276078450010038150542104122577069465073294906684398491674534334934609206985491083440792034028254963488641770761041049632507908260745966549723521980772943923646271879812026038979302738057406151565194584040458148114259193281831658720740992417488413850583419057415197978126506678043451753524036620101084875293949831937900993862113695057440075559626027127211890546753195497516412586253955242750787429823658048992851171654791303446617568969359216119598993334256589792881380415727174440119149943029749294024454699915797858516312950808026517654665034507097969303945830481813776602820736694317410336675329005309352787349270764236510530766302796045348298938394101052115951386020640236600653557568272658089925541772723978065445252669031287286492506855068617176516267745039322255329001565698457491638894014998933708367617184608506571207563132783758132682078672418202742800847879041685325385607437240272345448955691622520327461113768033568516502763773672953123577253408393598879923248960242580915628599660163658524809120068203025672069363517097735241956119182405984602831558951408376896322943221718055768303035190968546636953442977153862567236050440373734433256930010392151302004628381415405236303531008575910004170144878290718950693171026898519544254444330031586828868418997897505008918887311184578804828759235000367706652001014943338904275633001361084066801079430879709064397498797507634036269343358672417880653587462180841744973562646822145879224545641255433942420899185760669891794712496514110068948844595720560674972755814882267835764750982276166457290762603880990431263648607701811592225956244478915770512491548133356005927218267989935161848115908252260299758951427053525582850267362989407245095080352410917132975443882440674495682798079403317160499033063286943212380573182391658719345531302372783136055175987097345080394837665226987120764212385659953214197293240528024172709918132299486781995839308120)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [17850590534816694935412564659426307,680631866995914133150873128832839021548591,658863764641812804226588524073280242242608,5174360963117194666684139023187884317865038990,11154489357082879301496040514727760573584710458242532663518930597205660972,1307417024586530142936145745200,19482031696802539787569,2139382847946568092348486047028,2416724948111604731999782229302,46773628212517074228457896424602584938600830129463,2535586541190810320817108833592,1285044473919315515213890987942162798761277,1257898213499503969488221263186,2535569614457565370476894115171,10304702164989264683620815498302827,362052786923381829428041578292691741006473500858738280998724687213,7589447145573384773119455445092841908534242989096282731803801321576093723139403568624,10304702164990297863480110254675441,2060145019929353439854069306867,170815939772488368565089270166217250302,281706577564454725437642239]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 51897902284104414553417969873123431552710715688084961730801734427955488132084889697127152155075594461474416768672113802087053514352854497196883554820725123671639924758679705104643372530879407515477686583157976089380309687083169035018513654781374373638630607455151476919151825740230866180695040879465586606393653970765957751441791383178393130394682821360692897247722979190322420268885590793050973156071213991444364178688823438450622690659366724416087196995790755357298301220249936464522739422500863285220209773165661378501012812094733372000407529997546027694526826776521864601572869600514711606958247125581669007051277315622732802584392859469847634183524655732270072780595635756333521612132998443362334386134989107271445847792730488844072739874001747362833257811369649180112562878381394898509520418387235319787362961566115381319796136419538686894784775299583065237238866071633358577985438943278889734198243979787346657652686802356808831694598402167698414235044797518440631665805135979150332697190739331089520373269123364602121732527289787052167307929441374902539178338517902085645027474283552747035553181183225417858330443110191105559984763787819118651439660253121271504390629202455934027395150592325597600871732344344068625280198542482021570270438881298304618258779640415924872003093012059191371581418700420867357013454616133380910412574842550846032858018494138436399952718861977386200854791327574754438716120628840651286570291621682325935726757316217876759399941674930760697908165321773155246746449209645060238545810655391143729481371814615820668581796425595877335993962928029845628325028290835945343565396535715305287845853433284349789228685967045789857469816659417975311684658099171572604933854474623771517735614252200702547286112425733969024756742616221615694394150002806608299058584634680628319531567794845786884028705845609416318522839330589958746495491003565985465267187991150379281592650903436078835436444883170528514101869400981371650388540097184095266119320916799805492332403981652004376160581672289473842342721869281999650541082399760905126431333351887216484047417940337382566112407301896137857641251616700409212626812309752349588452704934428800773736618623023819339514195712907799189922821930207385834956524969357736932567909874845446552733942316114949870353581047510982073526658513788266121645288316748382379558893496337972850900959810246207385496774950010725714385323335138884117502560135885544831430918192091520575652457861992571694809007006547837632668345028225271990650571712156687512147448050010991417049272945792222182697673100684799587816458257830012597181297220656468484049088417236506945425993681010107625990787709786085516112097181538225013024913670278114750795964736545698458613292056161069465490045268984003453463299282133398833116593401429800992079305892214979794356470594743602069517717955022267625595920783263777059754013786304871607863113543858289102905232746906504053565)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1393934830117289168279579051821067371828738,222456519205638648858433146,113089366635173679972632536088061780387922113534878792407072558097446010509050,1938453072505124126963317885601132298524411,1938453072505124126963317885601134714443516,124961793134527297363079825343017146163,15700405264262248925558997399857179481373955935,3367337155829680722554127013786,253228075402195085529418194936757114787,189491567178317628305790786609451802455904645037335784235534971990463634572587098095900631,30911630298118483628291263470295006,189493267013598325818727841138620273034947957143319954857616067326322156113836652653336561,189487742511863590555735765695123044297344461796331840571691274306072361802583220036982778,114296566677054268720533574726141915411466348649840442777153019335046982903015603009265321004817864703]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 9042451881810027411942991933060527291248229924386639511472344790581986049346568205360878041951798322811119118950999765077164104136924930558224446659038738680394946611016612284911833091943267167328203169397136023706654201706172342318875234066112864163272215987486283863677312460235000061137366839795146562207697679454745475530607033454113360218598625791333074086302524475125862758008470055789197241539088760225324831342079191150257708659354082308372590932677714650216422996838242362093635773091504715662532499573225440795712118420589103158654039005866784009742620322223916365358866725121166639801339104429812771927602547530535466833348663465858474360791389416570789236012141071177508903730574540094579134556644903401195498056749549731901304748149469401161260475515506568329319078700205180028327447384834929228801636851467445751872966387457283630660962953890168291173811112686692016861044388215029040310933806620728835666817922894523066067265324204748579712752116509556000137468037013030850305541769573408457923973912028375587561280358879854540778540124820274745873534684972405996307620198132263207415947042831598488479262860291025226488784444619781363053152949681426215401504413735251765617810906060579167899279162696648691660382933132286859860611032337886516364544772626919291845932037758259998104385390313772213119953636971419836824656513380850115542482644206168265569919861315355235084807025141500454696232128489706449830449299417583141731379018019755167925735583273529815182614115317583485052402326315966137372811091158586905343589784360801460774820115986493338176743501015264546599129428569622015930899659422476327367464621141435128761642386975039863078523737504637679121662346248144198641470857236878644045992932072622501291694114938068499960503411072404850331148252621772810433633462354346522399445844472667589777772334619742524203744441597157527502654115074768564454722052522856576580550162967183841694874203231209095836274237008043986907404877832573535863674439284772252686542453452683760959426207747982065742488977466098849127051046677328619847805142775346883838950418984189906853557816559956057271416574304066498643366058795319156079036767479155840470346851002703349449583849055596600495224861675625065156079009438841138044413162501583709764665005277268765193783718415309672986766253722892125942155484609557224950575663291868271221107238779739835861095527958486308580898254386166076793384200117042214142041364308398264494891300386498261732714600403628955167819817714775631721403066026778848690986901563918588571914041589162639942891344700516711081624154081485127976675967837836644409767677651169724461435169807838543673637934701519548227146862806491075739363878492243134301178162840186191714422479210681322018717938870269225893300191928148959099095512236246194212529420096438136269875204844470872061853091061)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [34388009956585592346886,30830520495764186554687263879354631,13804854325582724606034245127937196383487860609191632794488075660000647434,680645826161727565198400144518654738716948,571738715348848478348411919590113496237515107640072523,655987756827179044346255169292654398003164979390733751028737782852228244010931538631374035293,116710520058419297534451160511498494479135340197743917394507978031232723343812,7589447145573605723367304199286256367468477765189017085936024026509573606402299156959,2816176701826818253624388001899924682032408192228546094495303110211446258461202923,196317581409074181888156212704971431128258454655371805171635067036672999971318,69998164665104826081030183516811890116313781256258943453764699328971828360901637242053223229537016314,1267796893830737765706001865211,2292417848774359043209575865181729194662399]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 4006893007873450401129396457173423082360460406589355040815373396354172179662715580706481001519125764203235268158374467200812829930927273560468866169442050672269819662212611022439149975281545636981313772530307856579680348002967631785370920492438411812962566869933101173377866778202878213805991540127403101327671083461514343310619092578010970554322233043739879271556437766102329302712614539779644237826472318619929764313645720050487273863571661097525876912900088042350182044675125793419164901869587249724033925188161357531279071415316616978637536893331235386853040255034363101533204981455707003423512109586744533651258909518200297058123312748472822873211022313984700528877818765928460822833739722297201943728964687219797162306799498090546442214569575253403682237000242146670066543280567220541967207233247995608817612119399442896530231246233583022277289407589467358298738401902429597288387456622289313247637718918968128399562131492601194892709805677499545626367447938996271333495135044184228342830710395608396256264107966890069289580220743176249052897768944106627235026043170990313395472731686074641554958628778420152739686798975830092654902242429383485877790862479499430635959577443944754426323687284923081805696931341852983904389803505271160091171668709388642205552339154713916877223647004651687785865390909404533713616165974120098080048548040109484007066859172064576148946332255792571515533804036110515623182101638508133346851297371871867142829458794056210068529684718133191531815159897577000267432987363914257449522125200545651619135747730074506775494395787850820059838851861645073408866414233913841772938153600101884242776814674759683693797148552400427266977518219883594317016685625368327487892852534366587367353847572479918275288907795022409693873100427621708264410884441441285111515370417164617447891483039030843609093455909427096036256023601858313199010173931149715165610058820370018271466746930510267242779060199668300875620005442835099910070653648092176731969033042800472022294609483792908243109846260464930837426956684666154804761824566398295112363793110816387416308567148877844346513737107752587288529486736831965614322253510485181355734313679221080845929573020944623038671676708582113976176232068395750590970390987073559818554550248387301135648948633922698265435121678276573991560894764930101499179279546203451516563171127692910918263829068025936325824534636663878605758868406832716050348513192578578445205002892758767048378659509435037592293118767008064138197527311416381208359205625570123255155784897412013298183709990828196585968539783129781912940696342288838844787502359944786522095794629869000588528326921863229454873754219556564145100903264089948407990149958800016653720238696380607467229754939855375734170398579861460916779686073066424229493407139765581663548692695901103341696609658657659881)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [265995558306801545015482890,696981374021534855929305049270319038749199,69792323650985803661440166505418759598483134110271,295005647204031174551427653,295005056259517751550958150,5174360963117194696409209141979780315047680688,277818063226809448945831058095985023772,261145687928841642823146317,3763491271455481050865130691416,680645826161658229675129880873460645157729,1685162881540859937260039688468896042906232984520462951562017394285531,309521021829358086281649116,309519841453951931620285405,2535528505667036179848013306846,4512044055195634851394043020302097326135695214932287839226,565751673713116481595889979406613258664358560366484479]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 40634064479159523723466903522033389788104058655886636303270368986077297451598430304058968425815184163069763048054609705476484976420025071082209663640187599502753061399619904031233086557221123575740185836280488219330496713898024422508804686128565944566344928442714968726551327426657186582837015390726524216435381991137260075420075924805752915132116269345650918203650822843575329869725736164438874719257986447911820415792553444245069919767834984297872215089856045127103631501047530129218986172319269126179321407935239126892924196472042219692765589444991109668976565579651207843263083074602235211589214028936502396303121326405782898596934949250962137827125624845042228846129082049147364649543718727872143599177269450008981613977042709427451530369250060977767351597006812596936498133197888685157952982611983584013147604458950525032647167404387291788779001337780402701260019019717809007161595414354751102129067019791159156390646007225384307672102706548582296547288000595861760620129031893833361000862826703327296037083625525560213340369104814976678811760973245157945027140487569831537814259898485157460835210338564995046061278554183320531616911509381705305961171817793696064374974318623413719330502522965428973785662451024476236324791127406180311530553912506244117865971088078536854341023695962717595891768212593146617338412749517618818382701355122515762618372434864717431233087953570328898074167479329569227853892132165637373488858062433658247138688827822799037739978105018320045036113523485366125155558249392061322871957127200808177719135863460039930864831945951086645855059076266493828397675527270176565677599136900700966901684636719768606695654012343977407220084992145397871372454222278628715559958827947834479851010599951217181090711600273993091511764392507546941252607846362719562852528389982091444727707866616777665857120796193194840529796522597082292855013072097927555998103858345653412758186223511264107779332164986400747823316804173725983201010743027305144519086990841149023617530547136287981081772218645717587694503938645508179556491434523456942026840465549126370053817824610181332576838842590517046092873407832708762790803283636766723294784358117041010053577797069125555387764124274187439592295595602828214201572989065814216432447355379620578755901835109316966953963605448541351244543447277187346655895882127853064665804700540696018502367928409696361843114681141648943892997553201968190220272003424512152162073652285847494634859243476607524169975514469361944827195466182872194869518324107862051089502854469071341968900634362554878901630106704807090149689978913678301274826057321342072051086696336325496458434264332637167652106122228586226288496363539824654166128035888244413537531439849935652445213009079253079021514356974299007077903797988293793477054697530336793945712971694121324081622487402278594603109647420092032745737496196433731696183787631347504032423493501)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [84215494865367667949183386561134353321444991435669962666301858247918577348814773527747029135763069961,571738714947331618935316737749576668665710993759624213,69999366141505301335393416154187195925387401415143945323175149945901417335248838502788834464349969540,691494980519578966802372150090267045026953,5174322840856977451371709639765039052998990988,69998164807696349535137776644630393459378369000747113819480963765124454089817797082215021929266568346,139583219716643022757180117654748524502697732758733,1608286999819268523461603746730031694353193465446921463346193370831012110876695798,1630466610453744371776628848106734184773338123528862747724033480433319514732649739,6277850114117916709369285306512331933640334888129493654822,1546350085606965687228981647318056264424762,207358484729416583878367584909435688983609595635136916652231777597,1608287000371677842191458377217746177142530791562367658281968323993157564916456834,896387344773470533794585789403346091033589131269430790496519792711907466206658583495551638923,495042923472416074684903319268619620942649250440451186676433740138784485950821192313737803871739392974230,412147759204782815210966592230082541060088060786517392297677071790363456512458205645337759825991311711668,13175087084426381661159059113176431512935784629669693563617764504464571595751776476608,6277832110603618435079717181105778250011281407727530466753,13175087102519447771168923494145956472706274478266696041680344397754417667731552886227,696982703006072403377599915781830193733077,24795396738501280456150,170156112542091316681658199807118728676,59335317394008864161248333008565600414249073092207792764632368556589410897380156159901161688016248319]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 63588015399964406438944738584896398196772121265634672596963875844934463393370656311018410432620688006300630935270329627796460044274492576936840899543855433308028027770355851023999099820247786589617230075831538833255120361839174597413811427606720943725728561031301806101285620156257781242110671168109436462320545381075029827964591147382406942010975638134513964160521029871307558705701313220153413064833958146113627682838063945778623235157639607865804885884656854982932572368008970182574256454778340799241390377468574884606903563025439427719968870113464508966095001804154838260687139848566708968383098704862568707608055191897772555350902492484774820165199629009377491755784516033049093031990678256566516664393961897725259407811842726155884668441250154394662778415003413401216835383727346092303046731160951488468442800337176082986007091009743476601899870010299834880324259912099614733112824685556645871640814093712019242728306254696367136031697601265418203048899512275563917803953499157213986678636251763032644499252883507379180278737907973571568442092352834321926455363871886177479179348234621933249606775887093419661646931030032869147884686805634026539846813320122340400773991785537026985015756512028965560925092159668670393790951797596647208159129784690612989786239567701146679482955107812004631877055617285898132727951056957328411172334780241567556563843267298523560461790841317581871982533033547823356746300373642449812457529000800218967995072496574797164629068170355444252096864754617604115164621969827842492052748040898039601336248950209409164203521815658940678631608686816259522377758202476819039702867751947097384230727813543824664038102849809687142930590142400856934551584728933271241721712598570908893544611993876590790160662347767047341222192964345408216416072775427104904077474688632287335163756770221031967899072200280183892165525668692973297954940790659963268711463277564283519771555657335029219485611606992843881966158843301262765200811406101511606743908329046842401958041170642024372463365509916435501458527612350189720320442070752247641957417285379891784311863580691780879979136956796380692655321756513974429451761596300297300683448544218245344709656622514719180695090344346044063505564086132311655732951898072833623791943512435037311907944691454568335600155042221817703474349871546459406895746488480892033168346306755139257659408361149460251906229439566871800246486674074224435925762400462875811648959325199668752863320649326847006467618234552301784604760329312617450682079556284423480737284388560886832984284371607679805451610636165163027634846719976383070975332532342864618953814207650915247744419259919325811805573841705965966075767965035641257361909645675836442722768275864289063057637663365540939756688869650923837582712505753464621926124830706948209967029237226152662268037735316012344800278169007518703914817953535559780781)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1862084285050087471287615643142,34536232504480978460248,691516250439418738324179123966917217148510,32468539656637070859882,658539489663877395575044701153540193057489586592702074,15254035992299359008612283017780859,10199841773258307518038918405695745852833801831315606502348596078630684149521313848963,287123064924724095604334960205500669630,236621812202202102685812492783981354692,23964494559045044028631143059484127227691809310071257501330883915204943843,70000367858080420266835995978972151746016359244352876541962318089589159594341578194760526909518536689,13113948882118230537715715992589874868112217664682886652625919000214442292007657431035,61151628056168058066370415832175632383]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 268979350621229376397683755125715378618645701968237638786835728732660257059485632636468832673210815232349627731785577282336648398867007340506906586393919237370446346837809272113864048169065848156191283061023127443641307821963711092177291261473618708705614551523792399214039614872629194230054328344880885127957155877637186443304819789868604915732180001339752606743627755345085789358426329039073926258245244230438130528401173546222589343127552488121940720711899455315455898939741564776648127520438494426490014444787627425045232633322107828889819340808090440253090272403493947941746156804208293574431146123098503965104715769675353692885445512532336785340000731515640763494996378369950476432101148952334712688330406741200226914112610835491833579597857395116248311931708759400628989958341622740562963263618498675504112619922413205546933053911393611344113393815239699912564584514216606089043784259299829388889357554455604916686670362303556175983164081718366114795793471344867118450872453673185055791782942148792490823238209347780119810815208026833169971157815582347975533345169712808009486866622365150238449100879914934713616980157342057674405450675972937397499111085169280262505877340507855821174251872824253997771566033073880592636628459727061798716931767774765119633872198142270784805636949059822904571868097088983216704462762071184482882647091238117171482740046120706541393288669871242109614033544060674095285429281203504721708079607610381301174269780007422553888217705269383969982465726035980496027047538367583396887272508713539448911960384802656503120530124809852572499017984013645007420104942080312925127420775450079896824133263306902579478400416004556050202104379691851406970206567630115655955910118874693371360136269367741354736970652253905968204037144241673562259318299200897974748558169594258725966161770556655879554994691034598931751398738524527454380673094830449157487948473557574105248205973478152391994916048294767048862897521611017380837669597726790116755538496711078607255987923920899928178541849004611228852955114927846456882844669282327811178037070217156307613308014656665735604152381475830297474747147521726260569608574752928364763554758908740215011332586610290579697942090722552576279077296201711176987918817651902440657363189578847144139759074857644990044584684490127454510880416364569934166363211037714477150873351529541854361914537663316253651707877673858400780399512722793201071986319743515624348694078580685398506277157973548064033481444858961088238463867216193301855903357278555592698848159450267704450270545903670268571365457034840414493012062197251019869330556153603125154379679250928759651290100285724717685820595411992706084867991139043025433652649378472723056535701487206878598942874892432092553060089827793223042387463127049158043760479670330880985808808887271683528620)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1862084279737208899713297309787,658865095573719212306296994030896693796957,13915551878117983154126138524008778168922994646591174677014248645353169120,22798686255236406621918637526409452,20771505123888708074341511910154502,20771534851374907582130056791613761,3109858921414632362678894289341,2060145019929677868381021692358,13363142559388128523638420752751466754530989634972728202531626699353907686,79579246564308554296551059128599593440733845417688731317736587474016911939197490432205311]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 928548058934185870510331927472102077304654321862087232201445130727407410808088936375676314838134523292777762765598065537707247540255347185584964105903004718974947525256249656109486993079197544737928172449255592865384053510563607146928094219135085813802474800521878746789255606850174160034575584418914636910263366998136433309775078787781985876439926274351551975203034385119534422409465849907023681580977415764540150090058800905105525617457283461994222526086235412891118579915421972931257199546231704450858982777633963389468994577299205231707109759801963064248897914429996178707498356992429517965647192198748527350445557920663242703966764520888813612712387074758833704576902078130288381204692119625904189062869844537015926350530708253143034475622546314136027520823082839685795711539358438234588044755250158781874183780726462401317745804716593945652894023532533999872997091516231588984438112059661330008677973455960153841910755267880840843109961678251020752850711776804460966642916698734808341517562934882593364277746932116459016490125951508321405575866710590657783404793754920792990524211850875877816114844463767235057942096575091605213227262064319710065393262695974550636037366606094806649487090630602923866317250363586707259071337785167734843135078216216685753743787015355460002770723568940412257446875291935967686672669410254443886442739732394407168555963630217962032368590868283121029665360802406110136944216107756522439241146873133802452220802469129523514423195444569555248180633457987977880619422256376064403990545051610261792851635911841353255513119504762410129545532730811211685823089269953768622432589848465120587898247208153598075805633456840611369062196782506045658822047447425788217676909919983170217490858040828202181343297821510432169619814334096616544920069860553346067430337127921409145775702259934608781110812398663639189433678074082046754527478126954212266685312256161549383504027012826201342828382885717021227677966436559979275055864046256194576622309573191708308686160336273597547938997795147155091045659004798374973426915154978318507358954577227163809989263198147591841814328042291301084827317545962645583392643376525832377024292282550687573254081579879100698660683457487404203521362922793663883774770740195488699160162442448686529566693220399508803239142229981790266065080827527024527184530407634193518514216694546317462142247798038114140834607153523553169969162736429411190962477978221677742413568098277934177729764551871409502722578107364758220923870561297031818660704991762333033052417540156218339993969387057500947747186667082887741178419147255309208909599676691182291304524871531205592503105105295566758125542127479931004724830716656268769071639636762284190189617645607457486800964017081307506737655592482423684219077374975691605770725299037946950280746918382561331240839112015505369070065170546035722815704)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [1631242988206558657670705658294856781558958695675381806599810173788779,309521022099644417903714925,2060182498991701489093278458487,94768063134,23853797006509785480539249663412578110028838288343216663034563256702362442,46773717312050034802692597759863117974975927870343,28883300220580402643788181124834185,1361632001597031164733403383145478585642664850859388997107634539750354,23964224948058434501138205757209010517268056031897942847917163644283151337,59333181358074132200898537521317715227554893050389463552066528950407886919836229270981453628653593599]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 263838057606820191051331029050559633330278253711248252683292366341574790018163947843285190819730055632704677886145572638791495909699790002518576968432001434512190393741713640564393662122012313606326688459609831899296009030505554098492882254021128303124747286816391290952237186129590026122168380582631341496600188466994227318180135899053286841358316603050653455965336980720707225643043847481981038551190390527915413383603154113690864812193636458748969902696453433060584047777045985787159099684866965569117563988357485478662538231994213344098609168112929079765781626334270871752778765829557243976867112788639145075663764002259360692584267458159405211970284875093634937529685756205044420043753200371356655789800733323774371020908036436080495833147665814953545349533857940399631944575113789976711575480595215690836323856276874607534085241989078870709660251956076195052706305434437804206042462279059355274137234034149590224918907994297765432277009878112608286001487852334584459477861535213713383476824257759141737167107300055768210000046885677062983543672211473784113958450892921753724082105996434488346718433517740241009363230332482305733173251805524288034266410359678732286393285495585834102837399325383700276525163197086619842060514018428137643143782082052626639328936020207607574647673633067253115030587648083721862295907682052298731415041513347178030238094254978391349376128735511481880797765551995105337452396962856289709059516266062962689482705160400093738436797800328396754514652575024023959581196375207815302023380199779024250795058954157691386894238151412907813464820310504682505412092685482835394344989449842951767751217193679588201234773537403539236480962210861726404221779948244786723330633753279465936652585863883696100674191410253865432545226187320628202806061484018991591412599309411555345409090879057489482187244938103877161536156281946597143553661169281722780694685298495802486152810576588319049137900241008690163125949189483257621442494991730380981401923959116961594620372565128560592207949820933127487479223214740628595964505906032340891794010081417661272690670547568260750535817455400684001019913991499648529850450332811582321433509564895924838001770037840315611839362298773136349923072067515155922344386929554472293071431031786668750015395555328932772578842446642823414821905093217953648294686841565855027552848419507642347440996796535054475527466126456051425602830166479897679343764935475537563129973691283302940487255536604035939235192776992059919818022814807321598457947329100753690095051141762592496637720144662733499527486475590204939220945843346547273325500722263080277192225309438511542339066544667930183470771870364766795648493082213878572809801636041856325796806925095404484719360115286644478332731220043689137550564889295465052916815166893452854188934079125230961147844249524533609983852)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [166214843944950093351245530169125803911458111677171493041753711765,454574999820965605759804566,696982701302320283691474797989647942182041,696978713618273499355357021874203723981978,85080896432359708217188662077546980510,696982703006042657753380574843540115317928,85080409565402373894641550811883791562,16999286645760536851814337446738885104029335773908465397778630350024351907562521781465,225986365603516221433988216122044474653,27747594198527414205355182656906528,11154516328548480235059811477820653101688454725408671581983420037575370078,113995207134068580157415936183104278420193037689237301942308182484849476658588,1361632001597031164732672587725322737122316725372037050173251100239261,1361632001597031164732672587796102134380477504780831662105346313446814,1361632001597031164732672587763435027156067412288347699791896565147040,1361632001597031164732672052507437972387361328514355640637418828359073,1523403201537956098492037508673018732422362351441964507736141920888226,2386233390602916848147945717283803638825554474079809589924163865437603,2386243263630260775384198647098898982928584370495003391403343957091748,2547881174889680410689384171253524224138013919491137455321985960797605,1361632001597031164733403383178146357481072835810104577244192290530726,1361632001597031164733403383145475926456496628149091294330927706170791,2547881174889680410689384171253528212227738599203986664074302768440747,2386139596843149539403542884040397869846770458135468475871952994723244,2547919022900741232644050834192706342094653117501099513716934839526832,2386121494886776571921382080731406440096191052955598728410598824109489,2547881174889680410689384171253532199911725953951605375495483609474482,14246889622657264517202596139472850920298731790140718830352739414994740659,31879288692395890238901,220754732801520181580539622922987141344992339531439308770919793768724586194358,27156814112127991047607,31878297830102413665722,34241048387993196062139,223463641323122148698964644799747689569247942774307548643596927825157581596092,161040381697284181084510897423524468461582245650319741841419965561411523995069,37783183533699854132670,17710892081741086614975,343771901384963563779345571016360757350817260773993286825474978555923301295552,454573966370951908428539329,454574852319145377717315010,411052636684676875802011075,1408191036918608576811783074416923447155606061256370087945815301394926514867430856,411052636774753270959334857,413470488450011326329349578,265981981647278481251657168,302267466641313578116736465,411049685295701477432813010,1363726870896875225221328908372936939254640252734605470271080014287742139428398547,3387157494937410473054398375380,1363679828814375252822575842101851877874415281439071896180129385062041790433093077,27747505070472248560534815502558678,2139411868069124898237791004119,289492702812322425415078119460185564791141783730582709782450207269279483717080,289494359231440717230595293634398256105133921596346857350466571770765124986329,3763488853161210035821708502490,23041728512206097356164621438445019,3723878398533908750318340203996,3525783811222792113375952397789,3248549315490802066600730977758,4278467070700948196155867686367,2223310347214740127419214584917061728719004621188818672246088779053554375732651488,2070083603224962338983527736801,28558890586301144014957681218446818,1267796894125921754658760254947,1040019230171691080839106987120461500540388,1524572014448781904819577396587118719559141,17525824365341722594201208133281257,30911660032861337989466492813600234,28558890605644399886687116328986091,20771386279225018552927245278471662,236621487644023482079281198804541826543,21370669623073143865100557428968112508664290397577828161599601335928720653145388246512,15542714817633432181331589356902384998651338262521188838168270858674791961219437848049,5665020908974968165121436013098051984715048434,80425758533430589018134332803845350899,85080734133484514815455886989712057844,85080733846231645060448782714455877109,249922448552422044208484159472370607606,69792323650963870831602246492302092579593207473655,5709682289068607763996931078269480923042735608,5709671412660775662653551661583467309410608633,57828314430188008564460977928385914362,8385886066379031834405316965822379625117541883,1685162881540859937260039733070396409258577292875552957107481513977342,4159633293247878391212460172799]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 653268166796222557670767627999741227071992489810264309641182668109462199606288500980542098900085273914143565679525764447234874627405216667764891819348681948900429570554729246365182301217170745648598692652853793525000639686737408499901201122255016731113684932746851506007149601163831455160376423091582078353567368578102774471155982646740733261369061164558804860200350307870022661192135681506166670485537315492789821765735785545750441811119299962341498826991246527148228180384667868911060016218995655508712959068760871654914370598252310351752904293833078536665646425778011801690014146096906545046595735601113287787946076804899790858396659366086051754023473481528683028533826947088738956800357714089504662759772837327260254200988432145708701660690200332973500699087733427368218900033717581404349984349949954843554054225872381355871470870344388692656641382740324292154136072876926671135415342641581941042303469624668636807400820787023277990863983691465628839474363766115636358194459103442651195825251343089293214723434851106968646292087699758043427546582223788857093727298672023231297287370916048170060926582907732663956104918487725433852195292852228561889263081632299301103330607169225860210295693653556381132159975671912568677382360212574174461484274811073633484141329020411109270959139095014177011678905203743141434681523969825941134028826890457574912475681650776679796245854847401210013326861071728689365326742815849733088873326703831666212223052408553077721458380655182543274173883009763759055183669711567257373936643822104320132644054356760237673473439247440214166283636451229385942549714801138034733962941015543776917925393969575859364572579473053562165369590605279713169828942434710417426744218494511936138707890670330619827843714915011168758222297056211728258328652258453255897887745039155027170284736126784465670574152995772625224465522373556407192881520634992696426348026310209294549601004046131545783119801628246511444160422021006579009103920678609371327584452323300770585819931617305253019258872781578289926019898827905880987271582802993401601328522979350360011378510895919016371573584751097822638954034227823644703329810872131906442941485997601506164627190873006473307083636643869723073444090665434288444208418624397065766562207744042935328508900192035027197267833603193804645988555120580733096363869496160681957092426797953284392514712755560002734179099038823231202844861186078118285566466198536038249603535209763142610430297732055722869563494911043200053602006951200541562418885592593112040785627224163912234351532967370569395501344034256562206095096768984456856870282907567334211859560960477381571526474270114658047862917372670691412892758726412021162223868207244002125269723427282016925293024933671783302156696633593524055752251724650875539917284806812172665495445550228312798717450452809126533100277402094032407274382445364031132839584705784641368514152832898292255690109568986584367112205336158440323754854591169878091878452734076561182303029894886121896397892338729232664173958924327687741894533407927849068038581180155770498451557150633522828340866066146123656293488736988198540729490339626689133338157731465165)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1363712396775184779361583338841676091409378100248836261033698266997042850616731151,220749432300760829914604869104358970317871148909424465755673380651094369265200,80426488769503384219310991888440157760,111947933249,18664317323989897573518478561959046449211216837887267150087677179911628355,193450859274640665521841735,3109858921414614335079802824264,2535582907033158461037272196682,1267796893830773849479407363660,9679214949693342913803112556477848120145274445,343771569939379237829379935380077277547821946596240720099508789177135019484750,83086161735366037685848232791871874640,109423558166604381536199139503048706549038748443159192628596220681727754360259472982697554,10385792185696870026214208710010452,10385792160306032874743317551572566,61151384498883296907039192653349938776,93545249053028080751416586306079157500159229191771,691518244768239767417667387265196460369511,295005056259649692946294377,27666464563740470516304002161862250,1361632001597031164732671918697519604146719242383260271983650941331057,1808323262062347366125037514633188631043978909286244950663802240918016336884557430,295005647204031172940555897,1897309488384124861557812503113154174005790548052809914426352432649098157552199290,1897251586154894438015743948724036569089560636528116163613525376691926009817228926,84416120086069619899548297712387516032,6277832110603618435079717018806881293583522200899786958465,5664901122933075807996443776307065343162771075,27278087715277187696051207047842598446415433468337390059546806592238413445,696975387951878086046796524675807601911432,696982703330561238008618091037303050888842,12668108303944599452461950083371580066676500108,10304702164987346168193954175968912,288967807390610255246845621,109418822896353668561951945569892460549966181149855753374807154343153062213565403050960648,3763491271455138766296455210769,5709682305684201120033085184072376778090145555,8544697836588016567095942766363428295129410607755436131556949069818028964023013324569356707981082,933855973847867140911765322404545449105398170252933749353575295505970490236888900,4129916686052077215054167697227,14207278169914258500716471697324868051530181793800544842978024610572353611660345370450,69996295656067093256650678469726338240620319298527482000575769090761147251689329473652699939177916296,4239104519012607526679141097173002440787232419616524517706714065435018809693456334715443753412541,948660172608907495857131364755071645014937508936686472094199927558040158612907981,948681884398729446589866141721270899955412259127936612580086964046814363414325221,295010369642523277441132519,521531445417209192561527365071310691360132798310269165342406843030821081943639374028393834494,4090307437251506469197100935167]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 41570748984587190601072712260637970198589909454920254519899997385126895814909612382107959952588437075972048535059214885279360990704971891879579354455555158411516613359773756789501058692840302695643561677370221965013494146629117213510125630999105667770360810874330575347662588104747615579180694238498870111483123438061433175543241353395188211948568536099411102957216579625603102138688192894323449967705085795041120375149419146407410534117038136323885226538614313428966524646864667301920208750212870187439492723930577246788326399555607452613924913695059452976540891200689410604137418252278342195238078095940797192454715805565219155018833667759513602839809623580121598229454032840791169806181569779248000676713782514323575946777123825351196935466633433667666466094690362076729769233969684511268433072222040763891436853067928560695780860372737731868558325092981917955192579269320806722066488514156538271741760461173175574951276580305913345817603381096895582929206585348788945286995093115051626856672555196673966245747057019193842694920390344643137991966744104876492090012545862498837488859869646942731929147796094038499857285948037856208185645010387303051066106684213282615068720952468796247761395029989396469372311035150436223582004653376418286969829030085821987983589359855576801399024785727577930780315181308285063890195150191509869313024810065270354124317228416598605807300454307792622370529957276498316130025400640565687958114360552773906963737841083409055368833885059700188209331137720647242980437301365211717305927164212158607101093903544678593984760536560993071062649282129510277600282774437687190040452239161599597529903067548434127573109938940168553955234939293095671412698630856581110610990200969227973659370766842290810557816302644567471316200908316827435341128640046641422003148763331839174585444873199521331527666339687136690195041652963728695953195578244332721158060595569157376023469402340220628152451229016934962146464508881970553459470442614876069894840203896354030947139990796735543561836899536033257182257718664174921442849353456147507777435434527390068956960607517245605763099040650981449914889276288959776714002160831351770539725099220599562818694782523949059953618516810619218717556701576968700802467928787492595014421702906297251442328062448282409115540088020063455393010675282442043630195354171323671875484429976577961620993420141232485045734623427596101617041936653262089693834849545463534515970754880555423287796671548010071770471368388952696755407746140261632057840980425444284356702690161088060147856293895969599397838922981679136944171331371982517581581659617378587294977555105627061385113327552753749684307832494651005081649359326906773619612242612589346787115223562544203346059570672814174063813589567778748580267851448933867432400709941966334650142290223263271753243487337806095922214495155612619300683244509494511941342880544144227303159040458406945679957822027085148183835997813844180113139901559919933786962235368436263002425292550829223163457949854967557947336180456916393340)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [309521022099574049157310518,14136138150228671667831112678308065994712501092093464704691519399693281459,62670317227367996585176529480384236954431954392671863815301669452594975733598805188307129,3377253974623127430855205382330,84415389701440395862944139813273266363,1734216324950316713119759969102727490660061602332623707102122917911219306166905046,14813806394896877039484704406481403704898255346827451709288879759574909433582813604102,1043025090139775841284306700233334766620787535961211376749749525841874128826586477931998112023,956070866651473920115736682812301924848532795774881425456005081268957953271163186,11154489357082879301490052012036411585777609072355530653057107277738305885,68301144641316311332294777677521156655695937437785299752741276,11154516328548480235059811478266673450176937923254801361430106175986362838,113089366635173679972632536088061958793881042593695703191151708217081046657509,28272087475507533456560005034401828290920301087741566378838857274161261038,109470863846507548865645936819499004347422551151499518342665268696306099055100,11419266586120138188946366706609417778302970367]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 28688171633534095708796964195665104502733308334829681333166962710552746602137146009585432627979499489396404188831752731322135355728263614426832070178318561947170060713227262957096040441427652327658279776681068762268074907312825610845449233993058080181717377866100786865139952272681708800287306494719454051852805726771457024458047087779285960067383626227842622451615285060189290946911063413488143212864695504344587672416365713476383570686462140664045031272910310043318107988475620546109804150198496188328167336088896965764173029204183012595839674605100029709684288924249933054577027034492583942067708825854008288667410407842034850116620991134456961071594329733602645708864597434295448847271549430175976707231071300023862811257721770919047514745304688173360553413848391066504116017900677334200290014781194219600916377498165398230117238888081047331290165155278581994414543608200130078293908224423855589000291797948936963558427670494157832581048492476391868142353405931105533373720475143924282843632530240633911071924537949816129454810667785891379534603597873912399269638469934635761716145448555132213116143922353922590686809531027058554716997951131485740932274971801458327721248285384614397134716640758944785168213924404411610592296921363053116017262500162737084146315359893965166929826072086811768788559655573427124432570007366822394903519111624152911672763823274066526523739730258976096963843812664926879439298533142843006827109846409910165106012343765963934284837742843708951008103812824951009747654385055061613857087471646486674595870869258690388606159197210433241196547113548254669920630639717294717962503461204475506014705536413588300219518142611698010002207491342091287237144184015205755294873096851758402308521667998693059011832230013282388106870034040417015923966250964280788397509019468165189584314010510572593224737457675964093375411792210396652360909430664586558360270516391550757626418498609785916343176822216559031972275004439639744184498997985119604728304148827417888216962739053583230102729918275886252093579151837179765721501181176501796939524737370437890191896641755440091710701639802979024890633854141130863193624909397674437748322977613505897296927921384309598016244242259928820428567085990147870831407110776668674672159774937156860579311519985370093730351420955541406000325402847820002128304499819269965907328996920166854544658793479397550087208492607031367060761429720195818707982520746168449278124836658792601768777933841523278587738680393049897926770922616759468092924985050039803806836342299157610771108364989462804771085140856999814219460777031663639095410746667690349304685572489782269346758176934586026361021241313944053207429986585469256517312152278394403417176210273181808644320484838620344836196063845166932253802874199225354110393070543933527336433044787233074657558515118069237889413398741899675005)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [164170043271605879850754357130708019766,6277832133989072081520014441631865690072561380982132632187,166214843944950093351156240072721624884844811952882790928954321609,13804854328875139840523205549286629652589963398991993281997255147641793399,227305209928726561501768569,20320102880245432055861615083276141679703810268720838190070678014908328913,933859594559309012640536765629161417701582455099733821419838019174613077220027347,11154516328549685487650828172540153219395809805526721486742260510875610094,1419734159885276250018301992019809943003885166126057099265621474370247979591342840047024299571396590746031570799905118975890735393791]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 899550913921683516636253331218197372128532764962729529832030776700778989313619254974839061945074395765169971219673597734206143835667980723123437604315747337169667087311218740507723748563646102751795446850181846974786226984747359070950934655980158313603352050121122032410228983666294705719626371001385644679527676923615952101688197683690250138771976821353261686190422930603336906302605286938287140220000141864225644306321579063660237763104764825139188659783815480077432276369190743100778776930838778056150634384426842017289529263382125663987847890995468870392530822299368321808415177867626735441196372178324592426128356636845845304200344130133002093550770502715539196379997497344227187480896176391877521272471681654230376883079371078839869080043557936503489691835862274163744809712998281164704755691849839581388879804398900057331768283412342351261232517648129259649701531777832938452440305278061602885227633317967008982602280720131206376161877237908029325252631252418856846030273365609078541867931892482255979354320574065959179119465836233813229697023678468111769167551592339928261092638007461989045998267907171523012446175447741788838216457803064816377576100621539216446087134495822386592834956935901575114334680264372861331424582784957727741365819730590447491728206952933137512579499394362124202613459569435448672570256424609982103880015132435710840363947711296248528063450071089958414090509003740384321320429643463106228019010093414846288012251473753281857967718318892422255892612721069949238846031324849345898323999702594910201471441532035445261246420201287821705790611798953241140931885070872861909627072384125300548949482489324657507648050687368383274774263400881533546486205204532315627609610151644519388791285850917400400125592016850774174544120318851124670935965668794822816922476623720280129834999399657944093048873716346710320651907352413541435536924451012748317906786295784088255364765829872413950604062081209457402755195142542140827241820719183493433520205540456501716778583475964930464037597792752882282761996445900740141331734187941989894807308034520673292429784832304473021345955823467511729778405019626476966588079151776938354531659045585974313401076869667315965310002697440902474985921260503980504233413736991624340227811883250691057043661066633920760435662325501178384738440908556528076957505276804824507527274034623680058118703662805827584040031222629590226569684268513249473043202789611658851219112249534206182753103037709861877760525272004847395937493113903295199350208112988923883596426719652899287002593104578348790981241172287738620497448215843478136954460476187115388902356895394903507022355422963735971467584722287369445417183889330867192270531380222245803433059795685885779587174214982147638679826136439112549468112550717092552543253988919294018425832818228884744501298400710813852122806889793104)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [166214843944950093351245530169125479303771561200929810284468661598,2436534405707068896059181264224,3179184777706134166669339159905,63664235058546186205720539412293515478136353096607529967868899284412441929595277952576868,295012731402225464567688550,2198847497065253061516075756903,196317581409074182290062369258799607551615775541388452006792725072327261449581,27156273680172707114429,1267796895159029499184875367873,196317139427700293097780812903715230430538949011785836930086368178391899860422,13175087107044784883235719441402265643572872420322045129592964573921720197920327888378,46773717442734416383522465319089656907164861459967]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 297779665164816118554650926289377218535768918901568488811737005444935741377239172291357583757168991647760477723503293002078350970978755282826748195021626832200397658172118020382499613010682941870737981237145307073641123801426886347873773255912898588872108107580645122846268506722576352855189747479715188661747584402508222625222308511655979206413726842162676298195358928254249392336053343326388417675156410641242204706090887536196363555254566736050219420023317820397879313859294813693995590545718268927776197666728964185822424256361666643834035011029253939642508251099464917215413969969724756743317194935778596012623488096895802222777193854567813772525478389896831911769977872914520448243696888217870280720163946829834945849888694325873611433354784887018482498805473004044259216362941590733094212927414995667859934215338723332921091350416426490360442177435314773756075335688446211896434931674997052760026903667025507860070564566919098009565737575039180450476789969089434247208633221994201901599945884750542032795543159102339658084408425040474167879320878087115991970064032372744846764551018560554867625803408081845496214926355956726677849628153444004459865021566824250276399105018085839021031807166049692650544869604527478922896202324408103792875655343910045134831058282809213275530597996017900962135506528368961896772996624000075463290984032464243015327895549285174019422544327851321424324794670421175158696238753183788688750006869207776099262008721743334435974786044869832982063496035597604515325734872294653238066350984329669361669237925142658445223520801840490095109116511731000676554465838492887659348628504614317813444963514524660290056531299169177152195289376200164256956145520372017516328286575960176462037433199679090108254896501366155995296468100461094288201019503444178761919542878750402006996431023474567828646458884107118614328370180692927503303415474119981484105175697008931188257976746042869788707187484760714882507288906469382191387093059028317448886599064502866402219205094150272586485255618867712375468678566399649919851975657772609291065424582948681257125151007922043692645116232386328150348495112442554188608227659038198266883662034008137084161753995548292469594228949485287304133275013811759235259896843436787406849155005737706299574140648287929808093378345411180563025373539613674278660436099027441706152713356490764070593327356539894922951194783422819378922280054403127945853403622585551824102269874301625605665545692003746688647810852991144390789991380057219387804164042875501688438127884193465523733479147042959800172115933635913822702190019070196650065231411157514905498315071412732414073467473128006368791055077106571244293892833064491596455598863620680899640274116118602355665269298329825026175590201075876252635170111417165117743516471788344560899039742967430177458618087349921442448978829427152)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [7042923299428073984627653425931474375598907765115444429370156315742624725353227251268,20320102876953016821372653931131320922525025538779940475862861545853840969,2416686261009979848927722761810,230931693194456982004690525,2198842661361938574202359803579,170160494612280095907264490448736153276,199126341333808429891443550903901413254386240524372240208509431501,1361635294012265653693825133992161261296671198863100579877207150849918,20771604043019327310904456864001921,766336932425644071433388163539757647185888242936999825,1712162321723628720215415521453380678591232988015313259109741154693015,231611125372851569831878083060806955173238807125253873088594020300624129847253,103947599332946645756696250413414711209645334244174338603499169238511734891206426748940254,231611125858130609840589599364813226739592159250722472694324324960489114333178,63665085087350559132787797149064572596074837767479801301572960483093735341011176182149115,51427853853795354949281314317038372184654371809340146076676095]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 351134187915394622737439521995357572589009587663415928621043836641455526559458474827653899243036456261611387245382545675705197173950931310634861677262497920326495175683918406847401623786601138550949391256126433727607771136776654450320132538802476750003257016397614086391783739380750315671311330973060124949401381993933382669496636196477893140773128483610675175555278305827465486096334039415996541341950420684298117003303394231387796951968415170247902214139786270185907848598360678649227554246260282527290452720252956313165897974516861677769202921565523810165708517452774885016747568456065195086364579796246052783608313308565883014931782661610090881263775317968464356048588797407234930604860704860658998306502631426255647147779975175016824162499026553861198805531919641870546419313467033509513110609896838826856836586744714162781704627881962732428732818326685885292120077034694312548231968779137601192563016217500236804249518039565306317544947697640207367027183476562218750212299755221412480531994382851083414922488651934633031935432708602867483983310643734795233122503454231491708962505514042953615066572891953644892535846198694743856161889481097993714350421197511893663114139016101181047101727397247861107833144214195156349796730127236395311344328345097319543274338749907813213134879994144377298704422342693728931309100262852993239993005385805574458550982731668302800514137330245491823735816905764393242241046122264633521537344635722817107285802945405633269819542967914429261152701574477758984996705533242775347537829466222529396534757607708832098428456436717246335399261098874556823393328127928730951387815962514567639162484884923240266371753069926742706736135821425472568042808381572548662089616112616510515155730598438357713223436991272630183913579942848636639706151867043003003381693215949551134797887480973730536548078128833970416942868304654096530077498681224475093687337536058320671552626235474789974488227378087485724427115910061458154056074633676700037850251227005770820061063731419845244201906335738265960741798279856617321260144138732282623226509255310137478145852495724093093422772570249572174868202768086980895560335246776461282817969311958335384072251140612137293223409399665654956389397843482765917855481140528227072608650899568055295163259797216439448091256052202688096521844455904846646037240335881125212535941536073593639326852141061200907641758895861216486552197842392145028176096804950802581256824130502207813179661192807220633486695897655571447155350917325234986611541998717460647705024484087201174392621146876245685952423209320677882903945511306589331000041349974024101077550795869370401260491767655206648206033239456339751120065850521483838796621245501229339875052875770655691981465578443718381799564267097813784284235037675619007871829255224671624701079955203810678367445753773069308808165982892190014187321414841008108212140)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [166215245851106647179421953526446689928104946834829528696015188034,166214843944950093351156321743813486076190002913845497930153357383,307583891525979872879600930695563286373364797037958155237591624002571732152394,85077488393303639970873769544018358357,62670317242206572668902608764509424364963175134437305229101927200663570792253565018730589,3050424501787622185336264355934,115805894091646716067968829420279260162010722697295941063087746987295477231711,3050435389646270299072333770848,521531445477917594538955701371011099275285217496419314833818416822951579732868997682284359778,15745594767906829553062685224250269017535082600,30992779738739344375708780486062185,85080409278191818905044700130189013113,115806115271055755390046989692639787839382451507659844850808371846966702928053,295005056259504555800031414,7771424136726820333605147269271469764358207245624939450055904563029648890348219560230,14136461681108615496603640045542526926258598381374963477798080487251669289,222464194294377922935288139,19797493822388461071114506871927117,14136138153521086902320073830586636777903762210728213662760407927185633666,948660172608907495857131315706234871291334464337199409953959719593289894521368970,9714293138489915598211235516526074202210162808491863828116339465377964032775677964705,109422283304960720486585495424247228535483641269582276982559782878892308697268764151017914,696982701302320283691327188045645447459267,12981970327939978393006643297939916,546541466378359204063375120630499778809126764400266014274518307339410597848713374039352562116130318217727]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 18806508220279494465411723250868575328179388979391894530243763236974414816099302148259640636886459039855963107542217633301651133661975793122347327549892558188865836937613108620313715079754346612664204553042553734903955295947270339145139351345622313344805947839091545377092121279702664830366359575108687721311484641806710677046666471571014584699492584387773562629484972462847484723081936483122764391173313333138587647375020788128645799619159116059374408737729228437829314935057790231766947946869669216078326627364381824937042713182639754869257032136890180208370097786297247078582761376097156769268195590367252509360918821123552254688747705122438054066675363971909097625194179054350299608884364468512157151506835880096346317858264255395464053328761468898242273558652168438440538301392188410998332450707240928700776046452157222775740729957943205963886174886351594605393607416206938783401574364678960132720244734344011054183652792618077426321301459391846721415914327783499146302707205310211003958784469714590863795353677250268153235994203912724038835562103035299427691890118424073225073013838998560656030061501440117107861824737139654320004910984714532116837549191349420153604635541388292006553848450984386021940475338856750698808168240414389272942974554664244317909089932591656033524057928807812574648437875137793162527916517486953819820464979982518631524485797170168992378964838212170569927129128332515656007081732537805534256182131777146434814144636856404446395946157614442334074242603910099724641378248215516190222807144613352156849706391217448162349879634886298461252538442058074909407468479745203765904961411052960375360864144633136086879806846753733940682787682557018518963074027775223456998940702685663695719789333265545701164442803659776083923667098367983363598719887852754370860361650806819961982044732641819265628173870672135299903173503681816132421072173433822387983395348966812926977687824383218077725206274912042366592630990493054336767493667439371514621963850485461685559427441752865064588160002702722459781761478505303895179328036761619005853601793245456409709487238988065912535290160004802658818164997651249998156377966794002899058707722047380292577581107535197497727402868026817073208499111702466636236946933280270333610448296950958347714975117307614617276584451620926860623457630852972141032682728791332254293216001995465929339536020578585126021663473564890751504766816104764657173583146478636811167980877027485534629500093243000949869994142091712675823159135258181458665407977966752365865782934610073486606088585071373101784266162434133077122948907380228590242849848327691128721283303398301820911194159827232457849423111455005417008078465330776664250997466573197979474456141878153077157397628218245973629755214866587053681838275412311977891495836748064011754040299832693069042163361342457086118622217085757471315962705847629559754724284711236)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [1822441187802396988364280459797,426765720950691656703996644,166214843944950093351156240072721624884843603027045161901270135611,36011359208764097852243,115805894347772791424129192293784657257012249842363624797492159076995147395981,115805341951937327318308513433768256922376775601568065473104139605256203039653,14025710208680022647232156584511671702422178659760606021247922157304050600,948677361270243613925982408488650656574672881190121652489165337652424624989959106,4477330405424366344105674320052508622435325913556780894661672977021591656507404598151874616349432221878350820,7771616835570475339055266501159523721200188639125077340361252668122964809176425067512,948683693650123779655419635026893319328454411637528606289522420921732298610734079]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 240547949467498590465067336004797926384545415388227180163723765519634937204241433002700218401767030184200302408315079622427672191460143489396328698418743698632268396518606359213974588321166403066647991927773086894501779283146617509674588664322854388871169968470741620789521780621996449080237716149637961123318787166619979211083569590066513942902169041566427408479526875092873682748352625840415338984713552250102660694256792021479420599945612176879028535874113982705136583902633302463823374033554825582754615002023884561274448882534525528194904223554001064880066615281694710553365007563020535836402661086772385069039863955698010808804824420525427202671689374905387417471471480102323640039009979085406760987004242155213525574109843732073562731199134858355573484845004710160062516777836820972352275491127279946715648194718077778844627849728649489854882984842301629121540238968797463266178321364770943953458288180581980253323962687529517734897006278088725690340379095997053063267927210908499229953421056326773607909523529683723245288925606576065338538052528125502212008668613484356027066764328188164747237364425923246970912469651912681704383510945056753742989763587304513379414212273043728140087448308631702891668249471137011838533194852750954239701527442224844978469703271344408391775629747326300380653463792632192603942056252985414661096247570413598590978197401790577650163726950110832764191003040440211289018763727162189104128625452602490198144139691845092657662494544897342813232493987682327180475140313026781650836689002801351574731781936109629799018130383320602198376141953108320644532638261296539963783833074470393746474294559643186105993801880646143478465038036534023657795137723790637825651264033318007659077619936648676180170209580682505955119307124552116946020938662378660035975194199648864082765615180799547233819591519336341905677502470355215729875066155506866018926667174534980978403511875696590595805520021245800597124817245417729645310289738229533490541954618323508910325557894955550847391450433610190927817244201447098222806992663037979238748742887466844084952961079600822194742719353644033838027145344255992199156515168404700777792883636481766499211712615102895174240385401696485752977785916815768238908037861702053898984738563276206293280827422567640285907539966160350416619938936992073379046641250498645845280190609434672982864363884364636952386303951846469882566261062975570102249375752331820743246095201731993719955694713392675021612142573747262088583368155287253431376164547311595316151177615857878768301644740225160419114750464641375681499147319643492356747959437545868508306821052781210995767087385228311224840214374304292715273763440985162010503343861538473622816211058749984578027589021130785142501079396150951535991436572464388851859088672108361027277361237901310105994885)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [6277664494635925271538270659836028413374150807644499932296,210644873235056872186528335181802866789265391436233346662273283266,859731848074648657771828872788329081942519969161355902434621225772243609175880974,205708359563093254060063427634130815274317183839332607072227456442,1617763015274889494327200327174704287108156770299121604442322953729511,195412403302588919256779076667185175011407995687528868469538195372419122886132,1419776134047729437494650431182635165544764565218335952465341057910837501741185116249147913905073371202475067938383162040112218535423]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 26161638383952855988555436551665333018776767881685512235571449100677190486868598538975134701188257742625162535739571329473015939022826741953904872729750359550829676523089319693131001781050529043240269876478236772578575598784705065070153859690437388940066264003120521960976220961375108917400902053505431793502894086890068092191227028751414951853334582196752063765778133500230515779578984209388679550518869874047830098983790358722535665678063305331577588905279504832247786624922945636802790831610056645992672218449799766015880162564312209369769375531058256154519028415756288667764563821083560349644556879367155011176505523190883063523007644436248614379456563889896666576623164362710163676800647113232417468752905502633449694086826877702219068235474050705569177343725331066682283233881772787999138221615936653939210913559178882390219808483120080821786896413214096519710443173958406517711633285667186537729838235116148334370577813425038619800291783990234968910775112048909255135711119363876573894446542531223976444908529350909557677349506073519363800087880741081679893111954575201880841944944363777369406518268976499828759773079013325390213678765875079552572736309420791924967907335198874302910325505472160962353694039958227415190484677495055430210268821356170037072066430564110403556239539612156515724115639284400395849447868847670380210103439033490073654192797822925594539760141732658677885809620420991690370108723614993094807149686433284854374650053279726301870993807198212642739394377098551280463883188323594218794110381373440754988711008567454875797343235216149755880162830096283768073719247997117698434124459431570568322574736904414899126188782170438127001395975960070384498905395519761275481405975266760825977477607148311010751822549555613662874875512454791582501824768855629830626237051008207111496433584376624835460328590767934070240615814100570456448477741957272194951319822431029030259160373151321011008528810136213756884076161319508807903760092107470954334812217986357386438537914408332828758692087125942197833188829450530895461108207637945829247312199391124685119622417141369383766427393299456821473934906747656915297880942316977427400941279988909243900029791795277610140552225245567137045855390669485401591117849684140903891633187697716371195838540938064868504571210158816504705869454141155754272606998878720726750872304475785777389889007143726136890710993137536457088452594550210520686687974137257021728471596968159230560362153663949165642595517140482390815520004351990125992213521175434101263722437995578427572457889400536900360440969529256254099510731809372915200640960667256040343706349426307519046343799836317762929600181953286173475615431286656179362635147793484505799058255605491802429342513475102676614371271059316299232703334940973305686180745276528214170642327453763801476193431617865502689)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [2476794182433934410678688288818622006250041484752806115244]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 429 s51 30208 (Replay.Compact.unpack 429 30208 316082656740682915288638916459553787562109435548110869577479446751429113172367466530275839429754210754508776722956869102015761409511557131258280287032672926062785816994970449371855382522156676025473742886770259684059022105026590144875796223781953661472935583703908069410827259216591843788522931202911193602702262329183247572670141775960121694201435358009537694636101680863367847073048653544657435242712804183182847589620491827165970466721468906589698095406102159483085457825729323295730610545220729062781812507430614973749237591441537419621295349672746489106933403223475581012142990652897599090876960929912709298474445874770376307143494424876766395912126427013220459939953810713198674644810180721920730308670937272672319275571414944858532400953217068961489773504175307724842298441449113860863220674354942016952956761925507259720714093410301797211121592529200310746101260962454145441695259514699555421427456736192802618241533792312322661747864514323274285335058269494165870462805939497030019314949563976261154878394759708283336268443502847082688158160502985395882148064089397797611593139821601581569124666581996953980604079865797635147610498498955025843352434833236077819110326590024748985822868578408602484183489082595715785103537119070117401430014336491620072357819489529337948790256008149158411090404789096038191680913513405506097611490995652063632625563033781401163741250700062372663182848157731930528350951545310320017501434318312918521373472263981217566116186824821368095460548154264750869201496413893955022717772368518324225773633556506597865781140528718121613157666571513745203777707611357715336355773576239749587914889799923806606656538623640959976021996010634911787900148898828804764891436255752280282389830525025091147802107405941205622731461349022913860016297537531817015424853581621613921076184396130443442952169561508539838894672691283497331685174699439202334485848122607901663156971092004900555254983504939830087801712768893242193384331381463291684984070720404852004446406036924290898196733368408263411844884356600536980419919089386516870553037341047931187219199855695280967838222469547130371650343930604811804761575395833159468371242594506876330669663169228458036852562701945485484362267969091738350516380839589950362511974290467062942946848714968974658555994468124098189038602321277665004796181663895969046030220415416952229824803208527214690084)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2555302273683684793967037399056 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30636
  rw [show get s52 30636 = 2555302273683684793967037399056 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have bit13 : assign z 43 = true := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (2555302273683684793967037399056 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=62 ∨ i=79 ∨ i=85 ∨ i=87 ∨ i=94 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2555302273683684793967037399056 : Nat) < 2^k := lt_of_lt_of_le (show (2555302273683684793967037399056 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2555302273683684793967037399056 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=62 ∨ i.val=79 ∨ i.val=85 ∨ i.val=87 ∨ i.val=94 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
