import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,151742536912904,310099059052553,327691245096970,362875617185803,433244361363468,327692318838797,362876690927630,433245435105295,362878838411280,433247582588945,433251877556242,332092513292307,340888606314516,393665164447765,464033908625430,340889143185431,393665701318680,464034445496345,2911758290802637288882579902490,46981746715,49129230364,62014132253,49129426974,62014328863,62014591008,278079800105610851337310241,389272487235618,371679226531875,512417789546532,389272486318117,512419937161254,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,384874976874541,525613539889198,420060422705199,525617834987568,525613538971697,420062571368498,402469310664755,420062570450996,543207872761909,28725121078,3268289863133344099724308058167,55572860984,58794086457,63089053754,58794151995,63089119292,63089512509,282920816622902522117689406,178141555494975,239715280654400,239714206650433,486040249208898,521224621297731,486039175204932,521223547293765,450852653797446,521227842523207,486039173369928,521223545458761,208928955142218,208928418009163,244112788262988,459651433074765,490438295785550,525622667874383,459651431239760,490437758652497,525622130741330,455251237245011,525626425970772,490437756817493,525622128906326,490441517404247,486042933760088,552014168559705,486042931925082,490440978436187,244119770468444,512434434576477,525629111111774,512434433658975,525628573192288,543220759236705,525630184984674,521231601340515,521231599505508,525629647851621,525629646016614,516831405510759,31947657320,33021399145,31409672298,31408623723,33021464684,31947067501,31946543214,31945494639,33020809328,33020285041,33019236466,26577834099,26576785524,22281818229,67385397366,66311000183,66310475896,66309427321,67384742010,67384217723,67383169148,60941766781,60940718206,56645750911,302267762492004626020765824,274910391472257,266113224183938,266113223659651,266113222611076,274909317206149,274909316681862,274909315633287,257312835670152,257312834621577,257308539654282,279308438048907,266113761120396,266113760596109,266113759547534,279307900129423,261711419117712,560817778692241,547623101763730,547623101239443,547623100190868,560817241297045,560817240772758,560817239724183,543220759761048,543216463745177,279309511921818,274910928015515,274910927491228,279308974526621,279308974002334,560818852565151,556420268658848,556420268134561,556420267085986,560818315169955,560818314645668,560818313597093,552017925607590,3723878398533908750322635641000,295011697808224143180173489,398064284766391,398065358508221,468440545136835,30506893365331175986269552153202887,2416735833167861125340178550985,454574999821002989960433867,468433028944081,3723878398533656513547049144530,1065652466993272279562242784721236364492968848858026209,3763492480381300689685440237794,36011917996005155180774,28883389355891336869634975299932391,345287726633197,111413072110,102286266607,113023029488,102285611249,468434102685944,111950074105,102285480186,3496097431895766654288593293563,109798592764,111412809981,236619865813851644096680911161841193217,308312981921943310526550274,228510151053491476870238469,295005647095979992025796883,1938453072505124126963317885607733932200217,250568889313218673551303019961871634717,297431763849446150641553735,3723878398533872666546276143432,3723878398533872686337485443401,3724023470665244109966185075018,19797820673622551787526058064613707,2416739461273719718727813075276,101210689869,295011107962811134633742672,16771488995229394045218368164736512012200972629,2828570663971066201,112486027621,101211738470,3733781915305948501027127824743,91354959443790588062777250682542507287217298018674,28558900489821163078034899139006835,28558900489821163059899554081837428,3763492480381300689685441286517,110875087222,94768959863,696976719776319439693567222224401157886331,27747505070471363116819264557584767,3477194569871593856,3289464026242212290657596399946173229890721328259038794066209800786373,295010370093037186571702726,30506011840789485334709264214954440,30506972598331164416485742591906253,3909597323735077326,3723985993964926163634930586064,3050483746679072898637832458705,23171650879269461594581,3909592900726428119,111412285912,3773395996563080669823899800025,696981372966780231897218115857675073884634,696982703574168056091517481936670884893150,10705577402895226992347561985749063910454366694,2416716486811801264502432109035,2416716485631858346867568742892,2228558062140731386156382589422,49017127992418332024835214812058412236670247983590179335016959]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 42428017032342004467082554856021263310653503203984977350076940382910049342108465535405492691193348217521726069412000979010406546248584596060974480382392569793458789084790802860425670604621300863254849840346720663920840310618405035287328554148575647934628735057385836814655532294089689165003237925571937522122865574684830750882626704257984112866297201407407330787765863574127921072517386276414720211646333959979002130770331731642528672062445444248138990056166079045046156599896767123957124937025997231928587080950084053810635865513196722904877961278097688440628279943631377274857830708783846295032855553866985007725747072543897658137978760560068764210542336524314942191753339216145714598542769385757174862947024712724650813109174370317313724485455595760188822341712684966930913492261875886551981070195080341956245169780609653051667122172859888894068205798390692223813558778887084175242813470912616454629744693521662971694470018214711081883548770126676087649678134921976226696663900541036905951253709747026386464514180553686312972581405220483638724199122785725066867140024035670301162936868041338572873160513116459254755201680052405135003365127990478372215805074985007237897545452521269422953818679568323360292695434122079112797739805237822619958662424783103805035668578778637708776686373751753715888952005006347174706610232923204390141142165685366893624352357165972438115585501185287255799833688253112198353831537677876960344161042511442533886520670157595246128693274922485896687010252303507430309972593707019352537135857409099427709467548887828633662036195739854838023735964894129706124734918081146711432905206891529083779135862587733069093480140729108448310919739624452841327321215540695334226934544347582184256679737172984008620013620630680434492116301136756670959730766376947556532706889354045267482640447198321808128515373275402842137919583059391844653866919638184122132447831443301519223163367854941944701286392577628662739908470469796557540072051983085317295588331317566228698881332104040636680357143004849677169168175990704952716973741583134181042214618337195188340208205343414552092415152482330420678201268831485591641444405286368442240151096101257784409512638387168105940545752224911968969258214326507349912734613902371175316913593427604296462018502226592553832177355709134806930658010151821767604716644888271582200728564110293307409244024809241428410568555262105297305888887120304665412653987524028975658749746379066357221183407682864831084555508397307138604096773828961525109071472291487394736358883628029589918236497763960823308357148682652854261941971790803259587950397800360952448409126896016157037433406192422321061902325935785651617659221310624665137694168093892730602471083481415422477738639716909460803137159092831516578203525287040796542613399552461040929856934251097922289356350103847521745440523187773067988961052788066748287987469737680100741261373418177123928441102747914858195370279524228638963852783131544732474522242969999787057714040523850604252209410796039716889959305872155046081141988758505692420869689190290895523355055808862016932700796413782672367754705011516815286934771731724552046045304980725071942274510340210926948731662402103937291884863917992812371597590259368896888497809477964271305641276541030566325875911682329289089093313461131633570783923896536933860222049305019299424762079450903807416050938991026863278381199950681987947035862442307716744242035443158657161556555714331519616124140542914416850515659627062562771436366006849275007720284743754501317302918096762041221617080483750416007637220953567836961957789448603028366944533953640241510007257122837003633704889174928538313402478479605136000337250153616440773439966503032474934789497552019946954200657527597620149616642)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309521907741522755330183682,3763492480381354750475570647555,85080571636512317136627024050283909637,2972668251002507799,30831481137233343700081086729720388,2468265072335000181,3855294611787321974,28558900489820572764194748761084535,2466271569364440307728103641721,3098725050708693626,114097164923,2828570663970148988,295012731510465797989470859,2179001770368223919152820294285,26947289294746269229323600590360469106495870731651841035053426004680315550,20528215269236653302680787537269410,3603145811899355811,295005647204097169408266933,92450862637106878052397510576778483424443593462503,2416685052970198506357725467371,30506893365324092436534248543589106,567352831906550,39195906810,319167042423459685991584507,29517817253581004346108,29517817271173190390525,30107896891158669955838,30108185121534821667583,30108185147923100734208,39846372423455736304386,3134852824983638788,3711348765417247494,26861305980577678693127,31583672463447323906824,31584104822205959607049,31584104822205691007754,32174472690159777059595,32174472690159508329228,353014013965727887467352845,353021097515452191935173390,26566410312165588341519,33649960036470056162064,33650104151658132017937,43388579648772437709587,4143711926126646037,43978947525521274409751,4215751927441756953,4215778316257694491,402469848453916,411265941476125,398071264023326,411266478347039,402469310534432,411265403556641,27452034198080779260706,391704363136410020340699939,391706724319651455163306788,33650680691584670012197,31289353326164871090982,33650536567599693697831,33650680691583862575912,3855534333513405226,4143764709665116972,4143782301851161390,4143782303461774128,48701314078768254817074,4215848693592888116,191337842971445,200133935993654,472847183614775,481643276636984,468448598135609,481643813507898,472846644646715,481642737668924,235322603574077,508035851195198,516831944217407,516832481088320,4215875087778288450,2047375332365407694500056957029581749097287,4486062474086585160,30992789678531565876379095108883273,38223563444901229499216,8600633093964356975628342196835154,3763488852275532137509664199507,128627398491811972173559147576616383868773358834517,295012731618618168333964118,2416739460830457272853517996888,2535609505025602480425011155803,19554154459806832385871187774608223,2416732202847744546635873948513,899405343495010,27747505070471363116819277444060004,19797870205724148533510801257304937,101211411306,111411237739,102284432236,104429884269,609134273762159,101557443197612856434627440,19798018802064361204413032713818995,19797781094602356655150384103199607,1808408306707100272386976409134279302663618676498338377252860403835695772700578727,123318403422882315544695723,37635699906033354150829,92082574255,1043086765749866488987621852334334912883368553716308708746350887710882402478157673574827856834,20203696715578226576073574854595527,20203696715578226576055978371224522,1137511580746470614783996993217666788812770241674646478,32027385062549857801168,2416692306082340262381890442193,2466271571725911845520245134290,3289510104186712014256724031021132467727697857804704708458192891876347,1065688269411912641739533702461904398849618363525764095]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6281495982923077136267810994237111993242615433429975398741581615911569151359440704860657980594440573270781026134391017570102210396264114511875016039975775414631900530556478219005515088062311106328298141747360797604970300479450730087053655249675910948544733147665662539408051975842395904510869960954127787240209000343533226332465126788230078079903786623539056027936345391127195464991278865804786609206546498436526533828379178423206592559170200407321796295503427165309266630916086933959368870691334209488877387642930706735148036544090696105211052800851938872738402618092651392037404428154919446710925750118889925074567205112291592432253013696247421653636122828248529686959221491513089061435781312326456802083879903351124602734901409573707545660713895141166415119368812581082619466575293604767387473190202638622338577730193159329195530917273836259298422702317574930972257617570608252073484393976435974841082106114713134836059034373929724436032677406977296421079440135736013504919972698439344438325315372974915435595304533863946591749758206741059749003537321321837012748940576041364110682932446246008052336730663163741719597478722270193322148645670641464488810725026034001987826016512057262123041686921550451491146447331705517917542286056587353459796070076565461489753042099238424255798044454569619467196254898137352090733119873679992443292269372296798489287127974277758937212648503379629701406497603628358405959290055773914339999858005605507600647009223955419871017506863797980974217330276217198125093989899006463891826492932354987438386522369903273599223626134866788402891121244026915807267740563744671112272506395667589206438322638562587887723361272315782429366268407246144828418210026859914972793193012036217353558557730460112912033495102702984812956584559944459607873862189668460125736869795439457413605821155446953675554297474432727507734091659315279941901074045978451081707450276875045835963392044129966491277450763315794674849965128298850837087250960661546970565721205262652527629253632896339125774389825791330568271470538283667408828509628371967470047823573331639424049433708755607101979040952050693424963032766255350470547149581062062768315878543954285360632698194310951543765307644200637351487141748957729016209020887063149929875350626109437155075159246679799584076007101568573436761163418399604209888458099940910696522754608369061072670610188771998812255121377779972836148987448679465020002469077222950094508795747093012662864554969364427671511040006419322222611613613352704022180562626485028231650095021078669481107938155295199868514826525301099163179195823017785228571997012336769960480175566401965108351947570263331111213126040906401048533529057755671964111238377558742271477436905132069810277757054082034030672421482837888019503476319472661303736695843836470489198283891829106885927645110618520322818150385910022935049525641576815575217519635568309802981038336270690204810119509382375538743104802834376421739447641720634631611894381364241732429327642307049967550232764946680619630388272721974216130932290626482005578284826328809098896783190441575034178621020848496773094688787943398813164852067012558271775052028412629117361449959180986312859831104109342623480976644138099063533758692629204705479588)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2416692306525116163346448127031,2416692306525116194132773704765,233964330687431858985564340729951556677,301058541002038669656855625,3763492480381030438512956445773,459410703171527897864082511,3763492480381300654490598872144,3169357424292756897252252849313,10385851615283155049269660640613554,393640733709492,1181601951116881242089172329829217628230844,26947289294746269229323592916049614536184052878251764488786221047998911777,2416744296976998177242364417314,30506893365320402961618717065876788,547623098324280,4060598090105047969224826230073,3773395996563116707417011787066,3981650504696468874,275160580959274943604685319674409391500,251482546378110312668206552,28558900526089675608296515823441369,272039746142385536235869660,113023686109,3496097431305398786334775842270,468448596137439,2416716486811801317281138251234,2416686261453242209024809801187,301058541182182654751970788,2386998669362771676685198956005,36750256177291491481062,102821303784,3793203032468739777818262509033,85080165988320243955554520523034367466,696982703574227489305465317472948042208754,2109658994280714175353414522359,26947289294746269229323606070991609097381813995469963721114749714427352572,1393966071681343049367623783809180839089663]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6764231459359686963554460452002404935070924124204485802730592234361102604995962688409131761681617585004748452806849302020499244487136973448412257075885446935886615042497057503564237008892361811311091709457761578357793614042320265526275897275823556342751406782010177965523296941177119824585205863233903672356237353334207626643227646891615953814459914609220287983603140580115109428445603551186225133862086856254494712580882412178039737206042365262376953644753406165111088668195748127176213096944483047267482138361753726173511043799077074341455637597735008000716188645331719506379556578161439043476322253460783019788650755912492387654407920071754370177220905715352867735138990831929700210069002300625186306675050895304917782253657415025638297290441354598831067225352088870476175626585890749221425130726219138720523654430635836776903833320710196197221908871603062475551093830322445743913845521151105536451649678657802558786698151339923568047541896206061315110153247927706547121327978688669438767283347866372578713248310304173342855169676715333337633739461844703223567146727243760250747169620609221634448842630897546215425769448277785890674819639164016527062494380127820779752359799263829146536113930691919222763058661642086339331709127320184368523093706415605093447651529358454724055554842799986823441139768874421014145778463321971904816813722460047148677013845941613714296245970455339480052322445821445144686779421255504341052582932319070029493311946095005895646711993513335063287945322328638908924541382952449195204318354191658214774015461675583461376679251063876917518310261139434675809012019945681513151370098697170734150635304243590820046328976503214434929140625968262149263209225362269466326032970384739756033600369957179949261100882394809223776410258817578819628978145353160785079119756957446140487708904741332771769300271076625815327792461267536745502435314873929923959272920138859536878107746628746215929925019996158181807761065186128750739859234194164227005871175140563564128656346371060265548942919892436150640708978818621020239381700901338010299403259058054285627846285587122619355811611269051638576346891757906703167736966283372146105607624718839954511725827754442640956464773783934800469425822627538120564737321752657599981325161920037931824160793425168909841482027697999520471677843897689923740976401973756157350566645120116350190234777459344700902800362886295844994277070974502953242920447924179715845081247333232269670462087995695730854247375836373203714559245102395573590658451880165133649320996570742578628021654027134935380173276542294865374300937018972087529697664383989129631188128967387821939554735030480549656167985541570043683277617791602212188068847718167590515362766575111154763936515654559532912157980466828807897974699377969947934962833870718854178260991102656755582643196933595063018065458464250945521042228707856499722523236358547078590711117460932518981267607564646452175224547889870229404431625899059071259346354620)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3289464025237581693032665150884962711936529892363979330942200193816083,3763492480381300689674970961428,2069121502376488532262019579972065099388437,9679683183549491135212634941420743557280863772,101553901350693110162789917,3723878398533872666537954481694,4248716608564269051576838264352,3405101791461774881,309522645683396082896180770,297427631472515647007331876,4630230433353635365,297428516934245611226207782,295010370129103360006690344,3733781915305984529824146789929,1808408306706992432598700770451124105907567039143256521083194854386645433808655938,166173703189637101787670385428721014343,309521907705489559727773256,110339331657,20690533973234595540424794495194698,4110115682525797128192438310475,2535609509748563508814213518924,890609250473550,114634298959,309522350427347328759076432,115168024145,101209380434,114632463955,4228957926297193634582754235988,309517775202462680950511189,2535609512109710710468713059927,37783526058004213339737,114095855194,85080409416844732296273599627350251102,112486946522,3733781919438559667069225146076,26947666761973187205093023873148009785427466979170719658437955420923959116,170161711675713076072135289223885756256,2069153403604909313643881680776333404280673,33588908374265346747397268000872292,170160981320800461591939052975033718638,220755286114099161334677753292839837158956626107678103985964656478960025671590,26947451082401658074993673093483737406805038468397593129124197738295662507,1897366487312955361147294118801585342906861515444275056936369074459534336086054831,26612432974071876165585884099516342,101211871165,3535711512562530955135843833790,2416692306524809903176205080511,1043083781385244611058715878671925300281592806624703979025955352030613476015004363915390425087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 91111671584935304164373453618153728792853978931515553945913543645422529827579468903147114266119783789626847788711248863660533139622540247905265128576178448850050359110972371705230212382853719677213996250764332180206416435353381085916260581972866101870098110894063903327466080621552806812159167707925328143448825171053130190669835746809999779670193951468297798643097262026432874066684860582432170299082591708215225771600227262465789629767719089584160042864774016098020046253146216311071328021481773650417981995986190028969558611306127314349745964893906071504839337588928248299559823595835410477848467551813143556466430190226374232421608421329354349385374532633362481957227691594256730676099348546950076632734713386796947781775420413100970786557031351310584474606889971891869520870206953504555190381922478421030666063741439828448202722483102281102448258023856241050666105081810757547487078277036339621056393427769158643935990548557656095680090294029494249272665172373323684544717103500271607882850150641122356006711003366633681902198856266458624178187504167950702482557839248235652355962154337918775205678603657855992266342397935536931119207338458841704577264432895477653922110436121610742819408772687082918037743384522164286507889019560078280347032273756069030685878351708364315038232945262997120619665662041275623724955358910358634439495428121992026623522037879494235084983035511503931781564476485428870340384622957153336786429289100318872528181364847898614787524552642767922829425384248699289889232990793619080726830443823757332250615730254011722614003496138632509159959970800914577340619393210747735681788509932347938318846106144545213777525456317267893142993199519357454630690131175295711912443680675713146417635616020531011945115564997501589271753342083790480934671013167100219632485350026174166387850409917159622603909037031332381884002542445402388073956830850576446791264528688702709874584030104187900375241812936794164824846182171515867314794574140669586213524172792387811108228515051568627681355562107373089106040928786821213571153103616023985029231516584991222597031327892323524847151855084670531377106133782678375500137300771622879971748486144184212951912950677507043032155508258328802982422796853413330973618689236555751855880413122279354886068040737834582437200791963423441338835848656946996647543693323125631395486806707695765066964575839304763585853322830577220637976801444336549188942608898044274923449488995980785455794404244450318731541401829116722919481585890696666355044071174225854386505195969566705188196744260559619914929086950458063999734267164212241299204453948543758115272838398433165632698586059524147748711896483846448483855023044656998715118360375916386093415748672743850266011253757565593918487948661943156347756527217070627047856615489495089034227247038831879448007753976896335538689231681239770643186394681172297666596652525637870877569455962294715254534394686518596782707983257576)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535592584787088904005767174211,261155133526665655663466564,95841589360,2535592583753909079911220320369,113021458552,102284040313,309522350427347328489658496,3783299521305122741461758974081,2047375331797450693488095628601432407677102,2416724951801295813707712207025,111949289650,3289510102779930030852199825548743763975639939327898432966808729884905,696978713942792046971073328147257774086378,275167477691614204853775309866681637106,168167139277537778100984269539244153110,220752967127311824740543590937572429299013609139490961404520891351992577366397,3477194569871595941,167502200840368185860295686196086315454,2900663432448317888,167502200840368185860079440819627006404,227992623069648792921886400121591992563902137686178987906862158747865165928919,37339615071783410506203,4642598961923197441941882127596088555238037680001022728648791925038677354770235443974415836835531334408018431]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16158396259664983347950470325377274975953261895692977800480558609736431425440758080930373772223886621257591619824249357947962447395299379886072317394622190731213055561517786653057550920013255772117722609232421522105122976825258448468471543313804421005875677127117359271220655552534711283251319746382308104993155968945613082379131651722722759479352264001322919084776433443297809645973301910945357488913027423236386142705014567873795241850305091898567821575938681404143725296563700007235303386512390538612030902294322330233851797714050767851893818527121589465672230250873043107915756026192211474342880562984734489008930416063474777100628799433312350658354770936020133869168297444130656012249985100913499006679269385400142381155751453467736810158002897890161113164196507717774802542019011012939067140558676873600129838561785550716647969128504879790460667503776495232447602089251651258879846163743715479293201435290675732989530577680121570292573753438857620639206111780722058760932762670974372847252268792299569722281866364848579260964955516185424696984689818749789668220157284852273653568193490314450923243919149416971743551842766851758086397509462315078871941307188480041724611173576151077289097385856502224745292181784388359293124720351199560660323407752293227035479011148289036428748172121780775704139457335645442026910930264485349660944979865369955950665729197241859435331049240906777001586074027822448829999976633066999748556572353292720326100881307655046489717789129241626005082119029845158810337620298121728305509998100515656753156485799910386063030852794918826187518809834571153328094289862458918308001400324601325402485056964903789845548249092926473414427182874187707690293869498473591525558849073604228200980235065461081771981642173070780921856043164312185377278494532636769805757221636481473129607616395247558105799966040794402656159651646516283859202078220028367131336617630288945906834615241125077012602923065270668083970404131796917588744766275239499076901869939763661564477568916009187270869866432007588277297483955561954620074537291586819198711093318512684035615786417255548165384730515955287156920925165665327043058592758587060410798582749424137221291928386252808659378131191014161257431789872116455979792641694044984415712472858197092287159413168196091853180145858416782986390291445572057530297491601426672931849025922775155198486053737657949348748329130573086192520596804480912555821333577652850352094555875574576601219690730993646948320561806337153260646364243514934278068111623970863725248330726284426280892117705089698368346042126850996000739036190221976791936784721615904717050993000569662844183144478797267818437206690440970317541909763350045224875536568135372513155474496454043981661455523641869369797735235422691172572106933453115453004086938627367370705718703423456706888210110774067546557331652015521370593058096)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [233964330687431858985564340726730332692,401545901223939520950449839896493843423267985545491011758325307981,301054408931359562184464974,298635670749404501880969818,20771653708129330552812377542400657,1916571988692434345138632715137577458309788,302259202013680962824379037,308312096280054001072413385,2139414292858685480646556490449,1911588588438081488895001270995,2139403405146746744934171712370,26947397162506515894854507895332550789892068286650902472194771680255089528,1694939272580355949247557016642132267619981989003726893955752780813163256526897454355631709125,15659872394786924803060518091791309,3783375683779422487672324594641,3621230590160051154,36750112053307322604500,295011697808224134318660565,2179001774795568617424694123478,3477194559135063002,30506001942105612290022095569296347,3763488853161065929439659826142,295005647204103766481148895,127329866736474420084733464951019622449319023921185434464887255959052334074309596185959398,110876400615,82955901928,631625222361371146222838969051248666745834,92084542444,113022508013,91545836526,309522645737434884141358063,3397062224620361095051585002480,3377211657200935615718815570929,3909566521305734130,4159589762029295949455062080499,4149686241715012907255869086708,9679155041386680342756943057076984121366289399,3909566521306520569,13738353512688271525866665707454544426954267647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 187037118453271352638511656786111545674877097726544889322697319783145745893282644290225496253736866251632680544216572611802397843524554528415202402902932603569716037430597146796833810875077394935302648113675566060490080884339806055134225639953366838038871498811635701081148294647170783448382277009215976349425185842456920928861532213482538469051878756488467334992097945646604630452396862291412045905461507970009327447531434884499431113838641118416618309990613767493171806515960202351143638348412276116880238587425037652850958141618802532039716504162649367462910137782171174519636401584604689607547610379797966753419555867057133098449613751843171102127884275795359891722944525826610258361840836941214551602786487858743398023342669669925742393685473311807890746086868100901458977928357520383847169128870330312398451497211888653154972150930517963307272469152208036409285529625827060504434968496277007883884564662402046777736943055491710872448334578756342045120684148490187752641042054468767146605223062843040249381465463788338350215182567369634230585879751886204018083043999231670277734815069014145106666694841722027209669684929577399612777635767816383117432262798729456376993391075096230736221533061935180291448990168352332328993222608266967540962482259430481456816849175663091141044802705981411775981288003446078012687752755163694744384420215490146112386096658643105358902228343714168588263308370564561717357604714149883685412952040269071617043653259293412157862725132832430372104076326922652077927055400494207552756423062393316433921179133109287729085422383980897377809852439067413657664948239844151633348358478343304021376159011833686910064146062426522567292578871269693799181989435790262760632013608282810601331591703505277436584110272433635866296088098356218346365915534734813660114094187840080920142035679049172848921470265719904657185553700388981025425754359399165918601282272496557718619661599860297611912130106800862441350689637248139134148234807615066188894994799812530281234412868680531658221477483556584793195717965789083817053935159543476062304927815772549319688385611474335990132803126416767198841607284689561638018038561585641564363915691382792057701127579073236568411448540596365313127884248983770539519731622986575425850530801573611947576510798511806176137791716417069899291115685772326895618121710073989114253684999544548663780435877458405773900921190917593111472751750742637691166691927937088591793202193947561452821951743296160962033321159163160161851901419890948433331474633490666492352842057135469775886357992206538922738794410337131930195213938388376579992589170253232844073197505224958852160857572583207057201099843638431585773058384517056271934362729601517493903656932533782100357154366896300982053723151741406637288333554961235040940482010346561137950969992712902778914352589372323950676894751188791651746391039549158413219814739061533565592587349690134939263661933080075744060176873302073462869416748934232)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [94768897024,4558164037853518849,2535607095586705378292838964226,86177913860,3060328025496574568637892533255,631622565933907760608991022519300987165704,111948766217,101211347978,309521021829358088429116427,2416720114327129981298092448785,111946931218,2149306924869202491183758711840,3060299007143878265344639769633,168167545163477209314014555199000484902,279293744178296237845060648,2505885650621626557101383457834,111947717675,116243078188,543216461880366,268413411801764561581710383,268413411711560621195205680,2505885650621626557118026488881,413470488450011326327757876,2416692306967892101700038302784,309522645665377284733541441,43118491342313097042685969073485379442566333078597,8144306229532218777142908897515315335896220178107408221974645913002272034525402751593191129357418,3405119357072055405,301056917436268435808066671,1845483487605178392549971171175542908037489458495177235870207491208393229766892680,102283254922,696981374102783336583550101968687838141580,3367343204000553657863777164430,4053725690921360527,101210299536,696978715159825763332973810843096483241106,4053699314453060755,18256308046692092417754682300013719,10036538682142428356381533619134124454213983393,2139419128709628192471013137572,3733769825604958437173826886821,3367337156567550485514051787943,2505885649293406934004113480872,220752524660616111617787295236906265716567212855339422748474070400377272540344,2416720115655457686389712919740,642530211840993306454961979872010243284159,1328605934365581476321575620068541156957376,730408836248021483981237376480732336155533114813848771,25070256736320466302424559695568071,2828601454055201998,2079929089491877701313812339920,2047364698541441415170121905175157940034770,112544993242351917377126909123236975873576147754195,26043881727981985266321210938629338,393664624467163,3367337155829644656380692012252,833110269172743580856920751196601244327143,500952141814851964633178850178332608568552,372358007887384040822152426,61149356139072222536005628371969383662,411048357058066173695499509,2047372673909416101696358834950747172674808,32616942341947599756537,3477168178373074170,3477168178370845947,4630195248981482748,516220180421524912612187390,2525703573944166763373861182729,36963327016062352679183069252070034979749348811917120843849048,27585225974511820179247453560249689,9817835170175732827109433073605979,9220516915197674778903077953053615770469310960322495159653,115170385277,5321186725129628328714396392141589020593257471898737319318,3981650504697388439,3723869932510838033847187840409,15744968640374217482894302666854972003862584740,116241898917,4053699299419364776,110873255337,2505885644570463920013420666283,249905248999749882156299348689385987500,3733781915305984538622387297709,18554916981897254793004451798469615983517801902,5397308517429418825196500614753909703564467633,309521760131528172884663730,2466271568035752169513573981620,3377255183991795019451439521205,85078462236202976272443904716981280184,92451085660902388209360285265476507807464800001468,16876836768374066806367159872396733,401540075485038802065087301367337030524499346523738721874400681458,7853727719385574602760597872237624195513787364653693661791113027734309174739641232450462340506974505399197183]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 24286232924194249345931301773894224685303379846527529724305001828052756741899089256262953019030285925351123365143048686371095859952896578890414960109285482061724772918700099026045111969926779797180874504239029263579708179799482034137479177643606018252004837410361406492237435846873349566811203609795934808023499872619960576195887990881107446454742640151229994103239659107965710699601832957613660205463645012154961320832617318957599124868657850747493536933415573482998730774897880009598275751799656931555563616864143773786677224326079079101861831917836172497184583577613531007153852988115282186665034440866084613154263433875099058420895850586811367368700386504468194294528134946935378394566013644796674492252830212767277152497210692739681366938437204197754756555754209332215721815661642173769864595912622556822465940028787081762160860596424195312236685813692172244901675511991021982777672489192279470914040193956362788988928512418664988929617991463530621856774018835271401669547417235709245235016252833342866237973726827898481654022610887134729733645374046048687697004693912938666457858455065114386916839124459537683241433663637134481024840027376512198418363178922983248859166198587132298348123970578852342892847436658807475793288188880354441553038943901702048380522605895324642959357581989749842701714231206197323617873097536895085724599063117594661736884635299178100522046597356887927628281630397075344317383498558814896061094713315608081892860598119200237824547386985113453396719472585676935300496330255274657111969598433416889321294023541295568719872495627198125088465447530062168306394506994766485048854175301819130320676715012971262754170677290859758706122239018383134619931231755293539245405881745536741359746250964501234581995479760595267608760300354904045200400070245292926735873722547496699363597402079524357248245315080542946516804868932647406573803514443973881879856532865362700178402432893125866070892773335390519304486954949422977714281698451732402576198832246200586045772844412966076701386433791942482129085556036158654052870343150757321710076658317822523800478684724633647569777303466772440791747012115024575966500995488129521248310535602360012053286351724246015322958364838716638615875433278294856486300801097322872185853714428265456680369747830272986188012736202899999829713625413556277286454522913211870531596876421838305533333839785770782499440736676553292969597983019300025431327357044491854540800097794489586063505331364941985842212725475513223643716505039350648892350687246210680241310077055299131222338306697296863827836093632637349335391289759307553235684369976089808125662347383188425191610782133762773187369572420296813247346724169784498796327603849509007729000662210438703651732938622684427046190384281449434338733693190740992956132782474205750361634752055234421864052376982858030320366281356412940072136646605476940933908526885288013796855429850277129764599457125192880183793185964600020692073522913733120794391236690361229864590853797724200656042956042617514460505128124480877568301881728632550180137917699752227996405528065157514698036581770418960232561418840216751483097077331748984382)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [49016122474757898842707148641324453949438341194429082108075564,2386991418316611182935186611773,233954512812614967934271099628589391422,90989360907221166715442637105580687881255154032202,3367337155239348846021986360907,33588541916203553834712629387075151,9655298583894582734454872869576274,30505942512520507894589773817060947,658861771611115520670695318147372310732377,301058836672367999632580186,2505891698350282044397877730907,85078462236202976420017857306657693276,30505942512520507606339600282033862,20203716526244156951539152937066186,4053730104537194187,18256308063624138000538945099701966,673538885160910845211457690312767331152547245182820061,137392037848919196424077064078554914937879530315504,26947329762645071057297436025772936469452032130538090636789581888302489335,261159709220025824889741102,295009779743183624014012207,102285090608,3377255188124370147898277371697,696981374102595169701268721568162486296372,309522645737434879845343029,309521021829358072054554423,116241768252,3377206820907361338047855206206,37340551996459176795968,4269795122701573954,308309292032646041167404898,393664624664422,253896560878414829542285160,259941189976454990066982762,20771713123204816301605542233120619,1393962083753946938481796895512651570552684,162183341597361016073694783592749637486,85075865770822368599975559560033869754,162182367724748708061852624391780835261,89160878097989621955873722949993244981464033009599,4110115690790947402684741459905,3289468965567731490794074348066295857037107793583439165145532286017483,327668424646605,696978715159736629234064565714914112053200,7476818428950293101540816151329717383541759279149146326806892516203212002512851610278543587942397,253901135706976129444061183]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 28293843543391604811540041819768090248530850769109789902516016759969662632517412314492451468035178826540477562733333235674219462095185581860204980908362129441580110272690075470473731668009278120185151686820976161473175390058249691927279841080833740799561423930661086078273032537037984731124097317738492656536476906671787314482790617514372546293389947611000968781079433803748366499999025025006604574745124377193472600906282350868068748405382366172474047977084388779017021624532533771341418909374119055411172117165652437742261814732307701500836569526733612370694038970118592962880668598527797360564328133891510917726445880111710289312554495830460376344968996197542297073827297816280835427963631554334871288274427784364507534247718433260111389007120318905316738739923303199276826411225942934886635504480309389740672357788829926661300640293896922150168738964227686526138736500102430364221781585535731910175650124427674909729784975959657798781425066954295300032400970900061077417623391557060080810197182739308732305796608000149421311300043927901756049370025100775064046966948171097574357894153930398522899000478057558552363104524261380729265670268796540774292775879460095715507033487485563558635533214123544970863895740922183445320425857974382073609710371747329510039538661660823691209390425330882777242832719755121141331444779439170834185884575469439752247111157913120457029756072542813866094444257797681194386136123280326012895616981860113592294690797345089833700383163083465778840592438567965919229243511600231591249518985941270125450557859752808375960529661618273646812863037347405483560786505292750547253714700971855189073713427667634125447404171105796285117140872294491423946306810260918715064609332198079530276715304831997364570229929044355877460232367319404701757759607843274581692650658808809201923117595606240192291968624813815561673466014125324447967340745904611873453838715238194337532339624049176695637858552736218541677363755278098212033708963251910422879671771783659304677976030612797576697187294492936533110289445875782874637872171347666576044379674003678052204320396833126845894163857180242604976195367965429297130499694290281524161803875948666462485662778482555344861096481741520146942273187981918686772281111308557094380733290241377328650417350009920054747631901050292534489820386208253656886915933322443841324529459982939547971028662052336765748536729982076315230678501034139799838375600467132379601047705976160110339194742787100249870607212328531517421877776735996614269900529245048031811976908702638185093360030715693131907367476867513353852662147870461809727337837907266514482181126246872058798608853779942607964905190593673461957948208958853828351566413242207886659971905684904961025058946650116830208929013169856607145486780572300659828035491241408163413582148436284754233719032888414736046481470358730784008768064213707080895771176622777761379577931478810753118060967030142588307785482082543690996797131033234382667654892732)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [189993595023121325812862383960904689440376322485501233474588857973824318578693,401546302958429613878846587012520667515690637727062687065596665881,85080409288095339661941498308821917722,49017127974455015266400607892731439638816556469428544843587670,10385792148216774822712206363861083,15255065550300759433314986623613685945437200481,111409930340,91545706597,80425352865410923026498103261363052648,101028792468096786228734916771013337199,309522350427347328490184816,1225160094902656701037130306925262658478198,142234860317601584149933623704369635451,730408836828167566109301967579933023911963176477008000,2535602258555117275268959969409,3763492480381246631094869958786,3763488851832684163550658044035,30505982130228542017157719531495558,3783299521305176830838654836871,18256308055154573659469040882065555,5517630544678724921492382235320945639004166451518493040791,58492928645972421558100986090490568856,2228535087975149991943422386331,75532071616297486929004400630312786777411173078448612709245094,1667599697114612306193615143019314790862969990289298291090631703465427470469341377,2466271568035752169517869998275,455773889440793453876879556,28558900489820425064035816133402821,309522350427347330101256390,658851136975565636971691910924628455465171,4486097655238762708,2466271568036058535243105214679,3496053900972332122109131497690,116242686171,2466271568036058414288235176157,90989360863655052754454819248204713129536509747423,113020543200,3289468959340160011288179112132648209746939370295641369110471795450155,162181475328440330828584928746172096816,742384381378294090350869917100147435092179379441770812,233350430457794278639739199,24738784413289119869247870960526646515729502962576881316808442028797337932,20528274693979708235415436524560718,7476773605702679597002729869979485862742379521059251581884017081904382382219828167167298274468175,2060165571225781357523743842643,2466273990020038672796010553684,2416692306525116194132773708124,2416692306525116147950869389661,37430851992222044366188922294849503802697503535463171790016294216491590570163738463784915756065532958039962165616,854888341061520011151939620383784455250298,528176061775805911466235863845846427246976,2178993308330280545306609066370,32142316681950514794732472094107708053050784214417353508102539,49016122486750985159186559335345942121201943551380596292460957,5149654997512760614201585455743982423928753953548259697055,528176061775805911466235863845846427247013,1225159429233894267728608712877960985715121,2228553230422868340097043964351,696978715159706898119611463301403809292743,61149356139072222536005628371969384904,90989360912665019566482039504726071855168882778595,5709344704366820958463942658111237387123663332,165506411576917374084186690055894606312,2505891698054791874441326797289,115168158186,90989360912665018836077585103222146494587411243516,2466273990020489103136084238846,1241433160445880415264949415989647581258239]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2186742529477121433376027628696923798228258613762995562653596885913568753690045810185811157764782770906234709614285787336444600297049318586871829649954659526548832514477944459321080619598721546063737276957968120631660959818010293891233710681371192671825826519109862380300282560271706648116708124542928643723339937280749599035286405375525098255863468226537140139436764384336739955592538151256844886851260441697111878440854149883995438404266011631278654426790610444786006987775297663217408686229693327905548082056853568755322516101609918537625690901081235345592111055348179405105827913676409035048754333922347928663387128899396631496346766402681452696209627234318172470052613389727838253442177250625888933565243256513995611945950574873891113330476304628081297260251033100379835214331636054998860581880175630497133900823404169988707904892857711546327586445945994604023095046370936696274259319436202644904704142820792089943487954826082549978055633875663389319485643740733704480278462782744835148627589752182751679328503764287631584898818033030598617685538428083630148079197002703478525566217335559224988212966932844978423930181961619360810849247451379038796592591261756868983490371069045036012220824676915295360398181111838540369032953335215121713913141534017504660415187065727004328815516102064200189066089764294999174172653756288704043423012975106062856404623467797675887489729440384850586013663543647027296070432268410170907586713266346318233030302475108908919768473661821558315988870037013119668091629849897627316057011219010222455672569285088817714542283902170417814132280388613005543111360505743273746342506423417233972659422528530463386915561518067327589711070226765021481788425763896013457447043305427592531424228432647094296158904892994771361813678692591183841369330417671666964289978868882778055062327679549740069144736724853394083091856231136425404100256757041149475254020426068817832348566486095053865992809006527900366964717957056404397099420303244698722468638620937268568640319107120630505366209470225666901957237459995734327877249766422657827052044444010574510036058590649703378824581748585047286770557949638177037280033686764950229642705009679087815199950981300266279919707784153368618202364441737250743007070625962852422661120993932506917653701441353786769973509002301832328635101358789010313539219046485332799718493452383187574406939246597632544426358643529948631865935174705992487660021453475912569876077512243792696962480637013538814240191995177856387881353370052319907980028698725745385964451814456687505474691600321423593939888656958504177460244383617554855713450928779969927576825870881802535527012130000990693194824917419848418270516525272761494810324438738312875252361851124437636503621231897201217090612153115869527930149282332044224296000922759583940569307342496904578424452065856545580435582502812576365163751232029781509553835169600986414491470486127552400496483906907433935066885098469990153419057266937723079936065413102505902325438329396517846767196676037117)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1372170044585303708402339811307051012203008,220753519280542333276116780509248661110044164824024497995730020438222299603485,994185466383174100167601659988894326913546679245104443689688318969953654374956532757690720879,308313423688925805147923058,20203716526244156951660107807105666,5709518950208685319577882329461493187517850243,994180493150810002301180106166412858705145674683596470212513914330184722779986407423935390399,3733733552221550857218802983616,696978715159736631650144885105955707691713,2416692306525116194130354840258,49016858192377347241008845682380864375443078229105288776655561,44215688033303393054756238808523593282693672608466,68086323139545210080885084240015440948202470836165033414028700766450611670494877627984115286904546015,27389418987837253052310245352119535948838918933338441129455413765308293943,5397411977226668240695237446952129756540838712,49016907292103973217953560206079672590577151345599246720705340,26947329742895600547195112170668024634056773364023013115300056904833311559,696978713618332922894503631139159767917394,15057492317627028041160514697777739787738447754978704053539542176091451639403890647901,93547211888898570501185469750921691437586031190888,295010370147111160102134633,2228535087975149991943422387052,36678804588446077273370661656488738290226026505115354365917636968647395063459604935680892911893964721475138495367,37430851958623685682313896271341873802838615517263896212568732017787643194344061016298245283195940428324037501854,11107110622447792616764323315537388007411819426,100364584167914002897106703180253242280,8411443137416402275090351966280019354758505288776282653953908340882678973678712150507989619844016,35569466286038946718642,37430851992222044065705742441627880517214765077074266667612248506573376601117573754739475169216613498823570236357,401540075386950107983610653364873377347267349929266652005106099154,557763159426213855530600325901763258943416065603485145620551410120644622520504163530463650310388560929774,220752525415573604525674483773801123163398560218828019857261279778523927159807]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 457653914798402708492315109800040077057357204946187691087592855818959739073162546978707684204915672544758261093335571797376563622170409245480051460810035526409783252066155028796572008159603854383045141425423945801070042980523990052078121252658674015711352606691852061909954402497225174185578174662994236709530477178986827461297458945480525402571510479495962853870115998121578886550498307457836035022736079898292908643802427911191378145847937366604781859016632173568549752017697487718838489954843569252999742628299733600692268586496016035588731695078823217907017302323918074559359916208648421257974231033104240811993985556219334373409819220943489513610594990434531811297122617149757915474721167106134449684878291286246527465537533404379215004021899564604714514785820140193097192290511269872311552183446717287310702547282996925261642723325316564874740134926999414996783297050095956639038313296011256858250738153561604778828963231516379162232186685494627492434901748579986288756136521915288313918850016225105269387992803088869037030843290332504281156393858552198878614053000544994745645822113122146955365531560605213806483361337213549916281828709988257833741159181898227047528225191442424483927526610986034253575171426490084951787232046484453623471107910694992861155401436705260716013099153702461393988505700509210701911049184642493063968312821773594147943695558904872610983222460961146841273077374162050518859639225998898207976806254377724289390832601407903564846091903918660133111844791765449069853361072120970940816302202733676009894127555541923026245666797746494074935916449544799238370465912891605795911354186523001543206322426989810024405176461199890389005937173249406969510957370545549188882709861022993214388840028576781912720174656828580600752842541848180002895582893456475092572205344932897927781212838151113630413258513761565178921775203481120152143267900506342518069873150883728193849440539915479619287175533058334567528375347719209245795507068321011246895412365894925758040680857436333940934157405975528582817508217554220405815612988257431920777512550370765325413400071182216946129509459106032429803530969932653468363636784928433393913989395462632757986424236979012307113534599859892314049558433816306561007251198836470572495715080888113618210125190590667387246633270604684078291240335128655437168065546887382744407801226091562920282187277548726800815137788362148674604671770907054001645032159864906082126564862409241537217879301664100235214793048920202072868782482980808213427964631773069023761017376249218510481018906119341373677691899451104292668383468303137395425697619086047582517155265724257837376539561787554708399789290570757170903070882108072462533536171586332798816061780304039327466202290440005493343494161572700129287918585946215118352334484813373222845126667233539902479203466588492023975097221665522595148726380839891031565023519711229)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3289416284712184035182225474342682311718683174767527834842192672892173,2822658041669001642297349121294,28558900526089675608296515823445263,28558890615315806407566541582214416,4323598591941190929,4159589762029295949455062082834,18256347678913287934654244387071253,5397411963268962988569475304941016887807321389,4159633288820155353187686032686,696978715159825771800767841024046118479190,9858089164411217491131970223551321512183080282,1148890979368570627246405889747279896257891,393664624665956,253897151210256208181929320,272040188702045547884979563,261156462124604322755126637,49016907283108430640013050091151814135807737442687262833386866,233349839621496987994826110,2149306924870697767626322093439,26947127515314587256389759632455346496674474421189629608426309792167142843,26947329742893792741910286217552644534562395755224085246644258123767129588,649588160320855553231135717588944615890829569757423103]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 417516965220934130778183306077687025857071070244635056890259356317560787002731903316188407584074467722778727038838275063025145778540191124372961437892131189425484990638272856564528258360328768038775793089737367492465808993934837719898681151595836442677473282290429011791633313606989171114872886540795752114594190688365289368940897683885913558390521982950593364141373497510733770614761332342750551634565554314349663695338593633955090893825590874511093553366367192670897787270703544433218443307896583656505567401190719541304772332243151687122006303890728065232794416764590587612754259143642629128672929415699161090449033085124470695917906124376231149027545246556045222790216270943816060067919072264046650898996559869084212559914625056900454704465040081100844818403990242569568749003181261310215090809928012229882365056284937995663058768346928126751539513682154823161816435795691596227347462560074353882939873632830032754774105636319007832507691126759849480321328800978905034157499246140153010620572064387701356994414536447465431711505090757312057291836097364178983711431488288048841195684476330946078480996641143830888831347739714980497635259276332807859333814735410652720147540885891387836540917237464990799132858814033398061210925786945701573484864906903401900609487487756244359722105198254531145457615395948417804495301066528863576345890683002368690296321922852176993508775970669742721683013985248489654644440069145910286129960523875744509390580494946608641491795260885256599246413500211588365903869244786210092901784583767336245452064610086468342541821335323060716369975914456243683850975367493415845390995546435093936569693512545851927823073528856137544000796796472631896416165410847510118866087037915965450579962597184154780975613190668461225715431556967391123456013099527683247547356958079756236812193633049525613927615522624057125496926123304413505074012493500995748268648493136335424657274765626865187398042486955007043498254432902088949866965186913924263358386935110720587475087266970076761620406778663562203829539745150319323770430527022976529112725004934607976488803501796003121181927286172001595531567307087556304498356459390043956922005887225719985589673215554139572702175539588499589111448458959475504500831067111243981619454324360966262720863693452632634903740398813798984753517481123765588496091526033977049209781335094315559699488388361834364622726423689072700442947302421216170895525018033751876828619010645038104865744145187981011655010991401545315834728315952562919351058384128751421471373803445712554435948577654916517328580698995013398111445615490451105495827510591667975739336362905161635148377567008673864179584871835028268363197536001045776055095779737606702132640095911580876688487134379606663607588645726470054170769779747263064322481736395022339329303741611259129893618215399245292652586893815315387180999340967369875218870206233842685)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [730397141692332933298110158041032181871080381553485330,25962752096817538851017276966020627,4630248034129552916,3855518929074497047,18824215531317459691448955432085016,2228553225847085059686940288537,2139393737724686543423185102362,5397308517429418825196500614753909703564469793,140245480879952466342168472090707633699,658847813905863394908552928707944816977444,4125695326173931045,3367302095947641991225313732134,2416730996874286876257057121831,5983536130425367766835511132771233948543855438259376760365,4100212171067032228439365920302,9220516915199102320636307003103454759391935595938707187282,1125520324340097137647923368559517553601906738110146138,3723878398533872664338930378333,22717170371062338806881139238250078,2139420337929748923379275769488,78433863750121253229365445259921335955,658865094681134689895133317838673648690838,455778612383807453159630487,20528264790463526527589667382437620,3138904102412898656251250532858979309158784762307140003573,261158970269176840963729142,170161387157154585189711884206973069074,2476164204180790063686679865107,2060181287704392399250813888286,22717170371062338806881139238250311,26947329742893792619298670692243930441914438547955230319750022735780423557,253896560878381844193453958,80425758513602996059906582206388774792,3763492480381354750471275685769,2535573240645719407059767666570,2535607091896852215377641351051,90989360912665683450164612871502528434538792757171,696982703573930343793219520547930279126965,409780054101377398873062101692498722941035788912999527200149874619,696959437215928667055878524734971201333180,229723652836803212342011837,2228553230421985696149980948424,745384844596557288128993605410610756432183228719310807,696981374102783336584288512231770889922521,15057492327579567425717810272729090813730106353828108342617430011750563124586559973375]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8453271573807371516144991534940313365311830429300492366246426783062956134751772322989425017420271371625544509218445756656882103417760675791726021821543262216157970220691258883913742876452028145058743805785724949623943958329595216489007124721589330292213466173966040331468065395368377428869419562830489248677562002403217355707272823617198181559774934086822376367962439046435804454498336796317376892766664859371841801880828577042718608659636635600304185838451504121011748240591433331210191413267713342994383305451709823106467236879433738067278399180459478761416084000276778034225182234946920766045382025381486948936810680227413999674167004891215680765769902050729095379841363114865000485248732907696089406605020986523464447171276402405146103777083889017136020387481273318748392571789835038081754102176311233421722015174850802409083971542200068147118978482210781878093780046722120570825411311365000826490049993620791842820197718877669472428762847872133414755818567338660524715753882596964841890068270319445778255348999433757936396299231108238254209589600751233176653604243917396365028840614437969387724833721646061027651008648424673154513377788241880200829584886452528854692450588028080474940647427618457600233982285677726812629830946317527550325235740439018360128521533048774090374545888501077565595426982419796877222234540416869517823610571153595879663147656437145240985935794515677541315666037502747212969956144855607915523408653879387592655975872967401939784495978476913186842856215089816488524763319151898374111403573310316797700927864495672321891403675685156510755501871611921748973913101839686961343880312501333680487145883418182382815585307424928713568393068610518335588612449709712014658808164826809145402126104801319798774258443184071683436122253571626986666817738575273388317850233315637906575377244241985679043765359817642167760433426695404786502647208239659039147133270604393264977031145624128258578876328902713713990069148861549504597083854088756581238152749075485701470707749495565954665867129847679609795028367983554872618742327354460795259169071526775224515079094168275122927300281554664034880675165937361275766585630371817632910260441549613133333714143331591715108610692977460608162041833842948059202576281641622698169061573126341290132910561156385357402123645612531895947960922623584435662761416650691169265233105119257214107506139619842449801724644006792743844992368380505679231472113277935931104014951826188405156742149141860208034713976131560434820407949173951186515088812773794716316794716602836004807228861582226698331426494042191011610986536640634451167972955406751165996427301666803725746506497402613935800021681454142395662563286039840055943942505673028532517723657480283543778547226490664917758872268793450655883149065680466908923621052595434273178402667068263873054244530576204160788956957031469623717223215904625481964863528594573806083492990922675199341192748336672695447213249893704173746432432123440694637461500481836293776140585815593781848623813629)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3724005336778040008708385941546,2416730996874286759706408626219,121360530675528094546023169160728795098779771040097003369441386647576155939002702127999318,128620753196453763107427412763645526889897198070104,76513323353,2505848169197843091267099699554,14814510494035385635875542665923573251467713995973406268118737190442971542084544768457,8411443146866029552682217094520326697624802474400809175177608501469738496712815389680690744666577,27831130734285795427774470151697891661960884141969775364311429333140515291,401546503163641106386229055592048359126616436576368353044452747746,409779651680272411760548000911523455012023867008618020477848037871,517429106241139541786896880,64474616915991933142380636037341391348,4630261234711538165,3405119383649790454,3289468964563812072891872654970840362867214533853483473727990170003965,3050432971794649077610860653054,49016907295097130176991571439507656658406222359703347622455807]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 741069006605503803602842646877065261230601220588072266224518836416405220721584926499625372833488724425116661868579353098891586987204504594581339636516783059227495164652174195767284129954922616332943088331042042686724891959463329476279100659069832337301550229880149226274625635523705915254600945714053886392841318136037808144401237198977884438453691196919749927388868234368028259814032175162436480382646565476462126542309543443584797427026453872460564791960193112744602204303589699686655621569111401021205963234869959632334161436870288765409660339653995047641955257344841739859487039096783014134002799711224083756306918070883383269519292599837405348671220039838722674445953819825595575636684361298595290465287420460943113590121208912083077635545724647039569183840650010614824606819929421265329476189286114764050974411941380183813984694437509419842414582197273551429424494081968032448526418299596137745518627389190943611074745945556911869624907433411583122216888534867479960666437911665527256818128291387702648764434156653224882619386989674095729513774753386898505726123951974773249255776144003805984508650434591350503383920131787694755111654212507231726370777536804844688576405268586249680736933138777405063228156016425994214223331912967970709209809286824017053887273335052678138359197990518703149171065656846645980677826044973081729251294158488690230496953460878811527132716593011163061143971458177107892872341708380511173498147387097382125329724768240509708616014956044708480854825683653158083118977071125844882875501002094115852023521544430742753249442151936364993320567574764880758579008683536760505623603696828217643489006821016547320483444504320170020926002849625424276714572710343948750789073097784192479471802923514755131769139844215838141328957104978019548505181780547631618736068245263748970426402514694427870518799608918861819923303531382604599423989022837831310581594140400535772810504083615559252614759098893587576697891739411666438820903216855028138964788657425235630270485347655720175255590425287597487923497364586313374301213879527792487313742861620253992374522675094981333175181725227057555791222409332026522864009615835249876688136460760604098021602690494322659695378041582954589672818709588139117495521163646315478608998714868415219183681396340239492245068203139788679563953550231576079402580318165937487870541214411197558302389790055553470917949161177419081951649942753898029196737688579578532724194980260801398311146533337623399814520076118347504102925908409159052799135510470635507505696429884120234764944302629682303104911855618150629825733554266854671352410586006447618750641614005912566519342539211079380266777874242070025856281267251785840427907079016983737450115062151906093519602868050075953332378125094110991835618115924349536915895601918218391392919055570809144165847945950360822056651017702636)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3289468959338590466457927706737381808331471825012944466689520449006469,22717170371062338806881139238251398,220750868605457097999600636969969907738906284134803967313528601857880712457145,696978712888096815043700384670390925536186,1181593977776820612709610556425394759019458,85080409377229438570808282338099342276,1181593981022917380770916061015327021607877,82219146717755828888140537503220955548693618273266,1393966071031929546616231770352971366575094,5608090204347944972736487850826521936698952897441992404445516701379583]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 286524308391910411323922510970343916759887691656942634061284024223046864172206141608765958701537970822805771011608635193398987552220264174744772670429390876904599800132220618386487157994185190506187072470141769205858701666878160252118101358810441272952834052184871375559309400334673139706586058903210713310332606368967556901311444123932477540252379395293841280239642865628538967690735047651894531896833183528901913645229918251222815688266766083713894221308900600462252662859832120376411348181749313649745743443463175712232894225845016709372644503844591758030197856072054345410505710448409439151724025772348859330667152882283530236160530626314260312809655437847748538539265761761021525780618690012931461107529898569508474570599041926545621042412214290331400039293513107291392446037622713768366922868691716363419145730076714314854877557165559755068025345092443605886522968607801990201271504455435835573971802829837078562423779563986498470543500460258998824906809707247506112591017196468697693390981879860759993860051473666914726995660698247652002556823210043046832418311698202234540946897356125917702582015460908818342589317810059299715454795946669467236124508304852399958684425655989277156687938166040394016526495059966289549637696114451456563541347039597814369062828838437816970557868998075012522434719249064698372175965073940266536438095850271205852638352936929285655689467287416849132832781820115621098157226252370488864231197788387278621061726887539567890590197189252811415678898310629604646052873121421884772874190694961074887612169121385543734274242458297218008038591306081964306543264123025405302098132359839199077442813954450128394380404711346130560968705794630709053694014664302057612338387930748972638475615805758894066112505339664411619210310325171923110746193919120790070822389050767439771300239485626901008615491238035115091767089478110041568781308960046978771756972124780356014318913723715699356505456089157130087192844517723230733266398102173980624763539684378556445659661129293047706745970265952943234516847158308339817226798174363114244902141399064937695513491722913187050847794242059537540038920060926714033838143594519800976753521119889030929849916341094465143801906462558712545672717717309086181047204657398894245178418126577540273661948706470503939595368867337703791023354725260680728093687580506084833631727585935641994534770386457303865298326356529102972938433180400658410017627744060469000294295746444956950346252265581665007563092345831348854377229755774566731641338510123156167845318637113496831838574301450986450655776834723876256834357601780349040204009404824131218047465144206038725492744804868526352269693674637984060350946986114095165623536097794755839803347606513339560799277973671096274235214939708973208156052409116699355746529778493285954964944146141553132031275286578922050809797785425406)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3387150241382492785279350123534,4486062470865824803,551988664085541,3289444276770230648367295382199643448073897083974959962991570219871545,2535607095586705494856106388794,2505885645898683543118743743803,3289483775510702673861756184905089939360252539715691320060143787617657,1393966072005841792354512108599409581010305,5983536130789985097839456212250880236412278625479040478621,9991915442257397682466095763025610811229515170,101698030904875925397573333883887693220,23965559613527127376014873338820360376616947583216090781565716377821916626,20771713123205406849617474164927957,3405132584231775702,994181487736574441610923966073145249588274981869150093984590429124085389804377485550406643199]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 764798899075191301194896895774346844719740961755128396387464746229959007487225301054324899601952556687962483275035227203355975540636726709606825052343998002289550119145428982117412277682911501887040494655052641533510164046246168519376153826644546645702277544300046232388783864119876037489806244380338807626995048311901838362660583353279467094947627714575759068465875017565067480627626494275098800755518175469089494395633856497526108576929626944630935179571306711017790658228910649833666546607634998359918466713099166608638401983151447223542629657987508577582973272322981118236414880090540144338384762231082369928063800391802312867041713588738941837774247777754236016591142149260354878610163761559230818864884054540166480330708361437570877227940852352172849272142228114105222738717638949769317909524495043875898572033099900890008154797613301205550123339293698074362364361142739216733314686939346979859351289973941749261233135824523289570243447994722145387652012792911268055186437436222960116853188941836567353665066070897605500941268142063664816247208749000288025535555404780256379742443764516323937345570634020751225563794467932486180550333494143160865776581788593113316236595981811190332278935743830761892177485137272432462149525616745409524370365143652021296587702785591956694334904633141877224331811710107844770263074949983475308307476025128151809323869836546089952567476876487559101609547069942511117336662341808914998948689787794710398361528282566354313560514724338978065504046647433867567802188417688422263807300923717947221263884725512935539952928635491684614453419816111844248567520123700776788538759427099867016556589473947965053294831140867366076174313575735828425329644352391742732885487739582314129478846614458657683505649628750378904339257243692386755027539166632530388554892920016255312199715433368226895520865848083568598699238245163816861492473317602435811165395462063128290263610360726978776168780110532442898229553722766941870751255548300072035833256913555340095793571101077894187816073975828693982285724397794634878655499992989401634087192643549864756391522066527284562466903704165145598700206573117732095405440446479231484828384593371393604132697334108817862266346781505787795101169377407621726717034543392369123896002155619768304749327847625807252868714123486283617073660250200740780957009007669169714615845760678289352718125983025448985922437036404989234601764116981315680935027924286398265529775719853693743020739209110102637659821453707886995069824579969289479483645152591967474422366772848889566150361889717175912162328367468403433490316565627197020929445693545356691109183903601133418802907887394047896173025274135584182829730976815364377866223378900053376053410152108192935314558030074993170927513953453800935642158482220105879404762660298521651828955951748059698784973582740783638385132)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [401540073817405277732205258098471961879722067232364231053759655574,34399838300349620723728113476447898,272040189260608449105833627,4630248025539620550,3367340786149004507199608336071,2047364698541441415170712255066095569481416,205376111140952779020607747143664021198,2139393737724686547821231615697,14814451179530826587300050051154140897024451360553903312077485012771261753935924473583,35274390528624593088240,20771713126832922124148122482257652,85080409565408419409273415886410100478,3723878398533872664343494799105,137391190420599654524171460926016194129685206806278,3723869935315049426208776007438,85080409565408419114035370538346458895,111411506960,3773395996563116707419159277370,295009778626020415356710720,121359984129440818642180115019766801625042067030481388271121888370497746981035470580002715,19960169131705718057456368527978399,298640689741153570307321760,2416730996873115801805811003300,500940842727612975655387475453718418337704,994185467293800140683761670405527812816399836534742819693162458456558984448238184315224240093,464033369698270,3405119387944759279,259941189976487975415820272,295010370147080373776560113,3367343204000643734258934493171,66718623940598645420122234627085074246498571970527220866013539829745483952126678447046526311784951807]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 221440603747898869494577027234370101118116534521293027399988573549543236503694435075890166323330151541706310328707205681400830492842477895732669591901181237271305824530290312821288801367521777149060208003793132054528396721638436637897836822185645976797599402423982244075347081510562265182431546530907218287121472337358217131361835716969912376806205453166007127647247601500078354148255031952240949344572593662957118433290967604088441867268189597015009384026476231226658622455038928370424711896606487215163394589005577277098943599253373450185017942789898814073940244238124376747859706116366124547577653910144985655944415667347340070776918157954872521074518989421788129843438853845717840278239031654048798374576355991609006113442137995207334833989745188237816863811266509507635010467994477524769350469062140036439258440399931811876319782609787150440671160649553005015667041080921760996008706711798284262738537599251029418657989800414910762194399365470666634499867766209939975340150074004363124723675656360622852753670431813969571158642193232297819704159512890197470965563984959537355596953721781751365954762440933310882507380055025425579461832453578958514467723579952117396163865751158433178166837279936577978438653639943640781199067427086170513451380561390638252051457431706704305675427597399246154792985791491723960895081859770027772539144920108599519691762640181572519742289001734335858388106163128289211240135243111475370354829751590059469600312350973835462007507509119603694304478535599053307571823216733842686331988324945764811276118677200336951199355261947234578324634046827663947556655144504646208253147428307648384210128956489117123664223455659537828584415755106331543139561265646564712601244494094239578640821740363151013978224273595493120845774704592605969020327779585338399630061398885507724580000290638147578208386387594609301881679420194347548965404739970000164199981010992001938870640687365437520077444020070300795841443307644302235890120802185028411442978279133287805252720117985740295025593701688408477494087324645481670121546881182403717747096824900014788451618085628246139044156030294165508962213265685031183742688847764755311076953526629747215784263850485028385043907746957713291561630672166379039265878086902147360492654029958568633659163545068685348404826827408113465981050946181687668877048102503038012717952787494569848021099040153891913569115840847793830619787697298064608399942566293912231202195317286757165718845484747126976715615172724049114899797091612416337891292580054093979542076233409150320637232296173185110647267148864294753086326475074670538383916688975675094506173861796725216258048485294411968394082755970405606398359933808249748539330285803145014499233476854652362369948076141790958917749372033939461573019030372208967332594408903974153617870356497990078147219432856463506458242203576663149620271096148619813064770216393225110599640168404326982029808091417720)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3367308140872104142332653875253,2139393737724686543423185104950,220748990090148401998257326098574940391077425794564343747069219492403913863223,301058541290275644221698105,1938453072505084509250413354152988680794171,3783299521305050677263940038716,3060342538067312797524101574723,162183747275267284648992891652345475142,464033369763911,227301668694507496554770548,2466271571725911823529207935094,85080896432395980566785874392474595545,252578308395567444243251493329087115483,1808404685001321598302360662538283020668814575033554157800463179560335775031800109,2584973558849151643516000022838,114093633847,3773395991840173693419876528444,2505885649293406934004113486141,253902021276796855387795774,15057492319434401621136915576192653112294281824667298243607454071168507464979415478647,5174273840196140618331341941049137205503996286,25962742186043669650287302724792703,101698030904866253400720606491784393095,2228553227175809090344280797576,308309292032635029942907276,2505885651211994240328923132310,295009779797226819544527255,123350977080806618081135490345626958558905111864458457877579860527345749653919475683209683,2047288275071379202564536148503400390865378,2416735833904721923633762578917,2828601454055207398,168167139327118250309228221686038016487,123350977147531812927445671332272229050325009243974192955972368181289899978895692979679723,2416735829182355440764118413809,123350977080814763135716712514430168773952025712048297338193796005711491555711308416594421,213350911158652800849216742856032137726,295009779797226819544527359]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 26496052993317941061128665876956113221046998409895406597299332998865743021931376540298515906914039701211347347135211612737643896383510274211760920130813111766452626832242477360210682472345781834289437199482594565426653382470046483683592502926532742333920585906128170028362395017653208237584311320386592380075209781368003801386716647002990853055810499037791187517901548431607372518280688547276203026873565628201308285384588315456125004265331118707149297977354516791310527991414989351357500031615225194545209062723549860820438917127118830767415128172378043566616991268430766750971984788692167370330420561028312067602218454512006562110813489781156424591340823142190590888197468537586410014067347385140556527670201206155155801126317913562409908808332642859202849111821373268634889469919948208513497380562074287875777664670298256586641577510450903709065244062288320388514316634220592511355847733540745408099025918856532379352645610351145065786142866364964860452742180350754298229666926251297835944858336140496817125154265095292840139574343920068701574171414755849598406245131669429585591501547768786566235664399079320966270516414722251693999807664912660504425632056738950813739021182058911105440802889661755040033621593292295128720690582363487556399281144301678249762643061094540354728489797874916509823616883927435603549971822217992020258360862462614464704267556593595888898698733633211632326650014954925111993379834681840668330409146616666040264405645291235422388543888039253218654292386195333951189604123379305636793995895466258965249392606075608878033719310011991144390414549689543697661777908566969714165709261330886809559506786390515542816800565416222005463421093544177513616080938107963237559252893525787539241480284034001232005355370774776767389030136853947292494620585914103963293843269865194978249561350645125730324470540671905631589829592758658809239964078142455190306830914273209243047421872556391460761357203727549125066246017781858284548282549726055291982155745375869909040011278268274789248475366936757013632733817147731726221675558423789704905008578622326304731902502323131606701915168882648976707279990848562012404400881232143436654290885758731062709270979253038961013533814047184165851327157122110379762495208491202749733844012568135942957494056861017560306676627895537890323433513999670044278894201412432428939304721735625696928185370932119558733954153255235038836334929690630022369116208740539645063304846291185928663401087120658034627267224416976974622329739332953399584009787646130153482826042081239453784952288132073826354081411286972945987180420030248035042410838483482352098138217333081756183047929032281986018672061557619257651498621719674464718070630823550878451000877181867201729551733173777004618526359224498110104931376147829848391135094947104650308595190955720695830047720031350524676911236954834327545922156369005796858225130105556369701821797659134449335177791397874815926748098516963942496775479943224278900)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [631625224633317973171051116414000811094574,4630248007016657550,2466271571725965866724736381679,1382992619900797707603209543515723709526769,11107099720784385176884152155400819184708498240,30992789678532008598230261161767745,30992789678532008598214867998978882,29517763210385475908556,220752525024575379771019448643979571432693693269927985351399224574488904643565,295005647204103766481155054,4624250972995677428541247478832765399102755150787634879201768600155197773380107474786161120676712483138188272,80427705743796209186721612236208452593,45803153812212018874504323989431710922491909462046297550894077,3477194576314053630,4558058486882972671]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4711658349351530768229016121628723615739130951891056388768517458365676624074528512173065379711573728173777674346372924020961165519462604503221176916422086618683156274071916605824172804263616735528051760652402858101865267333771654285097973200044241853060532541576735499337842092289977326740145764349321488769102851934896818807218931435347636938031916895512426101279503632196959317767358192379665380795670248724003711359500758924049262182305470620921174322015068717323712557309280198403076070292337172221157284726899608444363035097874033491659854435651072748169639455381245595933347773562172762822571295563639650256248615631264629216029047483018208982965739178978859204724364768103734453004567346345479435239927985183512930079986633843066238975316020462641071608710886579962558980886431054904722162486577611137019276960244264320254980858284656090411885730445684954490752375370223201175152404427855252977631490590092198992907157713849796001143533403748894874206885073133420652857428712800614900100907160995912301063821988483950380882703892713590007331220441114694688161795597331029483947870904457679945149449892194107023681856609022806262501812124454808546616015447100214571989935639646628663761058155342231504289624235767847869034165631619498899818599028457146519243308462724759280838098154321427621475766907050640793889060311372285359978367459851184084102973817447082394396001511501213519722667443350226856904264106946806863443962221583487300584710339415277344927170528849194806698575978364050483771981446396284682494085924669459782117678473225654337498536011297945872101257721311497185055107491757302370542476056385421131312496958116327088833362479926561489329170924527289227052371952491470121090603386117252871589161650884392105738362577354937469254034042019354216031199724208900981292145824231156944421296332177224765589625323754280711590546777622278592692434934223900557496423955733820611766932782957983482551640722195710486066294500966434307785419463178991791294196928780820092005709064457838226505682868676838339025930723676220504510257493914034315708499518858653557781966523865992944940972346338684591811094269553305472431648762256415931127197126930370501554846137325126365464824105443066121499857091547416000486268491979107682384792858892367891259760510103662855089945914255852104036550074567200617671633262881349620102157293629239201621626850832085740637322853332670219250855507668030915976843408301736873214806778761653197852719184051207310087927448023632844985862834755478398772843484530858198878036697402941703767833578779239233201598682420906853396597447735965458495049982733329625611938672350094407265509904215255094830442934137685218645561781289221690441369163290401913519856160121491746143688495555876991309977109200885223339296796220964914566924537510142375391394975848584147594220419262086375973866587844092748479861757)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4630230441943577671,3763492480381300654496773190728,15745023091536398202709564798879574753651930191,1808404685001362051392223782121766163284686471122254138240094284134742743968822381,3981527350535795827,1203342803647942690460396748613150670861437,124972127893364705967815209285264568880633238729855,696962762638974782829834699979537490392197,168167706273830821572112055185643943077,730410663794444425146301512019750558003342085726549165,85080734143377154207030551772196123986,26947329714913986788454522539548287528404991854239256024340721256408200550,277818063068330149456789276096889238889,305894244658814945802499435,3733767402735228284338795328877,4238846938763663436497638012270,5174273838200919420804549104320636114019169647,2416735832577565314980130698609,2069121502376488532259658396730630276265330,189425375231147869802389764286326650232,2900654636356613498,23762162853617411601788,253322142104833545325622947453620879828868994284263655219812449804022521705854,3723878398533908695342758245759,2535607095586705494855033206145,309521317409670403855234434,2069142770024421090913625362110526580733315,275160580959274943605189786606227830149,277154422952952317414545497196648347014,27586206572935639493346091229558156,85080734133502650473727616095751124367,27666474501114692461457323891504535,3369037809536087448,9817686608908242480069699531584925,295011108088938316237157791,309518217924320462598321569,3909592909584807330,37340479921228655146405,4125765703511389606,85080409446555291025315261403993486760,24989127030200700483504968248898986,295010370147117773818082731,4053593749522494892,4486128434318423470,3763492480381300687475947517360,30830500685096632955806388292826545,295011108088938300935812535,4594096082679313848,137392037919699923559231148238728774648926188385726,137392037919699923559231148237252981079833895810500,10151968903661433959081599386980011846801421901807940613589,295011698474836061458314714,16771385549389606205713556529441638531110548957,500530266653338143456900575,16771488995229394045218368164736512003610031586,33798524890939925083619,696981374021683408729886701797839614031339,10884026937243248534600095947478644943449503213,340166209639626851192560743627790882566706459503404071413406701503296964572663,1263277702091838872450727006746306828056057,89161948669902009637712719689819671032851320059391]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6190588301390090101697512215172665973983146007613349555286826034500986981226976314144487707777153719900959405456168166428718794148019797547177914808243194917348171177300795409375155251010032061067795317567292104000342966791187873750074635079043394696821993932203193909456123555647246378758970935354707265361047307300623116325423661171084820117473312791438627871096834366462784865351419889659173660963355671130572868380186306310600290472990620654971511245588782188440617727757923181421552372345096886034189633698506211553423814934898118272071739385864550153412077871079961436219848917202950779576747918330059819989563223767079763719938279702216126447461378331515281432695545333615932911557985933279996263204924799217876164716235728112750699916956491040468829614204870378445536064113299192205731767975286601565216375282627781560407641516089895459047933214927497881212593142172158739476805009497327196177948414821729823023887012071881645742320591474569774349463611789264845924963392628127472732170303158976605571263362056480561527543496183645272963413487026494578902927845615126051302632308712258479584399422091189527981610308035053860879436289505768285594707151762087943081738365897106517553976590307093148777456460938882750335859034733017095976962967632272203568073468970158384303931257929815235159507324051093287880275542236275616550715763025023652427787548890064142279986750742250520567010004861100335145554026004052163248323713325791010540080014769588707817997866319327863884914257050309314148178730161752959885515104116907320432443856617005752253038508340601572694596099185756932638773763647108409369251754902698191850050056105206581521497719690545279565613203255705961747375180986620041535552873915194799250245118758012742448244950872263330979833454828614170989816481458773658829186579363083382796563939642837194731245666495657652549592110241641321757071768898636103850510565494369141379090846790857015466889633778879429384776633315755219553786234658270835830610004816943252065931640864979317381397851807098134230227473844362223399752790398270969239158049075839733817738166068968402929362232367434417302431646413162112347703784476241325367416435501420675321930702008468236917792887790256899018249559232083059779966952704776098150187663262410222789527147788329213190615270692636004462964368933420519069567432568902535929005573967117283865063667599602691343805672436153611290598075236281090958281496662907298828350835373066235018600356504637212872827325667983929791982866282857522882248247356262542126174368879200914627690615730516124696848901273723794646700467843465724742924488443958462380744009267855166871382537484731799697467113499783170178460666786259575519560276199161123153189714316548634097051796138080100056726775952011064761568762097894963641357478576945504655797532990844227272145111119842184429536899564470815921946303413484728659317345572332596201919687415865472302035926677426366484123111299812081020505619317784991028492086815958765602)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [41524195512651168301864240290077366217965372311259971308609440929055028770,9318321265368873911149021615724841558600435135439221634604,30992789678531565876357098164434477,2387020436816935488611519837743,3289508459686490985666999633358025293895068266063671649963509648275003,401551325645323606648803660736881701144875459730974745224301590090,19797741466013547452198608935106133,1393964077190173596047091837218573157545560,291385068013400438760289881,137386863580520859698360655193359660743264448591450,10304702164991478401066422056662621,1039985999959138825356941495696395294750308,8519565311665265277163746358476585040310449770,2535609509748473419240485959276,3367337155829698741366789125741,2535609509748473419229479876207,37635573774458804385393,6253339164199505250850351606452916961660626112405103720122,251480184870609704674932413,37635663831053085718206,20771713134087215055784415351224001,27748544965491805048157392490772163,302259497341747723753043652,419654487516129282895457414602464185591410120758043715586977314582,37340551996411657500442,93182014901868963050454687625307162868074796595017,309522645665377276140500810,301058541002001273374521163,35274444571820121536339,37340191303813672122199,58490900147502390790198005455852812122,3437809561732131079493276433916008255402538634443999175824797134632879,3367345621852282965716307163075,3723869934872273547238477412293,230707494403592577055806926457207505526775839685914459856228092834898719946744,92450684209306065803881158271336937118760424191997,936542152552890169725032274506983894824959]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 73596542902671257298802202493912653213557566233078598164331932572054237460990529328861071862625836621275094989870058290599104970681000980772541177596511180690788447208793453893017741397738347069169548472242423051983578348756599305343750917452126820154537280873024529838118412279364560118052591431924778925590343612532583695457747645513815838184762839241884154260848362745933523826670192683331391045620826219224424732560392461211029654449181097624027893172635603474366089356502610433610219442005496338241422411357010539767541347691316364415491166952496228792504203648794742264348731113668190842182519668607282384715195621614091084931767330997649902465212986399348708817923365044875291262699675933059224401437676189396883286689451134049215237087684775611221483641797200422567152517560557558575886204993304419708558827088863301882576717542581654376870968256920814812499043397992383592449916046232783793646988860847295682035279779401322438999672494148656845225633168751305595908942120383253850210346788129960172181073253865157177007734747772663794696944729131944149496468256661699495195949140038727831117127983010312300681044499425552782138150618953882022901072887347337248470043532198179664277160255782894680834701612687735697068086679334165293259954990620901232256965975427295751678204792584938540342736511917596276552447638207854532874508649977869790085138608733308219101548899421299540612214884363059048514510307731865928343589764328731727385844924253032983672334629834539384690325598067990830038293257314262749966607488241903754804390230460892647187987419522135027753903053551733486790123262248646836108173671266400308589568674473560346188941746536567464633879750200752442510654119945858023553037071475552293541791972611158056222594639897811851247109225192179249507220626676972195182661336659883922442287068397706538226104072884723332092227965493889709588782416906965559179074629351688767804436810127696367286610461163529807935511477211272656653081540421145792462913131990394658378094828092851104801363607544852840316495962773057846434606453449285463483336132240532891865914378044728840924317822527399946627350791424361696635719646559364431669004467950935518451910462197384725504569716907382356491241228360979477083687007739257685788641119539264636316500817415861484080438929376801424194158794783797041208115368689474779480532473522842743384698760250695575138840466976503315199085401800882616205496591854749252459295340680167533922244165552085469637162281194806711497754808142706361926325376203861329184712535439566654963844262244961456971959539882398904265961417343403462647417308492499506078633748775583530708614464905204333608329294546176337698821858374909811889172781918425566184565178365976484870017937947468557515076772855775601012874025174619404539706521389006632327575635993693425946043080719908549037451559299694450803737924249252051503602907686595783174209165770237427718484)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3477198972749953051,102822361122,696982703330798934589699265315005591992356,128159419940173977735018535,3367308141019678125708655867944,114096781409,2436534410725430145578361469028,28558890615315806407443396011276435,864220971415738,582745994705083,302259497341747693687257339,27941558715330571046566425369825874159023351715536837103345218199742724376,472846642592025,225993748123297664182642430146966599964,4269801720039979294,28558900526089675608296515823450399,4558164054496524576,20771653705711036570010122649647396,4486062439458421029,302259497341730127272032550,20528264790463083805731898353203495,302259497341730101501999405,500954137036049498684588010755248139680052,22717170354137377332263135310559541,186110175648617515027247293419416598841,22717170371062338806881139238254906,1393964741804221002479084519859043618011457,696978715322035523773821349377396588558661,115706870086,3050424506805154581182138693959,3387157494051966750919270119752,3152895787706759498,691534195341860557127450378257168260020593,302259497341747719458077042,416361670424499673400986093931093543931931699569794121774020311501,58441194949686898080206,7552895380291110379426857609833251629599042566976658880978,512428528089557,309521760131528181208070614,5709682301696516845443603174216382146270607841,2535609513438380744113234328037,309521760131528172884670951,20771653705708527434493912737823211,170161387157165465669266014296803916273,1735761553846554885336588606698467654732991083834811157314164288973266305992147878421474195967]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 32287188319541367103594044091872136632790723467898328541536393122819266620900493727341623882886825041551451270523563809288548624880218174560187643172783483146673952360265812217237861097040104625231029293242317174008968053705832261216152041007371020360141746652004066058917286432275940098843646188047354243225364240386508610562975189476079356470440117545950125880264534021529680032344139188749252799828846286000882266046037809577108197066949296208818033918873269550008075928180072663836541934780993609627390422246078348863863694766953212884491570462201942557346222033720461067017715156186530377747342630418483422803222190915270367072286968535714805766158930364815998359190632370817806813384251639008776403270580093936888260750820883432829597059832726741143813091140084936171057798332882218698239204470357924797746242364772629092827781506395101659433143779276551518422035396120633459093924302853576749857819332044117364410853475103288967506364098622015159820373519560838796281207595982504290319039668575570784127061436502541546285638263506646306403256261801740158418340834924041770535851317726012244714141108979417727298096411546831767273993960003008101298274002115980184830688423421305428970711743469460449640122022066546173845312430219172960982713667271747513392201376638087064527916215008248329707055081132382626024711961755482443855722708153965267434150281889327226194721155176371201798348746483261143480196485895673168026215447657310320384229961542776207257462556595502443791663656318463525243947578026383414960891848955488963347639646453795583775434027476510474560556769293965184475820711885352160387912127630462505448764673270424342772520054060463143994614905029966490110635854723180918557651661692444228871642669883764155821725462405050579979546396960067801561304303199392528209750692966475701158528769578055503181334754384717473216769878094560690027049136456479757245448462300180994249655668663272198752743080045242322084851059885529756184996797258278306849430493815087994070011658225911524446828420276489677820037265369513812605462625236816894282421599067484145862567042610203215377451333688765148780177123390121394951476020930848154509797695009361971505656437679877114622992006033450798136935214125512533478783911057244651227813311553638409167477531679990932043440709914157561813975830783863674615143687144590961691546745794505251715504096385244525547416301452945894064063706988087791186462331110473025437201393312299792081784232774068703475939885368797871839916842224154040696557626318400296471617305081054404815100078228625295510167908304151073329288398357326102990226965155824462493559254182942373559822202745673516053433082477220829142937654667665354010984029717617941838813388650229353279785752465969751147527238016885833338205162484658573127831554766956671274145600861569554696103111569216951976301932893884366848678105888734160927218199244321458950102702191398009867028380966657028365862682731472745410178787208824034428925)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [272032071576140767028034105,27941558715330570850131602827306580812531716290152780409744992078269921977,33588581533914097254983533853293243,28558900526089675608296530587433660,30992789678531565876357098969742014,85080409446566175637804836508893461183,4594223630059453121,4269832506096925378,28272963881132700189385208075491471137380733079549398407260299187366279875,3387150244924393752633693911749,308311653612226236653714118,19797890041791246993900453969017545,16771489001211487547457920033072803054536637142,3723995678507222218809292896988,3723877190198438995841274100445,261155133526670056931211998,85080409416835059856608916077070039776,2535609513438380717723344648929,3477168185889274594,460609592719251970575710947,696981374102783347463882910898697907354342,2179007819424666690570567662311,18256347675286510475810356862958312,5397411971243194900738650048891019547103509236,5397411969249352907061276239535308956682992373,673530479117580098466699459183130813353133419493374711,4110191854149645906175587269368,811318243473650799548487119374744941148937,85080409278156758284847949072724278027,85080409446555289696609179166680169228,2525689064472805861821340203790,696981374102832885625458337764288428260118,696981374021653717518251031100181190556442,2535609509748563508813944896283,126951659389628234818737558537022487324,142237781341096733752106957960376892189,11374605215990840502780539647811508465249696542,85080734133502651802055275002784922400,120903798879048162997320484,151279871043618473493724145106590477321612292143915,85080409327713050205361769213288135470,2525703575124848464879375104816,93182014901873615674186560072421797560477623696235,28162535929707207347087708974075678345963389525564046959396921377869413295,28162535929707207224392251118650582580101683255609765415595091260512549871,2416724952245188805322018012146,15482517861186228465185242691287137001080948442000906844057982872533475701717956180984,421298183802221165123741563767461718164015587888653376808335457279]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 79857506871514662458951476313799638315939452337851831187262078591513781001741585562805904153082144970137421298924434255156062594494122166010516019642807618675708587294847187857998544440818598311986198922490546155538917074399447599108843616760883005379618582066686886388335317375619175541041389464076625028706451982466951059583632662488304847404735633128594026246681064470793194841704873379559585420492351560444146000808764415494253172254085514849255807754321510631584213353084764620998778325276728372664839972684935061961363010594151119991788011011686317855141641024232404363669906251001252660930560867534316074609310477063836835448108644218709413066963311862779130761877046830915862419907255920265113559329895523444702006144557905984074766004861466428176020867371503166863610505005376781073782956196823460678067005095732593014777802484255511763227797960819402386071581789584856080001996702767496130910185893321882781514348381986370215296251731179898804353799868419627541199941096142725577645487156776428099695625872176890262943162542258666907187326484842010404576390167118257841900742129982259517278241524013272271693116310731550495412486641145968984850245383435839969840474741055266328529083668680176098660850117846260990009858291814268415758937614965163122346119272322016301655069799280900889730344905500141600533544808281590723398976831241895097277753466807228340409254584762516950176680238300547187695495633825380792682275330474125042346839865564748681948011952059862871765514422340566118172315356863086558403182720401923042222712390864425357673806717804436313711422515944023265397577922507481635257951992952927415969569972862455371213019064192291575618740568801491964839969885384264146061033302011691787451033198823482439714565995861197079035170783691167151320862642913969582162554360330516033346120357614147658305556804411389241738192095110118897659440512275803156136906198614149633037010908132944859247465814487151347425894874680829982396674813364156291418838976734838608540688588271275212929297789122271671550887055616306777679913010805037542673723165171153863650296674287136327967965771197869930499306369363060505086402923563378368436460787106741508752243511435759766100945642392901367136039010782927156172746190616321752517059612171184961561124105881793740843751629575148035188995635117392516697311262220950432597710751586070313818160545721631964181695128319599072797216504219320025981709316042929910295102913655720050852746991036645648875713432994634015646262493453834147616681005498374458491180058552776679315468581521552040747409623002435036437776329325302174397379383759024331686055155816785860442132119583891681470951124455615000100928834172765811832323304513575180403230709459099739949766916968157931646616856363111207911820519599779337167196021934943256264919692278493388674379470823682308401873734310583167522968691349070866974018717042664379402431190594067408165388772974060)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [82218076064157724510445194916814339956953588874319,658844488645086475197946986103024988765264,2525703575124848445081991789653,295012731618618159744040022,3377255186353266526451082476646,278086736225526344729148519,309522645665377284733549672,2505885650621626486725390548080,302259497341747693687258324,3603145814046981381,3723878398533872664346716028166,1361291652728855717537015272974824359443721,37635916076618324098351,37635916048028336602418,143573987109859426783292477270082633013,51227354433116865446922476835489773667888349441270149764496697,3260969004756778298,37635663806857926163772,37635807867068273147197,1393966071762452872272037522319671197089094,1393966071762383533127007692584784856628556,2228553225847157128276899806541,295005647204103766478241103,127330230972053134337127754794342815889940388701062563394933301192124935308913135371828652,152007589652457156501589629229416323765476266917302,3763492480381300654496773193143,1388501613280131897320932553352704697351614,2535592584787088904004961877439,93180765929396965399372434329674339281044310212034,127330230972053135000018974457486552244596227940577670846012373370485311755387898914291147,83086567334034467470276515978724130254,20771713135295107641551540827733458,1529994602086104729265390968916284338388441,85080409327709419738482046385229807066,26947451087342189092067939426388318525159401991694522591650904138396024285,127330230972053134337019811323007758335268164862063937893961556698542084013423541294087661,421300393906062220388026504809437920193469247639687116634457914879]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 5509639782230156386975094902437126528810841369404487098501607895127630286698572026767781598284176482204406576745517200954338348971296902804297596905380002900484949945834608294838044410544846008240802529251779302995013827354744303470435463845150031347848855557459177465467061593051678410011861467965368908806578263491885097467778687587635558171778720318328414654418200073186287573249636714781633117116238923047659645947605121566302309618621517963225570251015640985758745005240387022461178177925807782907142421203766437397297308115834685399915694113069024400558721571947636760332357177037970640221343740657694258247556979725580588534894357657390623132642591326269458822449267014112638018551906569014047229304816578106259594388159008065871300330040238050130642700716129669291535862030793879643304265658603005311109361660423659675909131727320034548046368228698994161206204143699603933089013438922887138187736734423701466542709068863238967462642454720973498855473381007659923240354452148397795746231427884663955092804272760424131136790573017167724190566352910522621694891253011674467107442554755770390409686282055113644759281296554087823106420725538172714683987410198752784981413765183417963153987953188939838332335201918235345723342980993706072831691822307974820361554656423596648288091221386433720513440226871780592315696614100829456990248073878278420237212954268572651329217428234182242717853659269075468325158882887781911548236647086240422838371364434726573798851293779354226466176214437406566963213598055188693298639493247569476368250778628630064157184267057452601362814184022999243925208960997263834011187627840751981650179914004123966561547103386685742209378930589735525647921743640950372869220443761384388553137266421880477164094184360703984336267576896611716414688978720464974354054563655124812883918551433796746271980180029434783386972917865138151656406815583916234453004249139750898417676878227337183183480802893832938471678700983306239677414645272154190041833225265869433142444090865660232595265149104642684905223450263065085974017094528293211278758777306954240349352201766049277400508331863535082105022673715123449846949048727702767408685124606651331288305368790006741464970442480895539563836038026458804479420658340102411310110048113162384680540885488074711957089931008671443179499736041937717332092337243343023561172916957188992042780873371656640916808009090257890565130048175362553416560273641026829758830358252672521155312680159382224956590245439466946052532031235766576617896687479157508274801627213150056518747120722847433773544689591881014683026612503045078006290756138242493961844683864690363013643445705910505718689753305156529137792949597242388806412453129100133539226845866667363670944033163237575172006245559566031809483329934329315996142880357241966877931266045401778476366464850955838468959275619966298978185308955095604612196233672662117135177207258106410161602359210142877276382038191146669867693011882276965353)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1128513115656149547521669260328633063972963357056581172,275160580959274943604685319674408877748,340167535125447526580257975185216454660237767035838645610698246619138668183233,169494825839859850747184156176257072869,231612340889211071657205602198634277601371973368781718218758393140108794937166,6277865072216803399586527663723397938958254553212182773583,308313129117545159704919888,20771713129248412454085742837120850,2525686645587860679074663120726,3693384937730359127,170161873994446093104884662605880508254,35569538438201992593248,37635880019229707386722,5709671415985387214280922161650049456648634211,295011697790203145453453158,4594197233455873895,309522645683371894986719081,295011108016880720856891250,295010370147117771401084787,2535609512847940792173610352502,250569863037253999955964889059222503287,3773381483992360453135567306616,170161873717110042143558576968635268989,3405132584229158782,1125515574459775812213600940895481980455807484165898120,37635699906023689305994,120899075936034172304506765,22717160465124173262914251029004175,28883300214535773545686455465164688,166173703189609294426126588039360659345,2254115479218380338013271559651699272368018,3367337157157936372267916509075,33207904783986798935958,3525801946881099906468215406487,3763488852275532122107911192472,2535602258997929222618159038361,681283081450843007844086177127949739730059717969133746396232269727,19797860331230304144716669972692897,1889947649872402181277176995019176092712981229170230429545274121106708087490101217,18466345632976420952820003662194263961261457381,2525669720331399946787579740137,1686805054393600367444022170024319626512827021855561850207661983351304728078685876057790627836,3289483775310325816902822139152604652032110578130629146508735367692285,75532071616302968451994511092317981100575340333769026304753663]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 61357113064052834709583548446755402637022933038729098230481710362977750383573959548289209242567847580949230062104987737658219755725485976435512122070345151863678645194510251947737280582426074367508247215481028841721744937144242727964324708482070705243254001545169863711353925363498676248661016198371203657214629096381747426625622242943346447636889279196389482526500368466645043842822251684921234028858985290020872846187749604563637391099824329860176738666063831351837017801365846716039714792970630487963328669405461609243862674198158607708429154825308384948755560359451605431906318960669247915473134717439175776982027042287319506488762106432054494022991527538643776184282103398385098708025820064681068858491825881273207483222091847829867198962167073211982651049810729934567211820995413696976243027161071481667530821631649387048701813057026113649426825800541074761074287974591956864720007613038005889825145576381009997485847987033298258029181556574126519321147747934007699286062239415578173725404086496796095067531004308074979880286689243824972002332022068674264892802055687729027150007735930542187869972693112359976979770869616053846031058076360988987088126204541322538386761262123032755365613824838028115045268459403835237451765310645355423507653477289142742976839548311558491900881587504847577774396353454956433404789405057601360464714668917881388929472316108564592950057728574508978441992903365194478796763963836514262840662325713128066185164205379791712780484580929729537649685388430361576079031576073460586701736344754752895368011355748199715341734755433898350001112160177239452690446746878738010421516151140780779749024472693240298884008379735029649962877425483763665203481318326764999284033601618842057136482667595501654597167249739460823165159746223060434643217466841261806100537772525758808083814864537726920334101820364500981898762080279908432890044820673927093590164794095549142307205480318797021566031755706055884611479051852591111860345798546556958494911815304235368445196280594380575589596517334336135243708700591600772887140431051982368420448330232350728432530270682936398197591111509523065725247296490596284874135677771032767770347067673332085199619431028609498900041393318686254672114543940322109268000188929742155826670940975721316178369062428494034304977392534242277958763653357884523455556247590384778912712017659510430053096338515033426877524070145720424703004893295618026859842761830252522965731287418562964602485018114842837928201731598637290268229462259273017878340006061746447407332913194598748722913063407780223426747511585191130188872733858942165950073828606682555443836547151991392286797554189646816034381269963321309299032214175282619118853588958538911155149573973608252619950576659831420877314106425769978497420184159842637901340021712061766378388449919367704943952222641659583123629368070531013823158781357081961456982386876139039144702154090301455988074115332)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3289508459686564581368998558020832982623501863468322730854851277307924,295012141214655439283830831,295012731618552189046374457,696981374021653712680776631060791145676871,275163582785617728869485053829187289178,1889947650645424732064387289851663416303095099475428271572779955857391904165871748,1694935293266023132777067792732332136999011697922457450473182945405994472145953874744857084052,130939343416618824950044408346765574293,308309292032646025866494103,294999742732520198994542769,2069142770024421090913625362110528729530547,3621195402294608052,295011697790203138739159221,18466263904056488363677736855646749910335307969,141579090559563139274870355720207614159,15482451159515846705028983946633605525800675573499934418524872550598158784305423597927,730410298419035100391396121406482959488031904877003126,327668424524152,14273865442630990773737380889439089728961921410,261151591571659518334747011,265991279761195515935080861,265991279527001735822721438,15482451159515846705020752406501888848114211872681916813093452565762506428006592299509,113198736607654607490668578481605392177118461345813598895806420399282373386783663917013395481014190591]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 153807097161987861779832852498898003522256335509958655264852087469143467029690543291913574330697144773247174121024679740164982216300177722637688106146571749437698196220329756404290326443657281813146954570811926682626071813525342615544277029254108612315809462667648572095437349644823628581921311441741454190173849693818722635360882775260197733774411830590655729424228604769666352582722341523098509000255464012716788121965552493869531200642771608129496698627506520125084423602958197098923293425024660358000536137702170504363420155233644449924305487997491875929412393709141265168001357446630842335061622304945295009084678796385830368204151877743564141057637964236238500206353119442817525717894547858839411092800818866478921408326715566337394770856800528273478644407818936436434895182283664980299428052425941050728716525718605810725803056218734402212848879980980832093706096188035669701428151906463006098299187561776305635152519112743901991369161425355946024311636875431886826507248022889475428321057033739519814539611312821894107699665633937870979756001996266268840176101313697928002680029709921495297679951679867669019730135319245463519506883672683370307868456768460497263726406005840185200560104571702795619682361338614491315941415267383945036884544678813738996695342073749881679655140161886035722459887479722381940821499315216154495357609740876430576530523475485613114360006446338316606190656283667548985533683756624713883554151062973474303739345400174239847761199349952103020728145418036365098212742185206921224620734137279561716697145590286694103398065563721204601491434505311864776234085504717476678184021036184705960911559389891765993846910974259895188840515566169853270164309025830932112431718237561531063108627800427597999914974529633943350450186472562386358732244921467974922582288722906204663127339215664254027540833048690690621446621905722827299918116683423707701557412198452350997559897795951913360696161886616915063689562545396427553877301922691814263947442956685538033021385675846747099211565951466510351006322759945945513151243089409817154321326441863505443327069590236809236802346366283072870944028132039513662939575139468849505862523129136143947585566814055440491609948392682312711129530572823820831845930127202744705491735674908990153683540069153845150048334816729511475162445419728050091323988905704651857106297287930693338257327052829487393080619577751467979330267252179466223669511359414545190699784997208378440925042217412465321623565061515778236482980518305871217415630786166774793412662518877715721243525467123585222463348440776783483210934424787551054154526854243491877836440137228776430650022824939279908676519680301076470680473728438871380032980786545397946511422561653872342332256630854776564768365064098380393731300596939313618210885907483227949834020121812173240613094866113091660205132084831440368845316)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3289508459686662670086830328321606774343558932412840643679100965831268,20690543876752105810274801710056145,36602664210315654480712,265987294813891301225677642,16949894933550875004150487821561024488243282800,85080734133488141592878647091749602162,230706500403807663739780445977221097303729778197490866056544704717472754189240,297428516934256610372699065,15482451147754387385197987998317818770158154288855626359601072424871478611725869532104,45200576577518362944201033991808163755363617147203961457525715,206901948797618997524024213217075198627714568795308770924952808361603863568120553585132520,3405101791461589993,13738544065498457930364311742603232858434323436,2228560484715800064346817086446,151276303212948150315345738828510463246963511739383,658865760593375156830495994941148066104319]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 3220679149992428574303323008978299916466454276206815472717831681919892314667157495627410688740642008581498798737883458607677242648659477088904055034565897719620577076304619958077258632203059993687025349175743500417871810428673438954908771080520651859449074413651300308752606910249332217508969854108504596832981717178586316205570756187248028376672787844802656105437730304537329433877549389333970718495741219296246425420146124109136703809183140820917545664312330346550113369529567213824464045631396156249642379923957264802946639116735358283069740982784245421951225479138425295347816620544052927315469393038577150458231102197488552920765227587767906539416814734614032577855741096675396801750833136799578810047480300361204621247517665423873486783059777728847894570554120654520219809944675224353461027731371290493368608515180778249272169489240836222729081583136510377989593308336828419497251044540281041880666308362519988239093251374666276628118149186615940310465635628196383087606681899906723010145421247440802187425387570233739241749438669444755255465529404555357154038622977304225365512307808735046828486306372174640127238783461074594998071339184099965207121454561481148533186502016399084724892547649513757746641398065595278999971168440162576303961685273901993048113191493875505590204589249039718353382202345722673183958188921679705381915526391512500795462676212894366770870464588806804190275722179716391636109414799226521930362349221908729907297698242498240823644843911159793430805126332659965710393914308379691802099290677843206857354516988400412999339826365978703752762272702663125029299184545799392015175827562854906221803197369074998996159015116065415230926181210370201084993881386430889473381979217419687705418472125402222808307729637018746633797266290874231052575556240110393197792257840464246677751674466047440857054295184119800948362911657436956118253049396292138367980850467136964494832428644985092262589266107026312893083100522716938629142991605441625360783243334205945133955296139696762600137811773068690946344062090309382793308563456733187099549313877902712089723077238145566074469840560626870732790218671386023447607605024756173470596864054407485721682282500772236955421570778962282922868534557454860879088569596912677044332212348165460486639414726598098833386501892997493770255325188947997289471952304740022825161676075420765927896354381508651783797728875099442864643650663702560395388146728971840912976333478263502529774798072239762657216329339462718731220751292947104916783120241741317036095160975797495487548550391805001330816488603343773403948722269327779363461828973937652473122392875054205378691448045417022093278409890308720341285197865539222616271566032476972866812450047688175290019431560562937324429735591054443122878149435661921538439540147389504453261194468)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [332092512814090,2525692691250264705708864488463,37192869922289237247162,37192617700917553022140,10385792154261403776670171677902046,19797969280835569518417393873241318,28162414578680810063632181258461894832004037500590139843225124282535658912,83165027326534999137756602308004966272071627767864283131102635,3723878398533872701730648802733,15482451147754497813177389077797695292332886136356705415318273037295637425139145393611,4594096082679317964,2416724952245188607386301285848,8511567531714912980491357194961274384194056390205819738140152906450298169776994944403765106984434,25195877143702296263708106332395211130069440675511189517573415806788256209947513472511]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 64825694422021700657694160359166260006704538549779462655958148288733986213970100706382816775012163739743175946526383628008467255945072722423343750680603361235990327233519891412539922690484816785196866635282136997836368675199312772945360595212741029199190524694451167482225159926209983915634435685970015540601239447127016497039626540446827516757295197998045508380978078869431940145453096364070857061182599692397885508012663735168796660728657019926935459096406015997580408510410486874044510256573508687098667779924068231547148991418632463752114978362238697441490571084170381787437596999495782933061700089764579303090599656576137856094626868065429567161597665100238349155581645722650850535980909517832285872410426788532971045696191079564719380372004258781035622905528488093347972239303149171769645610077218382616814828061016006934467429243391593042248524872217854917308907288848918603748188403990565038798354963985120694125414568004673330635106504403175866973230053908726754388221931575164492832494860968897161956376931826727908674650121731496707526454636379430764759745255298244702602602120523601411894745903881394434884246950920130330743211929499685646513399601657997571681274710906652585233986822668026791093186719782311826359870512423871496624710200412452899990410406295777283099233144325574482661134794560866400947376893006293634036677705267220922866454272243818538638872548104189936953282689905978565984988389894557441358593461292636130038602240067870492762425062009763359896597683020561532069214220970427439819256270934782869937272028437041130386487510386678325271181369863164276139056113082471526381236795284342914994687857700282496348294711502031408249082257448179392394202189384468145526829420020138380723010269545645780634355108092094874720395650430259110048328646134386938545056560539043979299654353450495769238122692048075643792634618948018345680184923656940994974452614031877953245913162992609788118462301817249815655934706090736932852875052682002086266954718585727864401820176930508494146649206104408736097956726427428204526493917023981269679219472646853313593244052562197603813988391251618187733077536218454545653933706524691955623247612470069264247973140578347022358112467091873648577713696718430149431099798036295577216099563901735111356553189774299734655055379380792320236648468696126187220154074266835200697771651918215018559638619853779712041779572048524695099674135388719760366425615961488610038028126846029824188800985057707601882134455978466030884218543548570487246097089493531462608528927196813282023841318258189280019725373018755192281609343836772956997967251656749394993887574865849440258713035608684205313939703756288186849147571465778456441584615908376370248724300551419248517143140010621619019235535680469018548453925926650686221545770876630982382622099076424213863649)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [35569466310229545764409,230706500228553200259487281862366662430935391304661510780210632008301910837042,4594096082679318323,2416695927988399339584482494260,30506893262560675186564740404758326,9679220397536312097135554548405518147987621687,1181545458683631829659652038791913268496184,464029343237945,464016995141434,36011575443127452583741,295006827147071980487460671,3909313615108523842,3909335605877950277,3909313611885725512,295010368921859365391845195,3909388382436476750,3909388382434510673,3909388385120896852,481642735683413,3909335605878343512,4017487970317322074,2720464469087766365,543190959212383,3909313615106951009,3909335605876377444,4017688096197527397,3549128999011895143,3693384937729836904,3549129003306862442,30108635455094245345132,3909557724138588013,3549129003307255663,1694935292597993521776342944997473035090646359917048394315649580094199354727977037416567818098,3693384928871466868,327677014591350,401540074822818143011471564854959928588074699433294956403502958457,464029343172474,4197618765568034685,2416732202847744535641564792704,4197618765567117187,3909388381899212676,3909388382436083590,3909388378676414344,295010370038993982719674249,295010370147111172987045770,261158675986180504375543691,309521317409705596817262476,3549056431244461967,4269685152475924370,4269863279803910036,4269929250501576598,4269685155698984857,4197601170159847324,4197618762345891743,253900693057180352771147680,3404994012745975715,3404994012746500006,551988125058984,309521021829217316309452715,309521021829358071515531180,393660598142893,2792522055609632687,3404848873453012913,3404862071351166900,3404848875600496567,3404994012746762169,26861179837974454257596,26861179837989486839743,340889142708160,393665700841409,464034445019074,3296967015183108036,166173459523378544448469696753676830661,297428516934245598341318598,3188794843964262344,14929438182671795784527610983106507,3404994014356588494,4629973125887444945,3404994014357374932,4629964329794422743,4629973128034928601,227298716170479831587112925,2900529283439937504,2900529283439544291,1584749446703605406305039697895,2900458905031952362,3404862067592546284,3188689285478369262,3404862069740029937,26612115992504192394536138495117299,4629977526081439734,3404862071350642681,3404994014357571580,3404862071351429119]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 9872370663166987680753642121039862120161727222341336735039513734266833313276353796461032541377168766166643048023040034098535443040391261849105250112828258509085860484794978718619500447011896535857424678047491808298499485083731842034406622405761208215874475502299572373232804799287133167718826720342235130692045474578628967522531026548777467974697660494019867965372752483185292338791395481911635290276504402847782906955747842140949505251268234020134221447176544655981600577886638550391322922725356000575347407785040304364811233590587952427859969228221053448752080058704394777983500628348781601327093113189521426189890426964310234599511378728714541279709734898618974567513528311801347079942127028392116167980094927147694433891311668638354848052734667073187965987626141360773707697230780436424871871963179687277284232406152103810512324615084526260308435875717057050683645664416895915971156945331630769584676247398953677175714446517157463368955036124732573716633475277717186037072653847770796959761230012868257551196019906369288053496681091869012760131023232983211072626789037414652170460150716038622861960754337687186815618359486669921820541121466222596567268530177271947028624506801235214457634692611539758817492398155850042880002454511235103810571767016573323024195958463334992797477117833220793964002404294881410400587545204886806239105519942003812578699279810577997016636700248118307173658134068761904893920254833457748158294675674270612892479391110350588636718434934311810383459483367827333034111021055885961276224690854721498783154742359155193491914565050594469963606437284435069990208568663384471822895653784238762431106487108330692081276467698810109806032777156052891904968032784500758520757411492395304349534953529722222950725773046228007031478208466742499090584975550494418549433318028061372702494650121090510468279974806880853913041777066550208188533613989227696239004329150655736335165676591366789244229201455961438196990228920253293044326013693239715115124387845103197910733990366046580559748840217210818474326447875184894209864073485510339863964724538301856393130265241967416535984539314672363052965763198855745516579758101275297765753510037296767105525619790979064224274905800927655134792938183402056238448189846438240070139540889282091340440735200531035738058296931674784695753624999940165503869443281963213969159822747431000998487438507127705342937858165360110877884377549740618010883840294317715041997025012048912578804286744634328431768164917051318920902682164120212788167900404791565871691578662730691416277971164449019399116740594536422696710855976819971219295416295162260504982688947332175008748661188364294254678121613446306033501845056644062758200086716087362123982495040408362622690614513211821059355246739386500656330988202576554092194810554720173886825079734232364594611493237566720707459325849154311006133585284363659799878693853875782275696865415451684621962097296866255836904250412746671997255400824028898772399374338151277725024878866048761337776721195680256019392637870911016134950098204703663998746840618416718109154025197821401978493015429080699042417928116540101285599726987792067559610599344244463277)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [4629977527156754434,4629977527157016580,4629977526083012615,4629977526082488330,4629977527155181581,4629977527156230160,4629977523933956114,4629977523935004692,543192569825301,543192570939414,551988661930008,543220756858905,3441027209423046684,222465965343991384744151069,261155133346521670568658974,261155133526670053709989919,295005647204031185825712160,295005647204097173703247905,295005647204066383082702882,295005056800169633320159267,1065652466993255928724366179248825734191289487198930982,309521022045592442388629543,309521317409705588227328040,229723652944902799149254697,309517479982482315373725738,309521907705524752689809451,309521907705524744099874860,309517775202445088764479533,309517775130387494726551598,37783219778036588038191,309521317301597208548689968,309521907741557939702286385,309521907741557948292220978,309513052187373504032688179,309513052259448690256660532,309513052259448694551627829,309513052259431098070616118,309512757039468324679862327,3404994008987879482,3404994011135363132,3404994011135887422,4630116075552393279,3441165773926582336,3404835679313479747,3404848875601020997,3441165776610740294,3441165772315772999,265987294922175630145374280,212794558642941571084339273,265991427100947728428845130,251482546378114711788472395,262354761052225871796815952,295012731618552189046376529,19797929663126354065530604550768723,267204780931709796950394966,267204780931648221076179033,30108635455098540312667,552017923557468,552013628590173,552013628655710,552017923623007,552017921394784,285334240503034159461451873,4269929250501970018,4269929250499741796,4269929247280351334,516831403198567,4305958048057804905,295012584026615990945007722,4269658764196857965,4630221644776753262,4269863279804303472,4269685155697150066,4269863276582684788,4269863279802075254,4269863276580849784,4269911669321386105,4269924866682538106,4630226047117838459,286549955228785299640731774,286549955228758911361665153,4305962459794524290,2540322667446683779,2540322671741651077,3188794843963345031,2179001769039697793960267761802,2468265085219915916,3765255598414252175,3765220414042163345,2900529273775868051,3765255604856703126,2139341748600321390945778550938,3693261764239575196,2900458905031690399,24794892297952102762657,24794892297952102500515,24795396701117885368485,24795396701117885106343,281713661005989281802799274,280502669871779273676966059,309520136601859309996361900,251482546053851139497543853,251482546378114710714730670,2540322671742044335,3693261792425691312,3693261768534935730,20810305314711457548470,30107626648762680133816,30107626648766975494330,3981509762910931131,2540126954376939710,30107626648766975101120,26861179736819384502467,280502669871783687829604548,280501489100014571170842821,297427631382417280946882758,297428516826132819005360327,481642737191112,3981663682461059274,3981663689977645260,3981663682459224270,3981663689977252048,3981663679237998802,3981663689975417044,481642735618261,3945494137751357655,3945494157616564441,4017692479480088795,4017692487533480157,4017692487533152479,2535564777426914143719394920672,302259497161586142177216737,227304030166014491901708514,4143749286165006564,4143764709392566501,4215875087505737958,34386910944130993801450,214005550966207424288573677,214005550966207418919864560,214005550966101865803598067,3711348761387059444,3711403721937438966,269622632606906276981491961,269622632606972250363513084,269622632606972247679158527,309520136673969689182357760,309520136673916904034289921,302267762383909433500453122,3134819809297484036,3188924607005870341,2416695927988831702742238644486,267204780931709796948560137,22286062947366245026061,19797870205722967851824703669192975,30506893262559937046592414670407953,262354761052225875018041622,262351219097215336421574939,3981454772028721437,3981632903649839391,4629973128036501794,3981454775249946915,3981454775251781926,262354761052225875019614507,262354761052221473750305072,262354760872077488655485237,327677015378231,327677014460729,327661982075195,340888605837628,3981659298641627453,464033908148542,3981632903651674432,3981393199377566018,3981632892912421188,3981646117386996037,3981659301863246150,4630186457182521671,3981632903652067657,3981632896133646667,4017696910007617868,3981632896135481678,3981659311526529359,4630186444297619792,3909584125302163793,3981659315284625746,3909309213839214933,30506893262559937262784987995097431,3909584115639273816,3909335605341079899,3909388385120831838,3909388385120438625,3909388381897640292,233961733657485314798940380381366471014,3981659314748148071,4629946733313411434,4629973121592478060,4629977519638989167,4629964329795471730,4629964325499455861,4629973125888493944,4629973128035977593,3909335605339507067,3909335602118281597,3909388385118865792,4630177648204597633,3765255604858538372,3765464512067815814,4017688098882210183,3765460118317058441,4197792511221320074,4197726519855434124,4197862859297278350,4269924863460919695,4630212847609858448,4197862857149401490,4197726517707557268,4197854075283458453,4197832094176790934,4197792495115192727,4197862857148483993,4197862859295967643,4197726519854123421,4197788097068681630,4197788104585791903,4197814501453875616,4305953663701502369,543207871760802,543207871957411,543220756662692,310712384565024142766688681,194651372802360576362465710,194651372802360576362203571,1916570657922787225981822987213953116686773,310712679785004512639502778,310712679712929322119514559,310712679784986916157442500,269622631183768794732415432,265991427100934532141828553,265991426992848141084936650,285334240503047353600985547,285334240394947768404560332,3405110588628552141,2900529273776130510,2900529283439806927,2900379739120749010,2900529272702126549,2900458903957948888,4630120473598904793,194651372802360575288461790,3909478559836293599,3044734649991186912,3296967015181076962,3296967002833045988,2468265085220178405,2468130931916425704,3909456565845641705,3693384924576106987,393660597946860,402469307435501,402469307632110,309520136673969680592423407,287759176700890805498825200,309519841453954130643536369,508035310176754,3765460118316272116,3765460118314437110,309521022117658833593453047,2972668238117620216,3044796222642997753,2972668251002784251,3044796222643259900,3044796213784889854,4125660111468644863]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2275826099970264281686439910420674543754019052384617961853528496043645115942693516734626127316678189225666045741749537789579406989665782872004761502309710513776282935028437706711264770417932729215501521669676714989335830231346100847643657525449402189581245171798848725557965933980615084492268041778437487170073135105024183216042466660529034180339577469934046959203971264717241851495677983003274487401616585426367370221467680142009770906940919351452994793644761630557991883530940256243980517882280431767627020964661151704278665570492535418778209315018246567827816577684355760001492634092231313908782513785376088292726798455934158333445385826107227618034270089046712998980950323879574982972948302293498047716726635727909207674942136030236569097980029226556320031130656344070774022256036889753697696767124524463649971973509973476844128130583885575433265775978751533350936487193748875343982763772486212089543979074284780408608368823397242713269166807818477411477961980067838619035290979593274586721318429973345669090265535031979848469404276395146888752471310261430027525282715228470783423227336272856446068839680450140710286338573002999606413918647643204931728575484884765652846699207419065435174985230863668485861615846909060735031786496317985968965766783611804712524752098388017337766589571995421704379448628313526350000771851049368837013344718481214274047812442361178044900376825454429895746056031647177863421397156632318493807008295383423299488959684228046001883903517960751429358054137741662309165992242542609901365941592708455069297903959897794412969706420062116579834938461810446765470928403645632252028389499484936925529774446977065755093687307562673116782573136077234731912726344949645164437410765565354947397999327455597069063991778363925758163427187055540195036553259984043920759390815423939503524487215820379684127111726173483343787685626660767546107463037969726385490505382502333335743638479198479031722892227471135835689934883462285248423649513964847925398458763993949989174032596409327313249082616649709271139819190981933592589098275864952314430835448399552365835372403310634429735307061450390927554764913615592119444464126752059684879365233370485391503094191307693724954626343271499454532393562300401904998744742229808725007348015849569558135248786620825715977058182865544818565174664161781754530858933090502928630462948867052815923155162689142676867970911110027266052743887625879536884858191324814457083699798834073175265198718916558040489566715383987116999082658184364163292637686290024878964253006259265992925113949061165930766376440189198126245161481110069377209078759830977258603648946629534426411740694833331977311011184873717736265040099456489133779088832848005506637693609575661423333473518535429225281601271303992963389822517128237509713082527723726380198043795009780954757776667081686615152947509564642956759390272251912381230993570496513044750046523826656725496218052104286150713663251296215534515045088254756943384309237930714962971652434021834437688335950544548171817355545173588161454655028703688142362057541493037465778927260359225951206611807418797458290927676014070980661833733796010042793784276021870017532744633984342858523683941442029146283298889962671321445397036886385112434275520354327411826263235272665615585648052739703629183220994009072430553989687696925757671298319366139461786711068542671918707657270685647155159512093999609395338687030741919096378095631728877848290736895647314884136619417842548914653809969061685016181251980895245389765317511099848974642348454448211628783933608791227291029042504557070209329210736128387824818657468760908432313672905444319785663704858072839426649804289678229442057546211766401165043600412127525017156921634325808754521257085916208036332218746027205027595937303461813074400376680270967921726935136612966092120346686696548110843110218745476362001503459161292928909049242813079550)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2972595670350187008,4215751927169206785,288967807336567059718392322,3044734633616624132,3188920201175386630,3044734620731460104,3188920201174731274,3188920188288911884,3188920188289829390,3765464516362783248,3765464505623530002,3765464516363569684,4197814496086477333,4305900887143369238,3765464516360948248,4630226039601646105,4017688111767112218,4017666091201022492,4017688109082429981,4017666099254086175,4017666099254413857,4522139652303309346,4450082058265381411,4630226043360201252,3585298547746294309,3188933395314919975,3188933382428445225,3188924613448321578,3188933382429362732,3441152570391611950,3441152570391808560,3729418120178453042,4161763684406020660,35274102256442300451381,3441134978205764151,4305931677227502136,3441126189897173561,3441134978205567547,3441134961562569277,4233768524702370366,4305949251964783168,4305826106662472257,4305896475406649923,215211524550189711525497415,253896560878381844193462856,2436561007091750084027724614220,33945288105411482241614,2436561007092903031927052716624,309521021829217316309977683,309521021829217317921049174,2139411874859382312565744093784,2535586537648440792181857602139,2416720111818030454326137244252,279293744088092273029696094,34388009956585591949920,20284826289905448847676945359850082,2416681425306701353005884525157,295005647204031194415647335,295005647204097169408281192,1808404685000890151937516913054765976935234421176471861690320683319512422127159914,253896560878381844193495661,295012731402221048802200176,19797771156019946381779232079497844,295011993460532464421456502,19960169120815644304629995424500346,1393958755003714060537512396598761583069822,2416681425306701221064489192065,2416681425306701353009106537092,2139382852374705437348111075975,2416720111817868307143875119755,2139382852079341289007162608270,261155133094135344491416209,2416739459354501563180329749140,220752525024568803578725217962615805043869647753353300227532035664462062209697,23761730499256014097058,166828499292906827820227497280958909091,10883939795042708769420653695529368734338173610,24352170440183073262252,2792522055609633454,2060181287704068120257170524848,261158971134057100184603313,2416720115655295504017710271156,2416724939404651450613618494134,295005647204031194415647416,2416720106505422160305064266428,309521021757291681923484350,1393962747637560196879402538445858148469441,295009779653006064391703235,49016907205275063747286606278726929263468438956638554970016454,401550722945390465270161514218711247859919595357045575579536345800,267204928253599367701547723,90258610072162339000617069796946516682148348086990,2416720102963449177155841968849,9946829340583293374601628581288711298145209043,295010370147111142921226965,295010370038774063212284632,19797810808792143845019493331159771,28041321078955369515743,287757109908769475543452386,20771623968550035493797628031814372,2535603468218824695829374126821,3289422885210985544525206685748572297155881483191128186508426441476843,401528625193180180577661620926860556473647560186124085716880804592,2416720111817976419928579787508,295010368723722972020099831,295010368057190227169266427,170161468177813165923924059079623658239,2367204931050850553443844573952,481942227472696063399655954559379803220774033384327938,6277478918638514198335653627367434469711625962084142861060,19797454231273252358516323460860681,295010370146974803480038155,3723985993964836054261940636429,28272923431335051363451395101193686788393282192414022901869590652886862607,34536322565486465272593,34536232504485276044051,34977260795473318562581,26947612855243888160712002912828692059063566847097510540824824200707853078,2178967919116730649118830906138,4522067079435602715,3441134961562569500,2535552680641041085551484881696,2179035627816958242905461050148,2535552680641041085551486454568,1393950783449644545547652123200559959690028,1214212565989171578701220236793348524657454,194655800579454989729811248,2535567196014765604528758213428,1393962748205616195613820747478534190680888,4449939106989624121,2416724946783781379477882948414,16771488997880953274722662273822327665559751488,309521317409670403855240001,309521021757291681923484482,2535603467923100116571523140421,295005055701117575633980237,35124870803259837336401,2198842661361722366229431208789,20771604179638571621174652308573016,152007588950047889452217253181082140835156815825754,81484425958058340947725492758567557959920558689116,2535523666421370264075031694176,295012729672812405223934823,284125609867331494414273386,309521907543375366842174315,309517479982480116350471020,4269801719767419757,35273453658931121900399,2535588959633141468272687074164,2535596210235733552875030727542,231611125804347299410612700663967711365232870336839835171827287803040597691257,3289468959338688641963014366839990154858107194608443103854537499822972,20365975776477002337445484609948543,16949894911616990451206012632790385927225232256,34683860315545277483907,32617572777710674955142,19797969277208054009418049148832649,26947329714908563470730646591895658692901005558707092912119787214338411404,3441027209423047566,2416724952243531265129094728591,33945288105411483814801,3441027209423047571,26947329714908563470730653534028436014689867026210048314464130580017990555,401545499489233878450216827397432754166510505701290097031141477276,332092513110941,287123064924724094276169424281807768480,297428516934113639766051745,13738544073474069125600190647202798552849468323,233958488471912458624851263858265836454,20771544757314549063708646326684583,281706577618392367849556904,2535598631332954802822607358894,28558900509164714169729300489096111,85080734133488141592428278340436249527,3723878399419406515654096604088,2297877871589615669211180846009,1862244444553102835293899584075640397417405,28558900509164714133691718383455166,3367337155829680722555200916416,17850550866327872476104110577175490,766334739058591863637252520679912258530940036696656854,170160575652757818778642468789777222616,337363990844961667821824095071458985597783723483659050828228348900,127328288036357838957211406267036764868045562766835894673761997079243906821452655975877607,3451240162697005392365303252413128824923996327953615442203840615304175,130084172806764756665807347629369287564081614998524,1393953441905636087568939621872307938544639]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 7290081990439900631514970693366114980574584244275326384303801338964378103817931958333924169853860904026656119927063617303982831024088484725337848719577983733448101892191208609323889394925363568600806405012590663106653131884278487116404118540285833795359826852050779639108620051295918213047323713692928031565579600706090537522650486988159985211842364087670229203465041623752827635052928136637014990128720243288126728734927478202117962212176485539165060718126870898467685932720366422702888832516843168459372109530610060606735995291777777174268358463503562180622790101820729297432959758673239658414351369116250443071735582108943949606679012378955735158186387438108057001653475089885019118746921692684799512036763967511077007450315562488876169799713128598438737612807460376881988146730786791867658817901418042602032161025252744244951243126473020637931961366607412785546851930265298241768661909223462848885105050250487195784368778070658714289557704967952565343980179784343052923561138943756090665487688574191304654700653247424696451021815975482131855393056645191290365272426448568907586160150703441891048543115199703033178057241256827191489682835327607913693782770382607350022827139684375558384876917199589989083937646868494486011774839298693021491210405078373389708580543009108034436955972206688259066778635225356025898530983436899139123054688270467658004274849307999151470710984587107747916951065318490201967112366629737458571804193275898355918270576608547978725729048355193836491366090664937319181360685356048440842425455694203457059801171448253688264850383444129114163513803115780695478259951200867329472982286492087149591986426768066528749355941825117999926146808892316374878395883636781397632476880823486516928598934334483833629038837557175208655971131414459319022753249480721881776139308446202841995742379477057698395902159630290566757481963163461777001041076321150774329210619892957497982970502088591068856446457255717934601756717625685169180509663792373514924200867231030019487958323194920977379415756418685303929135895402288681513318379047991212569364841566704873331937688938976794367830218570951466390734096938883859204675812883384745197922077987238222479075085926191977098217999885916369030191685407103719157623312747106507635300137198261339297818637904606345075753067035108823245762051651501943019148871509403819372326443740805048347110214839361588771816246098996057205817649784739771305057229642480021072739419430538731169818598856994187884756398751402564583622554420581983380202727105231029237397167804907043370135597501671343479987523501985177030029497308131449220356595866056570336647862342406210918124462263808560895540316997259328394631152837094339840226616668451879036092322420596036502044519775830735487365405055696626551986161809201400479018205323374576997124581762609697889719234509001331562132425067872737983594033200624574571362038340030484985071804344838480810560514609123160449236235971687275586715887796490530595510086876358795139494388842114892087839574958842621117118231360164301520129645443529508217871754295613700309412352862477274575462109499602563847892832900507795765972980203719549448044994634222142564007246296224308379294876721550923021880040672301524972943368582588387815488351029348670491075186265994965993709847100664618502028762977381894680625785070969607132117411768350164422687340542556006133290272363608095695149953307129968752867256489842734351408509852527013717109754993268692043084472486318778705473218638015807289868720476319017338877)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [696981374021505145368362236227499430136885,766323777662349509022188151624091960906973532580760684,8544942326663832436101390176792180242845488635666047797647860619708763961992159618842345574124701,36011737594704270478495,1916587937562055419904715625452750540655777,28558900489821163078004112812985506,85080409416855611595542364773040049315,28558900489821163078004112812985508,3723878398829110705291095985317,2535530924107241687664913042599,1257898213499792208667982187691,83086648750906405624236197271744302253,309521022117588448206277806,295012730825764712262683823,17000161182701948135893420591386868727050017707198662217738402182331438684263961480370,253228318989209752806616308317693299896,229723652836768020453739705,227304325025605711818476730,30992789678531565876379088396995771,36011359195567810825406,267203747914057069894880448,2265004514635143648297930482963120938241221,5709671417315020788933268424736654777213144279,285334240286808576361909464,122302606976210525231227183333777132763,215211524946524076824612061,309521022045592425207647454,20771663611646398244932978344479967,3496068412215102958068530695395,85080896402660028639841881043818794214,3525789856442185996880531573992,114633657577,297427631382437072156183787,19797711691369352425676134310366445,85080409446566175342656931329540639982,696978713942881193163225410263440180169968,2476175091301586310109243395313,3733781915305984538622388882675,2535598632218290407782499503361,3397062224620361103849827093762,20771049518417275970855514650987808,261155131941134673973366108,5983524146108105723773052641300485987232370514925217140088,3496253383621626832231899876733,696982703249649489134168797501668012838273,250273620558495683493514697,49017029804917600840122001182985698972367407299709192127401449,11463258232688417329015929795711814926282509804,401540878071247721974822686819707160631731154972608586256755510775,9220259501280559213208430327558982507622117693742705430013,11419168584799763032866596819293124566759034367]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 17029978177267685102247560788107635589342000797170822273665613912657900770745483572162163550755714624812581836404976080130196938603554603014814160374863080092334004161514428187843478733623261106137486337524615703250613798277227921869125412129770056786520234821836212928641296070212805472150481201722259493797512717919859784429593144766291776969629763350501436965563088845879553947550622503646091005684205497056662129226886967370261035152263234572882583981030467508919351783104728901208511529647127060273972804146623257243930346355212610942006272543824884012724002707410785262945156912117765202537329181128936109740814274739778372892381704227637049478730487153159648037007249813439127961517777510142207632896634596670658179737784685880613536253688817158176004637961086905454595645042259401658195767160747942298526615365996123583488631516596680488978133064723927602792696431039335839795902047337722205083089647079385860756111751662262103167214628378482699943355212774597216382597676785480741638067432961338089844279550478001159535949839922780686975777934830058815710248877690995087444210117534526923127834012494708145163934498442514436041788189523370913182925476434508245543962352910676587560415169941284235346311869406022338375245748516461207129372368867080775921138415696616414813162817548737118867638662106281661278608234558645381382856324259595694466010970423316090581690319987967317268519892517686681519782892074767137312577338651022350696071225262082261982462402492926021255078416227367625903925332110485239440459152514892628296059793688308782381104290329203970090562628077107244542449762306982537161621240741168884034507900084532484218705567253722224074520477384910250515904135676508223349932638987775080540175171064975676286768350650211800148521241649770045418728224966174807085365592655098902288133741142757530794604255885629628307178915667109517556530645410710735619622450735472691302169241011769178695220087435225866671038676737134320032027397424430420417425653514792430714697665988089396051163535989990057770793384418201072538628396370381705529793535458156568316801129901114215648111444109289618352443780347467285974346103787888885140987578205274714452463945786146409872607804690530300396393784132345704265539993075861478739581555986154024356494296522722721263232371939578036463348098579886110750778340829843260217032479344316006987358247027821399267172531353296958791544752617506628794760569545182314286200421196782020399634294640396471476275244274848163482545134977087153928374459189882332588743720629676398673465793569429004244644017256886020089750010645415309927536066247278797926438107552745839509913234193267876370432689741701169396002603653389308703020516517423346305216116709891569682567151741896004194676117054270237839828224053135698083769155894693233351000444682470092120931678941943740475471031747203646264466979987220982871272677019042939653908253522107143337291955528936082918901524339003430066580391873829242427875980439484161800245314164207227637872272766068187889480959256553926641)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2535603467922793871793639018029,3289416291140720855922151681158824280881190641579179025485658944261715,19482031767178800025180,227297536119247087384546910,1624356273226471383263620124307,1465890275757773586184419430042,28558900489821163078034912023924379,3289416284712282120883882660782431372048376892976105855227749349281540,19797929626842934818383679943003910,76734724026360939554573427816699901511534134447899,137392037848875990591483040489621365951628989714208,3289416296363269571600329394818501181218478468117233644645932472028967,3289416285516437772852145034910257057915630901092363436612080833744762,26946898252088271579750648445588180961306662220868426979877778481182298047,220748990548553068808853809004211382836548748930627669229298650229468484227008,1056670076680997314800170032439986990435874015959994308,28558900489821163023960917284540357,2188925842863928054217504739271,851169719449883117665372009516804084669478692498789724029749630546438805645526261629088744624065738067930,1862077030608663110708699844572,295009779274655323624329181,994167064390969062172165698964461108045785934427486284884888061039997552165256894370300710884,2535596210235733445120742412261,2416720111817976411130339545062,2436561007092903023125591248871,16949894935542932116066131612558935623702695915,6972782341733442377685606396582756875165790789947584635376630424385731421323624203935719711909233108311232502,11748931040623403147343777347917000307876114776666075281234318012405480928627639757949887526260733,128620083988964259379023148350780933777931742498815]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 2804416465878557124558820585605372765996781645525889961449465002704535194685384059324604375205881166834664999405999680348137811978722821412482773096494161418953573253172834938546702196350079819586553534717060084970655210339812846424075906681214558924953419785184506407428787007448444995090098369104608624283249056169111920119744012190830897875152018239390924540733881140849614064560672640261141964410736944292148310941073572209657409199007509851932155434198138697495846434160028456399719206987499169833651035077256531350536520819868973260200646962816102772614327464754398067175203993399114653492281863577717859858632753135549479211779220106279934598594466908790333934270257638812807463737230484787545357777549690040687380240791489832465565959299893046708966369756380381366710511829125593273771054176286259488430117789657446899950250362156094197924344376143996673199334665557061456076459554958514058189699877331014757313243786738526921269912926233022518708395607554457978854493649499592906164459651149254270661046014109630696503631508941369990259417528860474123290820553348696177856456419540940956754684349799077973541514532248373259133862603002221864035353732170971478810907571118419174379857566530357415192615769722536693729998590095599608016802664251721777811207414595611330825792978834832767513719428510030628643425779826254689567668246473710120854830328149854899522691940887063541895340213132805453371578414732220289361712967736145363586108984573172779307017945494686005576320845700699221130994151272720279807824988002604052063827550593023276289578238388709399724793777110406616254535158027680152759419000809081466890508496676848969467774950772074730164092427111063900708395725222293697210439235015671234424856455623973332784388395808581194184083034090421199501587006303709538307524138738799370409960445627973244125083489585340998451547099187721923889097532995995759616971511226137819897379210661191285761110515844152918609716778550555479439598075979316377320255805470601152291133616185972070166833702737125718103718727895660652109331570622599055711465122729381908197547493030759951053889312920231752263872405644960669870903124150039359585917615638757552323977054976544515244641350051658444906949235905369804949265742209642053523204573296076378255127025475890614608622503227446098874865286022998509648625461966692367818244369083026090596505698002737878318560312667059374210948971670014780066610002352088730621002850287394119686295683593032687462157334472183382583486435989534894405427636121629308258026708797025898401351669954991960280155519426903865135827504519619192153234336804563799034187608860649553793764496747155251760091025208101648195329571781422613181879557547523251031392590843929334724129763695085445769571045637835859496655693121126815681248127278214652324952100937607052075312125554783187351253049655914850528669753355801080179364658246349091160831199282811431264502624816451664620575832704419576)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1862074615857860480610784923773,220748990589001221153180507503393506938877258717096107109046658198819148550296,57850827002560726192281,3783299521305122719465619837082,28558900489821163060016102583029916,295005055863324144141750431,3289416284712184035182225474342684970823721760273620613248410739691683,33913100087572523981766689873875109,85080733846266708632088552369308717230,1862084287411306759111644631216,26774038560525118978765806822117554,1808375730794670024291601368879677622566993572023545237161628344684931443212046518,80427056746302973590760540080161870015,27748544975168081707646068865159361,27748544975168081707646068865159363,288959394504172196780888278,2367161405736433252528250474711,30506011840789780536712614140760281,4197832094177284418,309521907597321788165476676,27586226269962689858565979925827952,1808375727260531035863145140142888255383097504309850521881630166228148640993923489,295005647204097143637692834,28558900489821163023976310447591892,5983557070817036115857686683036770074649393474776465199606,14814213983955507540378067420529165233646610540192865309327655678802485217567372104187,421298182894876018815322926413023022101626383721573837370508595709,3451284598550832842499940324249830405144626216053721049939452528841214,19311171634843639299028164498903551]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 9294078048536866360765160492684716590560649286637355440995134879780866222896972553704848095261589166170772288957098161190419270071192268331648699172157550065738479996805342612497873870725348043867156433435664031592445512309067638371160008686086106342282590777472934014082305493411082871754206973968177804181327657684184152991979647714936805657559683621100571343763297997087115294468934460771341405228386036275110441543113407980424498230630730016624050372362084664970619111040563897044837288047763724021214458355057071942300219110992094268917707664709553449034486967507266864157847370011534728679108172882421691125766915008122904345113692994404971484413559690731014494856682888707172008336612798433552280079562146980527454112434369747612400753637469275678960440936746972580737864886612950428914919313352854996429685293095329415788760147764887416408621123959986069668125706579423193668001516338403460854707640521197849189379696891065518256385997796358405291250682159280325928122114728846037356563041935433460316271542447824732764273345559316234746800839049021883727167960926806493583045505824284852732622239194136511691981129103220039400283999525013921315256597881540461013113120076821367886887151015822798121706498210890239642895817164589051273038990350846579900136649328158981885708730936997064568594230357366538938021507608167522728402221465692088554856193472474715362096691629053982250383315783733578674595014601620848930736124520595156915311280941407540610204362951048250143423102500536070622433795534367690349668876385252465791477695345323870585742189397636561627444377689689551648665545823698854500277567289434028292605831947267505798294383290012017049445564272123103397771154984289987844634681900623091805923228841335910828110009135229802348073543062628126394117132056678776396828092416614047354434284197872297880606121017312340943289494612865296955611003101204362747187100892553588486879131879641855347737598662915892676560742733607151698889156848233064145390177548791833235120354629126019704528860627410419825654761374543984169802846852754450699401052332825938973370606908991788303005226782995087166542694694296316018873620164727553255153688598944190301802415463097976324319518749006062369501196377003185731624162629573902556769762568266399184293111430713533518623452834139121811989265069707541584814873515081658923862950339269326329540301359306457286506477293973318119822769052393423471524440662330759796273088930935878225479077173157813017404503980954359977150810122328056756355941044161285736812013380420667262980868037770386426918534551374178994572076230793760162709722841212664940836292453311019268643705504566014634271316954657203459335104912038701426194520081219272142619280394551538541217983684408458066576802401906027093548020381762260468185819653388614153500819783979924665913567495305578137463100897406318609262644882838780174451594328308982118050720928596560321448984372253540338278724564879882505984268911119244980)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [34643504541972847946087474830398003,83086567383558113670699728135531582037,20771663609223527397759881367966359,20771663597138697861373962836726437,20771663597139435731136911218791089,3387150241825214643048379273906,3763492480676610742041685414579,11151712076953426178616785884384918095436239553,28558900526089675536221329599484625,11419310161540560920952526444180803385414963923,2535598632220308038011507200724,696978715322273232442685178436080498791126,3387157494051966757516339892951,17039163253214016248940709105919130666702754521,1181544793663738137769156596524914416603872,144231542195280534396027303168565629666,680631866995914133150873128832839021384431,30830520495764186554722439661015793,36454765969963087647475,28964152526570973050110250131804916,24989077542822864854470064651555576,29074789135630457393913,2178967913803419855137935217402,866419994678011,288968249103578110230057724,79291638120817755065834043360287882895715547534085,298631539093010370434978566,284130922385447976535479049,34388009956583444468491,10142403245063541571758180453602061,15543174389211310167762306665537224987496419638113975595394400137578342694531031978774,28558900518836120690575755425927959,28558900489821162807697973338231576,295009779274655323622757145,19482031696802539787034,19797771156011976901864865741198111,1053679845579794683667122497654532707061088830813426467,5709671412660775642841675329738924394325791577,46773628245196810254692401023944452720708388115306,26946898204363015134280766757129677800484917505152717102477613004881286000,1257898213499503969488221262706,2535569614457565370476894114675,455783925712684010339980148,26946898252089075833503284141915016979276159862696260460822418898905748344,1808375730463332278106814933563512234053896720082674234360397754043938945215386497,1584742191379025358923307439023,26946898252089879425134046968359742220048098428539718803912710180869592029,546548029198543369835244446145802690025406399694621420647810655387169466578795572885578311734729585873919]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1219322304881595124805896694508753375269312640669047414499794667888947717176322538679722460128429310751574905001142487308359508168386872936654046144335606327367564456823658629099707071217029786973755726205836659026606716777542512365446816770138605070317970559256755589955535660460246366764352990672153982344665633169960974046302315302040690038694541670952359821752511419085966022943858150116400198345740140002195144777234501936068030519372431318199889743273867701520842274277656618152631302047362918012582502634892547639869032359609104264847054383235462450464297711748243551341072395208189688595332212366905777208301782550097394174417803969779434130098064265185240361277711341561196980347894775373043421146088904386127489319980085503930386800722271608129659640666523413691489921728559794280794447261566849349703150780987666366680717024377824263384073824629690197530699084318124140138765217904123304466638661591715410128331536820313613679400818296864191124820384713045341342574529919458804431637343429348901450809826040171602320405432122745834364174507688764393319165739579647260725029677037966385537701485103235427643972061797813867310497364836523789445445893707690423410117300715534232476677905169163075903904363059844820673563823013746474503116893044923407091619793409871370682097040625903839035415294557881237067455097731724942978885128830774023839779698931355435256568699634013748135642922983336974852468377936863577378406936027030904194660061665235673857971175437744282644002403761346645149236018244773338546396694195569089202829395034804008999902895001385621677424379607407495765206449920571777614194302846461503842224577332685027204636338715719330049193533634004006896402920056760370958088697441077213494617960594071739792306799638320962902410234914904139946781643312714407736048943358950190750776128734525579532963108844579203288678763543193086197420932184721237667261402974644531258264236139473584396430081999979342693710980354006635570020719417079123902110931124905245832379646665790639757457193326735281504843796163507937971230245896546174290600534221749207955593915516365810793792162439544622278324267056249422734986354010013964868548676628919468320211349650362193241163709273138916477392073941835712538256372806496830174653031537429791558902409520045979478657840908660839602427277168488892620107906125247888888638351133718808124109619855999608714578996339191030958983009405812886384638031124486136490747884609884368470314693255189211245751453201490995820954281508669092676962673561326659788278334214541050463039807102727618323170236613052596003616287955486132909695817219859451431767203879684151221845753763209633144321526268990902773985022010524834217604228939226941930178287987942936433989940056873227681657367351869895768397853616270146550517395387515836125755821701770468199957876711658809893253564940320231252578297459297825000584031096511979012237415961044106564913215488720217890101966130031718668592995533176702006630122596782650251113426397677468988285968)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2060145019929353439854069306386,1393934830117289168279579051821067371828246,26946898252088272290909396063801566040323407392030546755129028238283133975,1938453072505124126963317885601132298523674,3289416290337350009297743203490451580912646926883118879036567661925411,15543174389211309898103601829967263623308689877345604240843577421009809008414379562093,17039163276476479889332722964336480395108308107,5136274683230205102845134689945679988393863730321383389583401365427402,30830520495764186554687263879353642,26946898258670289907121174271394497437937370025570487534335773060580660533,14929131173541756997609924925609276,170159196300359219305725800727160968530,2535530923518963604298142340435,20771396181534340854935354393777494,2416681425307079708164027471191,37782931523471180518764,14814458590221887181380537468338197058677666797311468774165999648671959420908025042423,230923870838344153307108858,20771326824241697713866615808120319]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 68908884971673914726594199438826832473631992280710191926915395347692061060151423793287978440749269399466511915748217255304607507465387199833408294602728037764402839740803404101516425037900428864864355712115546531279007015536332285531620833460825583381807710316832440134012232089214319667853769301505200824814730454820925733787736887825840034106791202870537774619908587724087850138854404334412146596426529534001412727294536559945733306082129113494383847430329537012538825616850199620046350938722802857400195133722164750376201254768458759293866981855222390321851699872035074964479290757646564328613834067422528317145632477690411678687427857204494892129126888778316994070583961903741049990372505601719474937517205165020855082687045954783528842249529945558778691886148067157028781495481862794167786300332754523857964514353989066215698471857560861696804002092314195421204187228165360410850244308722619121031006685197021394757532892246460460717303714050780742911125040412047119091588618915439123830700772233983255357721658876545158228475719190567255355320883454680532609080901191020940216796936175362280867858797163533160220838045224058915402181039432123918570760488896810720453639108034131059032445346679508057216375455320244365973281458414940472510208684348329599748640355450659560267274998149788193040316462706651484918206947431149345239482540865652317538967362572893488552537970577015037269056646615637466542041695967882464042697247771200299901874909552463459625324552484049855210160956110576144436144185091471274638773867039065931563928034971342810254308238233674267345634611658367764182046766698068753111100668187011114650656335206349349110039710053936662599075943763091779560603215667768093101034405006875199356392254928920746154677970437685726789792816884380227108304393387774889589365266621462765803598932473202168731900479429763351929957295428017399337816666981162589674478727918168775031768618844614899244330734872443354517846844420721795575208866189364856972845315791589142522441674367336038181351507062202038582716460405150537124573948639149403908602567502365534475436201406817184979419273694670735428419980457726216738300488567433069651303923056690951752225148322237155226367727875285304818993496172073750865241105066571005528498034704962856320729868870778660336817044000823569797651067654611578018716845221993300662854770152331204050303342522760720177833269139300933095688856706215666320539411753561464528215828905198088046650929245620662766314784443198311617703113674181883331599646731870480438902182802087509195850720746395102963970261616906238695565016835148604993984112569629386374496983567472301196117336099743733657484246511490851707224196622881483576351997997685541274017532979542389647788863337546033253466210504670888463420193384849160657709167434469829531555386746809844608074544638136414178215685594677957363408274584723591288639339434170176648622153306413521004758843908)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [220748990589001221354047760042611938127933343778644422294500026311128551675531,147559723985865621717398738982632707735,1072658424582349537143467203701044407621319,9679220397535906300379796911529086679696299739,696981374021416008849682349984063517513437,374541985525203239863019525811746346460358044022956769802654941018862937069279,28558900489821163078034899139024608,23071001470913535946063366834170936259157857475769484142478138015161435280381227456252,138857374735248181462089003969211938818218427602698,5709671416650406979207696902906889940396300128,46773628239736340025296322227651976395709397489510,121358040956566234298233624385347887382023950028677458662478899862119301254883719587977064,1916577303737940581727798485243998382086041,220752635452470860118370119947050135290412081489203199878466895354267999557537,162183341310009009383586569518409471911,1808375730463332278106814933563512234053896720082674234360397754025920148659394485,19797771170528532677318195191371703,19797771156016109621097509833824185,696981374021534855929305049270319038748606,14814213983955618022251029542788422182016983928960643896207748890270032093707587966938,1808375730463332278106815522053773278808292846258457158588264724962449089133696992,2139398573428091102713608951778,1808375730463332278106815154254843470994966840255170642514060656465059765069174762,2139382853850444941256790136813,143571552982918521759669971539892656119,15543159548826969168474390421535711474109477670645069903684928633365482118443640313855]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2515040149303986013262775762814904871343981633173394496149516591348252291733470009915277693887386550575478830167445589350160945413830117209974426947578200807188131498551279244520217725102286254803209721558594093631172354852358597280744611229369000520416296041417975586654337918099224403520874662707378326332694246444564124895222163327825910499193343781510539184226848141803446664664638562262524367688405306203501352868497215773838379900196446942033399073557049977240833065173635003253152234930717798388376077994043717845358156217644926571635736123900591017724953731749931523377592890551389085058342005071746635533262435955223774053014440486150845822964306299433403974459597395420436702642581464679442886002080883571873557703128469323152376092556897942906950047287291178303940403785332936838777848601393601308349173228474755354038455693548047448661664890913938568150470531856277298921914035349046264231291845262755507296481428030571766806755875129937876843545723544968808366892356186508699496533338412625862525173256039947181143508925234694505480906383868127844045478989264711933187970946954480236326959672718378009686203193064161168640701956830386480669326086618271897214922024061184264041542545054100939330617056754593100358114239544314296066041769415571528708066493882052294423608334408881663019949891131490564837455108138946989175989936229364352531951856499809954733549811442114578772880466112198204441872533544415037121588864825798628795457363372322251499475960581655065911174741526399836519591980266582109079421491128022228261952894853293118930497248048096052690515565946091184722158491902532899672021325872135945885705972172676209933674661853455600425987234498838399252177388336773232845488509658504046243446130443525616909080774762325282589127062376440449411752703850220999134706011502221865598501390560088116353713150005285541177923847795008442490049292865416173426894040709514044306016911405135344666713038832860562083827104741154203652236313442788026392182174358629604677347525131832446498827306237396605697210034634491477575992410727048503199689405089125745122980866500822355273498049622144283474901644390735134341995316974626688342630251477453719733462361052185674371440807598615030212524545822402978563682697196528432592679368598433509282461204579677520429361606892163062898258930467435807022848102149748699723008985881548075885904155809716327421660563475045619211523367921516893008010172734628938788790307551445813140229970733911094158247460217704058298719022141900095405927109045741725690563883359892093981041270599222474009085697809255290522307658145439373545910990342594408274049401718904181682426639672827214241665568608782816139792410986357216197223367814593419957304082941828510558548741573214538932593260939691818688183390905825650872091389698818400145812919111000909817203274121109781588799667222916338499081885585162967441686573928211548166637902413056575208035965074701314925021194)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [696981374021416008845697781199944704383025,11151712112845340789462122867077162191831750708,49016907037657998455871652998849796524757605047919412864014403,19797771156017880778713777266514017,1053669613641259913170790741251963410240296709643851951,2416720111817507957593517742278,295005647204031174551427283,295005056259517751550957780,128983229165866174076626465393364325508516498069719,43391839340823984407274911095661935405580975141847560144836829,19797771112493156206982034696722654,2416720115655295451241153583327,26946898258676115744101588771314620111632099401852285242706049648277477703,170160981271161950171347030370392267090,309521021757291680311761256,309521021180690184077531497,5174360963117194696409209141979780315047680375,170160981231625249611961609933617387942,277818063226809448945831058095985023450,680641837828663489052670360903226650941922,26946898258671094062713279426703551480093533268719403358350478420667161086,680645826161727554313344842987390049606143]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1216009362031352195103326684979143576052353033193595863075407822331504069817985250840498148550381591594386966929029854670625743656997698764415516183037470263461750385241171717967503684628541087937620959993867145247933530900022450811710192827802464846518696555356994100623144689277092453373928004555965123678959144996941190363522710940934115940891840932998902770089808571351720105069436791876582172511003698977655934662194849173535233039909372038946726740767401805841761690464671499677625743160306505830290596081333233715970531629345667701618091028445686428836400206388537945722072968316948395871326562674050909555320414065945427383211283424813934618622365805014145157834881198963140385521159650746931355651150204470217411192286848230593674892381464961005073333477842501344265480099382021244937348459554892462764337057728873584978500458114834796448899188890889787219214873741107393502394506036808236540866202372028339065410517683867005583231802703690266188385978333200441541976189422530798355601848063115967150811541738120723711037660286769114812357155851043284475501690498932709148802455533259213836406395806396610889349857547721811146977577940619731735677350248899744037371713064372008380116897284160465138198295509954295289737937120861702147117252572596568043552918938562448376560357244051894925032877838680786003922120869826870383655932398439654705466067609299347631556865789953980218034614181158882435461218072708154749864903502465084951731158039382304219997755820839609182388021370887951673684645905055402717859028628972432126408667112700430029463470928620599820213643184914165041459661972346767447100486698478838715974020068364485459354966605611148173573056129134207497070841780959105861153555923829551666734325846375064271141646134344232447670901846757155146973781053096525417583940262103148049203775673798576670583426826028554870651889280012387933240336945710191921043333995071974591395464988613646736091666094871401853181234727800063662320090585054358308259256913342284834160404895999089140204551758931061591088923402478009639459370832562295298277090063048340731836831610140189469824915050508444219445324190516681334812926353883225628724745984230308929297639158754664429540874434143745209531410872420843641678550406062004084358532482842866245373359813375925844857302388964340188706675316887732776468809723429725782033703956981845707770401592621788592387532988469277703428215689288566729839347318078498018046348148674250759724963875194805885671817551123086055117703424835592694460302648638283801491227170896476242132749507040012620853833725675559000014145175488744327107793715108607283865240495520700414177728645013739021938831968640843620655546596797328318429307866916287287439395511075031316249984950724197117200428693511762165859491658877620856736305191452313855233491785070883680201781990931223727874311004649171477194622891665300)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [83085918346450797260202215567088704006,2416720111817868307136358931019,3763491271455481050865130691207,691536854203569667852945535539870905555678,3289416291341588123427877718676086113029464114449522404091520858086166,34977260815278487690008,20771604159086831732883657613531933,294996496537965968166378372,144231623334843022827551643220410391476,2535528505667036179848013306805,1808405589626587318475114841658742398440303596215195940167356321668757426209708993,2535603466890064579184571407318,1808405589626654766063021818617463278747669401547385840130274979467559015180295153,166172729059495779901203433767468194804,5983425371982518831377173959038877454103933044877352688637,2416724938666277159151370656767]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2494864162944588242025845190675053756157994065953781610515010919518695709279914388707187618968954761263827696772569273563833055174726724824294796164945375932072429931009619443037454877266323916329900798147359068513014881217374123492535520439534998760534437661523138669704460952175192108228827147934147013836266185863643777374798323365856117131834159281386749690754388895619491380542265994724533656697846507580562485318033803959882283002122034312720686595408772673248468528500255785424331968373098435251223680581499141877565531142011289062896978824226921518289104165043389843563377821214758802628711556960223196742090845450366906710441871085977398193861115598929975867391133977048786188864972626893200566033704096180899567283629549515911063429525291016449895994428316091787976131669266748940954901926801507891411601571898946987901370645487758637055424790190827046423965325211843241726990129772665870268559374693320922489994682618737876659435160773844536433480429741668274998097991750057904642297344186594685875387388330447613235573689439075236196713606950942821970038416610398911339625205058982841282568551640572656652115143609740398933294155479519582469936569169152657885909432450689228684598361921851447347589516529936003025927119545444693135894343923933065171050199920800009292523732957851119827138287384294431850937152660805762846335620926182477987693109231383408438465554983257382209180572538518659648029333251473524866123466073905021287042609432489706610154949183844513239725140564819018110045263460237469562434594822110957169340507589815888780933224264478691745477878759755838626528494188234209151181940429495850713947444385139251073117874041132204768704035851782783682927911970791052134654684201983205236713809907806455677476738797422326582752899483495643082875442619532710141414790374445502947430057200011270442492235784924145305646209284722700977037608098653962767013706577899229941687502524746324672042654601282456161606017612676025972372722188106709156250764829345668256600394745040252415039727107446743232122292412478187830412575927031650626355524281211897571661237217713916888659664046506900547562487290224286292448900603508433291349992207428844053622107161733678341426315463280562594779959550795223340246853598529205225697760552286254357102724705471142904990549988009211488101043310515585446985028949302990850488378712793004265569373447045272414528680800014760125805981304337130418274534319924211428123120770726449117652628619503884111867341764698129685976099149290772458451504119658848312746013705853572699649999451436010960286103249476603155314680158712890531547396015539749165270345637403630575818358323953985383983076237087805123856503661035032055232556793702428439492024260913472908770499254832418018452787205018575613890282430257885332976095677282379604997099105695233619604297707537668635251526768317114242284624998248928495285376979257032842080607185246537450049230795983115254241456)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [85080409585220295445897991634620668952,295005055106596246944111723,93547256452272025230042140412008119280048630717557,220752635452423134660370824557327721077779771130560308048438769948562060369038,421298182796616703185448877749158883046357757158986747068081921167,24795396738501280455829,1393958755652731328167426627397968030784674,26947343194880892611609357264206737706421894208716673234533199795414523098,3733749273570877078898041576667,4103816282623949518489261861678327824063552733,295010368525626155699166433,85080409535697858466352200908467625187,27747505077725803496247982564269284,37045277922313553992933,287123064924724095604334960205500669159,28884498559839123862979032716598508,1198462580962195445604309556462,2416720111817940303155597827317,658865095573719212306296994030896693796128,20771534832029731627527569276624163,170161468306633891232992272972762733927,658863766751302283940925627301862029909368,2139382853850444941243904974270,2030448966096610019133438320064,26946898260321620301422794813469589294189449906835021108339629511626087879,2783042754880701183365567274440,20771534851374907582130056791612878,1808375730021283505991236857644822229408866002453094919917781076447147564282043879,3733738388515125134889763364330,121358040926899936535029824857570966972228695462791707661377228984950873326948541807353343]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 4547997324374045220398603747533042093416425384541755571015256208799402997842423092273986113882001427522478669989360646711173038904942158172731458270910828082777658859544768191145720064945986720641964135319646020934873314208378657670421190447377896351668749308244356942334147457136772421584277310708335971898749451724187211411488225362601858691585850613370684052317833186035250583080552014767873425381619075333478133674601299089973248924012641825355316443881925871288607174769999057981540954810540818896363385462741765287380431784867204427836213228961039947344666118466005435811039926701519435470249804409748143233637233615684094266045142786707613878752750130239863408736938058206842420967185844395975665072359302016523367232998348549678818380057858867657154712121158170451997464965804175720294997802562151458165625307262865845281777968971557734978815519138155239828570293475511755943258008301118024754257281262843901328806938509779370059263503557382637295108532457412163388076665456019884505608865075848613538729131478075506291403313042366924189203627987824431331219041780951573022008896648699633396983438848997508092175594715453705341317626357458733255445396765694838466972370922530555417152963505065628071109732472178727816652880297809587732124761963925688506852126599354504397772480246805867634614842857551299668386089647794057284825850663500950553466252276544578797854785483530890697968069337230606728224034184119458591049262148222322583819454951591408769506075989313429945850860963137537828870282944705443689610753312692245895246097607851402003520233743731467947425558518425298810064567600667787610706396734122192469432603703063310561866450975550903821877074111736811500324317366968736687409201740386688699616452529269270767465518106692381583388357735028796657912522898917460409165688849917513020537009053232412117907707660982300251290616514939121178978688703516343294443322601019231379288673756901593438793596760430988112047066313473587648390521988245193993690918134101630520274797645687362496893141730228262115143136417235025737669137460521236300197974917239152818139357474011672971670672416550152482488659052419361018078261621527556146932371119999280152556748528980813229657151102050059918676041134200363983980453980790334168152630991837640780516856574161321589923668238924421428201614504363781974569801012900276937929287674666486152005055247055535370462194864790594461036254739080890151964496781913748765197217613926882670157539478450858018589702940553917867981182301228986169262430800219638346332961315323492292575913509019695872962482789033904573248117002328721087132160606574652364570876004646825560556040118555373377009634643109890561996827756708265128398748807615685591140860184260806482665593091650232524102626093352393657246710217427913921837443158812797047463603458474142572725675085197092881481497069221818532454246790730578229419556468927826620448475991537395741692245670942092343606962243108260315232938843903335770945644817902680)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [84415795379343029543531424819310288392,162183341567575496416736700034403950118,3289468959339375199965322285048534694326270533122704298981275753602712,303476393019532904718556839,33503214829785167584940,20771663611645807696890254180507309,143572607906006375960495949702813736623,113022131890,284130480582260752565329677,401540073817417251084458332615042892105652652757655336778484572054,79292039670351588735838439290981634215997428522918,454574999820965605759803333,401540074332419561165288092320388965331203820987030831627919318982,994181486765062084562834935053837118203399967815969839638700672232001746356987968173413654502,20771604159077977079590677676449768,103082735347727096143486122515856733979244124509025891450292511426612334377271141135504597094648045567]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 99384775564996285390408207803353138449230589512126376086481486140063017906626031882639237285152938323652135990964302168420479519496266726735429138388825516157981092205922599479039762503734119781001918082150350532928301106681561070587218857886888053609877153844512188526595190596739233315872670963807502946555473622511583242635123287921807611740534717967263107155814936541329604461035535365467750796329285281925965548928756631854663261556296202941040640212759804565837917818939223783586503140261764749329055329337790009375331925643298423777170909880854010870120711849550121320926121685731078109975140127221873650989229307871766296275965316506093755566181786774892215025234514081210782222006143602526897514787983521354379792790588310573566666939315924359570781121452084160203802885634664461140273597772242796067583934424915881761122376891744366330445023308701850977546552579244955904064296974201193487140331464552045477137472707958921063422866880632915050303497046376423080518842494482923226473035594733733576197995585876441967022989505300835966336301641120705789584749928408077385217261509920172884905992291071970385302096900465244426439712171397039479115057632616792013593241039672864071930607867059061430916311603918155802884123687779621961989059518044914442804028597404701734082204615707580013503195856171793004552488153100861142424574547409306517929128452235153251974380429178642411287351003536300187777746473975877506010760475126001866074906963715107669039661453047966708040976670413663863664750611232628889232909115640835279701486452097890712743036666078924329790451629215667319613242921652444101197610036962637991200652020915767574635106489010946898696323583752171169702518588860143272845485065034503332313668860385359640374443813883065693406408164974292169302452072826187294420522871803151791714981155215590383839640333226748371860104654350809017607942902451606835627838332903185657413107631636121343190458886940433154274298729782761108876571465879235924485931025178941550162178520449003100210645531424513996962253063903586118646252405513033611294516716581543326706545904608639618572545064621862482543610771141771032948421852358105327503041666836893196578422131533779315258971108838771497954589374695750147697710502214412663107646426186590588977247007253102769771366704753445644500999402122579823027796338592301459029022939862201257862220945226185290056889973494108040328856158715446492833239393484174173347972700247118307873490319393637247304456608841840371755683180807895933184106447012965438157537050857815660164484801215061560949592608735912425859266904216358834247634958609908269913182342065231159034019656040954240193437180478223023362205707000734590186973883296192109593257249442143719361154956596352318076197493456705239557997059347174072482828073008559207153682173692634281289666233621550483772543188656215932559807893394315065361003383503078915593786495403910783175108)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [213351479155282400882202658588556288028,9244779440161534910760419624682398889352559214151657873441,302267762383839047575396403,6302358065398380747788847981462787703861675893425423016002,309521022117447692461957316,2416739458616847929026079776994,28041284905011002597608,680645159194544252935937494902690819137773,309521022117658816411427054,3451274720902021622852134961286028842548629918999824774029514841809160,85080896432364544363243069945636610356,309520136673969663410495806,233961733647573330970902385238375162213,28041825482103433355624,220752635452429716678502023679839154498428716305415471025109787764289423434146,16815458861066192632015828911533701126926524840,295009778193780417133306281,220748990198034269222266101928560618697435104425098168370842083425694232502750,2416724952245152637959419879904,2535596210235733445120743334369,309521021829217316310245858,2535596210235733445120743334371,2416720106504845668766435271140,14814213983955618076170920466535503836128497745798759519207796452767838695734020301296,164169799872778653235274473033784156662,736405378135350127951422032717109494776612215581499903]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 2205543301575605946068718861649549098233489395499761560444940248553137049274815155041972265076336425684014701358107732797779179810385612282530741153157832130130827453992917575469895632480748633060934417757825182993887816257262912877550892932136859296503936899804007327447068664414111424480727545384806844201550021467763193719282050777846193142921927748175944075528015027728160579841265183599074196987657212427620742581150573352991002671462659435387383749017011051735634979549573332372841411952604438899711262343424441556768896647687504843888983243941447198088561653084588141630299343919331239289502473522219487614751820182702668742888296197930169379395767022514981710176759327489097093910711192151500174419904812997275970085496587011465601115101479313694220319212155738495693365421441633678529525050591430154486729672880731506030867279196806197408533498746773042790583746652285811539971213929729057985956285851064816065208741286346294162394755919925734898175345115505791063784656658124506983835278373476019823430473931903413427128387768306766842306587475005030934613439177785764778026796647944285489309010122150528450022488074917421611122158494818378120762650102791368717276544814106607751283990679268136681064661064064553912621571066869191707266134523883103632685810262952648532907256468894110367813547797693497592253921710014454043123505674840079963270465738411822592933917074433312878929922339088851080352844534519250574235761864465984841313151184061476780931360817646864083171251447760187779168362358567314382957695560184470448628784570229075435035051389956290121589643787765310628185025505584786749717828682307290926459633718720821866893779432210543532892762615048488921704640682800556095954521300735101583779467249451947882331315894724904008415764803498916937226879884868975469075360577169073034715140740553564476510074001123419016050454385658330591616404927660068872732044643904319330499146993880314305407159356669889501181447021544201911358712366230315791018723426518661730592845225695244029993844049349147524822325087452556805337287222145427538487508030143409852453116723253081630439220867431148683878169849863598763427187347981829157946322407088959025420725516989346792776489743702155725389416856825676110454658893350894798372891558621950879533951726594641000730069801751420460874087974934406325733205021445801654969946301274674804869647389298641046933042644595908233754606310620868490943769033903682834583332298905738923309798175143586416134995215845919780485099879002991641046078186690331609767201904327233107104220485053057928187347519699385954883852737191522569539363511308601213493286175108755980803151130623877505261513953852042633095876427123709119184477691487955784970989595301372084680106889029003055621771188360480700689049295252490890684162387714082507155824961924911383438762653200950400609638425870408022754956496192807704042597279739645212580577303363860970417205)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [10973295243604291867513019125582894642930573826,2416720111817940382333321503284,19797771112487695916704019478536758,11749069559071736828107409238313362883588481869609445052195357843979895701595672110468292789297752,26946898217532675876005321560333828128266915614123431885598459669701354109,85080409565402373894641550811883791092,26946898252088271579750648445588180961971276218760885063903636800022143880,17000161182705702793759030786735912910727533714365355313927394409431835113224122295179,27586226269960476249261733025833947,236630168396481928782963299904695985127,26946898210950657646720497391713951398037513594192488423064140216306918377,220748990535027019539083536875860765194723950730315916132759834005790444119023,3387128480717757740762035610608,1808419159012112249245131683674381710839638447698371105006928652382028545344824307,2582557743240249775934268306300684356904095930633208336331913612437154435080870312311910502990686098997026294764212216831]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 3346644113813978750397057837721760554355244916013630167178092105506540884705999714127333698822505644186306063669756372284828368094945169720623994979575682127266039565303455770849442571437119988291912177406435939059531027030077499400698059561621512309074500995204617899553559375305990846950449355147134771728024709696517763309968024731578558873323051393136666255426378138996371628644691108796261700260097251215934703618066498226067575024453975834010772917490566835901327288267254602479351735133885871639856358289014244730700166904216699612034103581041503248173332197258252706720343976791385719487002796837213555159202815764415069387791743682187938800374956288439081980213131542544795887384820502123127623132529861991284584856724492797876557414075287375269111946301938766936204592319929364762132804198211601846988966795035594162801874282088255453319192883284239999598792900837644114428864786850718020384543306425020897814460640980170427662740880452676118591506563454638814122952860713540165041551311074866769344700913249591805143841492242853826284001841854561806349976778313327806553121445594226729329749106315308872085520957739008415459815927691792456338541166939801274811284426929216003316020738396999225600937182090436530526618424789163455181222495967675665613844398376381979598676382894018834807861580811646346174195713785152373237937329571031492857943831465586621300399466723474534293054986316114135716771907418628291902479773194912972736712940674650198827068709083764844933822791509109092572589751963470158767137466114379139188767820312925229083593059962186283130888610070274614308544199835749029803319434229860046235876662155712414817576498534824833787297245484705151112598621616519233671963341078411425678744644722042971788531840563696337706968907041446594789311034672794958737057498987352490219828441700814066802907792667910229889170173170633860084341724705344520403920306628891976320838852910213985176005238746331815502314587142863594466661143567204687868297963644996249099850944190118199427786514723243714502139972822045889571485440859154884995340253284889962034901669608515838085429320381298026615252315925765470484303843389972598218185094010267876510318825771622176988537035894398886289318353080134792112661058955028191164027968092655541469067921590436988938608623225234348230148535551730699141193901197076221714662673569202438276172783577191578274670771166868069699984647703554932643691589696755728796905906125986697008502581044915986012975304393699668368899863392516146323224203183830750047423189795000034685296538887087032457182568932388404072587044134623059387091633073668263696355176309458250716974972077326785750535583342813866489288959652533104471947424460438529843005246923195655047050413497895950382456827458325697213070506370369687549460607372168794678064289215722433528489316443498576460788356000459815490061087412566505088485535874704191566019583858507584090336421710729191625923837)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [401540073817405277732205258098472367607143512296314615363082282014,401540074332419561165288092320388965331203820987030831627919320095,3289416301788573529427472766726839523580123606816700481933195958707232,3289416301788720648999395892057241924894730036498327880888925584516129,3289424530715542805868141775643969330798013694456972051015120194004002,3289416284712282120883882660798766919664834893425370555486641043432483,3289416284712282120883882660782431371723779109945796304613604390757412,3289424530715542805868141775643971324883455717868041334979091390424104,3289416301787175893494203076088016711091362524841240191853764513522729,3289424530716327527394876592693951131271617575090750777224484239074349,3289416301786685411111314509698839713246971503570716245521669464417326,401541080409612158919450900347164224950929406061642093869742318639,26946898265258937442411535590425521512084153100094619628743371037790856240,2972677039846908977,29156265985128053916404721875752711812393627552797233960773623795161556019,295009779274661914518545461,37783165745836175877174,26947599314375235663686595204589328101021480542568624399968970074711548983,295005056800081646619354168,36012007788691680158777,34682941583427567248442,3723869933544035845960016651323,295006827147074182463677500,295010368921936332549579838,454574852319145377717314623,411052636774753270959334464,413470488450011326329349185,2416724938666709575084342142022,302267466641313578116736071,297431761831604795537122376,411049685295701477432812617,265991426614281858456249418,261150114426746624975332427,26946898342597853190402570909540425195230952199331963668416518654305657932,413471373767621662277952589,222465965307826231103480910,3723985993964836027870440350799,3723985993964836091648558130256,3387146615047755792576671966289,1257898213499540007081870255186,401540073817405277732205258098472367607143512296314615363082282067,3763488853161210035830299452500,2416724947521867306412284863576,3723878398533908750318340203609,3723985993964836065257055872090,3367459261470054914375728948316,1897360154933021227790225353385474007330208214871084383918794057545924889899787357,3367459261469784698387616654430,206901280834716006076213718655952428628891818607602541527212540385598528935882334560216159,28559781940611000341638938524410976,23123214749892437849155330336515169,28558890586300848794992708804437090,227316080436573298571631907603017950307,1524572014448781904819577396587118719558756,17525824365341722594201208133280872,30911660032861337989466492813599849,28558890605644399850649508184581226,20771386279225018552927245278471277,2608784935329495295375265671293514154125904026043395656955423764050149403347281006,26043852017422370708912691553789039,1897358339054710101094520262499190029600856954697617050494473359773116759823246448,17525953113526168670173080490632305,85080409565396324542186070927821399154,16770857370669050137290785313487732704216409203,691530872677321210459296418401600739632244,85080734133484514815455886989712057461,236627572248052661368698637317915698294,249922448552422044208484159472370607223,696981373615817339213923635121848692040824,16771488995224119875918707318928756670702838905,9679046146374939158731400520604048405415126138,130084529662262686611633314017331402097189329724539,128621779008942860494481291656733814726587713348732,3289416285516437772856529629036124249075638145807028455282602823738493,220748991006880392887077377068586611992030265336162705733274931638778003350671,1897358339055195427854964777057948748255433879282444567528762638678898472779146416,26946952275655826576538334721393311997195013434784796617723369184549037268,3763488851832684163550658061525,34536322565486464951511,9946818448222453634569121529086078627112346846,59621714433636843152609,873017064449250,36011935808072316904675,295010368579662763821950180,295009779274655324698338533,220748990926038395472412164800419270884203851125619627258542152062065971717351,26946898340959982079190168148278715007283270904810147024999926155677426922,294999742732605970833007852,2416744295796136129417184699629,2416720111818102467931923965166,3050387024349236269296121996527,1822363807399419796633300788465,286547592640418585009415411,2535582907033158461037272196341,1267796893830773849479407363319,1198462580962231474401328522489,17606389428134829904078548920493307,14814458590221445415661539447077804765965494896326667504210687180591800263989566792957,186766919199930102154062224684907029758,2069078968703216179617081740057383867671809,121360227051980668410748796761630836411664266262670373522772204995884792927845632694445315,10385792185696870026214208710010117,85080409377235487480055438725952234759,89161457982704315599706068360422179074274033952012,11419097784793466888600653375239019559299605774,2535598632218290407786259178767,295005056259649692946294072,27666464563740175296339029747852601,186099627597115102067025209761282549097,28558900509164714133658722028545407,295005055827169988300137862,3289416284712184035182225474342685635437719652731704639106729579537799,220748990548559654040959179353205200543513986533865891567030882961768654988680,295005647204031172940555659,3387157493904302706545837008271,1808375730352783016798164225496026568027081915746998300360329041621337716363257238,1808404685000984566063751830068707920339442644936960980326347424391739757891577287,84416120135581172561644279333299152337,282920816586862700989277650,220748990359793949225758424971296980093973295801668591059082754293078157583848,26946898296516894725508913240958804972303967008159199913243754637272966633,26946898204367032479391414232952353511125180353446941245604988394127386092,83086567383558109981278849196071118318,26946898260321419924649645328251535725925751603003703231293580752747652591,84416120086069619604328332739973506546,33832327020620519832999479015532021,121360044771094079851193937319285889972595155992642355779781255680582514033915883185137151]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 3980731202867622069975234725513438648219183759280611505066518308050474390301996795811881052869797896870360732106392995727271224303391014985699918305223463326348800378917029115135402525740010290612297657647686414102744953940872180938679819569540306421677620386590523130959038828411558677170557709747111670146290677234028851355829749054076328653163028573992696431624923901774563728748446828714697464592403977980200009246448862934996366169069804921527358639132786146639422113714495165992047121949115061745294784958415829288589939219783768790773407635018640647219023111144685485705049606356570031399286337288814799262520964629863640963862387054229934019968744548115804843417270726894633394377897112600937447352887551619260313297941707010451373777916611272894907877848021789589416167689029320558980097210564628796079585523098858680616888635428066269261225274944122908129791358691481515572973654311352182488062063324009821478826267693427110971014680227935730899076874649400376956578428156422734207849117195465993880123564991248099918436781232260497435250579740474686758546678405659263311039724999704743948900948388268748568822763346156342274406858656653626004585840058582889205713508865927999991235126644427146254001178590936851882220608081873416178925118729476812113079899906526480215175015967761253307593850972518725357494279623264489601978923395513382316923163242224302736319949302621743394503744984606551752792392167939840958532284905269836991414855461369198234251138161253075335027233278370499955687845631856107005388482969102884660742825657158617658857380322193107101863796244240735704533872867540602506753681867621021484652327515695377841417732037748144184135549568673648165241168361487804096620441515145342478917223145362873411417168236295992712843720284312539847852927090861784255618668440646554974465168382867656364295491541268534123071720071060472540226919985868226345784009650119393265865738878605510663742080453204497579912855755469491184545312654140463140001856362297700957376032778891531106935096957207136844733131522461345037430020512625646272845344496096207194510643509517617779535502934706064394690300883530935213345607791124449885476033426787592897564048674788759453562807956065390411766156105060924634545812741653044518892559335953659306505842532697745897383143998490338138389713372003017211487561581542508501125089558232275899738553496585910594910887150497218966469324158490337252100026461622982823030166225978064882613937498895918196176237089616267834509321634541131585429497457103347226727622863228293980897522851895675376001512154749969009725804273941501066184359334273444407628607104118408069963802280059336837946220652002985594828326070306350353750487229665654328798407171123490224611068466616670775490613661342621677355060319467420765445650831912340453963414100887140284993830775086261853216360938755870519567088942979621599547533782015754881852293699982460682215823831730320233569035961038281540188310791832563731936619282643985093190180927974960598458517029293864663463666105957070064718129026699377312541926228557383086051857107754243528792400604720238918125490373770307130397322568225341742768514359719751858390049823887592311600499274536641164309858875512327036963397393856297155694580906311384899007693157154007721070205809678633809621613160858620458688583077634497934116605488145651282626134153653433748369302644851467528636791857240)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [421298182796616703185270460897205425166874355005638985989510030883,295010370146974807775405651,27278990978818095459995078601628666474666293495781784409392757136469419605,26946898204367032577477115890004988786999997566523469234769499496915560120,26946898204367032577477115890004972451452056471116236996775499633588070108,1624356272192570948028753012503,1339496299578436233903888876517266375567177,26946898204367032479391414232952353511125180353446941245604988394127386445,85080896402647935396644543494769076066,26946898210950658235204772125984825818444848341748641420300120978570504071,43291042503355128553071101881696059939013498727802185625746473405502515082,26947343194875067265027515841371049707397807793112369515501087162817210315,26946898252088272168234923179859055382378610966317038061139617562285729764,26946898260315794954840953390633901295165363491230717389307516879028774896,26946898258670290397519747348478932112608012986247981523673937015680165883,2075214988122796403304891911218141388360339112776633474331605008965697453456517116,2371642736570797669240337527993632070302584273218933262474861971905166860215543807]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 113855899065245708841368343333112078362694645719357154717431030199060939217207726244676931798092207727145584897388254028104351819788891970585036884902686201646332499016498079083308522279475249608053053034002305022674395277418973671836088582442025558422864360242705192233260708365807890628292049986230907231169391715497008352516921810511798853753747309174739652136070837596851594198117860155921179885316485555192198902344691205774182130263026841522571142696952772165962221335206066580313995046921967381080479301686333230306287923845500525681534437843853078639435833555893988359860286756717401240654937301034398749617245341870137641183897676280871541534211303482066359949189055282799884439859056949164986929168155475382717443251710003058852450062179511888526831470313273613279443130111859869792233920677758682243376230139824512425992533336491906869326828991973659482773962632244191579472125433850359670319861926887634237633171438656555798147898158352580552035068605999127806112523220757487337582954276797297878041735570781167218569553961283785678175206481727798475162931129056664547184035869041015289468061949412524107114068233601801561266665705422311946537812151039123219337570866942346240696961369555484662567984324024566709181869472320920891967630521299533714460334998566037000140894599022821292045012200427286255348748366626489302833555177283213198711399290702465774291275091993081379732137561609291241257673290673867176576283902635459704872093299886938194840990823839809807423039417427073317163827607443980508076734996560376848692762318407616942542981559713398045903520245234773690180199438935070062138767361277645668041123298938749224972844205117546654269332953437676668150976015940483466458479787006729146080996832019707867028499868998221157396619939878287962263249532926739682020878182667217362292672386234220946937738377578476913606838065065545677758001109873351706775201771016460952882883880827313966035038811113480358052512266072418212033170398399027597119884340909313612665861169311303435967666503644915918709785759053565952815473323299037613901154120864417717375386125568621072753100018490961441784596454398455005850825161096914961486557634952046107907172431698861542698836106552098121011581725579295451489820193344448681792641281174036718712883545892904260628787833774865212138571459804615152212333301017619486552879218092680124127052751666267655692393024943522687014863614765509473878044412151850135993140134907443877471736779957843472935970061866778502160494742364280422037081459277601168440742132987110793529562584457566761831926375815970077770834032614201607892772619292095821153774919620629879650453482373072469599554240322913086059397143751600158965768928991775347300063864017712181698506296174397590458721978816087693544263239743849670126958214202183844979638959643399482665674146467158872645962510606245617237104506263378296728547217685837535393297018329995465898558333209450921357685790641)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [3289416284712772519456959745217106042772467208884701875087491843123220,1808375736095683055540837952887319191494460797607575835198387267124402469317535766,288967807390610255246846018,220748990562041274686897108274592669966397142174781347286729472787655873161344,2416720111817940382326341003408,3763491271455138766296455211157,220748990575466934919862619323264379462917790669870938433725154552340508207296,220748990548553068004698213905900720545152963821655495971121965058288370739399,28640030157249989430477396732700875,4129916686052077215054167697613,14814584590113564875001900195817979793266040974507842211562534459589614957785155791059,994165071637614811447893660490898922195282999683490530518791169251329619208034030512765298918,23123214749892438353622262155471087,220748990575521242194537374029121457842809506430604477545001540927605935859980,295010369642523277441132814,797425690134865964267646239851534834672361688298915911250767133254188172209266423233442802998725671545173,309521022099574049157310807,220748990575473522562375059053898963736515343265959978204898167111568826198367,11348425293401533113687708672445971542039734877397085731552524664715411464956490019510603334707556,220748990575514660176308089204952837966079277028584546601539006608152541424027,231611125372895997650622969108116622492585251470976556033526575662093771893207,51109002580861114756448746939349365152240216185269319591629416192535256002673070342051865362399403845560134167039]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 916407880511146644370636495059272523599057633874820694339663633012434879963063089171443687895961850538039050163161473949212523406265440079121441387270111727627946510113391489669401637862615660873601302213458581395429655185743410350364470805130272989195532761211369831153578984111170453493169647554257958828838459938211165207492279250497085415466867490082488268882193934370502918690637671477198883224832746082110812041416711007763362382735065271776888676803896904385179084471937253141326296513998921481247477198344051146316947821977651936941605635106620491602589519542276902399340425607494728635458467085803807821414081073684910602047282263723529523734874823656732676058249955465863320378531588537738559278696832263629930616869814240259660473153631697683192901305717552658606353526410431561335767062436617229012899177965386746920205333559564905476788730730816051013103767203074708479101471780693209787925420771057020398270529276776167020953622619078321457677751386806784675772540971756354781387726459367209007880236409859285304830542097625050494605225236674101713222528538126165444462265057644881284514258558856208001948880616617110832297373639558580523610727186519795631774685492322574869344802263503781311646664766105612723833455630096219401207563255467657120302253587012986276259248869261684752996938251698816173361825972023138215477787060270113262761807746568888026247129736090572127163122409867785470691408889473105561134651083972177219310485437643926821135117250190947045408425369873217269216061685507712844380260396009831286845392329121874087282873885914251063042404563204745204397551417389318166655974889725837251258265529148069747104493394527907762372284601558048103609398322532128646432594309164676765410081457549356067868012395620476469890567385044625192670478440505016790536669286223834958649915143097010416581898632945902241299451698978510065044746120903765513673788355416360403213286347651455714697325861783127103977501302519566950146084883342376602497819669974255986006708859259545717088318230631413677104882827441868588814374068011775848515143542350777135563035047963208893654351976091505999778930431499898830247289116187284036329711251230095314927970613741348725021086307527854339800431853231421899386733868397379694219898512967884818019509960710293538103368635335213391259544727148403644941852623035785142902896482268257473935439959208498104748516932362674562814298825668962740724496198312696297457622879366872345389983437921389875756031757141547578623857693696054696664761813041259673475210698918191107423312007563267048785155861858410586566332604249668335081994909199928056918374819813478557690020219465429070510905687419127979965942018290042375733518011830498498536734854780707527292164822295533569862914181620669008866228080634813983065204507952374997690215671706824587378296177039135233120981841604138806614310685946835779482829991885505305463163104966702595137105324907377)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [401540073817405277732205258098471961879722067527674294409416305467,124969809334626825328578202993147977076418531879740,3451274714274824352133129560040093244537221312824392485866611654683453,26946898260316598620094348575923594446180506654922925050851020470829345602,295005647203820064559885217,3289416285516437712989037969836473528292700153033410969519480772127655,144231055348126614515351614927445715893,121358040956564424715555465028141907711776491951429881847828181633526561122855923522890694,93547256457698592356981539955834224057236826647519,28272842452745490861456187889605372339352771764597079726767681325482011646,295005647203820064559885311]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 58887500768439444754538185032343404460397107507169056093161900990805807988319044991406950318067270051266370217325438853749017437669187485132089931528912858864440175740656533171889294290977797047611986581418290139477586824046034504751847753295529472858036145732696229896758302932591804021640836756878752906386334582497771478481100788181247186051544974256133584684270853561928838828441073627657122440557123401336751140409127274574823814455573058898503469370081502645887070183472950416940632075409192453805800047422768249521037501726550280398289202793359914009343504258056384414025033921442451072186618410074886582354555023356723534342074788332117893208875328294813870606439148782362592148936106727752322581020802734546043629831542610950927956667294349545125754520893247795204152293260667342664834957209361070789795708696891251690754644008674407492483510742635821738788364100205197089716514584958866285032005865006708458242178642247961292476662635319378000399153208569527094535417425628658194112589165770191840295284315247566109241423960669362883619546588717738416018188704257304467211705280339151331460090653779512530967769482354999500298579885802008019895577906953224748660056129398043634433601763963754967732015437030389505035941423147023499160101141624153207242715079839444207319678456811810874568950642890343889972324892636023877022071709362287540189888149539045809182991089069976709096707277516491891695564887891082651212272045482707479901655054239008169479628153824904587124231136911850659592425645195553235388871159072574003797912719481954256930524944345671143464670628802561208346930858157584834606390144115348110126477888504730233763404472785283673116175886197893408663470349148232333550148708101582967192870680197121096126783009840770732632671264088618369188127820122694562444341236320165061020994406840179478397403792079518470791660302078031946391639020269611466870749515620257059944399482719624647376921307010845783944338120208397957693105519783696642997713820338069008715374891512291032495675424858520906439090135673644475105955215236330152513339423092212814665996070943779415016900481340535367662863716268548880789420699479315685803303690588955742567997981212925049898733708183545830132323464125412129413308535142032483246811018783010197000594491836220186966529178530281038635329311296856185683230860156900715572793294534538366788997269031077869643601128005537957456815722628683367387763839910437726003019106092126550633953427088911262160011831181006423095313455841261423341049644229750005456541958086606244327005537386116316153018267907946200914057686093089138333974938082160611623531964413561950637191146997230698720628932798628925064313557149877676893254427899888334857415946011163846788189554883189564662337257983152078669492589528422730345856847305551605134484629603546280698179576645606009018150990833364015783019537746043331203654125001252305105879790024069846556)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [295005056475738919154773028,27610274803453396361089301841608724327653767048964677866008139657176837458,401540073817417251084458332615042892056125379632073227362426580407,26946898252089075833488318365148748533393754130009245722719156548175031772,121360044771094080844978004809044159729761019448736437560087386125706689451131967969324528,19797771156016109693227671639191026,686251130497203680822605548273649157239807300886714796171640532479]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 3296760605010608919465420377267149675850171742555605206152365136993951759118629268817822655498833510614773824493079021537610565271966782397648835001735275895799716266916992849501249362590842240959845248979267362807102286023006963317207614653666907173590102061999734080460643699632380978038015383073488447402347062303780387635474690322418161211372442954795159514762406014043191780680067246728962674567786371971629346628275625554447928076390059860112025904750160588550041778404313730765227599851714035505342563416751355036372794179290518908956397028522342172429559415836649586831426903716653900862995572848651387241834535058687485108903803525092408146702535802034981005983438224946909224338427398108715677323342698029661130937099845774349622046565530114731108588744455163336688256094432958498163492721193106166152353498572695574722850529563791368705848057586535670283564745070362105251342659426763966489021613862348638725548547417192430934379769258790640043145213167990721929282400474432358543277590479370033991024677460686786599158722389435566282758188821394755040210999819390925892874845175925056096633206317347392330242072689005288808141052609962453503122809261318030524411170321953849098330299661121811762902283558385810203874451205605474775889826921832034777557837170708559513567230678784234013991579405991170297951522616380460984773012831140602641843500401447092932316378957678252483425513804325178271268479870407441567120297904266988510351831359092320269636542194984334951254647769190489323653477023695565183179836367750314292460403789131577054908697940325915558583516524824970133350996146206322358811779757624914184119966213559417234087106553216817804327489217703684717799101082415345750366431659903904437994703537263787193904630956765814688266352168349751954917958189195586912495592424340918245483758660024049804180590717066158951841993960349323632687569757245004970967902451707548160100883235812336667608404729248298493296805255856006864996711759910638760181093255650784165668389118963857569558892312015811257058419623339033883453772282068726737185528002365549397707123775979924278108060773388526764094813645179812531657407216529989559125231170395087765189156101776129997877135014321003453449823775478357409332300717340961501052072844564857632508411855806852617382862564996864531600231374899436563556389063437399271677898674616995484072974775225343875664504736342047538991072305636962899141377333980113585332177978571845395694410327083322003312950848161313550523348476575709754635373619274077012356670445368611345837790387203805668822047521975689481950242024998593400600858228828123779490219479067718813602789733503079523478002280619559353975568839547573089221231025620770446418461875354711131468562658845695992355317230759188851991993469447102879142352162998734330184138998423749975304060944640999618955426795312612548676095486383460512)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2416724952244666249195367853663,2198847497065253061516075757204,2476148488144792685570142793371,1248264169649083602389382559600372702324977192302440244,401540074528578990396121866190257384756916123364647329851362406341,696982703574168036743981461126198185717702,14814213984860685444663733061824798169011197203005855343166902048584462683547025960913,26946898258671094062782121999828386331152599589552398028126242051113512919,61151628056158386069895997406646267872,26946898263607607734745740126293293878824651104500605625026981641159340016,15543159542490833497980469291836856774792924338143591717383845752328476219367800336379,2416681422649937799263420182524,2535603467923658562910819872765,61151628056184983028223329607195455487]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 14875810567994436666531342765085075779913985178103225126064980690641396758809742502719189080944231310432156064509930255153830586222451201878057723569519868127017666229254638696415732234144836568191708669463408068256766964728203918812052102731027666550465250908293213675297188452036622175801282014769733879954625250976645779997207059758244266450616705724958465081682301277642782303638627480197938446162214461884189718687801765382469254433251011971457173627799264828185703107420863134981240504188042780836871602166646557566840384619048089402281639220262435735121260423805032236043847158362173139709738950984839967188725595338906877575130250552115038649117964729743607529059335802822315413168892097557054187392610786592910941243337561222005996253661133898343799980770837730408473675422182511531665304865166478965861674097131422247216731287996734559370061678457127973569429817289066777839936597708401068659186292290216997114292557112578037890349701133107944129732027651463045852420959799151124322766142371766994049702066504027841285009657777080761628893129205340292801909250286836732867894674567651613490776372234176706798748794611380367291611333333180096573727712821765048155982795438939226651947431688576160868141041470178768632765590477367870478932689994271886174839789510197353544360434001658431706814583175897740134651799354296471894327147859967158124268338922011184223094467545949351434609742163568931588893832432934384558992727944907715717874232605625735487179987143073024069854610462261834213851341514086545171698680846007695426361815657997448888548408936973538422630306723223562874418638970623697651168291756311618672984945380209679599521550080606060809142250053809985227878443680297329148327257832236875426799049637978631007732743490503520777520210766218868047475807307323218227552449149208456603133409384412337236252682171734888365044932667134359186083604929377876249362344699968937934146495136752872276741289728430261980044838887127509986207013006668927878412449774511172735062449640917700754565575814746367744512279690488796058161857696049728930643758897041541424396227627244034898559741686721089341895647189285536604119407539633283274506574978670964138578109524976734098822328834459688997114595652111623669929659329214795952192634384643010653180415031830108875620289224010397849359484452222410617766166537723888795947670816409962322944611801350284301144256650269796136449114387100998423075358139211127297577161051099552947853146768074950385703402732811247550954271505567938099493611625173977603501147781139598926402017740806934878058639001124311790287903694320138568679286481632374024266913273297004034452595040713089068167022757835293215144276241567980863700584266779069171475522115377854432786935052616057402039424006182792274261671517168646785210239660694546577176161322048551907942295265175733557181810544887885720458687737219869947857072003119146015355286559723754877)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [20771604043019327310904456864002086,401540073915580774049766322846918573896792449917151680977921536084,26946898260315794660601809544383240490362734278371354134509590026345934937,231611125372836758482811651215214690799621036324871559139129079934207555694691,3289416285516437778847224840455495310792542275111072552852270317400164,994183476847394824160315317198840013094351646429963121958755245040957921564459450115209719911,220752525024530956773530069054820783960273650514679220733852015385465991032937,5709671416650001142848735684060898821847707754,162180744597126237475716571027415822447,85080733846266708632088552369308889200,3367308141019678125708656046193,249912469606897050685832703600873992308,3921930668718287733072125718645,1808375734328377678251130291778185937886520838176541908597982360236569689925775479,85080896432358496339493670092348059851,295005056259504555800031436,426765720950691656703996194,3289416284712846079242921307882307243429770423725368000610567956361570,152375997271616650682297675732467190718902040686973,213351479155282403686107757792408138114,26946898263613432885075363040664224123779391272171168563548683476973023678,26946898263607607734664924200915384511194654557737025577696220852945056201,220748990575513014672363772202298674272245451155319737046972865929793644163573,696982703249649478249851419846925911847417,226183592126712405685704343596178616776460268607521718797985279282177435529727]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 91961677061346497714434742413290953705437000635896386464050302841227007448770172148932372435586544773527487088532445760660456278164181170840799656943515812713812673811336262669868087537200308551638896910762269344018904368139412865592211013810904885631962781547542115377292931228650474063235391085881653985908391150034253212310355872823365650266551421893647908746486771323100721896257109390764795252364764486819353071001474058390134331876024303036572238835449762214333233400419919039018028923808982311651405267340559702046593730314448948799993199763459852605221137196835357167736939210892907974869411667506985230296867876938193566688909902732665576837232789874770508207017037062890706901378324293236579054997711242884448680532681000122364567468537856368667404260067233433914742403488368555165769806984146361815201914581489932185335770633527727194800923360214321339159471060834500080628047846084106126529457954941035104593639599006186586119740429745378737757072238370453891459622262101041906874836129707309215459902599630898961199943563350731051321036413390685554998188015864899677991347125601027137038198458311843454608077329451271733703557887819814502474464670857104252952258821254724034914001564908526337365095753873005058860412440141231649807993658340283503805330691432980704212552981977280006413775379360668798414190964394316939916670329551091455519850329113635706767284320480347310266819766554786095444080835106132213334349644248273575714636952904720756286077896041016959290493267636046760191412234430063443841510153916054080252539857950640912068780149308035730495516868399351139503511266833123319586607385747795388904304351880280839798459032660297350867130098773767860132225854702817975398299360062332326152319425836364148670883857058696226491597570099404436063589335941877017702653804396431850976303455083261909968010477465276765057781112158966492210191323887284396940594610804708762849326681906264284492544683628883284279288604380381249227833544198921714819537826528941881237011056606808699975061634315051644355488232835173661316977708198685902126820761000122443813895086702012763588209297806698601453657809857050282617293210919213916071746672062964989863168791767127350375680464635769275960938937761253207686560725614526367038765626447255607407965429488886941073183192747227369532478154904557494311941301396647695682947206065821290573874312907456320371527672596304767145694182322698182887825262800050353342209281609775060590764744775294036416734868695591970151698399849922279709155525717283848085953695707508321842268875186428562363935619252301858809105433487316500695561912163097304754704970459245792487844894951453838457291287375265151799132183841680489535291072320978819117789727977014709903065892854083675246918747279492278383901909143696407991696593075895564266898918924093486928095226952214488410234366288948389243818317536605677914952113440155331563723963563057114393057890086250613127474217844917932215560048836)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [401540073817405277732205258098471961879722067380100339620716638775,36011359208764097851989,696982703574168036743981425088598631248470,461828554846790351815930467,1822400080191955041698662216325,3289416291944189952881261490331794603761427848584123035998600412165020,220748990575521247819605187606059999395367443380277534897776389979262922683380,220748990575524539833056107680013231547458865794514126945884528253235141964795,766061061554183248771344765461560336481581189572178129778689669922435155058148483665804419650511593436159]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 14489979258161700111202862664299522714133493376118617272406473541241074167111395912326984823079815180934175013661975205666751115254705749229883235267871785400502348724750709173554604492637876170188019476313730399212616429644453952766320160996304539105398857743994664422779174523662728999615998462482214258831677784318737266036827693615575792561896216095145841393515247389068194684530302615788312306976222995161794776885889952058478670985536405053307146149067610311314714213487291993639658856979758762676226165224840002429867133883718300221996964269522032494732280318665254550577263096921193592862361399780760137117552499186101678901487664620999886395266687241150366307053408823089509483426599328691043224948714280589405094476333482931961658075855494000950203379121858162366719377348167180621422728104763384628073581128402768736020327499747905677819354746425055208628443945090803134010181115955225130388386707191709239760972048178145191760551137817538192518495776355753944591665585404919183896581377186749394866241882759740544436862913631210225316291559771911176589029725629545200353625319787592057217435169778293149165646391298580576544331305550849704609936665396825512678767891585462821424746384048877794562933627263526786840683686661283205863603529278041989272343317760116487081960656448006040802150073622214188296176451764347266713353981964721564867443991305451948323386942429941236342836340629223022310546962809206233137127622881754827141147598781597007345482765753007673175032538923360769914880382235697246648882722131803090684691168397810122101918966449432168506820810263016679021651384470867756622084643069554763661015859581762743376432387113168123752662893433041274838756503130266334445593568101017894344743911265298488622569206400552399234923152255440147741618219455695970720017298327320567718981522025919172989245801233439240666576432566358059462857298313497069822388000625563023083625403149414676041024096319384691106393240332878541869970619111281951875464029163455461227768008122884885517336859010095869155771545026286045352416820859715013154042881261054142969973830049943981467231605075700353709675164222184327681126470672478303133858875818608144544196517632330877776250245702891277251931972155111686104556820557537958298440951611234788189453973397545918534626299616163662577704952942332940064440382707190938096403712209176327910449553713358991728759068615716962977365831766738072725341326870573766415808536135615441299883645761486661152490473465610325331808200594614354934981175148486691771628144162159081525117317549966403878815286974032626572645615291409798217719032331523642263756652342590341764203985323047134472086470926628641187901719472379469394577759060469467924703615266773100427830288473228294235718715593907019589934005454261882619770935094747814421299352477356380530473732502987126462756491278108297646803176858379935073424964625617293123819923921586720892)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [49016122292163730191919587170223628159145760178234903128077759,49016122292163730191919587170223628159145760160216106572084672,49016122292165191782770792555547228034194992630863913424418241,49016122378976927538589094993927903412709487715406650544649666,49016122304148043707246865581899239977635797109022904344278467,295005056259504555800557007,401540074626658714146013200317817238663756332109167101476545656298,121359984062693008484118044284092185426329614381849320517129589197869482216750405078382079]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1311503264225907360833017522650091774358967654853998884792598081587461705727651718954821364341241196082534404286542055818410580205877822229412528384101909796491244633889637476389309790201801427954402778291214298130220310315619964138862178973034113570045052598402201524798614977213873644620594067703721438196125166888504457996281352475176230627163273450402041642383492225675055233972605256437339482697354807174321695624824752116782391886803233214423329262460916848684278022964773339672823969423335662044889672551650388538181117233418455429433990297271495017712504850277226526899159306206239312359009792402333431536438742988320103855027704444598721572221442422471969241444058361126076554586146252631183493957934306385034180699473931486816095607659881490477673425827192208958541502747796839604681837611969989839392310854026656330086759924459856899004868260153363585714714906641676140315140478052943429413009765539573387486176632449797625591067268548845355020157360663522990170634532060720934406880182328658772875699688988984992624904253168717131252548652657745961736357347402262887870345373693637800194591369779262207883353212833991945163357696452504243531761001442750133322027341917004806991135233694381777788658668477954460228655520471261696166619653548881995320212761006019295444531202932446813166319928971710621161890555054677690758033685195711692129164912845491773933994366871697344723749889170365641496372377239868179397961714752156493506184915017934770390645110873984975378747180974451249874108605076124455026300299810447469474202902383015306481752027125954866413765014656758291900046352529468251256951343494569322452285462701151506907087498462545698110777135488116394021384665505753702674657972070547537253530891457379956611304559777329848041065298028057651513793288101641483850595055678223079168633685744833896078340108346330380658430331307598266625862809671204934437816132134134761807615012992255607974629400848811226457215200337200188541880303222545494367635507856507748173314295686713400834512125421397370411207115722628224087551973349789756339496831058832945292622206115664904975821689659378424960838198701424712322452453085299210117365577169734971271928908717316535181908801462799621596907827279308678354926131288218680921371084018020306272193742998192354901460406345215933469799093081293688297156219469002944821233622762254186270714003790063977876871101129723626345058113230317634762487016139811451342784484824977372441120326736222155974124319022124920616032239839846931680896096708038096072837567145546130043980531719352417772151813781351220528198050377225741638206663004636322722950120566133259692743603942451616560203670434761324442826301440428932319074504712512687161507476564807637225716060406730857765393663261897128182403138936292702952203185461252831047429100501585893827250843173609651176237556044598569)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [5983413365742642845693308980740188984270722675805750982437]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 294 s51 30208 (Replay.Compact.unpack 294 30208 1902670043595633202699342453324482869689421351500572026933953504075879602832598955395577930055168909305731023936415681235318016943368303144296876521686458261410714767396886664262400484954887593514969651029860480421115944300856170065663221653776270146881916157210209098173036348724640118693673427516439373389201314736448040447612132581971488123038799907921657320481130142658063474982918486131671239843274313825460249216279295115609541174176106337487955490056398474177611895702598884247963344563597839389950425326522034326576997276879280332764032699149499919883511253724755438465007057294635847605521460478406677197455643269258095492773575730754430345615327339586576346847931234195672538656915174810352502467288113060069709918411405842965778320724366302339068980279072890327878170156917732497348423264372365667600729968855897685579541578252827889175097091333286482804332943352876301828257159690980989106260265949161958040455603819347617947345694320070132570000633449859215554811308226831238745493339169521233908864689354202370657049584944033857203884478283892901589313033473943082985851483786235021830260183761965637773956557550456103767072709204539313022110542981847821336172204520574281682548299893907605435010561188975368105202707363992297308956960460875804646821766321411953149965994375433280537804702546221034591105472780590351256095906191064830506812559016878475483004013945067031542338985481470394033555436754751255887738743810198481310734402120278695784174347118666285963447319263081110192024692828654009277447401960994743323974088733949697022004302444590556070723264223192464)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 28269553036454149297852688665740917986973294789366610426500890174798696448 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30501
  rw [show get s52 30501 = 28269553036454149297852688665740917986973294789366610426500890174798696448 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have choices : ∀ i : Nat, (28269553036454149297852688665740917986973294789366610426500890174798696448 : Nat).testBit i → i=12 ∨ i=18 ∨ i=27 ∨ i=31 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=58 ∨ i=60 ∨ i=92 ∨ i=184 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553036454149297852688665740917986973294789366610426500890174798696448 : Nat) < 2^k := lt_of_lt_of_le (show (28269553036454149297852688665740917986973294789366610426500890174798696448 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553036454149297852688665740917986973294789366610426500890174798696448 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=27 ∨ i.val=31 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=58 ∨ i.val=60 ∨ i.val=92 ∨ i.val=184 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
