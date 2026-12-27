import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,362875617185796,433244361363461,362876690927622,433245435105287,433251877556232,340889143185417,393665701318666,464034445496331,49129230348,62014132237,49129426958,62014328847,62014590992,278079800105610851337310225,107763146592274,125355332636691,90169885888532,230908448903189,107763145674774,230912744001559,230908447985688,371679226531865,512417789546522,389272486318107,512419937161244,512417788629021,389274098044958,420060960624671,389274097127456,525614076891169,420060423622690,384874976874531,525613539889188,420060422705189,525617834987558,525613538971687,420062571368488,402469310664745,420062570450986,28725121067,3268289863133344099724308058156,55572860973,58794086446,63089053743,58794151984,63089119281,63089512498,282920816622902522117689395,178141555494964,239715280654389,204529834561590,239714206650423,459650896138296,486040249208889,521224621297722,486039175204923,521223547293756,450852653797437,521227842523198,486039173369919,521223545458752,459651433074753,490438295785538,525622667874371,459651431239748,490437758652485,525622130741318,455251237244999,525626425970760,490437756817481,525622128906314,490441517404235,486042933760076,552014168559693,486042931925070,552014705430607,244119770468432,244119232548945,512434434576466,525629111111763,543221297156180,512434433658965,525628573192278,525630184984663,521231601340504,521231599505497,525629647851610,525629646016603,516831405510748,31947657309,33021399134,31409672287,31408623712,33021464673,31947067490,31946543203,31945494628,33020809317,33020285030,33019236455,26577834088,26576785513,22281818218,67385397355,66311000172,66310475885,66309427310,67384741999,67384217712,67383169137,60941766770,60940718195,56645750900,302267762492004626020765813,274910391472246,266113224183927,266113223659640,266113222611065,274909317206138,274909316681851,274909315633276,257312835670141,257312834621566,257308539654271,279308438048896,266113760596097,279307900129410,560817778692227,547623101763716,547623101239429,547623100190854,560817241297031,560817240772744,560817239724169,543220759761034,543216463745163,279309511921804,274910928015501,274910927491214,279308974526607,279308974002320,560818852565137,556420268658834,556420268134547,556420267085972,560818315169941,560818314645654,560818313597079,552017925607576,3723878398533908750322635640986,25962752079892577304330685226324124,30506893365331175986269552153202848,2416735833167861125340178550946,25962752079897299832967334202347683,454574999821002989960433829,3723878398533656513549465063591,3763492480381300689685440237736,16950504684325989337030410764894259761806741675,27585315141255268490995351576252588,295009632223274231210315951,28883389355891336869634975299932336,111413072049,102286266546,3773396000105323967916475682995,113023029428,102285611189,696956778759917285346620280948422588240057,99063206075,111950074044,102285480125,109798592702,295011403236843491831713983,111412809921,3773395998924552176819246731458,696981374102783361978077160749058582122691,3733781917667420008022474756308,236619865813851644096680911161841193178,49016833660476072196763482979518517741543571601466855087837471,1328603939549893456042218240660137357775147,696981373615926283982748220930853237166381,730407740122054823327756433128351165935547080960020827,1938453072505124126963317885607733932200285,250568889313218673551303019961871634785,49016833696398322145096106786089197623787581784563185326789012,297431763849446150641553813,3723878398533872666546276143510,3723878398533872686337485443479,3724023470665244109966185075096,101210689945,2416730996431348814919588516251,16771488995229394045218368164736512012200972704,1239237936830496404687966318850476083281439999691231662,1125505342520892541391936075148479331908079749094740402,2828570663971066291,401546504536900799269100596221128392533166365573619681878154580417,112486027714,101211738563,3733781915305948501027127824836,91354959443790588062777250682542507287217298018767,28558900489821458297997672261128657,3763492480381300689685441286610,110875087315,94768959956,3496085338062165424393195033045,696976719776339251570046730901849629299159,3723986006510153318635075703260,27747505066844585657975377033466333,124969273953384592696637600495845878340931061322207,3477194569871593952,265992164952702875372163556,15118215569036931893078515092456758312022742404017488606089703682910039845097682145791]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4142690720592265776753442063814083236391946904886557842225913731386609931312230153612186086545755390181304852012669836808590495130894392742293303890006466399086959772759680033089312306168072995743041594728229803582580509258451729250256602791825710579062833045719624712861121092638379393973214941204968745438475333351116502989149052461195787782770646560090303821576887214539301525880397301238157280711701415841324875383279148275210224030911862712047893812220057295257704843207500626905307523714265124136068101366627293356927163029586671249589521560678723542938073470447238401974424824856720598496897792533397305303969742126663543425100363358797588989375687163549371557118511497620989964991807264221314757350453298910601875919024402853836726719685465114525891660318108399592280778704666620436249443621737522412431975074273164335793464188798738221456302857208918256492473832973963066877651361081003918716811586943249516213780723011015413305763044788030620061507184458563546833959188229028781199670109671837727745399496502363376945255433855196587616969817675940131461147336146220453504612483832184372005305034579629197165000927799734453762566566394653019292683035198469872346144911468833294098833585662502724134672345343120993556146118848608660806552338433892905019720878803960911062347280417028475077007359608685723146167685814894407166808214963335934915292342138643091858991105254057841383583005201388032914795295939895225587578103135933498611910642367386454647626984296683124636187743601711299307126910602197050900355880411668587325652823157049487783997523037416346465843607996788587935217422749086563645341260494388091921529953401397159696766984770465202457858652523681647421210006691480541177192542986137650435370388084045436084734054158604700220608942146993131040689420850163487353624865049747412720093108890362904581200125826296797986174245218494725915409398899708655449225702493062002848421225299326961826469694435959027566144875867365332648312700907746394453331965507378277815974385210893776014884987336683220739726463204372988749061011756296025474518984280463990486378057724242455204874432699996628029281929468775783936142796032514565697650555107677636260761772670959671971203910199981067565651988916364359151755365564529000535604450157743750077255120572631328226159802608938332900551098447616838683889423665866774798152880027030297342598206398037912847708385304375723276200872675995312682288130934276495662253537534909696930817033487065492113356182162190185106514677787182845929865372675965015811796493660398358060993148487804263408399953867130185382406805424386807787385383809397425945409205015766979328589575587183863597132457897235084312634672947718872965211159501851975255705514609103582365100946497239247972543940249492989884159981421179996147218035972339199272058332902928303976122439953394167624139050649411230005677769525727494689378589080552753409851648965810357145312890550316258715669095709252747929859762353004606659543569151459756271440120838464055143335774612821027798527287898421663034927044506023058383456376029852248783113065234117793495269888961487481158286862178510134643055299588757442084512009872452196618237577702301018753559217529671123027705567392395252910634472165497258986508554365823419153150045130570327537351764737916499245827434697239448159852830856085777861945596678737908220106061638117373377293251580064282667373413652122336194498828768920814940035809719139995526412181987621880427946290853648864929417324805804646853565075814718538953280244018016394443031810038908276930498011990378151715755149344422686110710337416970788414402251906336742703106)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [5983500207079873308716917543758421518524634030455328313983,295010370093037186571702912,30506011840789485334709264214954626,30506972598331164416485742591906439,3909597323735077512,249912470448704741061580556596462391951,3050483746679072898637832458896,22068816671940529796077379719565977,25962752021863400039028937999553178,3909592900726428323,111412286116,3773395996563080669823899800229,696981372966780231897218115868670189933224,696982703574168056091517517974264265314987,3458977827935523506,3289464025237581699022997485046736353999580135423388684183811861386093,10705577402895226992347561985749063910454367087,2416716486811801264502432109428,4179440331810156906986159477621,2228558062140731386156382589815,730412125162184727387428656608794036818224020787794828,309521907741522755330184077,3763492480381354750475570647950,5983521163552029467850268124321783749317455758441753580498,85080571636514735578580199012127511508,89161190357435691347783580248700422653629406024676,2972668251002508262,83164267121931703024806001013739393598609743944735037619704816,16949590016623360931572652192492695703434990588,20689969402451014191256403283678207]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 85665439736813208635716697815947429367299664819148737651394502480221149236340970308432399479889508226103821357109349011107663424232041913663421637906082210670441548582198667288755489013015325444012229613424386641774605328113345790284103456301476414858417971022761888346056207158182948103766862055795822047044950883466990958674403656587835917013473939096341228564430558890652329056054036984971559325000824877858299321990382416550476904390965240016487158688936823707411973813393423828706200628902919898583960681359726986570128341325683622361827132297400093600160282675701706850130849047963970354302309958783125982980782389205475514137617833151528727873239479818069744043482527244528808928417494509191950577534031061937959722898656082098066060423847528300992196502367612331976337270520629024557525290016809554736239996253836303682552604730369753459781312767642813353631996096109001669626724418986119373424064273375208495670608119644792359292355064267406733317205238454315816459829694052125991801301194627291350314340183056681271591575994897951553898163344075196101660860383374773608616385163114097831023222186161443711307280327062485570007874273492671807885597478338690168178837969759435520748264795981689231825252436079533475911109317948634755712835856812481229985452531214343205364360615248052676948526864059683078724743345072135412236451952422327790837289694400347002760125848015752655729538835404965343328324734091359195063901581642995962763262088538758251112821164593299333452259921797402651163530439815293802202616580948295753836582076698104838021371267682413579274638562031703107448624197472417629262467001354440787042476281642256007599334749319993873270494404784646884551780917466052317619073548531973167656393379049532448457728810282839394767744247962752180432404560675070337855888043533599496443673013907539993656402277950222841012898126970424792984880057354935415446020823836581405726279504929546523751276097624892554425677674957492687794850395130280248665240175963438290448241809929999918782625041809722903415367640419517919866199882960719768809650813779260852137821681509918980627150943222245088619063567026118719504916192080334346323593585005713729454456061985905582314747314944639154862198007866792131802890913458430450881020448326956251384279701111570519499630833088739408475670749989745784177145405617172339904229131233986122578705431121579515341612450592554748936398394160499447024195269781511948129152791255968820597222690880355467377724565075434845206994208782720643246215301600204280131867269769855069973073811025335447402864030631432506514382584777878441555187193419444563372890911484161383722434905715188377094753280949673739544707796716063810868286671928492031626220882073770075001727227402859092879263980814493120303650436452690543037618612022906154788414099300711936513299709885548227895711074490979092708478081829885)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2468265072335000703,28558900489821458225924685060412576,2466271569364440307728103642274,3098725050708694183,114097165480,2828570663970149545,295012731510465797989471442,2179001770368223919152820294868,401545901518259484012866004696373654555433331421518310048538957112,20528215269236653302680787537270076,3603145811899356477,757357466723179545003049817228946676626045301021611382,2416730996431258657164060398968,30506893365324092436534248543589759,567352831907203,39195907463,29517817253581004346760,324003336069786156507731337,30107896891158669956490,30108185121534821668235,30108185147923100734860,3134852824983639438,3711348765417248144,26861305980577678693777,31583672463447323907474,31584104822205959607699,31584104822205691008404,340930363831955191593768341,27451601799733551109526,32174472690159508329879,33650104151658132018584,4143711926126646682,43978947525521274410396,4215751927441757598,4215778316257695136,402469848454561,411266478347682,402469310535075,411265403557284,27452034198080779261349,391704363136410020340700582,391706724319651455163307431,33650680691584670012840,31289353326164871091625,33650536567599693698474,33650680691583862576555,4143764709665117613,4143782301851162031,4143782303461774769,48701314078768254817715,4215848693592888757,191337842972086,472847183615415,481643276637624,468448598136249,481643813508538,472846644647355,481642737669564,235322603574717,508035851195838,516831944218047,516832481088960,4215875087778289090,308310029451976447770990019,20771713134087215073809799312283077,2047375332365407694500056957029581749097927,2047300902819092778700790244364937145128397,4486062474086585806,19960307800332930575120383863461331,3356918203198875970415986726152545875967096576683202121313248414406119,222564869169750434254441971730209373304735558898477022403259235112330035107321,1140471118885616902613436929637488516615691473288697343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 356258774888730242616425286828839526078817809587298211538798486754044747688399349574081607718730759551290666087231943883898442555724743226844944420174175899325117520791826475078827127944007195863154851043035773750854033091185212901859088091165868395734294970212180232095217366073785404745426485080471257837426375994056224965247663881938798422496059449227948245052778992551394018844122846655646121268124186346634885595505670154535395725438868111152612234077004348165748246064096826249503320644911823440985174574842805637274982223074254737967831496993850049814579439220931753313085831476938172940675631942932452593950752278640875395734809226140372493076570894671580466344604980438264147921522691741590449768769478764673954511629384233081379067970318150055001568121390844135080034393882699123301968829824295968439878557113212189749857150121234077862499100278027828828639310020263762552745702831852627303983671697719972571066908419927865617978783478587645993784069413015344069255418682158549969860230782862516867810496982165683387314122233069114569057490814542526425475026431215160161686421736718080432058516854448814923746106324411789006663359109673305524471111060783663288689391790162640284278705646926749409209640452246792224355490170835690173810133949570611425233413011031501597529313062735406083813330821205656288958409815791985113143994446919563459051359524115383925563752481542722553149226990366288798474216297462248953787501283774532737149111534941604355430193043213391130841561879421014477812796269759919843571848890792447070154043016789960183525586946921361411440788892251128969037475275211547696779563415237040018677462777636930532823610851390953813355018451415620780655044782284098447666590939965679810421056591887063158542990145269791873106174996380879007216580534434105835051705113292173701323858617731043145807260271128931812160610717841465167145109309434680088230334419608298394247716786649928277160522990708171769724194866897832514967603917784965374778119878267670704975076238422764392419599138378024378303580962776762566306636809700594791602010016885078953375290569794773103484373145369873075783870062333263755870800880367547315517868942056172403132330139764200166209791117424418220228745654655719356265653033586823956722273239083929041252403131746745769426239544701373257857299951907732784657486103148134465615894339772735263552082542623317639445887075894049159563808581014683105871211493735845896878963187558028912271347105308017385359899682872539726490028630267073725135892229158838635031915366253445365658737423516229586689150281574405479509165155455843249272321422692901169935455916474409098951105514965554744114280284470993480385026318793474266487190625139878087583591786852770410639625221475402625438670535866267846480908534331760676958642737689008882901139694483797315051343379404286076629522248166164848741958273346018301752059333127566434273442351038867264261977843559837802199457813269361383523555919209418117181112560517491056987449982808253468705306340916750168439104166396514867573353485703136909721904)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [38223563444901229499941,128159419940173977735009830,3763488852275532137509664200231,295012731618618168333964848,2416739460830457272853517997618,2535609505025602480425011156536,19554154459806832385871187774608956,26947289294746269229329598958544785446913785097221424250164562010348590789,2416732202847744546635873949383,899405343495892,101211412259,111411238692,102284433189,3773395991840137655824617051942,5709469936918560072515004448829761915332368168,609134273763115,25962752021863400093065536457971504,4060585995976298829747195680561,19798018802064361204413032713819956,162183422726982505718991988355890059064,220752967127331576219113331193880838183901975437013720180663551444011911878503,37635699906033354151785,92082575211,15178938795118751935869888676032636174881143514919143947408371536525539286567868995449,26947289294746269229329598958544867127974207209940228795790112026527930362,20203696715578226576055978371225597,112546510068727720917900282264751741759558526605311]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 273608227182583077338828165901068408886394945340082922926244563325852388294763739130878478048582642318311253073608424646621187626911315069874461191762257872384320348017172983435733348927769011842728758376354693218570127423443885825813551811182320074556435956986914121557808634970209678194488362145133185094519533769369687935750627979636790160280903304906351077541899445133518367037916937049258458663292656421621465304471525539148714134855433353917010060482497093442297097943584768511720933455357910291558156609237834863560093991365240439021655591749011501395480407858091952578759198966699187559162719270961147052490055538705410447895671976960899322458788084691288830162650446571886063453225912934369660540532438076426041254272871496180197261386932470342392808389575717795141434050736302702681681862183992699804768617038100142951729554554404718752299068131087365089183023682519958283708376191973982229772954999509527001070708656858357745973377976897115164732919180594405009759555588941205409638196763679025585271366421704437258083697548069214828449813392677355945934010886729937013344643107732903298675023260322955157787761041193599349448708044874827841774634417117827613915668384980931292992091464572240224320716892084069490391131538550250117966628962638753435578954737977025220609134785202007373886633503419029053747596957035717124801916737320192945763362228532445989225452023812655680749851211614332871926186381309128345332502463283001252426483661901526513329877987897143399483545479104991642261451205155184928723131284102859478423583624976210604035069703725701156442777595635256538746564249030213172604702777217264147439531411625203362135935909989452012970296346842264529858601752809574503001200799337787559826450107373806036225021379530022641237888814915134695490094942751798924689141730908866290541713035218185230920145330711028879898773402641168481632276796609417171175600281919132908875618850041588299709433731040431075691770738213944402782602609695013062660903470828600844303875991028729769833294529025250824573356594217294354725892241980431356183560024082657635935172500278418466268542201023539526460586997909910324665546333969054333276181142951826290740375810392991872929357161058421713457843996120411571807343744951876064946825128625184335710213216453661482080122256374463582653731057461963752842121579462989574511565428419810407172053037846560650419771273549263806222232179567155746794568963123335247248544930254058301877506085375302394126652956364794014349555740690002444841239838123671807933261562968193685989003561049505612353244094070221574253895100923417616655874200691986611907955852872759067110795516656493583496914903247598417127467084479319348710495928832222947029066928524850943330706967960721499302977002531946736847115902531046770196813849934096867509801880838801461781198649931348536069680)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [32027385062549857802244,2466271571725911845520245135365,301058098604371898172446824,233964330687431858985023902177598412908,15701586729957516055235879794950007807728588911,301058541002038669656856724,3763492480381030438512956446873,459410703171527897864083611,3763492480381300654490598873244,1125515574950397651098009372012845048966016963345815814,10385851615283155049269660640614671,3289464025237581693033398310369236504750178283622407974863693781539178,2416744296976998177242364418411,30506893365320402961618717065877879,19554352559233979247999911381571961,295010222519084590989711739,547623098325372,4060598090105047969224826231165,3773395996563116707417011788160,2466271571725911779543372437891,1845483489371984994367875959167151580366923979820546208463133788047594139060148692,2416750342048872151352795634134,26947666799826220756571687885108119530079399721511048441537741179745737183,3981650504696469984,275160580959274943604685319674409392610,16771488995229394045229251448718207260500433384,16994496445219478692866010967479810858715716076,1808427306387082258265709399368819429493575851495841028507129104280032926236809727]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 186622033932465337849186769216083841239054894499381937803907391239819020781459977044340485961279688934555433197022311006440987774623977135746644008773046254000587924049289166986080306499659466021764725329640239898000548409528823343690232553727773169588612839595845042528015104575370225036727706664160234789617129794421464329758664791045191660290886738732224083456176966312271061175811047028848666753961010527523759647053160258590872347805335545265686779918361891028497588227403985187843681869886512450888029035322427207563811881186342722185683489122151231626137770100633793379040669299904350694941392306223424394660633962324362806272210163055524584882237270559596665582284986281084891764759831070817721175864981711746942019122018267771480643712413299037023920296810776269409787321934011304717974525882714429186747767913689380105092922094404424072052850633845114705911525754832665054989913140606704196051233584549043213410982693206342093766585040770551006954600528825190026717129224789657699042003142045541834671198082255457698807236222125969023375590986893911415090186248009088837661254781197862182478094197110316775673592669388349789065951285485844770516091594457909284417874212990801998822723442141985057265188645128143096088354817550162975764118162510885864526237940076777179212569044965369449617551843403610691946135003086936339429155610544931189920248016255707969766986682275358833932518525719603596175896825842174149481610461104867139874260558442174726443079773060611976844460075831918572563208758438540892797246451907965775827407458908366030420758430653888654163398894459217771962185434158168239950919335350883357141730940455858837536117863192349889835401290441665568284481804561981337190937338780115162803173337541421451727871757841341062783374993512699249084638825013771075761109044653900685109223784606885455801048464713492537963572826664569897869101495910978623149906462859950157064073360759346737681320468491152127444805830243745687348943856002740269517437065389035146872537436900173360356389057675238654875259525190445631814218713341727289816613514589406459690451482688946661037667616647961496321215757851242838449540128293346505579356739701353144150107258200815053073786910173021551998125696599673074682338735917584106967425139419433124431301139098784279579445744329272999191651071340103104595572520734914008881496431007455377372252727842200165690154833150385335161541759907239432391210732804538305642414159253604313849119952112885756926489035849305525314651973024054031451582206813132476770718846311829699911569837711386929171854523128609310737563728283108299020147299952274261713824412679338769633210131352605564790454127550351839598425727453691703024581371218874825090788631893069736568537936590347681463703695030830783785115692680022571280959631437747876262973984515149410110651783364231386483485898120499329983101846182672518257142354095417431670443113690013288241197)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [251482546378110312668207671,1916587273921850910387040532856100833172028,2228549600398422312846350490174,113023687231,3496097431305398786334775843392,468448596138562,2416716486811801317281138252357,2386998669362771676685198957200,94766930671,36750256177291491482352,102821305083,3793203032468739777818262510332,265987294976218825673775869,23762234893601007639297,228512513029489591144061700,562770576952741699465128384036830642486837014629751602,308312834257907733994904374,102823271224,3793203041324257920264383109945,696982703574227489305465317472948042210106,17282326481148791314283069907442498,401545901518259484012866004683744690521261996922025010351793380309,2069121502376488532262019579972065099389911,1181601951116881242091386101238852461435871,101553901350693110162791392,3723878398533872666537954483169,4248716608564269051576838265827,3405101791461776356,309522645683396082896182245,4233764126655847398,4630230433353636839,297428516934245611226209256,295010370129103360006691818,3733781915305984529824146791403,89161413364885682162677207831287255237229109877759]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3108516505644678556520377799176206955629294852134919449818401647880113018808773609957577489141042417406007749462356733575666470369559795839319678511098070983572447799880004450718098280535638887087054420670426276466253259529543718349884767336854186250485202943981394013061088005310253719429868239988368446733216307254766993671328677752944193448494954576063092088824142220797650635449624935075463088922343526357676076693237948612717983575245441341293814414078987632866783227432627939286855561534312386168980535593762343953261731932157100594061695760839657689857320280748504046430321949910955284278934805803347856003241563371108053202745214498963016312302079914821618739768275584015596858710822871720221260555864391995111550582918140951357368887617259768257398674878463988473976202471534377142303919681120719850473804252524074964535580067209094526830889860532625093114504330502452641446877190068274276955106713513408465055782548719037680376415789865354528929343090819599889665443900031583774789632169456882867518470727402847407067758915370070409770417417043649171324706056734842423587945101911033881246217645257288606317945223064207247311344035142928627570210092665699869235508070345052430980417013815587720627175047306950111959827175339212639846036741722426672699122039250251139684003008327467019580497893793599469730931746256628617131022672710006167435005232251798390076122942539198461674558261376174489953154849078539568193809362263110161699875105255671939802404215574849756621455956649422090843828140984747623932709164044966458767082902954818128966637048021141207901737775224866306555570285208038679531940898622865341963692373148920080724898020578690437483590164009918236338038364917144800478900472402894198191491217160731838775465149916370956580003123429030226149897055804556606669379891629734213313614712278226164502840352692576573606668034204855107824687783563447095821701833241331011649405239620630391272137172155496999613750223738962135732174074504468258154873464257933532765881319753626540625996263109026364557432265826188503243966738696509859477126186061895377377112540250247607441957846776127938020749176434104652544958860987270392109672031198386890018384260498687564223863865894277468382299444410740875993652331424340361197750977752100827004100470616579305953046605499929849654829426316179640520001477561984085955128138659225459407462541628502601584630336999628981967508371894161142208675533837450267600084538819294349946003642017145227803512838670886989550004699164297980896686283226587574801169252733114670105301456311292931020391631253481355536674556626191803803643878435309077801212712723313809439562895009127256512037885148515975358149317088703184676755229622553231233371651409365548601906600727604844003800370799209402512535580361008342966081774214122995745417304603731570474558727226693423178523465708643545364818033578267238450599064302711644692907452285)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [220752967127318412182458590143691351598258799323032345783132837424799898803203,166173703189637101787670385428721015816,309521907705489559727774729,110339333130,2535609509748563508814213520395,114634300428,309522350427347328759077901,115168025614,101209381903,114632465424,309517775202462680950512657,2535609512109710710468713061395,37783526058004213341205,114095856662,85080409416844732296273599627350252570,112486947975,3733781919438559667069225147529,212696033321576718561003085986099109005,2525698738978848183778019122320,618753105612865492737112545393320910106927417987084687808659594394,3289510102779930078746707105262145270900913162543596302245094618176806,170161711675713076072135289223885757753,33588908374265346747397268000873789,2534754000470304788119242348146082917818092870590547036982360339807411862162414926,170160981320800461591939052975033720148,26947666761974995280112031162764108406404163548058663466964630142672051640,3289483774707233651732626199541408896557354994724611130209723807309245,231612120033319746233800551611521737801067601225230554848973428224291263094208,26612432974071876165585884099517895,5394962040201647791558752890484051636570626099079350984141,101211872718,3535711512562530955135843835343,1043083781385296504008202152891748841280978186413010455950676827377732117431210081405211123199]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 693959947941097499255232288183672307455659466970969862829155392435818258327196467732686708603136851414419781194817972046445213425296994099464798039345907471605734083990214394479843708752981940096121176856756379635289088849163266233134097045346016451721216010288573761396222163531807132003061289552131347287392768796113954221357185368281518414190311048404156195675973443521904675065763270515666202345419213109074370684878641434510321400398396941190048862903674206449023024312201123047933589805089207596321385195539184334252672989338810073279873636732958090061513918188604044514451380885337386241618875213299148589926503456894086769040880651175305772446997531379734259543839086462113193331233291449544629922099465959346384147209899654421017726672224327000282722889598458010064710607610191305583733042911016941728552639937403739633240955151439118524287863710485104011386683395704543653530489535068069468785794143534330573679973106681807310938191124412749749777904105435334465029059053587999496686562292374850207927871785547053485125428204102902297389885550307726804888022220049902143061025401483736983545118662845260570320649770379912633411694078975517712134644022834914868118128427704688026215647645733562523883116055533691251431926158504500849300667723521692382198824822778000404181947048081273336018594696558925300898157637823587054907185771927007034483875688077818629691563064367073224230433701896629553668056825468340447414163629955768196848995827452889223855452843534007983110033832663665507788883037305066641815814810553471946275013405574533112191485504558936317761935924054212058212492353792541121650311792480189120864977483487147507354425070071748593595583526962841998732466211122538979840417266052145289617563323888691992615334802990046870547868775915251851250500881377518060003087264577297804267005754523547126368291753424207040829910787819915645910984766309371983234161309964233563229151153719274789909765225628219466457226111862234152768080863995337268729912474680967821981268371849701503354434178532081231290926112023438578428327713839487780165808468623083979513003950604888217323707484224816892924079924819364123514553867678635780417147317474004194906995481799009568135868444034787756207632201988951153156611506403406596883313574451051304973614768620568464968099679474592574415865939162930491718468050192577047434022106708674280900875159155322333205801124037183515609027876669672395238367009241803591890912611059829794825216383066958936236687271297331444438284385838561865285751227008040785557494291553299672011589361082715535700436231424036299956326232780532882564708767364408588717613589139409867757574835191544691458609391534372244761118740518937626769842134614222369247640240011983409481778738532998808151243803289821597668168151694425882221920120622050477012731631168549714769807000957226996360318731773808002958587506484247178827633788612437)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2535592584787088904005767175754,261155133526665655663468107,95841590913,237277583079404843588110059891242180231,113021460104,102284041865,309522350427347328489660048,3783299521305122734864689208977,2047375331797450693488095628601432407678653,2416724951801295813707712208576,111949291201,401551526218253177594352171024538275975254922576800291360656727796,275167477691614204853775309866681638653,168167139277537778100984269539244154708,26947383682533181731029383010936513275423650688224592806979700269823172508,27499846921160790355425593403042540155178569162934384769155869761519886273,3477194569871597506,220752967127326639705245181207393672698539324570875708454127322711814727409640,167502200840368185860295686196086317035,2900663432448319469,167502200840368185860079440819627007985,1225162753520471738400237795981076027711484,134465332329271380801237080730601597804623051628543]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 34789411588441363580209888858456099149803583709016952820072121913351449135719155952631173894857385056715760330145170206414108276692970442050901751856609636603856756885920798156248920351876432256504907672324935022406089286545579822794563984486495561318030466827193946765970149020293826475654281807546478414970048919434151832360663692355862069798215329158209419932748368241701684364134887323574594579302737733940433365628010797751392163452490155099026072967369354310563060684242578610874244636013219990063235515430802872316003136999475288855434955617650016628995002702148231486244776041439948322260459548590959294293316538872635864832388743662385834198486813937747729938489120037606396115632362028768757931802293359158447042401829383405292298751789637363425897701462741069741329266919326273450782296458451188717877141869565052640447441522102410169741669437400368689495277407915413462849479379093159270731359152857266129236948534637963380079090308726856826418424849430858262371493806513648746288619828108690323301346065056212876625101828787657426264867924305339230972089544198507598609228562768648261270302184584916971973396694387244245955976151720770098661460428721949385692412918944212260677400895139637201632851426431955370863106593671406880548853518055275658817259087370957959856458539461195378947536263248146679566113848418235756475637057810175543677575661415212584995403804231133240208640282140642973371324894968993757159497976756969829358202843181836656392869964500618321591361534230560767265759106737009110714602867141454296012286993256344052075962888454753307103104323426042115840797223127700860500647741330627730915232013551004071266628605917148293341235269322974796178701431768732020510269949451543719281566187599397950958386980994452343209288075110757814186558439022411497718069556843950910002681929306083612579533956196553918674895969022775328875792349679519302256178939079241495581942387875544637370147381942579454156638006806292577445052225193947222920070617035500735778504090171651619813014624925092815659179492184304368963661496691997398365057441539053409610766475157412295476791392179214401866397463962031043190316075758238200998010533127185136242810122718499242213327722246575690204790028975335569060415247983005123633774976971249575023696691780276364101121105558789132544665245433897469857487221120454665133188519387179754435089184210200616003635489111006667418871480441277071778863577481043820020889744132671726566581726720656565233491588459755905786753055904703295887363459749308740522576803549221479899890071799463826496596535272408646884079661540222296628774903956858889590229045114371083579592106479194165940601381051074744062643963556923745707623467955429221760221470454537383920889022331197705861958057485265086324800439736171899600628389968271908092788878849112527550009904363232)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3486301506421700763510507577463,49016833645500429893018716329380695443317188329473250909364435,268413411801764561581514993,3621230587740168434,28558900489821458297982288225345779,302259202013680962824380660,308312096280054001072414985,1911588588438081488895001272587,2139403405146746744934171713887,25256563314502774912827566514047030886007942824237323585177481894521608061884074959294,461837852023855283334390209,31732021037371931009475,28640030164507824100883262134854094,36750112053307322606032,2179001774795568617424694125009,26946952280603388904001089530274435879214856019206857183159709971324740055,30506001942105612290022095569297880,3763488853161065929439659827675,15543196623104787607999690545778762506020388967169680615278844612939465158356067557857,110876402146,92084543972,113022509541,91545838054,309522645737434884141359591,3909566521305735656,3909566521306522089,94768898538,4558164037853520363,2535607095586705378292838965740,20528274693979708235415442967011822,86177915375,3060328025496574568637892534770,111948767731,101211349492,309521021829358088429117941,3377255183991758981856180052470,111946932727,168167545163477209314014555199000486396,279293744178296237845062142,111947719167]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 267461076518001142175794798602401086349229679107170975455738116330413016146815374775138174862430300178074949379487374617840849906757554242062194253487014568066413500726790672261928783670534493014248341512722235767341083739096254964830919624120002858806340838401953905583720676867290793101040983650886480114904256043893331753158141280718985972380504717676855325328512484278503413115676244649638203262814614590079607721299430429799420150963830734795178568976550314372198823644669664289014291784191539542841069903456664421700062505683015757688888269421198696268926470865638664734333667827952836031161719334529756744041114457414409087745497272693065220172187793987979903070739203027199298340373567712838825892670999774072424121755941721661127226129639546767815924120009616298520972005302387676902672161736258498253116925208021848212459173199400525871647736827372258782613219963368826607752929766810280778192250202579718702103257261881975812595707321594891562693823921478391550773160410922254265487129531414681703003878923102268893587646259209123844812434822462805380232172047230758019899112379938935675387966832733516249688351290120349520263744779513593713332452830574129605052502237032978087750456604335344187353713857365562794014822321677784229889636986780902575023205302084930500371108666127390200926895509038583095801800099138070496291852957133123764473026731115033279790459013468232846244404588324578179157892758756074690927595472766504302791766667588825308081947704816415952805792011598521973594195248963435254990508007960887548783299276152883908101342210770244992630420092827983295071070310742693233362951863057709060736536755849642206154461893096926087238298176552538868563243195743110001629432758115973059732734235035026460164998023662583893130551326974692781434516094275676001598579591468148203131745308962011287331022569345962877477040645010474480466788197307441842420962816400350440936588244392129964815185124313035976455753281267792702859453857435117512738204284077568812388878510765911285474617411984696937044370279012566077329577427020447297775570756152215357344258258871876503853947363566561242697490027629921823396027562616281838163085679400275023269531762850807306697947935741067978758697613855607763154694515239014283948776040320637270416776502849631281947763325285718429788694511259090692649850350506073026578410655442404356148773114039785912261310442114149074234988789770244816237793130741876238067165507845334493022019234080843321496957872485688451220386334395262452505216762716823965507486269636976354973173880272152481779077282202545716519662572127243452369352369711813851153906314494688740579105005555507509510100594657208349443179477079528681499406305884825138318092039599833626895790445165128267795414886471320463095249898826363308652552673055392138814604529280650776992128309411494238680881840923360134153849083466268381513538332929237088713723572724485099000002532805446614387801)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [115708043776,116243079681,543216461881858,268413411711560621195207172,413470488450011326327759367,295009779743078056133796362,309522645665377284733542923,3367343204000553657863777165837,2139419128709628192471013138965,3733769825604958437173826888214,658863766751302283940482779332308317643289,2828601454055203354,26043881727981985266321210938630691,372358007887384040822153766,411048357058066173695500840,2047372673909416101696358834950747172676139,3477168178373075500,3477168178370847277,4630195248981484078,1916638458125018507984374061391177277514290,308313424607778891958723125,94767063606,19797860322764426468039024094126653,115170386494,3981650504697389631,3723869932510838033847187841601,116241900098,4053699299419365955,110873256516,3733781915305984538622387298885,309521760131528172884664902,2466271568035752169513573982792,3377255183991795019451439522377,30505942512520507894589773817061963,2505891698350282044397877731917,85078462236202976420017857306657694286,30505942512520507606339600282034767,4053730104537195088,388074043542374220093334097,2525703575124884535462131933778,261159709220025824889741907,295009779743183624014013012,3377255188124370147898277372502,85080734143383198393100473984323560026,116241769051,37340551996459176796765,308309292032646041167405663,393664624665184,253896560878414829542285922,20771713123204816301605542233121379,85075865770813903167380887598541709926,696978714916476474264982386933970236351082,4110115690790947402684741460588,111409930861,91545707118,309522350427347328490185327,479174071467806083448149348008509034865267,24989127021736596126433122361942645,2535602258555117275268959969910,3763492480381246631094869959287,3763488851832684163550658044536,3723874771756413820453822177916,2466271568035752169517869998719,80427462354874916752865515037598032517,309522350427347330101256838,658851137543780115003681457103326474281620,2466271568036058535243105215128,3525793482629349026009961341593,116242686618,113020543643,20528274693979708235415436524561053,15659604967093457588579049094685343,2466273990020038672796010554016,2505891698054791874441326797473,115168158370,3763492480381408725489834435237,2466273990020489103136084239015,308313423688925805147923114,295010370147111160102134456,35569466286038946718394,2188929472002876404135522214588,114094940861,3050430546416612128104173413055,28558890615315806443604149726618304,4323598591941190337,18256347678913287934654244387070660,4159633288820155353187686032069,1203380024952541197647945583918601238225611,2139393737724758612013144613580,25962752096817538851017276697518798,3367302095947641991225313731281,18256308055159443653868521228509908,3723878398533872664338930377429,22717170371062338806881139238249174,658865094681134689894542967947734140199641,455778612383807453159629530,20528264790463526527589667382436573,2476164204180790063686679864030,2060181287704392399250813887201,85075865770817532453831128086229951202,2535573240645719407059767665380,229723652836803212342010597,111947457254,696981374102783336584288512231770889921256,76513321705,4630261234711536362,3050435380791725033106872869611,3050432971794649077610860651244,85080409288097755299539031581388317422,696978713618332922894503631152354712756975,3387150241382492785279350121200,4486062470865822449,551988664083187,1393966072005841792354512108599409581007611,34399838300349620723728113476444927,11285532917590380122245018698261363559569892104,4630248025539617546,2047364698541441415170712255066095569478412,205376111140952779020607747143664018194,35274390528624593085203,85080409565408419409273415886410097428,3723878398533872664343494796053,137391190420599654524171460926016194129685206803226,3723869935315049426208776004380,28558900489821458297999871284519709,3773395996563116707419159274270,298640689741153570307318559,2416720115655295444646498312992,464033369695009,295010370147080373776556834,3367343204000643734258934489892,2139393737724686543423185101605,301058541290275644221694759,1938453072505084509250413354152988680790825,3783299521305050677263940035370,461828554846755164491031339,464033369760557,227301668694507496554767150,2466271571725911823529207931696,252578308395567444243251493329087111986,168831915574386437210405419417130967861,2505885649293406934004113482550,253902021276796855387792183,25962742186043669650287302456288056,2505885651211994240328923128638,2047288275071379202564536148503400390861635,2828601454055203652,92083495750,631625224633317973171051116414000811090760,23041728506157336133355975471407945,4630248007016653642,3377240671420984715371491238732,2466271571725965866724736377677,90989360912665683369034974457043510769931228685137,30992789678532008598230261161763666,80427705743798627776626941007800312659,3179184782133857213492353770324,4630230441943573333,15745023091536398202709564798879574753651925853,2525669720921750189614031709022,3981527350535791455,146892432085930503468685570847589278570,268414002115584923433706347,94768243564,696962762638974782829834699979537490387822,102823142255,168167706273830821572112055185643938677,90989360890887612697430911022711485025384006820735,85080734143377154207030551772196119426,277818063068330149456789276096889234309,305894244658814945802494855,4238846938763663436497638007688,2416735832577565314980130694026,2069121502376488532259658396730630276260747,189425375231147869802389764286326645649,2900654636356608915,23762162853617411597205,3723878398533908695342758241174,2535607095586705494855033201560,309521317409670403855229849,2069142770024421090913625362110526580728730,275160580959274943605189786606227825564,85080734133502650473727616095751119775,27666474501114692461457323891499943,3369037809536082856,2179001774795568617424693633961,9817686608908242480069699531580334,20528274693987530789730627412206514,2416730997464582686614689031091,168167301774572848039792879442531754934,309518217924320462598316984,3909592909584802745,37340479921228655141820,85080409446555291025315261403993482175,3050430545678742395942117090242,4053593749522490307,212694735088851355949498863666473903049,20771693319789194306929554254898125,4486128434318418895,3763492480381300687475947512785,30830500685096632955806379701871571,2416730997464582561269020926936,1393966071924207005490235333394304406004699,4594096082679309276,1125515574638181773797221566372877851774828953661383649,1125515574638181773797221566372876375981259861368808423,4209126706414113260082641118185,18466323858228413650384898394171765031155409914,2416735833905857015466406061054,2738454679148340223]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 45467056395105036736461717737258250731041580539658354504565033260240073609865594713029910577474719640994200093096051726860996199411691058932487516415466741520704120104672886751255971947414280200949700954678211248069239599496700580028500104493252201751738544241464639389724403721954016469313632456730554449951514932608539597179147426838728386614921115833549239275916867352253110588465492216636691903035372618700932464695047169770675814994400836865504255232059148674174425674147174181254225234417986142243421944729050072171392944460150749623069423237860797529268196972849380081488137953861292634970384531079412194225153878656789078268455675175719059967262753484400583571712549576459307870957738756419130214230857819691174556821306236585664202667932676005802911313448452366686389774618098107511974845187311415415655891087212671918161042395381631842563889738614816982624789106750295480471376469894493226000964339907594069936353714787170480516154771289774267552580322783593404861121276315050186476701040995235381814979342003968414242213778058100654139105741372600216958963558885964387350552563901811759008260877973927042772566526838614794200037392065957971811508784458201491508563957891012461140815300472089511533776734927868687175426879958768745859612557306852891375472454779318495905483318119207202524206898323508218579915978811298301967819948521163812794624442831987867789049892446052360248206323735942586302908297989319879391010227873135515740978381406277718699499113365232529985806160512041524115858036276562719671851053353242658985027484178846599594175068903435439667045919270058902280204389444384439329859186049889814253878711147437610998719047354100491133366983945435524780268197954955360342408721823923247277025923321588956028404677549874129866554975340757573655356784382734320911577728367762942352074863323592268192710179461268635747002489976957492101777855764444669629934316823413026973075026566574253934917578755247307929056064404567770503710348241664395835955493443457907535963454738772644519039568639691677078461151239382921313719409594973840235885170938399773614220326099705807986894835252281528084805329739008506466018571917107277971467983002512958378020975879047171238879172957450838935425896400201687478721841902506658781291885468427584786610299034266485557756167521491139352139157053680338962841027846067261319579472172969477659018228998933588027675248894289674379022183894628413155305079102456305005890846948775828103431036433601647325956546028222897776763716063574819140141134977819139544238736467898483867750492040365658012200077712343802941226202690033272113804208601565821147905010220766965671562887658812887296598231341514146289224052085400018661671905880972068832389426159919789659094807142752153738455058348710827669892234851207362350425190226556121660152843007050280424184142747901172632177993973435210677282790393184684797294091141049691971690436112581473601933066873014060802066479642373712547204543299110655053781296983529852448466598460492307978592047634968503775534314790961299878234278162947736174694318570288921421815367526869969319929122397359981261098729991490421607185454085179600764180454045586692873695486197295592934395285427149712314538387464827113982599256994851637687443770017127476500400994844909105853568610172689951575928481178250838712175726882973308477347564285733676821692031038241637438390021512651539033397867336136869850792200859848916174688477537819141358440290417835234245280462024660757565222218157069699383705292984065835313331160603165638086471476785435309608239487605747572713262916673446439377694961746438699911946469692017534)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [16771385549389606205713556529441638531110544385,5983548106335293482418067819067243763354457942393664218134,16771488995229394045218368164736512003610027033,33798524890939925079066,10385831803406527768505412305593379,10884026937243248534600095947478644943449498661,2387020436816935488611519833177,121361441368278426143291668256754443733314327538617146755029263256044107821663997063734373,121361441368278426143413039028402725252000354838970350958548636885054106162715995211441277,1393964077190173596047091837218573157540992,291385068013400438760285313,199393368086580535796344335724540634290,2047223800130499298846135365848633000633524,14814517909252004454106045987616122603903440586241166621661340136938846400724250797274,10304702164991478401066422056658141,1039985999959138825356941423632198281372902,1388479008453439567994210476977848738292969,1039985999959138827778777595610174912898286,2535609509748473419240485954800,3367337155829698741366789121265,2535609509748473419229479871731,37635573774458804380917,763347065763900121180263931021172003055798812424185135,309522645665377284733543729,37635663831053085713715,20771713134087215055784415351219510,27747505066844585657975377033471287,302259497341747723753039160,93182014885535409763996342791806248369218282038703,37340551996411657495987,6204251407997202108370057280180967225306112065922682103241,1388520224420263812697748691480095444739558,8631778233222851401907958942459090898779497470660738819566,309522645665377276140496367,25962603507745050052967617268819442,301058541002001273374516723,421300393930588142295612155393443725376437286858802353216928753146,3179184777706134175467579647483,35274444571820121531900,305890847719349529428534783]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 137639617364523962422210826246307874827040914519928056240198828011527239792442778081598469014537660909708781358237177315615135702938206339789956788512793163949523424963631461023095910084544611848733121762970449729204152217656967394475426770222953538368782376665590154578744575760095794756827437490752010763017226477236971436554444681209965709164627356529406107920578237534305872618724420086529345668326895379238738869294974367502436104456274774123961237289699313371577966197123130879629642784869902217057038829060578804955207074226364884764191216969640165793148332844894540615360759410288393750421142868178223817441672031352188660505644712566061775848024895626634634807762524000426484220957342429011438953940888457662836848174310472826146834200537552952078238803580788720525225581846379411277240369321050312417348571983787462061089144269396668001303088852600812443858524520299510782419201305948252098383269378631374584830933538604914760420385435549318575082066161486106997534982305568354458713609381442247849327713744123460182621406936740060767190808862549396872957230817368264023259712476504552147758747117002282422285442203171633423002141930002538152000304189061714684773600007299195963117423100092414720176752470830672161519798543767127503422366812952125816727978274421553892804047536634421396370434001978879769513693225886303633095483556522103331188356556554970380854530092430732149918871637446058630607143757035486182427855849202444787557300678078243037644752285919623400661378379029584070771162405342863281712795618374517523280596212699406860561300486319954225300944575278933061468696964080234073322942674570321194305294963421180698645485826139625176883558437598419735631155850243346509739066604120442778215225512709272757128961070286980186512840336553053914122062023980855349616514470501707346193354813851158528347024137350545002054511539218836313447875843885608428401516276306829965633183031428810338146691096471447378230782398406491943567144139746016773216943791104056697205536599612587242390668072370109797119468503378741555666235059684288496880302608908756347764352964130964919492761607663017415824936902870351878749733237659499192729918182873505692191235452473486098065267888582887782563829623744096978558946299240503024981502320743003380203604979475960460484435371503427394515707221016652507007175992921154199026850297882995993026906724070700703917422145468193419467754282776603198603678901643753895469801448270788394113028965680589818092112956178601170245377371012134015500371085468417104251157232841677074548071970345660004515573505747938663065506767487040492211336664620683330848542502005451953516033288008267604687341508288837368233038927528524266345612688417762042895213257871504091922134562374132219467770656740712246463667630556882340955420718197851183124285811095269743260310459332940234772964341358597276922494989288160681050167453958805)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [37340191303813672117760,58490900147502390790198005455852807683,416362875799720260165372927834991738446198131093422744575524087435,1393960089749545392783563113838857983665814,20771653708129331003255913363285655,3723869934872273547238477407897,11374757676456959160047768577583603952271730458,3477198972749948699,168167545163502599707543314227048261409,102822356770,696982703330798934589699265315005591988004,128159419940173977735014187,1017765271191915199127307044094274562994885734034974511,3367308141019678125708655863600,51026487192557941535210083146446628704761010366205435411474249,3410843033448657347343940694567344446477265840328597989583407218010030,1875130787676831151627969813191610115906433671706707685113947739334240124046813123,757349058048328199721703440431939901356748974200596429,2466258264834041876566613469135,114096777168,5174360963117194696409208404110017364249683922,1377623212498443015913765979872382071482325,152003262616360432937672208361542111731161150138345,2436534410725430145578361464810,1017765271191926115415224521494822736041526684071634936,112541335756781220975140262896949952937278401292287]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3572487003424345706058930099924908441655563296441320639826247469604639551108789894829746219438552602146189404652794571671159525326609500929169024431433826376443096093992838743714312418012936311038081327231844936951967062789680298351508536584469941910172796773281555649925924387706660716551890027831064345910639331470720268945325820056554053297032691535657638928733113411130713843833966684287943292291889228789646327344452137215066478498362358932942384830653760172251575389217547068809017737750288907163996745139509032042401579027853087348920182660676707705134498356466102889417985611917434556386484646096726648444439990978246878719404992705445904627259764383086712378803965932057983810428649297331657743442562751034492230392862910392679259692784182020657592274368181534808278821185668648665588473994061212383794325284553990265487492442114733042017027398603920875973718877333831131734264886189870724001751569750205193794805558547398872846411441732275702018891126585442228420830721790133537651976881880128037446780742086262360591998360483065981116701006603649219731591726885979724221082631923056834092503326986774754349733374661477982644812656231877050273675336287053815095425426411140014736859950085078168993022529722312104185771815107617751642085087540122425274919954197827980050354613446355909201202632512333024015930156203032710822227506715308566342420561943726977428719265813771956384678277145783258141494631846259536459671693178273976741984212343307392426981185651788933323354150048132086337992072832790960319447698355346490840416702724621033403759093737473908298442734242008985777793586294158328596608143978352010482620578019447054961757501464010032848124060476529801126268349612953971427777929925547639318156797060676104861463100059831424800053232895248352209539758915738401410828370570279886715943752457009007565175579605342574425552632612508675156035875708360235609773066219269366471012993577714737684158679909439966853769527965075511631332556643543137940365721058000973373789723468264457895315679115762378180662854239068955908523661590959968865729541010529719763009575094147270743393298042569091054032054665027763286123424011844573599372912704031848335458905046958731686504898925896540291659831528523833124072643504953222653390411481839590233954965713885609286895850038157023682978994816447673793030145543441180391050194758060201507408094496933672084860240845145726591694908091882741766517545649566240981358135822743907822009491911453537403188917703678639313711956109865554376509428823693080976050202438929824139598901818982888122500342714594632029611767257130302160782249546021129511986680667745093921696020880087282341465125879064085348859628414193267360504394652307317666455521737142595717377512356084549026917115149508422597969546651913829775094404215680320821465584373782563305449430318488216801922868955651506336)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28558890615315806443604134425569362,105503631484,302259497341747693687253193,6204272365935141985497131094057429178507558774182956083439,472846642587888,225993748123297664182642430146966595828,4269801720039975158,20771653705711036570010122649643261,23041728506159402222755218484406526,4486062439458416896,302259497341730127272028417,23041728497696921485452814261463298,20528264790463083805731898353199417,4209277832177764939280869239099,757357466544817131581996584238876991558986038890047833,15165900697084415235700354799380283057588808029,302259497341730101501995358,3410823282572517779086989105881762406823430384668066346465530875619711,500954137036009880975372828121846432442760,50825399221740683189826676698914178913623688614294905722612208,838177046122818416164720236507575910690925366393580025,22717170354137377278219939782109691,186110175648617515027247286822346828287]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 38539834671654709365519639383778007927832458975514793041079526341774956611541747644272305809218206676204826492480672105721060702304147451175696975378355848205351152855333592501240091849623377235286086893399201586393184656396385434052841049210233648831652541098633148646854990830163268430033259591813718839451264302160928912266830374291166398642485067739501259681251326339967052818215097334962190279135677862931199130759305393765370770148504289061835385627623900922049336156205913755161164327233462068447573387313911352545445490091178515244028185948436661195205085067611301336297737588064178268270688716152997684601447575936777444182255270949550745664875546939569089340016434648514910822679335807682693749143392689412996371411906156884609518528100811963739930776010988761189230399370537011641423990144613746970629775699240697240092138924286971598025768853787940437346341805890283947408884419076163721688723053125231023187826766646588195426070154222616525464227882027816146812794191036741876804740959627255627851496202786231074253959298346388988904526523195144261703503231764534561030389015886264538078170253633488590612173428735307100813438232003167661686753295415599414305718224375420704073399090932115119660002595313666548023174628653290573576534809005710148956107073969662107044902976462689695188536032435036451255426198599783638169004202856402788796488730536080558485061529805052853349789862550296839561715633244190285807585813692592967540881610910725789855848677438510180050126617039631079168271126437075750206598391314951856208240935804056150929126330870939194821936395749870677382985474181919192273086638612544683806889530774141290575562803490606179624220839308190965003130859610326499624130649774489048163519506542317884700580081522797418787448791176212988412384526499607515259251139225426214277009196302788293263884508968586513629943423478549145076505161600566596828636592904252511934152446661026441940494451504522750822529491075124470496602654101433057598766571415299756864774137518159734354826076538693638902791844433959641291100986422007726578288873584086048782733971937290447363755238911189971145888321452582353617517965613016227094004516346066283927616422066078711697468872149777710945255138172485449678327114346044339284034291511295840730648448330315915625481080909692953696429383297462411050528473720591607199837771135850056139733772487522679841407219162676788911435343655759307359564286629351670193722648463051069830582737259390781965153354079930859118090577211416956783566335620116607444144370688094137198549741547980022123523424221787931418883987094979771576725697210707840891633964881781775035984495547082958003784645814052956614734157174799176891955312743915936505256611205601618857683286941311443199858451118685831360010062800455550839408845112160646061133885229336957986067028925769389146225758427750675913960)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [309521760131528181208066594,22717893329258782513452153697872420,1393964741804221002479084519859043618007616,696978715322035523773821349377396588554820,115706866245,3050424506805154581182138690118,1524523496896422342922441912677212715887175,27747594198527414205355169770416712,3152895787706755658,84415795329816962539971963397509622625,302259497341747719458073442,92450862615334122507567938779882077773165902015438,58441194949686898076623,921984299351942186319480697591535490692267806691044315,512428528085982,309521760131528181208067039,5040556489931438519799631004124939291076373474,5709682301696517132651737507872578802463419374,2535609513438380744113234324466,20771653705708527434493912737819638,170161387157165465669266014296803912700,3033349472029472748331674919921847692393791743432768872956366053583871]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 29693673288718285001459799960844398158030588378528615496053894598306325243932128618202355242879846892240955442780947658006043097263214927619844214869072736299050178026173795819344408648028599563442107887039106715759340579971219170779737255650375052172375540491392964829040915051229009058270083759194032511601658469828051242936136736728403129904294155359806822793976447049126058812743731983900498358102195140516906852078565006921618274555863637656150655388677206679982403815044514560084255598498788890003977000729211804777472497180568605334155079493832174146718713514347515109443693529055904334999435700907040435223874277414592117322198033990585828163978980441255544522098119856412042164763404227507128148636574117136952523115859171125884322225990295514174162541959278633653691487243586764553910168652075120999099388436064370026117531163446506487464681519667758609098295429362204683960305592435672196533634841370054377827268400195343609851593267133787352848849134112860883460581748536756132050352510773486235483708868115664760667652358115292307809284173547098101196105052447656151326546917206879532451053874782773763260493501412386618497454277621827731547109455510663363518111107295206290732463210378732151476517997563852946690146778980849817094972165576164765365807377820027478820382070274826566535758880135069704378986584396599350389300546941794575122998783214338208006386761349440667487774243880963411436074451529393392269996046377478895393511489449970719694783643837287220756919163934930303068344987463224201595092094195611424805791096848659520738721069108249625545662852758653807536485053099194725713340006663332045520271548346999502253441567142977889169894309625319212444571771014433695116656531813839701096732191691651933808326059193736685585289286192763405595712718383100336155774895797621505933668778367639986751332716704988047662682392731202942296623573790032223241462360098036231051161907755185441385587942217367606650946146794212309307209786452605177446841160275513293993352466509571394473651401107489539050619067848143878909360263133784795851652079248964629050850224303361061935148910869696799347543770689126720379779801656753194300633220507359842709445795530940553590461127116291177858822664342391175979736328827472617058619708412608385262265689427851464860415160906540958746347468775702854593765835726323581379854649992929075383250949407349082915606282821015262532916192445808068825213523240646098127806116726821574256905372377984308875161479240902467880565926557603346654847363211169522555820604083964719192555204301261103063866121752119526454502064275019101244136745512286227364939792996959028264608276130759267409440355602915512197661702760768291282405366587886469325166862656039929797316168153056431817698129217347367884168170018916704944298040313390919381024552348420936907299122593852943393409846438448134342908049479526814942)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [5040556489931438519799631004106924892566891574,272032071576140767028030547,416361670424499673400807698877817036895568845665799543263695875308,1377623212498373719080254356883194757393651,18466410986466947054565827975872530537213734136,28558900489821458297999880411327737,30992789678531565876372492132527355,696973397598874853085415211177519138516223,85080409446566175637804836508893457664,4594223630059449602,4288379048182891878979671698691,6277859095045790247399166278506106758669345237372247059716,308311653612226236653710597,3723878398533908695334973517062,3723995678507222218809292893452,3723877190198438995841274096909,261155133526670056931208462,17525824338743141223681272556727567,4107742508908588307,2535609513438380717723344645396,29856974738307892383735692444314901,3477168185889271062,3773392363734387113647961419031,696981374102783347463882910898697907350810,2179007819424666690570567658779,18256347675286510475810356862954780,658863766020897815031130392129531162438953,658863765777508899787310347042164147006762,10036386238300503767530612039314662966116003117,3050428136091370625695794998574,10385792148212051807656014795910448,2525689064472805861821340200242,696981374102832885625458337764288428256570,696981374021653717518251031100181190552894,2535609509748563508813944892735,1388501613280131897311634493564652417068353,85080734133502651802055275002784918851,313126546044700558807412038,120903798879048162997316935,10151633632257964753967335595082892006427267026009473559887,151279871043618473493724145106590477321612292140374,85080409327713050205361769213288131929,20771713126829231964403945822661980,2525703575124848464879375101278,1388520224420333142193951607770281116609948,51227354433116865670104214544287096400767296641061536110849510,421299992073450487106587055467304634667700639799932764352628272631,3410834801707069813001297078189991660248099530379409826271305700879871]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1261914542154994710086153779113618589546906808172589098027467893045727998020895859942673301153865343396263105241121262173518036089189907679731648000148965984968517374583323571858356786072260818120007750476383177975222032167115729444539141763046392934396922609417992746170041243342682101166811255331822516671622621049241784322994772412924119033788878776800867646539064304863027383982674411285728826824455663130479539127830226431260479273873459476238738355037778882447841980515400360908345783224276649809882925614086840232850327635802550659637588219803981076405126613941824020858337655534317099696296378755943162503325804226717697072216688254397388195853174996239708925032601240030932276348855312226637916421727512160523220989413395943311440066801892081825622354064515961443595981985578486876278065851901691580895313009357817055843659317585778414277030774289839228564987053961197034605449109710238817925369490346499121532526118153276222565220291087523237930589498406705644296824519718029667286685693535987459347629475527295401493916446535414540753729185121073441995378289894193391420770058807279535364619757996723946066053488408933438154815365315046501354604273562841254917074333983173693873391851255111384861353649664088482070340967680545930183225435419167018975363441353017693627481490714172155957054134188848690598009486976954378446412691516060000783927791565698549327917410635182343373635156437470631660618237724246016555436804078328569815018116262126565130456839188908027396428802554048620771841931213016491981886666522634178208464291505230640891888968821378852448304000878190509800392008401084152754644810171987040530554667278550304578489610319113195377612574318325581025235231704449756376937665409161478978698226812427887683902390489404713748346202638878467064783023158048722313381166868081064012923823785108417712283623729566999625417430981167361527276514134375695644517176465432389204445585162887904613061910804815909019011676118243145918597047137477770947164203286178125736541081852758423320862457527572448874239102761765617049882361686130601043727362807287221329534712471762437008142032372594407961490984934592852720176204650650204958383328522835943649687362882113798136302507786528588464982706709299584064384322983924300216656764585958516508895770330188116713717753837905007011357939295770252525833749941835076009372717855145254554491262025890727906750412258115351664095431695578233756853994698400069186204562652505344610855175183125921246676438277402211592486138936314974924417322955839245907066007136204916578533062038889552550368352953333606358507358538328772879003213209950676160518217281030051234997451567513777579545937238599318388257890211305939367988230685108269247321720909383167244741062136312095725034927357118958251069655327005127055402809888209865894253338069575705310755038535342696081663066704394031251658635290637712905545896281022996238889025834322429)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2416724952245188805322018008681,1225144804480041928744989503765014066933427,9817547926978122354813326592880308,2525703575124848445081991786169,295012731618618159744036538,419654487516093361741189235151931485589128361439542077763598036680,24340010744287881665600222415859401,3377255186353266526451082473163,309522645665377284733546188,302259497341747693687254733,3603145814046977742,3723878398533872664346716024527,37635916048028336598738,20771713134083672740419935598292697,2228553225847157128276899802842,18555613971247211487010452786793984828210196197,11374605215990840502853081248421217295131258603,25962752021863695313028309580295917,2535592584787088904004961873646,10142403239017879329867730445283057,20771713135295107641551540827729653,16771837385879624552580341709830894660703006454,1529994602086104729265390968916284338384636,401548312415811256946145585573876194764300499057421099786626543359,1897368296564417099014220472536335401983267944043378217408044814782114879741505333,127330230972053134779163088069179470044886266946566502510627666082101372761077864963649355,28272990831202523395631022340886508835241370219381834452992239153308643307,275160580959274943604685319674408873965,12549966925287469793351764519267808342529193780076347384929362793680103723760219391250153060052986,309522645232912938349441023]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 66455997346144711167425292332769415839560818559925645159511612664884498078661429604736495758815943162400717304571416838761449790784518088580962407892228136600525376139124285375933681006387877333500856960033120585074042616310922812797197549736507716246769686114845765350714141607025485367415462528671070382172028226535467746138033655334902486675160930545295994535132742021170568142435239073799254497494901256189734137077662376545768682850316219086295311350310461153711636290671972714530111803672945220069884626187612016205707284789504605169941559948141534893808147976707194821162214106360570402702760523074754789090871185416230571201933739220109678482895709213642402013758410577032028367511191688089189766896203403967774474356485715944219373819977235929683719448439134657605415504770181214127583068222263576012976398765565845533278187381265405685302244985693295693847558018729487571163584308349268870582119930876612991946080537073878331121702751853782512921817599419262351149786325212086472464812280628986775591681828341835004132920601426501934663492707512246933067582751245013682548430059041786271716552470033329935081874166193777411002394937671695446109346615531541420155280128272910370016422291858605397046688519295988352398655672170930745921844002786404743657072923387013582100337043925243041260161355962580045940715509373626909625624895866165498264860800983572530811023294780760228348736220712062271239178290487263336563830988210220894986831262577223118519182095695822835748675041463065503657177164893809034158128452979037404451940302930014811082248347536779604978904352365589822707832837787094527704999179828979415093810636794848374373305844298106544183699037951004879633468141381800055989445759211621419805372912162127285103542094641224169857611194850735278534039325202314154409000461357966888106769631326246747586850787437604591765081341877286319953956250182897176978525103643794151754601201716626506185884794486755110773762724689910614075800880169489474887782867443776867588263412989532878938541493381092648971281702064795758322226732176077734786521776068655985171440153354951373048792433086745387642098086326071165870112597981588742352613049193121271606262975050578654340383648153109103655224121539085857296523948805560683742347257929187288459965868363759895586081486421601933274047337510079656299865297584710585368489746593715181620018593210076032399174215930821879388594205969910242685568156309254482624877319899854537332970568779372205580442996131687771283339552440253120543389887223272442552256567761251372578937989524243829249045061610640357551362290673149473728612930241952486194341217096973372230066041775325524379316822500327354749296785629582737440571745631709802988791527965353638584758771003347009693017625518728008476206964888489049357336660929045568149917497137793336883964114776922023270305483748638130699942324318891824253124)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1388501613280131897320932769589265196331042,3451292826074526781696164641068828360491541046994508038544155727769681,93547479394328644865481164203522539453329156517970,146889511369394916912506330647872024659,20771713129248412454085742837117013,3773395991840173693419877052502,170161873994446093104884662605880504413,35569538438201992589407,37635880019229707382881,4594197233455870051,309522645683371894986715237,295011108016880720856887402,295010370147117771401080939,2535609512847940792173610348654,250569863037253999955964889059222499439,1125515574459775812213600940895481980455807484165894265,37635699906023689302139,4090336455013078189851198173309,25962752021863400093072133259505791,22717160465124173262914251029000321,28883300214535773545686455465160834,166173703189609294426126588039360655491,275160580959274942571667651546674278533,3367337157157936372267916505222,212694735564308584833526041604590121099,3525801946881099906468215402636,25962752079892577412450061363228814,3763488852275532122107911188623,2535602258997929222618159034512,5662270083184458336853755974749880583971477022322945796835061019685025,162184071833438651553518960416171634850,121361441368281141345518458207332725577302458438858993573724944245444008803962095621255409,295012141214655439283826940,295012731618552189046370559,272041074794409155326161156,696981374021653712680776631060791145672966,10151935958488848824291386932072658566431872558221779185943,2179001774795802811204803113242,28162414590201150358682681471396800723251792443445458563407145571075633522,130939343416618824950044408346765570426,308309292032646025866490236,16950417572040057576764418966409451353522483605,30830530399284500837718460708073878,3621195402294604183,1239249992925435925915631782473385371864852227619434909,1159815909863941236939737954070936831046060,230706500322927824743253306521642764393312491309024794179625972473377593635327]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 63473589637626441899755396826627275273546543313557468196098878617098227728470701689686510140322952054532522297059826501124063238941804487980602560096432990877516632524708899637683964661394702512636885127813657285657036463513396883025766968986178063251128749202006134001519111388870139150041088741943589831975176442890377779809738312613204944243870827256710335595429484047699553397266077471752210936050978052863102903542600621219821632292815930747281903442004329379056576311354183223084694927194993933018728911489011424861350504259572699752945078675297298150740213122713680093300223526764319984246212192780689465621743732751292840620436120669986230664427410904800171667991543009416591586675260017157938845812084165517823274639742268016466637648175631180169517106547788685387323377253535282357224945256484859320393517900142771837422697143605199641660874404877518924080226805541468544527520258845411507298691102503743596494031982945128132520013749209410985583193902105795341493597097693076069466403244245755828423911024474400326775175114423758288897227248184628569860012897792771660100332815552386148924921647183294796622506520780963026363242708440462710618811701782157265707725430918191302936666881150006059795503709506668343113753527582790528165444641380270866762792878310864144378782422888207516331204115595492261956162324105212152867007528365544809430260651788726111094828970254597522961754948829198893135635856266680295782498691401312136429478499002524797315583164984816579401354509016492182252840096130064611136998174741941190952725636977152279460795252649799217795400278411171752297482193578279841955592010170544865738820693113215258040251247914225160478705850865578058089299908726424211412787297292433717292004824511177260672706918902173474245777741682225387031087613720066715599663013621363681792245633793546748772209434935823428137271785961028965941858576068272872474310347846155944338678969540461169420510324889113585572191602215596634416208704916612536214488615145184599316734743231990470306346686364345476005362162538535072394512729890233370795427295904220676627532197925513722999441307026909194102524010622155282188394750673084858869597990592222891218080428492148626430743178016458886859171347013768315116073939562847239959157771102623778370239454849957952375463675855598789309777273091935770219582961431915456399089960059705471697640529279537277588733297632445568270564300728486856232575765448454076884340905734303496071587338359516630107522902306213931772242264347849833839364953479413946484670796379899104359454766827611871106378195157815484160784164255784472940889472302693800529365178592716713566206230565348133901208080368161778487201504479525371746709465169142310909214559880744848613848956692458086330894560684061199499663907585457425154185344021823695886145594770521891262060964410924033399322179153407015326840200377023540054229230993605391193503469660985488508732952833940260222840110252042885382349570024)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [261151591571659518334743045,265991279761195515935076904,265991279527001735822717481,17850105204286952136353837123187243,29856974738309073029393002677154440,28162414600075583994149840878593021509963503996025343389405224500988097427,121361441368284760179981927453241940490308375137166902362251180499465798895795622033634242,28162414600074177702609917724906729208356940980325634804597238625325954001,1889947651307992381360499822246408585845974257773153668006026746790284570973582309,76335810420511957555970106660444129889218402785873544995484655,20690543876752105810274801710052337,5581117094247893926848933072263813567745123666567669296699520046117887]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 74900915434564702420307501699286891498844774400759364684715786380776730087150590764375599820143084197462668679378954835588099529719362423662092311736108316590101869861698098317044688908821827698215890151789869038272697047164444006566429611623205893505386941737289236400305545720041460550238818855105830658732199060519993329025557508195687449241860741121904854373675156117943798203786680710651495138683990404245266112485645802809877033992882663435526011757502837821887423796420920646062678971624313067597626942077193500931635817143467241739288548778022882883309377495472743924447983508050309022009089542013043359341455064869528048921236459170133454501746522306591200163267124739038402850225800249391971393431295176458753661827614987275818643719754150660801546126614283117070772203613466297689692986520264992980545275330800530482879931318693943963987541892262120384084113947481914557754196390923594905775354583623756150883785554905748771568903123126111616369117024364226908167148531862543346755970001602728029172697626009013890288874746638090855544208544198160124530917960150403309969541080072719313453499354701580524558471796062511178575473822946483383690589339081779782822891137021053779184043348316038936980898208660248743352426582899218086478952721015594140119681070916263576769839984101155362809362832008782829008749082557709230861705522409954395838583119190371238530317329191591807493953519163408077882834823817855862883236898911611918149235811983145705498740737393464934892048762579693557858515184598642236237372086156983186488988734801016218964308418119867527981229976629086167212755824455211244547314274033659281919700195984881589755155297523291551597527789160432415805425678672308795112646915060997317459444002630748907645082868037750597589803873819868225796539399282492824755918683871077501029580555429576425091612793875945170458352562888199195695059890065714210760898198356116652515092199344649262634043704521667318370349682377451089279444065586146397893707820288722108561966859743084503826608928988566890447489307463717642476395318883692302198604617620402487644175829069049948801278980065999818085989715475494125853661999397915776690503875429292707777774660264475601673273774905461119774329513146438374767282794004981199781323326419675144153831420795167657143920103134068136270062214647593643094431605025305145828161366992472027128511432168844506579705780081211326910348059036277712146300307658973008616169903510762131683441416991486083256041209718397704425417443291150654333433215104196883328412936729939911856219546690521546459811801077001598468441918661047628832930432461768629798309424639319384969713478347079321736812137214449539202774119974136039752320446207361206938436603801055086982030216635143872562365521502150740822694831524330820538586235911335961902187706975742)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [265987294813891301225673804,85080734133488141592878647091749598398,297428516934256610372695273,3437794750985617395338124722207838845043295712797063537588012461470991,4540050653230839057,2047343430893508856515712272018072604030297,3405101791461586267,25962752079892577376412467714372959,85080734133499020891787108883482064226,295010370147122172668818787,126832725610448271912558437687830858624729209122316244663026597621772321281283248500127231]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 74072328255445310216299597039425012464161541606188685598234211201523560839770925123929715875137036714090803187473321133810839477628717428825195436749968808227807109441023833677438536402001655084256243719159326307129985329112912142686808590396372059291027749808506856441952363346687688693607628356713253489525706763408715702409737690948414970091094255938394906106448416527242787285576748886055838851521045388469177822710677981705349187159021070550840745446237699566733438455442273949792707191122102444148604862253077257512221887472316575552210495757211200441139903898403418578561753002810815114557468750220054123748198410697169612012286721885616576960007998113169967622377363661343765257084975920713542649483795626290502462064988217165459747057657783909446137653361724348423178575565807514231771155183606212317364476840581121237129350486709931649510889772776403777949184032010318841207005015004971007939244020289139831994707807316790289684795534513352207305874987715927313531161576960955935245643161597076993781053088522589970405918825879657847002043583469883821652987218283205501431493213730550053775911374507872362959495022608800235978876633951692198732981483513641258556632527515624188474356814426683773353239009742433867386591603787538857823355151622209484328252859823547686357912745078870233858043054563916968513535792927986126945142099027692655934293211983600895464287665452226720166232782491000175882243283031722843134309070684299813280595198689400280121672663058798727700262199431240811171744384139408894712646219768375672949922803817709167276231595806555407038540129452687433395004076629244320442564775674379605329578782440945534888964264212154502318706784776019318512143699378456723858482813620292546679482528550470671649053584789163339376316628012823995418026802634038482032408250024606842143028798469496005576173282082773517027944903670834415078497915941644343994109092688792323115527057085667236494698744927200443242692127284490304230161399777491116414899663555814546606063140638358444486594337396312902275174698071873592125708278803594179922316617394565131559940180362989517974368871181315595500340019660342590583680951053375432665907494894041469135976788665651915938076915709529457340421628926262274043628640410219299174392862012771179201993038876534628482587060592278738785122076279271636990608541451300098713410328652512378880877862441426812011285253358870226115126084866189456524813163974682728212911795225038541477530235771901276771832953011731709116904539634731885682475424662882331295563607980364663620992378216154005608154117016311939491276586241333851879398559287465676449333406304684740128026851645142107879954936538404852219315954929868790758202258593126134772615207391357457392871952234982049525159313460448844190935782408594223083988392903322018956339343659500)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [37192869922289237243404,37192617700917553018382,10385792154261403776670171677898282,10259567951419070263063067799534479337110812206,25962752021863400093072133259310639,19797969280835569518417393873237554,419652679244887978786709930315634265986560909314760962893615871731,3723878398533872701730648798966,19797810808792585558114934080190242,35569466310229545760603,3437794748374122385076990167620161231022438250513873674359465958324209,4594096082679314418,2416695927988399339584482490355,212690840539371939283139993321193486325,30506893262560675186564740404754423,1181545458683631847794867498575861078472696,19797870205722820133627166364710906,464029343234043,464016995137532,3801475731665139709,295009631916923884906756095]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 77379460571060086316867044976054767661310239331749505065724885591226465334830797362645487343042728605815210343478937613300152137190718821818886072293561107369988644451300655178338613875849497252895268618607760160385333755621755265200751578975968569122909558443069987290316527716263749529165851225921859556586574286613566321388866709502683694918412890581380207391734233046907885696316759575866469732201071107042683768649525709568748040728580118153222811389778017447732829052890774221918823741620765510856258270230220449754253362640627140795794207843866450107676432332984466190351621165947904747425964190360538161765020052832379089171729846313568911809452120548879282180683492254035838291186937028593434650720885247266972231397756190093145095819660110554415280984828912442726051805352690859123298936185356569177210260768803780423965975067006762724203051373608760451005022907588731267583421646352535948596035874947215153969417702978699974296825021777734620729778618456643780030108810729335392430932674655779626879017475601911404265568817252439178207625965873611207358794850359221787325616651867851521946524771133802227040430318265986738299531279251866013197099970248049849839298801607330969201470056545356623089567981118164052735475832794219534539190791583896166214193682984563790338014985458586642841769693694367236640982329143748651041077801236223685667808295621498487362404217808548810569640586963115138962602880283185873149019859800607919910348404139401861082270602498177253672475546558617254736696267938972155954948935949130634367170792728629964633758548197505597609124926645487316324202173501365211453169200293080273275085988937869753652629948676455479014174859229543634032104770041941636130485308070985486635777346892022341311163200445632514757586720185772713752127485269844680624114592936999246976610830926864463547815761479793466773797190388949799427677743229048707835069877367893482596361087697704271153587901967206864092998697419022829015138846938043161842365089414559111826460054020585321685659873705145702498612103388565790809328243729854015757943351297101142052534205001451557367270330285426010094734180604898434963894294587483531560585927763617429522232063447288292763885462956646403706488481965037583187150474642186898544338301807227462260171617695167473811978292304921711825066927968466917862274948819381958713059863035041820331217741565396206005350341977073888372875631624226640106624219151222284660151467308573757692711900957777321867095783907705308435270011890723872655285048539542693264061973720063317828723825988782230903875573928159840803444784386740905723948302145408181434549855032387199220971788453572112663444654821849419618198961370375661201132347025194457743243506734270410395615303066446532127754156307571135338788809268934947166602414499884054260852222423694736613223255409800710759154752538402667182904309190653)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [295006827146997213157931008,295006827147071980487456770,3909313615108519941,3909335605877946376,3909313611885721611,295010368921859365391841294,3909388382436472849,3909388382434506772,3909388385120892951,481642735679512,3909335605878339611,4017487970317318173,2720464469087762464,543190959208482,3909313615106947108,3909335605876373543,4017688096197523496,3549128999011891242,3549129003306858540,30108635455094245341230,3549129003307251760,25256504008144043710508220557691351706461103364130608234158605948020899220262324680755,3693384928871462965,49016122459807103984813590100790121423011062098086770182862904,464029343168569,4197618765568030780,2416732202847744535641564788799,4197618765567113282,3909388381899208771,3909388382436079685,3909388378676410439,295010370038993982719670344,295010370147111172987041865,19960307770105061421235092167899210,309521317409705596817258571,3549056431244458062,4269685152475920465,4269863279803906131,4269929250501572693,4269685155698980952,2416724942208124122881864775772,4197601170159843423,4197618762345887842,253900693057180352771143779,3404994012745971814,3404994012746496105,551988125055083,309521021829217316309448814,309521021829358071515527279,393660598138992,2792522055609628786,3404848873453009012,3404862071351162999,26861179837989486835834,340889142704251,393665700837500,464034445015165,3296967015183104127,166173459523378544448469696753676826752,297428516934245598341314689,3188794843964258435,14929438182671795784527610983102598,3404994014356584585,4629973125887441036,4629964329794418831,4629973128034924689,1862040760768597828112881694869,2900529283439933592,2900529283439540379,1584749446703605406305039693983,2900458905031948450,3404862067592542372,3188689285478365350,4629977526081435817,3404862071350638764,3404994014357567663,4629977527156750514,4629977527157012660,4629977526083008695,4629977526082484410,4629977527155177661,4629977527156226240,4629977523933952194,4629977523935000772,543192569821381,543192570935494,551988661926088,543220756854985,3441027209423042764,222465965343991384744147149,261155133346521670568655054,309521022045592442388625615,309521317409705588227324112,229723652944902799149250769,309517479982482315373721810,309521907705524752689805523,309521907705524744099870932,309517775202445088764475605,309517775130387494726547670,37783219778036588034263,309521907741557939702282456,309521907741557948292217049,309513052187373504032684250,309513052259448690256656603,309513052259448694551623900,309513052259431098070612189,309512757039468324679858398,170160981271195801422678012467718961376,3404994008987875555,3981597729209858276,3441165776610736357,228504837382365539950541031,265987294922175630145370344,212794558642941571084335337,265991427100947728428841194,251482546378114711788468459,262354761052225871796812016,295012731618552189046372593,19797929663126354065530604550764787,267204780931709796950391030,267204780931648221076175097,30108635455098540308731,552017923553532,552013628586237,552013628651774,4630252431102327039,552017923619072,552017921390849,285334240503034159461447938,4269929250499737860,4269929247280347398,516831403194631,4305958048057800969,4233759698275678474,4269658764196854029,4630221644776749326,4269863279804299536,4269685155697146130,4269924872050850067,4269863276582680853,4269863279802071319,4269863276580845849,286549955228785299640727836,4269788517574785309,286549955228785302861953312,4305962459794520353,3188794838594631972,2540322667446679845,2540322671741647143,3188794843963341097,2179001769039697793960267757868,2468265085219911982,3765255598414248241,3765220414042159411,2900529273775864117,3765255604856699192,2139341748600321390945778547004,3693261764239571262,2900458905031686465,24794892297952102496579,24795396701117885364549,281713661005989281802795336,280502669871779273676962121,309520136601859309996357962,280502669871783671723473227,2540322671742040396,3693261792425687373,3693261768534931791,20810305314711457544531,30107626648762680129877,2540126954376935768,30107626648766975097178,26861179736819384498525,280502669871783687829600606,280502669691635288582142303,297427631382417280946878816,297428516826132819005356385,481642737187170,3981663682461055332,3981663689977641318,3981663682459220328,3981663689977248106,3981663679237994860,3981663689975413102,3945494137751353712,3945494157616560498,4017692479480084852,4017692487533476214,4017692487533148536,302259497161586142177212793,227304030166014491901704570,4143749286165002620,4143764709392562557,4215875087505734014,214005550966207424288569729,214005550966207418919860612,214005550966101865803594119,3711348761387055496,269622632606972250363509131,269622632606972247679154574,309520136673969689182353807,309520136673916904034285968,302267762383909433500449169,3134819809297480083,265987294814071616837630356,3188924607005866389,2416695927988831702742238640534,23761586234516103379351,267204780931709796948556186,22286062947366245022110,19797870205722967851824703669189024,30506893262559937046592414670404002,262351219097215336421570983,3981454772028717481,3981632903649835435,4629973128036497838,3981454775249942959,3981454775251777970,262354761052225875019610551,262354761052221473750301116,262354760872077488655481281,249912469606897051128860797345250064834,3981632903651670468,3981393199377562054,3981632892912417224,3981659301863242185,4630186457182517706,3981632903652063692,3981632896133642702,4017696910007613903,3981632896135477713,3981659311526525394,4630186444297615827,3909584125302159828,3909309213839210967,30506893262559937262784987995093465,3909584115639269850,3909335605341075933,3909388385120827872,3909388385120434659,3909388381897636326,4629946733313407465,4629973121592474091,4629977519638985198,4629964329795467761,4629964325499451892,4629973125888489975,4629973128035973624,3909335605339503098,3909335602118277628,3909388385118861823]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3327389316558452352867544680167302523899988995388086207130801020637358766863116123987497297784129991280596563093979107935621618144112088794995234432874716374207929820957075305579281846713632298386639783893576412798960565160894909514524173033900875953256791933724162953744726471180737520115896994834746824230848982791954802348639702876463810789805295315574553490112067563970593663439230452359004692121252793809559970486506431047574439140963955580417505956909304377392056998069849944303959367547516008630505835645034617910010439388061077665565100214677107760884934153801571576737446109318141367152041682875670396503916692240988196677899222792017113396896247196096227911455608750704085359295653565801220378465315567517367845467170625796566053423644001990276308305371947197905419609203207000138660122874308833472741968405854959859818247264820778832941341007831348071731053557569569787177715221513292807290830207219667130571017212412361703219664767449473696995879364600081886161573776180303934811530669656115003497509926744181575319694926714261468530130448390472059386029717372798683364571916731616373734611985596542512246927137992738822081221481020917573256492115257107251323105694096493689208554103887618723393185560124528968656587883101199675994382273672409606338994606663374960884304193515795767157454337115531339320525598906051055132427925817937158252004121069500051487511890671231216793082870781980602508400126250313400511504106117638559138843721746732751778583507642462311000782710604546763244771344226731180690512740311763846835680788925537626339449044735938442459221088001901038263741255975548142886776819520224632091922838973219239085743825689937259272365409753022205087523168388835348323679556483362122043500310592949968246407585043506657968363185383263718208742590868432704725189434024281947818564515681346488286657998076481845653767652342588722151081367517684623089153499786190012926895690763917157935256380312045122119826619561697870553527461302702542921489484600040672769626981136945493138025080718109253904721897612080263712725980813872549241031527769554897709814259834139314775534597359341596591934948351616829850016389903052587145384050533325231435951370321586287374332294176736101178062054226819079977564429235286521705859727236029169244413044604482392376564385973505357886421081491528492726520843763962339412946612390042758160839477386228476483463802346723716421981168474070171347988917570993269696031333672814527123478338445169487138754337838756936116508827119908990797979670151907804248573083254088316011036547273537710515774605956615626420734164463464205219961911375897578592016590340748427659226356348896445787124661737013273145491416800924299701423627670389966234425945364847266652319982841131090876152606429542155000884369133722036339618904044491754785067593331929466571280474210647474928678125190825588934666069043837104366023345252799273946924942073025074127003064419878138613493993470233777079087999209572700754754448603101630137729720417737318366397388985819094033582481205163533243906815582038173528126978409604444450648359239631630356900734109610469004602404931283709155415626995686313576792217494219613565740724255606024600203429533683175941864527771346369039698114459962787496466718773714694172003778744609206173576558408006698555986442475277144897241454483757220761506902637060736583823423102265248336996067600241507813422815563588324861762272820603371297952663626794527266725037226038107146129934407704735459104966550086629508635759441870060225563016896369622868942674850619784389109044243528673498221530586609262926656188521624593040711804083145806390251608755863749601789628725025077635540471337455240651869696505602465867161527346761952123050018969619632380212210113795941604185974284693469216875136691389335342077)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3765255604858534402,3765460114021300740,4017688098882206213,3765460118317054471,4197792511221316104,4197726519855430154,4197862859297274380,4197862857149397518,4197862859296881168,4197726519855036946,4197832094176786963,4197814485347744276,4197862857148480022,4197862859295963672,4269924875272469017,4197788097068677658,4197814501453871643,4305953663701498396,543207871756829,543207871953438,543220756658719,310712384565024142766684708,194651372802360576362461737,194651372802360576362199598,3981536154948090415,310712679785004512639498804,310712679712929322119510585,310712679784986916157438526,269622631183768794732411458,265991427100934532141824579,265991426992848141084932676,285334240503047353600981573,285334240394947768404556358,2900529273776126535,2900529283439802952,2900379739120745035,2900529272702122574,2900458903957944913,194651372802360575288457814,3909478559836289623,3044734649991182936,3296967015181072986,3296967002833042012,2468265085220174429,2468130931916421728,3909456565845637729,3693384924576103011,3693384928871070309,3693384937729440358,402469310052967,402469307628136,309520136673969680592419433,287759176700890805498821226,309519841453954130643532395,508035310172780,3765460118316268142,3765460118314433136,302267467199971058545212017,309521022117658833593449074,3044796222642993779,4215751927169202804,288967807336567059718388341,3044734633616620151,3188920201175382649,3044734620731456123,3188920201174727293,3188920188288907903,3188920188289825409,3765464505623526019,4197814496086473348,4305900887143365253,3765464516360944263,4017666091201018505,4017648513778924170,4017666099254082188,4017666099254409870,4522139652303305359,4450082058265377424,3585298547746290321,3188858635233540754,3188933395314915988,4630120477893868181,3188933382428441239,3188924613448317592,3188933382429358746,3441152570391607964,3441152570391804574,3441152553748609696,3729418120178449058,35274102256442300447395,3441134978205760165,4305931677227498150,3441126189897169575,3441134961562565289,4305949251964779179,4305826106662468268,4305896475406645934,12982267467400806311717228552010416,215211524550189711525493428,253896560878381844193458869,2436561007091750084027724610233,33945288105411482237627,2436561007092903031927052712637,1916636463795692325614072309806430837291710,309521021829217316309973697,309521021829217317921045188,2535586537648440792181857598151,2416720111818030454326137240264,279293744088092273029692106,34388009956585591945932,20284826289905448847676945359846094,253896560878381844193491665,295012731402221048802196180,2416720111818030454321841453782,295011993460532464421452504,1393958755003714060537512396598761583065820,2416720111817868307143875115744,2139382852079341289007162604259,2139382852079341289008236608230,2416739459354501563180329745129,89161457982718273548535276255307956977545301998316,23761730499256014093037,166828499292906827820227497280958905070,89161234801000505036853647670205457727351517919989,2792522055609629431,2060181287704068120257170520825,261158971134057100184599290,17526062023222714032383129681836796,2416720115655295504017710267135,2416724939404651450613618490113,2416720106505422160305064262405,1203318877138182205433531314993798633634567,2179035627817570763241108290314,309521021757291681923480332,20771604154251127769818620972808976,295009779653006064391699218,401546503825679172367543141994452745228910134650910105744993041173,89162171633769929994850646239245093689465527646999,1344958097817932650456086841120747593317146,1214212565989171554516357263764506278509340,1039986664816535571641845505238258978568989,2416724951358573900961757805344,295010370147111160102140705,28041321078955369511717,287757109908769475543448360,20771623968550035493797628031810346,2535603468218824695829374122795,121358041127015809152594164484290442101399374888574175989757470516263831006631710154701617,2416720111817976419928579783477,170161143768200636703786840156227255098,2416724942208790682018215902013,2416724942208124149273365068609,170161468177813165923924059079623654213,20771623995149798572958537326541639,7181498817692638388270973482122709752120916809,3441027209423043403,93541725257612976406976576249895974276385785953101,19797454231273252358516323460856658,295010370146974803480034132,3723985993964836054261940632406,1125555037457218167582944660196798272640655078793558893,18466410983139008652899616713250148487432649583,6277850113386452016384396990496625540606995499849758849905,34536322565486465268595,34536232504485276040053,2436561009454662738513300831096,34977260795473318558586,401550722945390474040598771031047708717126746955348803070768855931,1290433157317732867077861960576318361451389,2178967919116730649118830902145,1214212565989171578701220453029909023636355,4522067079435598724,3441134961562565509,2535552680641041085551484877705,2179035627816958242905461046157,2535552680641041085551486450577,1393950783449644545547652123200559959686037,2139382852079341359376980786072,194655800579454989729807258,1465838286044301806773513763749,2535567196014765604528758209449,26946898316274199475499606467090273845167414795974032292047772070157892525,4449939106989620142,37928235323162301873075,309521317409670403855236020,20771663582629964478425108410547126,309521021757291681923480503,2535603467923100116571523136442,2198842661361722366229431204798,20771604179638571621174652308569025,18555613885503892755397613913706316013473938371,2535523666421370264075031690183,295012729672812405223930830,37044827386399963757521,284125609867331494414269396,309521907543375366842170325,309517479982480116350467030,3765442532842060759,4269801719767415768,1125515574058329688326262593106151469727911573586721754,35273453658931121896412,212693436687781860194491609760652049374,2535596210235733552875030723552,3451274719899107572889744225427876390635765860671922839439206877641699,401546503825679161404942751955919125884017031940595401834943888358,121359984062712005955419853097149108740030336318698199321798668005743302060859108922375145,20365975776477002337445484609944556,34683860315545277479919,32617572777710674951154,2139382852079341359376980786165,19797969277208054009418049148828664,401546503825679172366294289363664410211374586729561857944765742075,19797810808782992764790251023121404,33945288105411483810814,3477198959596616703]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 424009707862582789007101324465019782122149932056157213371546971124616976602992574875771104972741486535543304938859657576863027661283605596270400801208376363952397380763491809140302111249883907602042129316857559284149712968461160289469284384970325408683073527576663519498095971352041113174506209160742415162616819665786610852565367119607825401595302338467920962192772904031959528650366087916312848217176720116604272419246697624213783905684511525341309455771366229701644381049517433729697364549486513017893131198633219289820334852221939787518620250547423363307781046477227901267207362881233074785319279792551831975860677969881358910168044415259472429577796558845994838613486972826964945864814435901556124630933418013372927316649594784733023564923377256133002143114486407510935636278864596602760074894555922034102963031320206221722435067351857608762181841556212912070028024395033942055961125778110932809916798872196427459715071774436891871467445833712389199391665114554473621544747657279167472330861314799015130714507823429302456798244285186449365272111611480293272158679508984857315716206631529035785442007824900751817920130218902248716552156981150395324964905740133012344618687123080188578975283825923598709816448455214439539130511870644700370713888345093676898146127403015944203125182616791064818726695416585909111078839484066209742452489601589749143860731340172322250841427939989545991080824626995051339005876745924182269192759674421004084737311286033541783714164472142337714103182376846196655980744743954012131638481348514213684805220230684009184784521066871351690788734724089897214489424206593363675602942554798878782852868573483257738256544606785968904888461294436217693740485577381536760484433597564528276852466010750356815137635649794365238354030427975479934747343536261711147999232540354535963443560317700276230007206370735652400115553007903054826827674873233613103496374481189346573514736363687434674944201505610508572534040529733899771755221005435482389582284660012269426810825133217083567428964332229600568041559018455975921036496818809550409316049470955881387183097068032844472553470526814967925290006468396827037355264324957897887781152552910284571504213257031088353793727835818223334517944342155996785497831693407627623213514524908207930402035930482535602414458506467498688112752922281097432684120758256023336597345527134300744095981599232717963711766016988333622578677853428102903924903450760721950787343250871503671644023235279344020675122971031059154489503688363884288323708183608819761545958933315674125370422187440839584332143801578974300433758405502371844536597688007203221502821950028633747206818441901693562437809898298802818787441433736324135612935509316098642268096253999958316661455854933787073893290238665502223508836553720154212346561398055768240357803242390104837542111310205949847220360546690500730274728843011288377285376829077350009371578307917774991860592051508443942322851699122079230762594232090847967828168974849930886961395109784531916296544284520959115452934512945858810944752008622000350827871234235854104004421785338666613798543963288443983492107099135461450612163850026429436299828475447120846330266461673515131545110768638606100080152724498350567837266798202983848739351069881950260772860245968057945057241593001633467233460198079021935837549773342647846120538896387272758444227508088143003648714676134855048892010758303678481913730550947102611926304457533804174938042834490115049304328830755868535136082824020027518123521258647242313413908103913902771107328513851398564749897711929394941987569542356550819506871434281078156365328463661402039685094398)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3441027209423043584,401546503825679172366294289367653148884028724235135324382673648648,49016784605639831397073202145970389521207185927903857774574601,13738544073474069125600190647202798552849464331,281706577618392367849552908,2535598631332954802822607354898,16877005108871725987103547402501139,35274372424055123098645,233954431920667086386005194560116407318,3723878399419406515654096600087,2297877871589615669211180842008,48701656424907702418458,28558900509164714133691718383451163,3367337155829680722555200912413,766323777662349509022188151624091960906973532580756660,127329563001749402822574862930482340906321168661959234522078574206034637676046848173948209,295008155312592510478204210,1143478891396376797341141047287441841197302122817797430,28558900489821163078004112544546104,28558900489821163078019504096722233,3723878398829110705291095981370,2535530924107241687664913038652,1393921536620208460191361370432333686390078,1257898213499792208667982183743,295012730825764712262679873,253228318989209752806616308317693295943,229723652836768020453735752,227304325025605711818472777,267203747914057069894876491,9087321781888836123760673639513422,285334240286808576361905487,215211524946524076824608081,309521022045592425207643474,2831105750198930912874944415949361673413853655583014085278757851412054510953184595,20771663611646398244932978344475988,2149291208982562845188321852758,696978714916476474264982386881187235282265,15254972987513483053308414391003070317294009691,3496068412215102958068530691421,696982703330590957036026642619962600996191,3525789856442185996880531570017,113022582114,297427631382437072156179812,85080409446566175342656931329540636005,696978713942881193163225410263440180165991,2476175091301586310109243391336,3733781915305984538622388878698,1290435816017202520108163290028941621214574,2060145019929479540642561932655,2535598632218290407782499499387,3397062224620361103849827089788,1143478891931747131265361611793079270862201455909027200,20771049518417275970855514650983833,6277832146049047475960273600830509432421586073260586188236,16794954336671349296770753923661269,99064266199,2139382852078188288337718558170,28272842513647440756866619032099319179493228676086845079049655274605133311]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 5686897725293109166816825202159236744120537901991034966205327714482009189590156455594789975966795912261661516402019900440253177763185636518134151379105154736149227732988632468080013857718934927552305162314923829088091747432190309314153754987474614871496994450161083821160814049903005863618037122870998110687866545718352931408878386636589676078342926615833334241718657351672051589639042285369965799477896347998859926544139268525972525929980911198923926692893755464184814557050674245502089189890079864344328529361877033324405984997672761110112869959958329664296121657482826345467164662342714494690654951317180002846806350590540908091773795656951885204206563107247006744758808428462025712003771171369705704846436697373789746989896232599395785083756925863092158510931399039166163417183103724531359354944107861349924922765086955338294113182786477844752065611080510830571999225912309816150376482279419873549025479117778179684820535108256353215058451648368637112575063853043212546651236656373709448321299483211600781842415684149816222278894013216132666956431522669170451101922890868973219639128119258579154593403271416195653228506080308988455516622447639376889268895459574683179859437851610563734452697957847695138131794638825887653674076385581836396501960681334554133875253480805517294247537981640757920113348545370098492791255943647733582775397727508125211981173276953142027834240941491600757255071902403084716740936833635721544619827341658364745347347034404494445682515691821183445481170164578086610326140714090218579954209424032145517250453207840908757424516287775238359466604009227879499991956459922078548507324006866268439772109295922318704021737351815017960595823020305318145948076681674638197828418159695511668917422268538443537757828062491060257582320514150760507119556728213677546357376792802949314636355082495348354117585970644625241249715534155419001118719912852600757712806062280312866803655785045675462648695052185106449248033226780760402502123104796310764533032193969747918545530957443604271172566415761828018785535836181126813826102288519056398397269619161067405299387276789256424003888185517632785037690326688957004750454543686749234736864252554819789207086073924905511465603548872197474776447670677067772971371995269893413827469375118935546167902451513071410887077039488350713860724708980659939045918422716123826890126611003096635288788809969099443287089963424858828490961478206989595692131990888997011465225310901012643606274838550190321229428877309904503616838930584950243142149036384929600963090770398015191598938441918781151429396851940964656804878768077266563640233407773195451946738656913250417501527359308543283508261067188192763645179203908105017570311202963996127446396423962789725822546020671689883311863840755858189919116424214830676963032899332357736038830330240784968431811555590970197406567773262780616189425208071829166749699285636951734731080606714881242542171725736532830650348796881383506950469267716591031381487143228657923408602870651996597308336438687068684379677350398406136290985537741614707643901)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [128988983101175890225966123977040585225737629646396,696982703249649489134464017534816590249536,5709682305021128614989529231645237304041127490,20771049518426721730670562995224273,2535603467922793871793639014183,6277850114117960733676976444306396600495555366996237369131,2476175088940403068671198904194,730397141870913142055094562293576771434401116531212174,19482031767178800021398,227297536119247087384543128,220748990845122360197051167600959297678709231098777882065648822921165071859661,2178953399609350146557695770574,227972905979278063681746255237916409821,383170293335498164294934427589270824533823187444219878,1808375733003323254574244616906442567718477289418454957944478038176309567685804021,24407109620043126159428131091026718401786610307766211849246829479832633338,170089289317063276116735962416149174171787546940804133348530739191994492108799]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 23177833915940914641072923578663387096443926774988912224922424865593917574589216249572113654168416977700760525785565652452408601145978075051926455819644959937653931654453001701674579239083277648695586275633990733293195507793264974205948191235767247541732964942177213591829948668503153342803821957925704322369684053219210845840009021669923307462775929239170250935937890903259817711312334535870415691508890252436471671946699881498034393139564886750670358762357536609171363712605022629198701090753667195796464961729041349076629063673306479872583136894395575784156782607867805203950807854952075740424620312174560371830178988340949366065015420827193904183287917511174590512424122258399620033399156858664385258923128798601940260630474027105831451112403234728901261060143223151518745989552861623966348820541530767535569399380269445253322965820233058268616095036369207872940232366931200220067859642861709448811223061125847721067961569535171277578332130193097505780963311363090205286107761666880224688472959593070665893855920752312456050080168347980978265999506416002818242765690720813701783093506376193795966831235252927456183113798242624383919062840520531972922700799916526578115286677214050433593331569630444125378446328759548870324534322598106493504936243337364334934244993683912088094348052677666796455199023949690276937736631209761245186156849515917268889553392618456171838035111895139326729764541817869159951396585462283388776113999763801419889940792321027059976622100743299575670369041700674067945129283653541341669707582938691917100133221762200162467916515756849010574722072581301393907850907639156782064671808607957641870254943094041158248677290594171884109178102358761391875313911892179402781663126369674876933776386012891325216179775660453008447158933779780984594125920867055139737869243606704168376290225764578364726606577954327215929626585331807160504658768801666045867098328710768203051824995331610920467674538285791536266387629942209638649637530171885007233636170683809905532012984831494343654537377070252798460987370207916188838133369350462320741163403832277231247581663340807307485011731041114184669130787320347431411854728922889211670275673183778079523440084227583860982699961470948898143807769146928874743030263531787448700353516046556212827058350768639403573997398366620804002165403825132559656193096162927603527341287836033037066702974670404415228868830144983269616938987817534473756892446612705147819902123335088790530394270014338019875429547502893857289664284978504528552037754415131665882359464150495501113825473497637415386016655971912819175110319246585473800257827714259974477456935969724952070660116615336232084384537902977983496806116247589185506968933002206579760868242154123411215270638933854518643145833708186150526094826958016623209795072069626942870959295641797949544943455264535787513117473759657259857458543876897507151828383167134065287452)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [9220139762641167230751527872700396406821574492057114525722,1624356273226471383263620120604,1465890275757773586184419426338,401540075190623056937917348202555797385430816731873704890175996066,19797929626842934818383679943000228,76735437699209284546553158737558653405975964041394,137392037848875990591483040489621365951628989710519,49016122465798895322460959339695678315939643407921179625930940,401540075190629049095522543606142872275422711645429386591416238354,401540075190703877979086167999491318604643027294494832081970020777,3289416295962368845876560707114190400659753322340637452015416100667818,8656241268170730002842992905748379470870127874240307806642,28558900489821163023960917016101299,2188925842863928054217504735669,851169719449883117665372157733392738042866953541081677773656994481198311440745115302348603534827728290247,401540075190623062419172909059000598097211939529569182722090484175,1862077030608663110708699840977,295009779274655323624325586,7871627506722694863770722524038246201274212065740665176540,994167064391117278760819072362595579538795586286932093681237347986635460756634720643814932970,2535596210235733445120742408683,2416720111817976411130339541484,2436561007092903023125591245293,16949894935542932116066131612558935623702692337,103902553643784558440530395456891609358278181721073618777328887405470019532754536885540636052705919485,163514841252700665229928215172935631359]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 910023656885588856685615404407383809737308147617533433371823109869468001879140916498914481231094082396928693136883310828745023866110796495404357595838667301886605963748438114853142284684391255427056566559862404878249532479645262812290845403758749239050941554002765142983755392065485806752270017434284106479325511461497236742072990914421737539799104023984196437982476209660813286015132230196888912565511137614052539488643684831074191121432850740819314915740804914149535099349683662450407666719496497826950276520044069689041727659839783070280655204663591100433970439250196359188894264918233214524240583088780293742076742045668455823979097555826027073351948517273736632085839392784995192486191732963064165597508342453017741619038990488751132687848605293161071933384065607925265396070046864704172303579983315727487510161357635448874886283714420328619622285231000947282186914959975409387331748135780663920054225085810286340897562098578657130175248016080689916384078977364719820860153851210844067986442570629811154915335851509942882313553096452205943199242429749677785162808320441600963234029942807614010101535301219067663608256172383706111071458995478206993215826413754943474341707477834213144751014797359553618893096729962544318086502320514802044182062075237783444870702692518167043677200740280861156280461175768078367864384661251239705869872998484116873526794079180480263841928479962181713237785061433273332105632773721029688794588168685547274962386454760834421673992474888412800435831205668578101296627573193601737977821708703434120825223797089946569268284500638622428729947255284174373826426656022998015526767281691612680131567794486499924210038475920314768592589813872160505177241865528421430187227500510401396524041942077424431602251771415857373709012083025612217871640162662358952442870406998124932242676610413616505790971977493682500224241936456094808631786805700205315326051388883172684997473963061940530043393114179578659432881671317656078962895426112851973489108960552562487393970371983285922907294858162222022074400372053386017748632168335115870160893836533906899261440344237668174637187854235702632214227427534251622807378907394341922479897123939729746066826046579275977724097723477633560584730333550360120632733916709580577115893019047581274136324841432914407655998169273040517978670135762851670101504027785847875976248096558658036129665842005705232589551998611768261063320007208356451315354178612708259371758763529524985078953856158991762279662976668148657180958107439002127982213342043275900090638413422515370509242442815858256037533494187102225551886056342067809853679640114661584731190693209286334813947974409236247597933554125854542212936808713561212264405024431759612097982241010218960306681013441943995103672524944814561481882850307926001410457227035170140056809948646531941089698448000639784183656283521564913953049333775099967064995183842141422520349)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1862074615857860480610784920221,3289416295962442420637068045871822901232011333192486970887965748904665,30992789678531565444011534742176474,233954512812617386377197049921122845404,28558900489821458297999880411398877,295005055863324144141746912,49016122459792853630084193363232703462361952603345194825433828,33913100087572523981766689873871590,85080733846266708632088552369308713711,1862084287411306759111644627697,3486233806575802344279947100914,28558900489821458297999871284396787,26946898296524126755967503980456188544563405429938681961721300409422856970,146231631844632594842157974543047115531,294996200885613648472326925,227316080436576925349198844478668718862,227316080436576925349198844478668718863,288959394504172196780884752,2367161405736433252528250471185,30506011840789780536712614140756755,2070073923553399467178153264058,4197832094177280956,309521907597321788165473214,19067287427511581561931397459755977,134469569977220532463045815274796621343597138559951,49016122459802719569159032671651932779693859989391480069866450,27586226269962689858565979925824470,49016122459804546446205696300299687385734755343166049985545177,236621487644028318372981568469512668125,100625416161407574996721681233298334840150998518506812333991236456673742100082178186286070100549747711]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2001402734890252132683960506635704276751200271563972702327524582765884589713775779643267715051579184732058541269554772778921656773071945079031934962086624261397662561282387862390094189397126168594808620530404845567751732124596219320699811170077177297151206541448647938248757500015323102172248441758576112223903565014077111858958288803162364823184286650538179055508741484552257287989427643946355222459765431947991005995670215302677459897529725413641952310550861772468615059447803634995337373093687324167685581782150514423182864797099070958866915081199920199047042630176803763361973584245611719165601902071385298084287698441956420939929587255568317101861702142936493723557983917267816388008305051271055484061360502319979555288131147093716784393159846949824209787438564953896544560279741149253282061259716211255816257439316846726842792576594251594203123755894862010151107334374721510525540005516066055683657753659625792208984392726043577551166497934639129522130915190267958755322265395744706657043344938783270608130560901445122493368753962174412758445549595222768311104217554672697433703531084493482860848678143817097663575312332640706521687380945637918241429052712687665335095087632630021067137264791532246332178580095295662843894872521431690693496997846759684219744301244231719609575841621141385375962992569689937246122487942417153412533597747571716108957836211965893526853261230066350855156799382998352503523203622815671364676263589977474445515652251873425905539994696065044350132488108549968689980426064003362916442348537735885181681357230473513158510762726155669443100889377726332408642495642783606401758146967203525241599806269062218545391290951169146670999358133019308675304590747937335413248771615458587839704065752257235295826116322699372956286796211881275987934279732344346281117514303834561513677274077982398316024468223118299193788556112252607305254338936264091002682916362167809988449735740441841547720755683797654373457700211863786705589187181163947882981300197376598529806263077368799987636552567360535557939654855254160949997730985460703573781584898220306242133764459205079280787510686253372438908856637805935574666535830295468396988514971838265554619378801308123429420875764983830193504867229394054040159531321209991579722260234743612654784362851420344763736376376520875668485778384611349793963690874431244257919385984293990090134206714300191176795353994273498046815350952497275464613303609429991703367458606842136264823674736535839634908458424707770540314309152449790267737112173821379470670450582064735815575857131586268012136872559671509442288585231555699557052018977139636018653196847497465475664871052281938545343205854861752343903818886970301218801604223737970207595886959348124940445063833096469182971337880864100590579426601665238135572877022535978874952169915458468062198472491408624535469786731169100173219361524338484106392223666468577513365711436808335716811725)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [49017299524133159861106169307437240267034039773850573313197234,93546988576526328443930173528787967101520793355463,766339125169064959153240138221434305351941597986342088,85080896432399607344208680686349731092,20771663609223527397759881367962932,20771663597138697861373962836723010,3644784427818549212905823814986,30830530401702795198805484865242446,1862147413749195516107245573081217633109335,11151712076953426178616785884384918095436236123,28558900489821458225924685060162908,11419310161540560920952526444180803385414960478,2535598632220308038011507197332,696978715322273232442685178436080498787734,27747594198527414205361766840190359,144231542195280535724769383407445132705,680631866995914133150873128832839021381044,691536856232048346562072438830242864874935,30830520495764186554722439661012409,36454765969963087644091,28964152526570973050110250131801532,29074789135630457390527,29074608980639240209856,3549146580727154113,2178967913803419855137935214018,866419994674627,288968249103578110230054346,309521317301526822622414283,9679155044045136116434819746128889754409289179,298631539093010370434975198,284130922385447976535475681,20771623995141681014752196869375458,81484336727851632778955808289993254564726821406182,5983413386205182366006750070030033370428050884485999805927,10142403245063541571758180453598697,5709671416650001142851156340091677618066998763,1897360154933021260713172886964916893305066836013570625543776952648638263575332338,28558900518836120690575755157489139,295009779274655323622753780,19482031696802539783669,3289416295962368768047943426996672503343159104446803115096747920213495,19797771156011976901864865741194746,1053679845579794683667122497656953510323555439511127550,162183341310022308305742346750360339967]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 9515483285576778947567542289530660836782078716159925209380012735555085705943962265279132374391214671669496170402692265948591519171280557978900215668026377352302633941048543959991932132671858450481051512604422099430375262861325774630986782132710595057786973111242618533008833507608287360711090964678183780824014878596622154880721039420986313824508597515445595399789005062287104976949758649401260211206938234903108037546017820079640719782269592683522874547759137424036229330107995655612789306935425666721158623482651163440559644770310216101232438165984800887209089574697968905311113977073237331552757924129630963275519005969737713468048541641704431557234772719064960854775439470528601336308368798536474194624522457993788140574196885370349069119175169677911280404961872498850085051443768606295509565052213125475717312562816440191884946553868323099311501062508913966527857209626631136229621353914348150116704988989404643458290369905082545294461132083547801532382657664635395129281191435281078369601400677685044230981312591297767826721137612994241251224825140194692380461964218082122537432495102656194235042482842359104947482190596524861550943828231649561482682824738855602355257059088369313588041045921489538154353829948720658991189039959045188622893936885045157919075683258227490184081724029713468385851029312113669089757527252783619133533573589164928661073595063680166658339170435880027277368988444793663788989924640378817015494202236114083641367052097935445068607605614933112418732942678428309128127781032394100415461672421412381544034788253522937367735467623280828641547530695979230558315421763512701293374250500678033311898713553958440435444296768125492222924198780503965379402625247539631567853257447600008484986049870401391186189102147951832106233943243613124925015718387728573209142536424735591974070213090904505668010552690572765536558265237443513781188945662937317573918124825826880266161742309614639766960714728419719268555365285371203822775128036171617013762557896494110431895996427586601843389282519354599823284953877796756349233205736731217156129679172263661926970651011464048475250078860974958117541312135524181035005250319719220914994710489257924015809793400481393434563111631534732141901492430767929921965648793495014796008908388165323073673660722313050587929833339033076570753950529519844519289855283399966265157687298948079285671770435844916234819038096671127604641439261085052081426505126071691283943478283052638516863736054604301453359143444585872343177421244394036876463379838349337417245422237280717544531384752904002065853134173674757514600829613269774931497699796158275966189814078892160416388243666604088269850706307130565655975264234870775333063515774489472552873854410230297748678638380844667895376191509487480411432323196765252290271227616266506320877214931003761137687082447064188107613897041806277767805627970094991938184464888718922772421946381733086021199667282900052237771856861800231354354911322135550680199592232922018402338606045422160316)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [5709671412660775662653551809643870231494182483,401540075190623056937917348202555878515069231338555387484773172891,1285044473919315515213890987942162798757536,1257898213499503969488221259426,2535569614457565370476894111398,455783925712684010339976905,26946898296523524742679189435411711070198893348650344132257511774682761151,1822426673017779276650079864768,3289416295962246168408694222130855838025946035417066432964338598954945,1938453072505124126963317885601132298520514,1938453072505124126963317885601134714439619,124961793134527297363079825343017142221,401540075190700885555197498396200401491981570830747386490103416782,128620351565224247426435013974678571377552265856997,113749754920734522358910009714807774785855808599362812636999802325355612962512952199903529406092691455]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 69392184209752769886664758004108050801603897927621089952777091424568702630525685253414074493027725958575400031917955261810659614438619669645046908281866499025973264171023018354867066079771002632125625796464676121031585441145939562335657991409369751803534309900442178257140163220713662552418267816981517776644728413381413225524008220424204946503405332409742846229785230416726549025231421352014277583030677512460212117804881248203878324511060776275892792421918019190988425536305788568698975607500490979768593456767899679230161479688969065408138920327251035821359530740865335044848141404635851370510073834706239962577276463471033131376869248282058104116610747824247804365911181704677777890502183880673838692134468765122576132465062578357483310143682720724063126571641775471651273881521096674533123072757926319058382664982255324483185771890609839274854322287905960364509248178524936247956590618937680714210542940676430471398702973715605816193495179619670119257917947004888425076151398239583304098231246526034378243984258737922088432770480460507043702437806322951525281112032412078614510167765702534499583585602281664227577012284852665080843045038336771710563998311903917984681498787216505285259694452734809743348202474324647670878829591564953265295745722191110637510698839731917805016986846750166678323719142241036874692895176965505389678510353254407254753175221226198021936823321336599748252260816545997857873435312097471727544176747001219328357433613722589852928837555802289286600602264010288887281590937847378583023908518850044116303956192415349152523251090994513785408664559928492273489838048778961567016636803148425233069999170545564243235927302640558783146341003260690525714286048628786575022914394754796348106930551280598519972642794802734481320413653930314430281834053855282079971880330321443373161952459560225271651617840099554151211909632827135520812052070727713086553395966740068388316830636795654205197154530454874862520098531660933136537205175279471881412548759198184278248745034229194981573168710405833377540399524986145475120603669500407792492744162749668082279628465202761525017729404926674308871789428070556227554053233455756557554652818071241029446461727066217265575496605772336286046311320799945002842772268060262496433259771953001954994720724818457813641801764904834656643575355866079900949915403705629517252884103470320687496445781252673490880396070839005523815778445995455432853285061342628365738307262437563324589403382310552155412631347308945338666634914613287756705599530866567258449976203009085224182504595761969964221664445780829508715229499152584684156432369263492337833958639696045997229887720422797977813674836045350574990773654565601455236698444066509119534174828527622807883878537198072543274363760599930765771199164914531432542209202091750725030402378495542143875828201107669442507112211663858699023434448987214715845312931903266632122066207269499978930547908737)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [231611347037722317846173075288046443605723965340094414567804269634751656249352,277816521605200270749173371189756315657,3367337155829680722554127009807,76536456990692095500903348475047524017615947499723441184589859,25256504008144043710508220557691351701345401585888077497887516432387782483645319759908,2307751163739633055309863340129,30830520495764186554687263879350370,1125515571158895241775472007853717851879694443429513333,401540075190715850600499215426628267796719323669417140535985064055,2535523668783166131400230127736,2535530923518963604298142337177,20771396181534340854935354393774236,20771326824241697713866615808117040,3289416295962442420637433421281154962347564366779908679787954162518469,1808375733003228894757092964719420280001668845747250287532296017990196457000552911,147559723985865621717398738982632704467,23041728506159402168703226862946772,8144334739579388796850092393440780111964769796005200739912939121708321628104630465743160713824760,3171997657379410350694466252349556057376117539371711941343795328962327550783277567]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 14805997427891684524115494761437103707444736736267802835237199651449151885171316833178414585050129266511611920470921102025908317430171902806168266133919520740520473948928247983412222344341786114114739439649100519827136535243014083986234118168467280311399241766034064214138635298386544494258787356100936489084724292362999355606056856720976131018962166257697891043668058934334646486259980336719619877995236213185865725797899267463638377389074840007996739941346790319397470027205186041419152760917724689104236314556676145408241766268163042730251576460401925417825324814509054704415015330554234659666502800012874126211679292213478200929549858951321137665613141795410366135065847175163881535157129279985632755653885919568721662247820683813050967887901829001257316689132281514304607067296100377560162037602945747705058927733968773590346924941100329932498766769562617010340072922095926440087567528329810255976800837002996650276231415376146364530959557842074258442916500367908684008514099579945580002325945393391410531229012183285797527926498763962532701709663216088893932593433998875770299251656354095632285239706296216273825252749351063164759912728492793087663550733485047271756888386666049126993843104923175685412585335660742972539546961940556231507395235207971021726511148787623880105665988533678255806455647388994502913776654973459359694623871311175150331712022002404839200334737672711890366843448295772439159782305730605100058418556628559012586703407882704857179990652179988605261505184938016966561348718834449767139275215209789196123122996637415470579105607729784159494577512080453490217367913297043306134378415677856051900777088109768271214282197931550675043459987684224995094666310155069026028911526968165939018405140548850048428654517515204488583268458919108418340548231450490104500853419416819935126585587639767244923394902113049426508217337964875624944842695907449709484769108789565964394807590546137527304778268509123667154126128962853617655947429373697845353481250730715843577996550536628104748206475472505322710034252861253070668439124634911203366456240896314013813896547887756480248097435811488621365431125906077908260502037447097718362428460278911632485260864221906422513376353347556408921824126997557973601718716288093377321842051470225167616720298849299166684113093346548831416520179542174682669750594777934745553540050900801251663445014311173083877076719672515701357368874596316968532343379921231133277988026437151715403591916896304071738026730187548887539892162841951538554628246434343356218416339227336177054630615518239693754545302439139922571637069930643135510937364000764043949239677879448040101763003041224338766901746367034296021851352267075209285638960704697339722381342253742293304170051542439305279023203437378263047644318601305612579270762810137988795604282691101917711916341753923079345042379130278978023650194936392170776989594278998149226097991765229831476)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [696981374021416008849682349984063517510212,23041778062447780691442246074550853,1267796893830737765706001861209,3289470604844521098246704005415949707945714202405208156639156240534136,265995558306801545015478914,2416724952245134518003498764931,19797810808779007889715178863643270,696981374021534855929305049270319038745374,2139382853850444910457579391813,2139398573428091102713608948606,2139382853850444941256790133640,3289416295962344328941062206146145178974467567175889814589885441526701,85080734133473633892297085828121545650,19797771156017880778713777266510771,3289416295962344328940330741676410785181750118539476979737947826965442,1053669613641259913170790741251963410240296709375413190,3289416295962344328940330741627406136255420199980405561983648246418380,43391839340823984407274911095661955212621603707929758970694611,19797771112493156206982034696719316,2416720115655295451241153579989,26946898296523524742679193090057943101072146194396899152105445929263451122,84774711276507995164619505827671290180134513896537366143847423]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1414144958525338877514225039326758399383261652964825117802991977831870452109944410498177085241760632100978743811423340328528026376341023406048994346781533394086152169159189137802923184387452953024787232814572975028490975339737478904594870008196284476130618656648367300879026293988934171472150015532688000837074507617398399017293607611674136215074193532824044419290601737558206026092017241878397838307092240199753170422507754407117327353171877182894462658558973906221149841736849862846600646209831704074054325306756491500419374071046040564187047476013670976193068672673403676092724473838155989802791202020424919198085546875749056291789774769336072676949990813620171632993065215413843542487810468600426939078341999159708347964121344942438894898051137235930129708706187547844991471018669808590220795205425308058552711088330131345987651902986693258970191811643995025253167210549383985577668922075538681474919661761808206486814660405610104434291276937828227959936352241795852875105465579022768744580715462619452300224117349065018774915202365040184694308227678380835474216500162961837169724922027589890172521469068159052254642431401030008642830088525379149841715966563542699707749142213218576725494949783095276596937926649913174769543058654680518172358417874899569095153190440895982792909883761166764262051965588307178293200190778379402435676376399179636444864744434608472399351877489193506858465721356029328907389158712239531691458539760210909292953140859301461423791191752937894815466637073061828801110555201993568502931801634728348322827490489546990685593482339596174025937450603930681779609868937142079948826177736172940192898316458543771516359807030371567444855946668516583923938159022893292857750287858433702634297351260431037701379878463072619647920414783766261469211476914365803092631469123672661811836808466175786279051057536772538804947188500577892403451082552341055240377751489393678647289510761701614644539356189303762461613849521947400211366320865091311664975131889093471095594268071282276360988379410104156520639443438487499764372772486882673290932863461719977999312325882788240884617600138422687373328821094284438632049589859343240615209875030871393106652103271142041874369595051316555250108955316579250561302494410990944226380150515451294621584339434719099472800027656193442237991300316082974108413771308210384864511585261876163529833649477049034168714256480734595374016062038700854135084493185486418397118584776930783555634102017411919029457280248128685220597493763854146285252816690255018729827628827326730033009820496413970763210507628537396610026638745195607334829744708016649541387334448342897343111185737985746846177798431004275880088825349681489452031979013677152448342819284113955530439316608862620145464611507434636120220655560295040313062308972386420917850155628860925404191717054133595186492637593719096484271936234513049364)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3289416295962344328940330741627406136255430108337898935072252986805283,3289416295962344248124770828368465645534922677250134009422893107268652,20771604159091554027344122962267184,162183665472077041745184450730691185715,309521021180690184077528168,5174360963117194696409209141979780315047677053,1393958758249474044825322227793451899702436,277818063226809448945831058095985020084,3289416295962344254111446910285176724226766673264208328688506786434262,2535598632220019807642335726880,295012141034357510748785954,19797771156016109386910329211211045,2416720111817868307136358927654,3289416295962344248121482449684471113968964386376522372628667259047257,3763491271455481050865130687869,3763488851832612105955277458847,3289470604844521098236838155663892521987903713362740508248674207419853,3289416295962344248119289974221022774285427443770265221615568300428769,84416119897899106855437551504955592170,3289416295962344248122943951321802016887168071209238655648323191590395,83968496321712573058095120796284192713262881981887811943026175]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1244628286514571384173209883985920721492932226837816965464139996353305595074791693540603020015612954141003171715633636154337580642565676042396382971622045823789329366684995827538987361098521062116274981211751705194057200114078355022890497447011475602394475323175820313931244623762403568772252059588760974806303427727303933322779566699064263017396050175923311086636149452469194131249603546073900080321470137589088046074974700901406157833672768880060204468804117342060424106486973909206073742484084548423802372175845262668838594042976946428593658619654710306609404406947119931625257593898707833415560661185456727203723188989492640451645102502497240944138923877666307569579494268558124606988016716888544901938069150683678293472223472521611990134171706094383077052943547902460935640910692015450627192424470848886850551392730357976685199950975761984804739953719923567980691377490423228979177818026913930226579055061202591861541268132804878205143945844285427282175365782040503999597893800860095037808047625319341139491109192725126718922080079603890320909155393158980516346434159324981853892619006544013679984552291954465665469274518539361236693204010944266234155836900932197831280743961231030562856676310985929131091322842715385238014305663437951658071065911100986127853591271895124179614433347957887322688270410639983464330233709749699066079536465547739972260666621121338090890947820559601402268939742734800032903737062670507387421134358732200673327732968199364867982891942530079129611014159112274480586519551843147962890181022782865692874620737325182354637971562839582116287542791825109010907316761415215516313752782114052987752766728800893762520042448998207280202583863764206743249528047550948707899077758408401703534620481286341137605459347145516196154880734835875123225522469856545315242420373368882868098274424617370650853968144796895396842643455461579853185042298925610572723966175090325833269670404893384111959226030287601434337529515100192106059353682090899556266597071120248430342127819622817522749586557088176032273439557590673389032588330182479280931986203740968323220169409002610643865928491927422690152447126408240735014255087988016373352819620250050280790853778010856584145571320371210396057653727670355445709337540797328896408154684017957460065294538672294440207914430292373376546956440170190040419267779269968363772850584683293594962329946936402179862584727862473476079864905608431319112898100251541120499284068875236289112687601786596438429069199811728958614327721053288851803991227431933539385953000088227525811099540146914782324651235100199887545858431332439927497052392323229479466478820028436846107734167283238543594232576073027025329377508227592157231227458016157276780966346835662478661018494619857665390252054102675007409422838841033276883083669544827247746148087567833401137716915642835936803028867492297937749774222369746442521020)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [401540075190715850600499215426628267806627681162772210344169459216,34977260815278487686674,3289475541358193064848119973825129370520565198973285033243614101261893,294996496537965968166375006,1181545458359034043003303061285795555626640,26946979235608721274239484508490466507369820122466696029140524927281155762,2535603466890064579184571403958,3451274720702576595007546547110034236982601763473829273421598299410129,5174322840856977451371709639765039052998987476,8544942308757281499544197962531959067697390507553970989891038439414837685523938494418133029375725,696962762476675873783705716455694924304113,85080409585220295445897991634620665589,84415795537805400529972387965500182269,17850382491963022265834579205574430,188763438184444053616819042146467860326,93546988554708377686930306343315935874433273352075,1862084285050087471287615639456,134463860316742770581812067042291390309974126251945,3289470604844521086264216742649135816063317563750950011227274815361011,500954136062493837708127184733071045349365,85080409535697858171204295729114796023,85080409535697858466352200908467621881,287123064924724095604334960205500665851,236621812202202103276306461526291304447]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 4719663726017694955007754165033850218351188580784612008614086484192162744836986377182518439485595068235301381530471647431521929128434915451760034302960190982545558172923583817121592929865272662998272481294477060392973937481569814006203263221345994289574769441821199524182495446813685564584964247539997715084807270534105892695841463338937489162812262701288688045819071794429612692638024890045145445725771794326363525026172473288249907356476740627587507637508137306786519423397227574605312272980454235941248773453244938628991190067601550626251106008275639692870230402512103701394861352464424986451281970910588294496233334622729457193147098680084954724137947280599465313146013922287252006836878659771943208845974276140003647765140090363403345203799757104451613796729094024410213957709224778562233531295393423742541229792190767940847110377072444263278670914007683308727182678243657709241839022344055908518062099980790540435614301734736465231587443800972534266676581570512173472677865249887668297921549170311607598696423922208485300605117350533184367859167975228880056553684939917179822059337223609247740531901317290083873467910440353005608936813576519740722849554525906041577092643403765155072234759943847921165613251028279847275845987384603778380610938865061210269805224294719249860485870714133431344425736474641828938815985049927288461123371427812220688847164442865761866814107694217531221500620166590192467516766942806121495583715058533183667268160253592320003048099335891560559927840906702871824301577417951393856057510575017984139063719191004633824717881328368085411876434541469035267944669744710713289113588515739261689455680009916426997369574524900760181609220876804065943335516998012200840341372801018144988157045012751726058504974012081314913893518213770099285934627064320814516606673380390094942460011570539066595528443077178595938688044096017711006199103337005905870483133164879655831301068148332082019193333975098448451602025816058100823035359560124673211264827405447224396415869878185115930190049600779987450087892163974968690674742591698158351310176309883813167906453508768260196491816936135923994654795895282177144542749487486667479429362280131632951117872169858624199987193846226472362984764744725886191773095186415063854768123691588506973602371527615026065280450751623398923134950556920207395161370414252233700116476786667320207976543763706975679886422416099638248279991184648245704802702811883189088523047787756700088332500163328076265145813711884831214889617673407293009482560661568556485093149240598425533573546572395379918461597639127244210045074691458095232117998623060171254014722985566578503722006772430690855266782828173770662716283171229220691374644301375205088483088405271758977360963367210638239068285393517214119599673514235483719867944244005750742476905262127080742366387661637048521200731180069777044727885612747965712677392940825470407614554890981692045534872125316923588)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [28884498559839123862979032716595200,1198462580962195445604309553154,1862084279737208899713297305634,658865095573719212306296994030896693792806,170161468306633891232992272972762730535,220752525024567159079288994730997442634673261013074764474538690672687317143601,5397411977226668329855939218527640992669945911,2139382853850444941243904970946,2030448966096610019133438316740,3289416295962368848868984595849139869807864513284836834898207924441290,22798686255236406621918637526405323,20771534851374907582130056791609550,696978715322243508581787191930305257689325,15254885853956009137859212679921256947897880838,162183341567575496416736700034403946817,309521022099644417903317370,3289416295962246168404674155888003835662156344297678383884208282161662,309512757039433114537480703]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 41784614351614045748950959914276869447965824348160320463956356123930555042321354918347636052767582116020711958003743421532855763327217622750389648109057621749306488367172178455959640119953243383256209052064662334294902136814033560694420963928690815600775698742083814628197942466153594820433229001709249179362398122829100286752994489637118573363125017720456675033230719206702836518617106536319676123142674984791323637610477270162906277177201350757634881043683337376516700647486078711092228631537645934223423534430446986394197707731628272259998886980224458880075162904067161266285095761454269329568617235748324839214132765645896113177609944399901261240591287973068693245609771694048226875943084183483890909822548610549923788381212060552300578293182149557418806047676432292721103928120191441293875089476737008292496384655911042068729524153760687175483488487096195322421759676845267386930763861516269811444391871798125795944821406645653404023926543942945381596624532388409518701188329468920059091443260789239927334334611989283444743601309085146788745137732079247205987648292124430274974399881175803888800031540800083891137508469398100487941370848996934110195914687976607704603259225945512506783999090311447689557885918877288708426241959302450664565674577836466496694364638970404698862671154113088897099964798613340089872491790640672581075535978404725132044804775863584268893119469627138695420595690094311523985852870144935519917830654775007125479802660707903818087959387799682714229565946643258334520295133507904501301549498583198026256904045417450740696138908888990568582946234653935402572239781720501444937858598238383733138903936621462995429289261014149308391968953335300733550548850038272840883064672767652044966555299645526725064881346016900495867533882847784306687368659783439746780581686971706705950922751417915621484434144593718938189626244848440524190029126154767539223449018718206980423721577763273863614384543932911528611095236555196968903684159403193387266923444074158215969430421275149329112410860218304730043668356934531869876391037342719349189081678287004072547033854364207036793105654139020419057093968590682422724352040767183286559236148157131136711628671011611521783630200898409930833668807356674599594588977551069867602030688596830497197639218607482954967349461042140670952237541761635543033143945258829297298408593246638945121175384348007207091378107016602984452234717943176620551191871768390836315003730640975800920251876451838553984005219809638015791414358254121707380536525891048898953008553058380364282936403692073217375952337651294539567564557929419950938392728682615407427808358793229365290272344064481182484051543517368810147567888246718749955439058695417049279840525578807816330126413132071814276041671322482747571869161852607304522855981171135273954052502301660424432223066447841488965901121762135196500349442696261340809271926586277585764836)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [401546503825679171635454213272239553309810860954576539426471694873,401540075190703877979086200669922343220478069372275188944777401009,33503214829785167581920,143572607906006375960495949702813733602,401540075190623059130794257734900056754756107995712745359049642775,28883300220580402643788181124829980,401540075190623056937917348202555959684333816903287271524757820191,28558890605644399886687116330324769,401546704692934693047262643285726129111301442809873171788874273725,3289416295961731249902943217231595431061033840411982487539154591831017,3289416298373315326749456622757022558142846489274246503445257173226482,15543181799905021086340109742175491722179396488817130095307137110736644068842208908281,2139382852078188367502555763706,6277832150434979962316761695515816158621873610026197341183]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 91618131505747569248372063882893015366356380334619475987038346825084712607185289719683713907847472367115358254790589769930107631156312203067210018141077803866686359037919553605066418425726868005670570350806345659853586957082706063924607566086716321902520790872642491447379186449303441368703533080479231029876918617730131408660664224214995612364410934931296133004796976624354262221281666068945531648119301151006159207860375974555550127889412527446648794571803951623909342586995373308572116663193867649636198063167866491427655659136964956272153150085431913942710403780106442730775643611481224667529796551703290852837126126139674936770486991288271181747665762163224542697312977670448573418343139463495870834792703373128706783036847263213855854766295187623426226003549819846315495755329859436032819263361602769047935110562532233103893398092764651099098948236228482213225174268800562001576790586890523466659312032980527688936395995537116752375176106244250906083957968140672009389472472827073646534976913898655254301283685561123730714062197994470562962731658492256078618926502981818165446062875480634558982985872251950644464002512819410775027188953887450909482851359155034537439483838057705484942488110169381991344318253771482451719562890783013204845369623166772000955702056230844775642232479659702518688645936015248740601292790803093109811635395366241192783724728906173674457452341670934034215129276865557957315439114319078314998219531315451460367154504657489612191988330038649661209541497577918699516744963298517755475601480962816756337927934252208897809773925371189677014594244470958436969745955352426104901624749195724446970996882416661083390377262553968600290015926085491718102057440827078676663674323678192108875147269016166089422484183921931814431704005457780954162554393153800806540049318562140846934086669451628788592998731002481638590076537234029836630842180827782407828995246876555054239134868311634307431608807124384736465016971365337666212100653875988319285247841346607805440160069429672985747342297032532863635740798958223927156618754462530542449422065557161548834752459660026536535320465722526641370608629105379184896947776531450402180082873965215237319260383215336022587944405027470944253885361473608754249881221923451222101144020574884345132271617135073475772653029808016340115724211764615692463505681494530994133637427156170467059177255232750239295654883178912771205829745847120538371784116266427351621600186253478880907310598615645573461903651605245609978774680155206108126441212451312512729065392416053631487375509512931403504802719779893214802414683926009861521460689065395822540401250625646859869735167341914479068728315365704186432372841168876354457164361339474739517384361965637717882456398973844479059335636348280130642200806649242188353357212047107818828016495039572677757173)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [49016122459792853630116863794257319297404030383702057632814147,454574999820965605759800407,14814458590223985258336905232953710521458711026605422150772323155542098304910875579490,213351479155282400882130539420792575082,3733781915305984538622387311724,1268657744615392071470867879789900086563954,10142403232970003028302093670470781,309521022117658816411423870,3451274720902021622852134961286032830394896370916650112389100931667108,2812770241374834219821772199077,696978713618273499355357021874203723977894,85080896432359708217188662077546976478,994165072912506096979604082112364271917165151353189579847050045468743150474806266194810787057,26947343194886316223757961824575428027161996052456600134515889983113549155,1536046484197329525760186353876597645741923669824128469203012955853153988267276626677372966254,3763491271455481086040912352623,2416724952245152637959419876801,26946898296518502448292663744177462923703006146960216082699076116232164825,26946898296523524227760687704205418490175782017712885718653951163593020908,19797771112487695916712815571686894,19797771112487695916704019478533616,2416720111817940382333321500145,70712140173986981013917373107015863809635223567131086502385144,220754292303050329935048025535725745579265663466065771027290282434980467234303]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 35482729030365384955441603061156354240892919656542226446005739397652761816781827523625722298331635779842941247253884264622596018647558645398834296711535538118360873237929885881608186593487230869396486543663757017093487212168190130533409617557112549821313652000340933817868141486587893905555920629523469642053146643479874702003675358348050251750637980432139355811816733635050927014902298630015686318411681215999825357661025928895236616472508154245682386539495184558350038144027985392378280842368199734107804590654989833286532844496373119158519851717792859913705586759627190323122722139872683975874759984344752421408702541126761029959958769213158474890032938030980654596665629434201034658837213923669712912344058103952771063631772507852870319291628183491116759417619285112574387804550743008886007404805436277462645106942671125251595256434942525573486961462435417638549571235419181424554657649523605828951093154420193204410695945278733064124955114815163714493664942880594286992596736179925521754940194686780511456021459700726121237004833640307224095268990488700935637678406917075897070768488378197795969982139642623637316298645814781818876545825722070750032408780290284711311443943175495180425975852521114955627561988724889751969338587234142015735816478854893120770140359098501130064489835821861553429509820057729395118648258208529347185661969613671067253009203580861861404292114906668816399125757171995767990482927461292985054050873240750685682432960264179352817493902960276728059319283432034379251201756913837658868973006693656836120877667700868212491239559787255873515834121373372115058364266490857285008826851305846148386918173903533477860269107955191166978396526225116685895411054934848471375620563952807745272053583238071720426026914830588825678504907256566895836667953327476879903525575975171405479997316036176947928092374064172351975538816627569256770053369431605050012996798077805866699948565677064254975980024683515634364427152854301369435387588180583301489053028521145826542362048302944855220516947500901262087779094211525640833571497217047082380688391057502401885955865683361606704087942162517920491487248888003215180636575448894760745667387267384084574298501774969766074867310570033645674165115433596390090438876470929255065423925610504805194917261596506173622185850902624734641524319056222931821319315136918181491721752977998271407920892720285297731809346390072183363185404381209164057880978529098530014081077340193879873357667915601568626442385119759696228902768809819654358304047855750271709105337761170093872122359478940043690377579142620872651153269926076520099233051282333909456043509284812899116001014312484427747137170796183739321149791750439920983198003215378060269132495567772895782329046259954589388537338556257745338874835250561171052811633933310613571146812677526995752087554165809143941304075134412872303661081405)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [21371433029474677510929558117483544053518073104836280747638032983913449798424418997766,3289416295961731249902942949595425806960726553115320889890312139462222,22717170371062338806881139238262351,85080409565402373894641550811883787865,3289416295962246168404673888251834211561849057001016786235365829793471,17000161182708132612878884497288252725320261059539604927173657149709490844252460177091,3289416295961633170188327532708490872750988933327569290586492388923165,236630168396481928782963299904695981858,3289416295961584109378932351489199170278094361613060121147133577549612,41965907204782590171851434931949453520048514137472739023773686466280052530,220748990845122361000495669801800313591786919778916394083322271937593746806595,2416681417632351388805295134533,175077207980393006250886291346253088352203814525373864232062125726008587468299534774851415,401540075190623056937783543731364775945484602593687414550787413848,401540075190715850600499199093074655601581434920791053619295311705,49016122459792853630100530240645114251157788402545332758665050,401540075190623056937649712034925782539988479468239267131237226331,401540075190679932736260138486079875130070405198332531889523545948,49016122459792853630084193363638401188963437435087801163077469,401540075901925500128800612069447114537379744285712786219426010974,401540075901943459060920134204506001416604161971458318318514100063,401541080409779786581298246418402935042187777920322904404959319904,401540075190623056937917348202555959644707645945237096468186290017,401540075901862630712867548618614746626930787939056246969224812386,401541080409779797543274226473766081505446491030075201867107948390,401540075901862624135396480555960354774726572978134974284618159975,49016245167209446604162383595996452031517062734412215602009960,4305953665045813097,401540075190727834549263619572087682404838788894562496807096702826,401540075190727834550467946933734249787335154658149805357474666347,2416575025961056324403336238959,295009779274661914518542193,37783165745836175873906,3289501869431110204155756429312105651275108176623065850791280836237171,295012141034357511824365428,3289416301989073153669393311988370835151909217429233933384546330498933,295006827147074182463674230,295010368921936332549576568,343784711821578979291168908203649136641406836105585099303217585436985143744377,454573966370951908428535674,454574852319145377717311355,411052636684676875802007420,411052636774753270959331197,231611125858323155971401265208435385340462433754140793465694459345647918274433,2416724938666709575084342138758,302267466641313578116732807,297431761831604795537119112,2535598631332936788424097879945,3289416301587191457181112593735319673789482787003133627835937940723594,343784711821578978688272890490060119637609542923850114382346167835579186829195,2416720106504845692958105589644,3387157494937410473054398371725,343784711821578979090301697575547872984301804764097904130432009981195463055246,2416681420878978319389359888271,26946898296523323654744299176939272719340968852908059253961071384674326416,2535596210824876289986859915153,222465965307826231103477650,3723985993964836027870440347539,2371642736571080807924332534817140189419746625511931259107273791843392517677668244,2371642736571080807924332608424823944231876827050991777467696215371525389950277525,28558900489821458207910286550947734,3723985993964836091648558126999,2139411868069124898237791000472,1257898213499540007081870251929,289507169991587009672674597034977177506709628254886725514180540855675475089306,289507169991587012685609822338290633671356121243611486481449597932904713967515,3763488853161210035821708498844,20771623995141679285130229511280541,19797810770099137910904564271044513,3723878398533908750318340200354,3723985993964836065257055868835,3644646609242095470455102658468,3783375683778827939955623974821,3367459261470054914375728945062,28558890605644399886687116061890471,3367459261469784698387616651176,271414656048256354137839710341984930358382297382803286016830775606082244073385,3083069336931645960755398017260387889614548908280931697131633774833593150437742506,28884102429907475285752259675838380,30506893262560675132521545144653741,28559781940609966855596449542985646,80427705743798627776626941007800293295,23123214749892437849155330336511920,28558890586301144014957681218344881,148219307371725043276661224443210323890,1862173330936408461899694138998003751245747,28559227342262408222015726809798580,28884458940920835214720812751181749,26043852017422370636793523790075830,10385831803402543199727897004529591,10385792185695836846416494389254072,80427462354880965071798862055761139641,249905249039367588420074943899864192954,80427705813097877811417277597355661243,691530872677608418593630074598256932444092,236627572248052661368698637317915695037,249922448552422044208484159472370603966,696981373615817341632513630564387830683583,186099059679739055532524647543605090240,16771488995224119875918707318928756670702835649,1181524187789909565274829165110598243506114,128621779008942860494481291656733814726587444910019,401540075190629049095522543615447874012963529261497046405075851204,26946898316274199475544503796719980599620433304701726310218891236401633238,231611125372948665046641986559341094737992926298936116692289555064924626114551,3763488851832684163550657828857,34536322565486464948219,855424878401533,13737830767187796889012721276521582780280363007]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 11308300707799157531865828859301375481498348334047210043532686455305405762189037438620478804768846715449831014479274882170550755196468866823367923462758856062700735079899844017667228751629826470924479161926530727228481791806999495384512320035055919142856873563749861811121538205342730911777026777295015752746206304537323571107699356014929842909069170749688064883694129736687161810000530899492996888329856758852363699397624812820900276445536765265403728017920825303363542176695773276698619052454324014446307656688968407377257212033968042712409676753789543208792122992593104634945401830921281707599945270854496169307785523531301986716706276460643414671099765023840606666658587204577890758654677139725404099919581511877928454389340874247171039214634719709897044430017126066501639581341165334758192384789284892408712390276400916786714642371226733581178630495895671408052229041567432376855271052041127661104718088095393796119654463729456010639904529389515470252226681078835476928229437626473671721867378777151436726434353920985925200718060784175292695733036051227073465689417590618917451296174071821760954039367739306890709172468601334571173042883383155012926906776771341300758335452215685773834964778757721379118322170500438106149837222412741627386254298964677721333123572847139849233254732667265439335529075847968036403009746353589339397223934742880302116480579887731972984737883559681839809359200143383838674183581876199490972454952815687130287120900833106082111176554789357907098712101837547378126592895687495113399860779445988492203329390929931711331287620344804132642381043601032981367959082700932018282248494350713102115358151596572752701851832590020143745939029653751394042880348166645537556672391743238325647800200354712679254186378832982087753795014948661797235803102472584075829743545879632265552850725562914204868669750195044565693057479424614627426741564648721317252068128913011801489769643952914139238330710171931696615902254786722132632835414898465897299936333747142877268879590739250000444471494186436751193716929525833618528652527123832339894428217520944774650792260660288349732292807377861045836218570625648308967214758024905993300265138084088269058218994692142891541751584491354590857205286146837142391302546764816338776899119901434960162474637145325114116752609483578092243295589564238098802842139999669756730495094932083189957700671579880678472066954835122642642497891454428918071705637506540251841863322976545910108219815308496986065490798666205877469333213301792573353641298436808720090845373855217197174910731140265254219189353125331215728371117849273176062680995580198984855956768571742851565748008830124208862655352798151441133085725788297799600607159123806727647261603566705242225741505997539792913887389545191118277083773591639270666066965546004300436664537795650596097764420654711304683569092568311018587085854772466971198999540586462817351914747568696370466838710662973700835289246049506324267528486755435528010177228890397798896589334281946038792497774994304627474479613165337273559279014092375394953689884244316279258318057694460017087943647190902542747886713182610846362117216818445071875272318218314822216371436494176168953204515398772096975607149425208980532683144)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [81484336727838340336649520395043401317149887846421,873017064445988,295010368579662763821946917,295009779274655324698335270,3289416297168111739672570926531286210833717603585695838300639911368744,3289416301386716586363925756608130546262030187867293799544344157509675,294999742732605970833004589,2416744295796136129417184696366,2416724942208484421847439169584,1822426673018031574986235861042,19797374945082298770737110750386228,2535582907033158461037272193078,1267796893830773849479407360056,1198462580962231474401328519226,220752635452508707527368718505648603845218123435080401985252014254722969131068,22798696191397717548096695399405630,9168718846787098684572162750732355,30507794482909274384905731513833541,1808408305823514921071782669262130436659674386800956561219247095480318923305539655,9817855000187427831535869195475017,10385792185696870026214208710006859,10385792160306032874743317551568973,14814214004762672015689302321683289003812390906070083534891511074409926720321480710223,16949894935542932116066131612558935621823649872,696981374102783336584288512222973991606353,11419097784793466888600653375239019559299602515,2535598632218290407786259175508,27666464563740470516304002161760431,1053679842546887887496870159783888872688395067130304693,28558900509164714133658722028542190,401540075190623056937649712032931859377046520241725655877370927349,309521317301386068491065590,26946898296523725683548390413748388279444736613350641179735617220800305399,9679220394877450259282688202694114478746556684,27747594198527266541310796337305899,220748990845119067379714386612588282895695636381944428740832910140402194078047,10385792148213823073389460685904272,282920816586862700989274513,26946898296520912855359054422735288898378852912015374424333829291066415567,151133585647605209122003410,3289416295962368845882406713663513347718570175259671041853743436028371,91884855868920124072417749,84416120086069619899548297712387512791,33832327020620519832999479015528922,231611125372928914371663969851119416298866485077532851702925763957434685217278,691530872677608418593630020506681281763839]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 38458884359842364944781151219586191439747689506603777337492896781781319974714792225299450426537534560073658845789704082084649819823466994109243027416870804345276989936071456072874157233273960488531400472516161390737909730823349484574396689279110339889314057582871229355974812681133582203979637565261815743306424807887833804501337674987142821898076505962013434821130216687765454367043477029116540478617833911355333744117964465765169657568931453008655380506213781527614702852831979661469637929236300231652248608611594739356013496240498372822209362093143373467473161009080280297086130432286599579892587953953395211337933156528375625743414356426358683018252979585264507841900032614499952117087009559757947420137196890715595589907752545222306454028585927573822876418706431262793836287515261556672040781715616509896330898337718906172326623903557444128189433083067042462198394402879928545736480042523691657199800388836994112571506381242701378705642430659770577366745950110687384622010092666271735452239370359810775601621882484395372326151960125753246787552510087058562437087255286771179322080331895285165794798590006016107411102241166115038123801433569875013424374094131726125063238308171404024095587461523163494072546706984410605237658030148745677242986653394167979496419949346476748339402877497492094982322008722331998653367294551637051967125297368966783960998205059896466080220056215690041466232808664730988549838187231927725412838448920731358236284375704267414289990226293320228840606038510179806434616382705590572670139148503125140058911754356771091902076871650202387843004973112976702192746527426786779642943104190029211522924261685165732826388914884762824593471060971824287561673426520246200601910619939387953179329233381959958252426014928381022709036463537527546469214593336560301675293733219840370797352457263871378766131785688489159618128723661893838886234007743249815865167875043156131692709178143192529594939987391162666379045632534686102128716181074582230416653928693129296666920901528675205029673055087938790849938455934921628116656306909124791264843432919403310301531955334584576907207144134064195602960121633613970840383261148120607182036017746334708694033111248155931265504054708704306952402141833567514926203528657050338789195050467823209382576385824224959564158118412464882762316765090029698454943296247071830819496563335316693101039822427713465420166222734966093478233240185483857734471165898246385299192436787164090756778369669719794941339701366517150823912918550877494306663653892106983096152940416665261638610184845627132097290556960787159398026832601946491394182271554947840395736497033110771900440014458963196211249764017945193658045887116578594536828736766590089900371460149455891448154248790107766933897297836443613100967624252053558057833889092139694881774327114490765163613635517397449805824656137441377609192289569325681943460988639764922975486035648065665927120089428120916678428328762995868419338209690928891210888276532156336224212797252172060963925259612491395835559983434635544888)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [93546988554708377686870879175472973974785154144776,3289416295962025489048982344769262146924960563853612831880756972378659,28272842505413489948256573843258998816996694976413302413670443968461167192,3329954953469005877275012234070204808777221636637132323702576955677316,35274372417458049735358,691536855745082326217099636845479807736511,1119215073272769220422869867307,3289416295961584100399466559364301264934922410530068333776463548537728,1624356272192570948028753009539,1339496299578436233903888876517266375564164,696982703330561238008618054999703227915191,3289416295961633170190520677221522410086010084702606434665477970222036,220752635452508705116299563154021267146213341695517297181822341764468483185663]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1531794119345633310274152999575883456772183122966883784107975692372735527506769067991539281875844551666115321197099127985831173692921384084900011457221299638538551794136876403921000142075880270142260921830124379894709776048239963851404384546395695601296971843580594409222172150768521745471401739832151164730406047736661022943074117358196977262890250559533571062747765645361371911907795663335471705038385730870066306641609651937045456637145543887791292810003254164129452633968053398352862367342087927710853619533746308499986697343127215676707349718555467003289945435443281654587572742830955087449978496702210776365368785592209546573788852488690392189896939194764685190519512873827694375939815672375021725324746466852502650785991775912537084041897594528794209286244022011802793319131720843975224585950530944868356437565372156202997701326763577028528804981626498621843337486971319290671640251782007053926152770629083940858340559971161790005393694275747877472571708666777931596517209639134881263724437154361339837924465074152527379300326855853169731642939944653265744700016416263618091477977649252707416809764215307238463004091631817194451537632463247409595968571582715248320900051529257016070029371101874379962979950051088062046359861968081498279789986166020360743260193110721220615555112817108478095080015833574317351090790181851555323454220245879618238347803613949778259039827306168229572960370766061240295799351333472699673904421301057963095219103047984890439398308464415399675247564572502810879206409988228627540888241592006526496204593173424516510030637325731429204208087977931012753761022965451338148437774764342702915340529361075586491343440722925639296837513803162414723974427401975185177755254150598801418188810654291568788608165459767102123170775947462621457603382001132543177114154331685984865317575179718361221606016973092021384524111810693024872090061929945061302286431113128818917980412671768806246622343529724014423239311332379658219735563891645122654761056500852443788255672892648593781688809449135603597936236066312638244981971225090856528407218087838130768164515610744042037249884007055808249461003154994213282674166931140189446153209001037831992056572016233322838294598297999142721437258986534511735802429669108277783507608333117268469644560160916590872767319821665113799413203767896315940595377760721262016508398127832582398447986919751749898744891932889952555354204100400988102079173738333934969519212187948870242540250266952742328590859897914603159519831800943210636832668748263833188977371072578084012414411255254373679221056949019366567580516399261319870269368864579678390362908768341621759838777491271109631017682289407419594954985034664478800251152978963948913250216403322738483062261052363743251581181516652189637377839272443276439226990079425891442066702568361237947556071291392284790809309)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2416720111817940382326341000272,3763491271455138766296455208017,28640030157249989430477396732697685,4129916686052077215054167694423,23123214749892438353622262155467868,309521022099574049157307486,220748990845127297313521066230750640452289687196022194167546644677971006348518,164170043321144034932062507691821129031,1023752678069262953091712638919869113761934693846801743,766336930418903683944338223017962814205515244122201476,49016122459792853630084193363394962739191313540691561535397258,401540075190718844487317020531259288371205988516474897593612262801,26946898296523524742685181592749221306158838320208409675439432328007540212,3289416295962221654468177639176508056464594643692339775545521616346623]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 96998121666086580862874938024566807756598720469567878472779219310343691578940805340863106190377362990493517380801459212396170095183072256353273422469850940807580613669411963822018245921829060809886502058055472119416187363958726801913189151756886916856799225386480752113378743820727122021457294684674017774292432081244426853110745070102813120932664211572227668397812354261738093911940650241771544084852539794294704455049546389141827286378636000543991559685500887547750258564273182237571174967797138518135917249495783994649334640881151687470054542918361241874828680130421488059264741954355092904087842830490989278948507686929335883607570278581384726676955986826780859013502634466153917453359283706938685498686827990086380796230165510961872072862639389951503583244688903818297311590372798458878129352622945323196421393258951428844845971042785818887744435798511859973206052325587530971997261263602769625890140210425356882384207268719124373433278295141008157681211755084443793957677223730418013545169994245841865822174464610685036621522045280015727528177855652472106063216322101211746340946429183929844236260061519794636614252199707675278621962137026996613891035541759352793626969147313017704039543576666924445675156146246003481500297288249653921297386612262408258611920039701654087539693519347660656992540850246979098976281478435993642666621122486484419610408526375263647764295895830547534378288924286011688641637281370093666661410264697910023903491541853304099978840709788362906933384879362962223972092460940816846972810200895932320255246485157711099530008671655054076628611887311028838607982628310475125549121541975756509901726483749695487490174556808283593914976143509051867151503770645489537440240871761763801870401641462245909293762162598339826700327534816788282632987238340351276319052881170192194837371671126148410234108560587464127765702166600802776549476061495316195326110580182291393518453457297068526604585888129667549099719738001529944744083511557688993760265048250921733434261887865039392008188190435846280154752802207531933150765089251648166345494974297719324996373507299744514519632439825489574143062991406687637288507858986196226107518100988070992549534496268947117889975830815244175663163115349586470141095626380581899875440725209786225169886726799430447228691702302771643287161261345252083674081072484776141600970203549338445725630935297033989376936445048342021639681500412160602294333588309004662433143123383242881002409212765893002082082027214090356964388401540689709640506181441779988668061260175739584119885749542321175177727721511533905479896652654371338894627034995901432230341713237858963925611729051422534622625984223168327042076887183821138644853957470692954160840472379192773978470649507046346179418163143966005883373080991179294159353342675537084275510358155154014362474661692606953604025821386370547512396940233193418630088393271501001726262628096584995649103654018892392589)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [401540075190629049095254858440510314557038158502614791988095114826,766339124901466868588392775318193963512992051969941143,2416681422650370122837415190220,21371166219168021034259861527180425191145930330744929468960638715000760049198512103296,401540075190715850600499215426628267806622843983718197133687545800,3289416295962368768053424682590199379087357077359892855235637562990541,14814243680106360866896171324894073425417573352642620528353867246290498048090175594495]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 820914581349142963566175504327677343609784877327829773301497313065242151889486882323887183818870393326225250489521710817465437932654698281067458953749361095631123892096208848698304511150945059618624740579481466965637108393149031262058836697749132791123774966944337816530014289277449631157377295434919292134688787006080527964896586154426166747336777969873570821192912267644322914205956932043421868420189669124398888820309796182535150715352097042866523362926372191170095860282137585266663478691668345505130225999375703219612780238190828863048450777465559820358787569226637616534055003023020960609209022267468240895681721110980686402908535025072605666275403026299169455979763177279632886316273095768590598989060093613295855231729148668735595405246338835966314996643543446014589278723752309137199976221033013917550930140876765798802919430880789639115527407073894556351982982556253831314874483934000630268997087097063018702600469151518456461138666141774107848761266147899208636713287473824461777954113593301876676134895717514869645972224183720769705401547993333674083327883534350071281320501846919363093414743660647383531662950216250993483553322973527395072706597109514886523830633993909878276750268604387437736860283328980606482245812015777265395674927526003164305773176872752013725254236458554587308828079420652394996689123229010355284557897849528118296718281884602534367533015758186484149158394770473053648191937196712113423056181817346361244414546169674136795613397822225444598564658710463137501812653048867698260240783407577433659762206423713121532421570270397673627906533293167772622219287328098948031107141624346330396016853463053516458776643794267573264894294302564124951294264127981663776923972154307611927544368033532880105977893771294846167748897286316645287099690287639178339378946690496827693015396091272640830311863447543391395340906772342971126456436213722482311188343439103846115539750098305969802363475997066009777543604255830672129051775446892057707245855966161430308632159281488245472751745664604306623491393561544059307170887602429954330936730831931765951437573420147129165183119710665188165855261982247868471810411367768693311143125778383406189086624265886933868872149023298388374309827486662631805233941937866043448477223520642222692435897322423225863741495381949605850198224588176210433349747367046269421441271634996789970102283921539522693712913554660188223953462896053878564452712778507038818010536226254198771014254545745596424919476129136053314549843692842687414514355916867206286961781314840591608914235810661478794321779750825649343560206079633093252762718730860443638732968248319037297037889326272620199993632550761945380172842727537666394606942227690643193916194165810989381312709720879363913337530115587616817610113173104403637545045634683610106809492477567435160778704)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [295010368921854964124114997,3370394873469020687197399502907253940383155342473568539303830962200754,49016122459792853630116863794257319292566851329688847150899507,3289416295962246174396831761083407422574796962883692859216530705113445,994165072912520908413603690963592924125437494383341188185277374526053068014274581778898510241,2270526135761755632660531070170253995205033,26946898296522720611601029546967346118155478063477691292939367117949657599]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1873102264583641040219443052643837591536047844108303358636749785803615714801542786690354066845593514102440402494157010583697497533425645750598149093245100857539226381082427967116996051541038623069505159708565002055024633187656299596728036305008654192363870124933889746621082497345991783436746919279143632856480891454325637312924371821435052918631956920582548302796780359176777790848556268125838894869502315883475877236567204758840701326202746038960281149094720279768159126940948783124298356835361673058714157078062239489003682843893347401594915126426575242388824788655141045664288332588545080585500994610750054901427608291463212670581439501897230493913201247957661863029969040624840120189304398349738908791550058853914827724141061454173269920447783207159371839310099750522662671939063462209892723744940046075877593300985461011909347724836581959290221714339561205375708374099584019252773087787224206251189937202415480458191648124421153323452045150519037795857075851536469657699054100988711473005479783416456097646295782330072595282122112047467828481803807059406944708075255694792128097630678225447107112762430094822873950954512713900728222603190640475694287176778834345896695843966626012996444377741230112270045413338684980311131140195329043863677628961106420307717740068972882078673673386989531154854325056325387799164738127598674888018944159862439439646435353480685242326105586872496503895501505939722323173040916679245127309561834955314416111160034514987084389221804271126201363702608970169869144355496725887627564081650745662882835801985847036444274898963274663980127560628156503427854759556643828537120629967515272170633750086916140344631331744428299414798015135259585419875174276903363105012578454008306437867771682257087517707580477402257349215060417866474346595501858414678736414283146999689192690954245704188334627745981993311832789218226968407530736696136012279992993183120011497760567585460345674264014915481998806505337395576540043603104191827664752903678114430880853403253171972956041938693511291712477983008966731221066608139756894589124392715542331777071069851007907105976876550680126692888238747738122819064905039718919685079272291049970169524542843224679343163482152225858088789994912715036922668663463286900687108251654511150025301741357940310169963084474883498693094509500347924332851269491941791225363678850605772769690687782570511963787383304971895950685421107922606906328603359091428106918670370960017607510966226700207596182953698750450153144625222601033985690755346224677814242114984238298164803343065450012877771738537710473113824091659210261378837084203025930496941976500179142607803193497106146029924376414001495118213345057925965224149749990702645519139696583268215703803849415044234179776174456028296652936949978084966772406725493117431555105471952093181883227490101040106844870812576898589680139976659212)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2198847497065253061516075753998,2139382852078620761445294957127,49016122459802719479868916992125424910146466876883808966304362,3289416295961657690122463267048067532747019814285982034721444546634349,3289416295961657690122462910203477249032639457222005710034210702647921,696982703574168036743981461117401287385714,1808375733003242381313047518207317305879128258218686861009310703906197135897551487,20771604043019327310904456863998742,49016122459793585094635598848886651879941990108010959387911078,49016122459792853630100530240645114246320609348532122276750247,37548789542836628587757446537190198569213154253479979163926617054200882090,2534677998217221994621858406152210737037210437496254202607280480854553770674250676,232515751070095447349008154486488658517705612553816813830748806144625895171012,28272842452750110857442141137382780155039054437215005690943392800078717907,401540075190629049095611779267336904902976912237261374481689109460,23131709907272152539190059097103127899763343018588250525932987667615477373921245946838,14814488244762939844327579530083676587512554485472616330012070424283189735931085218776,994165072912520921081455474108209811734613919085962638527779511965862628670013644649420448737,26947329714912983286034043954831985281299237458087390703778933496149599203,649561485061152168551458209050451762139815455824077799,994165072912520908413603690963592924125437493652501155649996051461613677955055040688325551083,162180744597126237475716571027415819248,10385831768343104081076491425473523,294996496465969952686629877,14814214004762450998015256617377007253906432791989772850508713922603483718319853429753,3367308141019678125708656043002,294995610878112840958043133,1677097603245797095581629626740778004538367]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1160387411144106950630085822069392456128860892436507265677971536622093981015589574685027203742795281856407903198505472620461160617495255197948303658125777825768439422722412042764450108006812910281652179909859520969072353788566910431465721697489740989688225416963351690832710958778406114344535128329832380041817228159858063263807626827809283409614081846722426359578031593008089496334978769795400163444244392266528947847115509232564368501720272774087559225322028965553452563755378106756228555438720437428264509403507797920404229650647523473376387300808421896222332732690203281498413076879422759169332494918379060370132376589403103197687296880957427006185038360664083590802322920719122102297127529673191111562808415507236923264016154380411120617698971301636372803421038770945243602268128185526718168354165472785205057577007410399353406359174051558730090525875758507830370786198939653090791354414321657041086631720265591651188320915780035628040836169339562046022067225891385077765202600532381218045146383171442181428183286650667975486505603394663308975658040693357239756387581468701586978515917982465726366891231385753299131569056834421490073327867782876310288188080866608164368660565110417362632317790767515413516942977717791070668416356946297299981723773040949166838129225356044020060172930820384589789448492155418106380541703740601008246093751627380148052756577550074681375938758233096066436577887433303338632275430864134038712635067927637890305582779252989727264974972118539230942800458228011710168657975858057938827938011224354383236729010108399819711413267122028871082138438825192293068762181624936995310118493108500952512627353018406951767745135580449307156055071312224348414609750379170968440431750165107135213013954639735004823520411087109031701178193037664943257838322983544229136181426386988806364486382244847966010581919468702590730936139528570970201723287418117272346537528174135277682650584643618652352274789267529906536699173112805008095799792950231774128532697110941442878049976228403040736192769280317383231192346683371659768255538317797409153857182748516282774218965497311110601843309410415611019934327242189919722918601339337586182055189422613289258979931764085242047996141552569185597095070894755247335280997042139344292677477364458941367848044024938695316753006891113371317751877169506017693373042883608001077801896036020996403681309042702525839816607021707211660238652317472470374559131388516112108830366218108487803965493372555377280801631704269097083786446962035270129998708855692753595571480015907930223816541672112129340547696066933683480680389195877372264545865422750273317029264259392896166809791049638943088464574133841012839446823915628983220867025796420944877526079120645519313330174342202911127900929975350910071885927511710204325996546250448655759556185231288620740776029741606966739516128442304955987887443125391435300339252979229944752116765142004320068417528305959733396685)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [250566617455508897958688523288610399236,249912469606897050685832703600873989127,26946898296524127442534486485184976822083776134731821423930703025186956296,3921930668718287733072125715465,1485706985873930704029751993379,220748991006918242304822075771107810574025034839147537511688945254734244242470,25962752021863400093065536189555760,696982703573950153252438028022879404156056,1047157849877052865055648933725586984574482755675254917415301966685622470408816356537586050408,401540075190623060226920453062646383050961519668508044816201967049,1808375733003269341264334664788159485846204505895696695989611216637550050905581029,551043924932551666744797379378534456009706115210855867918091025278585874941008853123270312514201382446578,994165072912520921081455784152533399471519966742547998361843736493919820945536854940633425407]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 165258841616107961857823154953084869364282327663525433043096024047961573450915459791691080158077088837813392480553084910411967529519613527532862081748869429648098466012200802156953037743706261372959716108669889510040355344520176533882821318024416697480584613717233350394678140268573650340879084918547126628783945761575452837648157846670909960210433336427919420531909423877390094943519112283174163235792766833394876993129393512636042235587706882583204121341902092231220343570924873713974742754621034776634204271228104355596641204652813137932507029358582091816710684421404595928582976131376254536153636496946482297967550559414356569585125257602640544812064411834962060064117742081759682504096201481851418177329641297192151541068251477730259057775358213925157992834264915363537349644287768639467782674712529422845794442376392004602002297916192142664882268904332455331763640205412995926788585158666430577043511466988135592886285422482265540414177319364387118641468038503314599471535984010449605662935828679887836823897763404272920305895056404100806424857476489184156198577034444310515901887315604989319441516304961502028395882323744895667838162301121780100805881437791161930799492782724306770677641286754446642907834056149057631899930014442800521900132701948311583251779899120442252453804874489651244293917506812688712432176048936004064861614202116242321054185301602341956884200184888010526560785027509533129185137065158500135812810370346351763853285160673513801563422702958719993620187847385321057520849464815695686267348742335772826443229754237360773076980290955125450275989916667235273692594577403811587969816322812145917648939495833172364811067978111886589085090305795315950928615734042009467886360415566957838371283994318186203128260976638896047383232435894060491002932676365873322934223445617829591197744352719810535265512776411842272840309010012058268031903586201819239072884095863657748862517669880153991411011738073998563443729611880589816373146285138218896505888075031163693269936776039490120298919050777021586572244847729467811227686568818703838441157280815750812745126167652092925249587791633770739771856544870705012009223902246491277263459257237004669874926851624030122995491941632063890852632404735137294699716636610326964045152510712084600979816227025280409316172047915809331660061187594789586239992841746828132049242278767895391754242402394969976365220505553160787795603820750263208059105503352362262364165644208330253810341647663848953247809032269902061419194722942053418577499614395585711285844127906752527978697467244775982358043651681383376497374965260098088217013025302484123693974974555219946816381990840993164178709919920034477821534422113926782011089387317131343242692427639545286254000176797097513497775557788363399337769262233040940589712079425925520875159311210735951806007756165364499223397734966650987997711199886355669188768)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [213351479155282403686107757792408135196,696982703249649478249851419846925911844578,401540075190623056937649712032931534759454031599507643072778495817,696982703574168036743981353024407523551089,1822400080191955041698662213552,26946898296524127319925860461163103764894523213860353371414004725310449594,220748990845125646184018516120877631653789678630587743937796928193477520549855,220748990845125652009168926559717380493402263367302178080782780656101548517348,220748990845125652410903437624464949378892786452592828711333529101799757342709,14814214004762782389706017305786863096953382375736589947967288108464279047760085411837,730398604978215036230760445509198503851135761600276478,696978713618332928943856050526468694501375]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 2047256995109454626185568580504862065442103978640185612022035160270762859518750378309032788153556657107848736130369952672145499652686572542789711724083992661583427902013702477013574827215743861245326492898778812951285836654943963223109081806036339209395854080377695861989729278529607144754789852043963653918841624053393917896335449877851540597298997672277243494454270439971634286523239583454931272515735630232110627582126746534319318931001406549355243610614598956845340149807624705451347707623746538970012162436292916365508708238860897352489979569893731214772783904032319381381204275678484168378141961022973031881653375784025915934389946429805480664032827678996590749123623575089307205317606265491025413185398074386964621329018921502876602074175169556895076839967000904367989444376719045546613526605576792160925426642293191756496369188306646691768090336093417114896880079848595685942823145079996701574005896356113676707750358143658999268895490139619771308328893592481999471819480963915710439203603693998625595569972081721156535470556466673762639833024602437537173470471329291522554244704944134021483556330109324516233234842442892278202140795406550686412074536188940215191491655252317626885761078588882602079388662550031884403244663701863088844440051337139313189809423513472152896850421482835496636490905129671595878197397132683493144156131538260327057252788147766140801248012367461570375596372253585472260902397368037327149365149717961132575940116560079659398147500558123442986912396293878553888753371034194485771989035461272374274787871726958717961643751554920118460598575284114798575940371458721198759403942221220796833946135613723241519558072978545443848872256706563736066389424002984615241158861956458465303851459586870474506368558464002320126589655635846090635999841989457213514487372937185188988369882842130466605491796162528086798533502888453190214263836670745145160776530604609767160325932202946845998644090749509768995571197820968368129974987309147591541272148091498127883570814427412842256543332004376579597567213921661284690855837716657257501495119698001167616631945219735424476075681273681819851382461966132729625119669896739649395101507286406529781182217473386348953260800020119515937686158551097836229119280859324604352367206819603792886641879738843516585016962092122488602358644165309792321403242689963042106129568110365698190818552676982264754923175530528477838521773073445226010167442049768642001932332355662950804819593849974177486451846772194835409086963626410791562183924690720646040851774037675827318239312807069518465439816085530143536670301353835972030517613776171040210370516549315372372324136918731542577393329149375089654068039759872185145584696002024790850164899933262981847547338082882261532467013226071307432420377699096544536204651968629046714840352172732745425580358293840428041520439302689933402647021151945563031821701)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [3289416295962417807907809387726334609493461964212650725882966044731571,3289416295962417807905251180041630367590403835826722141741169007290875,43592142542206116346223406221466250226896631642212061271517692,222564868832681976062814377333783750115299292288197318133644914681622258936317,8144351042333858547737892504767539710574590177826918966514128695743238182411862567476440600832511]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 46229204330132672140528188199455877152544455438486004682929715256476872161840734746586534718528636213390139831919861668501038333756095145554365071491262179468887186260950802197364352564839970847035274661311189180606040226943186010007141122615863214374013922314695581181885852736566205940081758977319751016851892806923222089858594038505538186786873306981560029367416420489731383362930625458504798260175318018238483289730245071741314097696278296679868570582529174087544577149596429358528177048012941770462187068510258142278383680939022183822158088402492368185566483719030409954017888966086812063882259889840206444162013223197811294634565922675291140383833003274103797256674458832529084265027166741911315718930257641236099421121370848272877137211659251406797772797760741597361032559943563231136460617931237015931622788270543185675731545716567787512129494484008812369280101111369534767477902520970838845933890487512149758586130465086976938336900834339863042187775928189607256931542558104470774261175400013382386285976763994398365564637704071589111686996379953465071892154041504779566866024601428033341463719429377499216820514413568387515940810039226570169714672290836231189849366331331534943801017741400564440465964575480509979407006430983592975682342313606431704601307941498326770410320946874217213767476932098719431137781667204762670009756799944191074266297258863668944055929530848296829661389433937503435871661194990923057400625082214798431639169456525570327899198796505538107293997732751602109165102794639538534410858178929935827263764057827497025270442028804186315020626790293590456984110101607119009860097379897867440270161827527653347401231154021674138691949195525842345734677088657983334348661594295683026611864817708933125485213721588196324507145443779863559769243694887706395249749741529614586666943833410177265192053485351455095581158349315781735182068175633260855108151982718818213355094435264437578572985417770576977311318883222128913167389995680797385494004576787874695719523034635342304490477182869272795750676368851955064013305909717409936973244294904680902409020130427381026179205286090488511647843398673314531498629320235694690191436056584230173480020284419506284402434736107784389763206793425589131244133887242284343667180434291289218682689891713171766775001310595359394441477616083712392740316424758792191896022588137362885923296588805638536254303093135465953599385294154042213934809240584702523966235650784384672481413181864839382745018318877310092222799223282304465678252515885060171515714540778060084730634677981907850655583011196385828298677746427547368322489154830689584969828195390035424777570774626093313090696006522240907454319979566320618762319488577570653447874003377185092396444142535584849417054493857248480527685279184244146871532495690373526051882899528781807396)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [49016122459792853630084193363394962739191165966723577622457107,49016122459792853630084193363394962739191018356742190927080212,49016122459792853630116863794257319292566851293640257848896277,49016122459802719479868916992125424910146466840835219664300822,49016122459793585094635598848886651879941990071962370085907223,49016122459792853630100530240645114246320609312483532974746392,49016122459792853630084193363394962741609460327810605001108251,49016122459804180981506247895043628594979183123854875596844019,3289416295962393287979886596642592787881500152373608023625296462900219,117291216001876759372709251813253898249435808427007]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 104336336743421720594223688701722479185644439075883056132610210979192963481186748632186908038810513729452515097003554602418955477477487508995886931740263607104692633751297215498123736834624673041382579805793484308262184722780093247952770560467413896093049482362777516283192803243217832361702506063630449029575809053835266556318209945157461886714998643157801952965741130137508385453218089398830194502282206254418758456455210829544829825197353186387271800861167926493286724345228334618748543873984422042726231215854918671757202039974229389974218137352512886229937190625116784971374539840211481735665372752932631610628902140479086251039708681089989675594904406325272466019755072423312251068457793423816325524319527011284049955237828628092296456347470263802135148664334919704141099810283983245320038779599605118666458917198809506469673211066028536020531875831369649886466459040196568297276036801452140344136627214922299631453303983183649042261812443090901501230859721691906199141513018114895239013286677423925114707797564697649676055610372175672684423317349770896935288617779917517140623141348203239672735335658837291253960027404489319643747421616273682367820279618242037122808467926675483467225479930031450974030524937691473234559300190564079025537246276023850945634478424775776413332257581114540407693965901458548394210780755764449041666551718393539771221197812817489178014961175790309339133299195124656129010775710653702012547968079926895011185448828410848288469642171716179462316060524796840114831237428983475184057417754566810647771163697259220031708270400732512324386085544917143285780906278319864359881112943626571608829274240542962358142453636517974543984720043164723296989249744121089130825809384699452135279845913936914571296121724286131972400535880984959367324930643253632204008308343659889989596537681564518494152292787458398562185317652595055885991030234170036016041504938559881712639849637447615500294918522251929689438531808749796660967689457964491704864221453853082220592619477307912527181252646632576701964786706531345446216537229357928395783588879160382531821351877502383070916026993916028576541082803735180480307356153283435569242538095304982121096417236075081478354472990144675959500877223519927792446153279181371101361494191671509237033079638766474678725694468909186511542124486996398976647807036433021933761933289239257052048697293923419958316849731528607288036890928279582067979488670019698096020065088649408285662753841342699338000799829797543270865533059716640874558171814966273075885033767906869253415864562606030925795144344992295474530564188872088180825237776219039182753028796200755643408518242778600590248392365411156488777057474448036278126613674214910508293139626645143147716099204761312851430533956985800783897569624602673391157108718103250098424222909263941991227296473300772)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [5983413386205182327891136885180049162498903592606518897821]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 158 s46 27648 (Replay.Compact.unpack 158 27648 47259964011117231812772495448223335952588252038324587207137380486331435814529282917100776504084194402836882642938425147570914004152360456195179809600244271549953137780590868811058196296764507507029053134799138733483225565165418402008102781700597762256289723300839604040245561116899173558910470705921378900063035376237821966129308289794940686609757536246664608678733403163510371334846519233813137122000964817890233330842378422496421000512709176667809374356718221819715314426662812951332195108407670668400014727492322159746185037033393532535648538221009742744528645783169227513454214445473630389295146664118140066697920296422939481089669975719939052222039923782932663354498105287779822436297412949445155649747257471259619860268966189684511503956967052136010310967130983045543744919497633106865467421164723531804259338482250246160537867442017162094093433702834520640)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 28269553036454149297852688666097729910149784774486764620526197160850767888 := by
  have h := step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))) 27805
  rw [show get s47 27805 = 28269553036454149297852688666097729910149784774486764620526197160850767888 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have bit7 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 92 = false := by
    have eq : assign z 92 = true ↔ Seen z 27 1 := cell (x:=27) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 74 = false := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (28269553036454149297852688666097729910149784774486764620526197160850767888 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=27 ∨ i=31 ∨ i=41 ∨ i=46 ∨ i=53 ∨ i=58 ∨ i=78 ∨ i=94 ∨ i=148 ∨ i=184 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553036454149297852688666097729910149784774486764620526197160850767888 : Nat) < 2^k := lt_of_lt_of_le (show (28269553036454149297852688666097729910149784774486764620526197160850767888 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553036454149297852688666097729910149784774486764620526197160850767888 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=27 ∨ i.val=31 ∨ i.val=41 ∨ i.val=46 ∨ i.val=53 ∨ i.val=58 ∨ i.val=78 ∨ i.val=94 ∨ i.val=148 ∨ i.val=184 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
