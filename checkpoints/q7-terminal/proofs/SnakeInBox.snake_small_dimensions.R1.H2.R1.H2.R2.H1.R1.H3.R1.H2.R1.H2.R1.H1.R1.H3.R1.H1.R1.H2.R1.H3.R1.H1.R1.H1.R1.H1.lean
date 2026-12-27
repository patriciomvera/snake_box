import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,464033908625423,340889143185424,393665701318673,464034445496338,464035519238163,46981746708,49129230357,62014132246,49129426967,62014328856,62014591001,278079800105610851337310234,107763146592283,125355332636700,90169885888541,230908448903198,230912744001567,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,138553229807667,406868431835188,420063108370485,406868430917686,543208410681399,402469310664760,420062570451001,3268289863133344099724308058170,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,282920816622902522117689409,239714206650434,169343313154115,459650896138308,486040249208901,521224621297734,459650894303303,486039175204936,521223547293769,450852653797450,521227842523211,486039173369932,521223545458765,459651433074766,490438295785551,525622667874384,459651431239761,490437758652498,525622130741331,455251237245012,525626425970773,490437756817494,525622128906327,490441517404248,486042931925081,552014705430618,490440978436187,226525972762716,512434434576477,525629111111774,543221297156191,512434433658976,525628573192289,239722258862178,244120305373283,235322064867428,525630184984677,521231601340518,521231599505511,525629647851624,525629646016617,31947657322,33021399147,31409672300,31408623725,33021464686,31946543215,31945494640,33020285041,33019236466,22281818227,3664450022650534889795930886260,66311590005,67385331830,65774129271,65773604984,65772556409,67385397370,66311000187,66310475900,66309427325,67384742014,67384217727,67383169152,60941766785,60940718210,56645750915,302267762492004626020765828,274910391472261,266113223659654,266113222611079,274909316681864,274909315633289,257308539654282,556419732115595,547622564827276,547622564302989,547622563254414,556418657849487,556418657325200,556418656276625,538822176313490,538822175264915,538817880297620,279308438048917,266113760596118,279307900129431,261707123101848,560817778692249,547623101763738,547623101239451,547623100190876,560817241297053,560817240772766,560817239724191,543220759761056,279309511921825,274910928015522,274910927491235,274910926442660,279308972953765,560818852565158,556420268658855,556420268134568,556420267085993,560818315169962,560818314645675,560818313597100,552017925607597,295011697808224143180173494,398064284766396,398065358508226,19797929666750622442888318721102022,25962752079892577304330685226324168,305892473645230301950415051,468440545136849,454574999821002989960433875,468433028944089,36011917996005155180765,345287726633187,111413072100,102286266597,36750057930947762262249,112484978922,86176993515,696956778759917285346620280948422588240109,468434102685939,111950074100,109798592757,696981374102783361978077160749058582122745,101212262651,696978715322273238487904338121409338806526,32470161148251430588672,295005647095979992025796865,297431763849446150641553666,3723878398533872666546276143363,2416739461273719718727813075204,101210689797,3733781910583005487027845075206,33207976841616005435657,16771336546733791791863159814881750127122059536,2828570663971066129,3477198968457203986,110875087123,3763492480381300689674971222292,32470107067667943395620,30506011840789485334709264214954278,249913119525528898899851203316887621930,3909597323735077163,3050483746679072898637832458546,3909592900726427963,1911606726309908463647973577021,162183665868291610893845926274540933492,309521907741522755330183630,2466237714718169757560147808719,2972668251002507729,25962752079892577376412472009822679,77833704934874753890110682829664142105962890170875,301055737060873274921718269,3098725050708693502,114097164799]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 40468111342424308337687553424337751635834681081346650299103342002854371722385781737301593900051732537289543477074494649238991727641657759743567099689269659264657259142605817139490732694661367803630954636244954925813114820711642571480837562629840460855124233976237922832834572473399938924087649772309184475013323143586080007045034070229365430484973882102281422226801205650966925100144886736095224991580896205313075417404765954977596877176900726893380320157390810500696223370437165190118806065207898104955688109116961944806356553802182787966024441708789868903607175633165350487473075576803301588987450712907447760928331348933239635012110063875847990065058934136990486577265607077181545943360776557509285940619077736381627244279360577538858792944774978499485016334267130455716107789663367567989123151949834442654407594589170113372164686445650763928077317686832275958201919007011539697733941533723029326526693870263888660877946766110828558411320967095658423376438686463239995046678594550815608481902281985417293203722382631240516723235512949064340096767138717088995836158760607685806661856301016389541879621661255651634811817976511885774290832621024199572764943205754819686699855258893262073798160408259696612400617410975087359187660324906559837110352154083282370909164899437150558277225855674104541799981249045181821561119056837461037354671848397607475949282379340478197995666928835148252289296757146081831774370718647577727832239269263412495674403475009681637759168106420446768738648033497515871128450251192764109034993390473517054885094220880086267838661227552362426524372361274793736035838159284239298530910318595579481496415494614926777826419306559492914693777240790592212548137609648875353225805640198388100071203528140972376197469848312025841629739306017795593144245818081090804345087803567355157421729612967488830610796389429295296755137520696230434224943907277596388792952330720461837349522236072646748121325930628985842533886181884328812325004354476466976620924569053158279119238702511662410197600033671593052687272870515769317464259592721051470460468365520493929223804341647532596448715847067946853139378432191750885061711707446185749213162634274890368356115079519108783501015713205970523705919363812148718419318830935474880371267697159248026285391404364203603241199798885893524641321033497045032160635334821536508894770812749774724930611795493406717977938480906676973244879041628809136369310331676672834944998607305488616341221473104026919038889715047418094758779829342955216243085229300573723294331568128675051654885510279745974634369611253061950772941622037789422981507637026558420609765585970428618265681427047068825255034613010050521445140652579411476161654393573016952240188220595029514203803136166748465293968241182263799896668534958339417613299139302284497106121149835870975119537311896666783199955721453665363115845418520477141212110419709325789936766420138825140857113209664102398479484931476158260400137554798115567619758886905101077351614473632598607011585381290672201701351297540467084989729540136275789902390377664053723040037926903319403977382569558771825015648645930636157057476490038292732709926089925457123828719637418725980354358751811609167604650255775391713217174393010316434154085463179397797400201576383665176141555914550771383687211163490405330260829378610925413172706075550809223970799193525472023461877054534025312343814503200944296884154950180838957509034040453167000377591449598266718760825899167317799640915812791633933562122923590988445270889072925157675758782935563475049770610685723045394855422714903057290564457485189037369373689832275274977780355319523932930377334561596245776392890445018629312215494879705643330702769365510445521560403970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [379621450422038109478523404,3369037809532736013,295012731510465797989470739,2505885652982989905125017031244,25962752096817538851023880478265933,295005647204097169408266830,567352831906432,39195906692,24795162540335207420549,29517817253581004345990,29517817271175069602439,324003336069812544786797192,30107896891158669955721,30108185121534821667466,39846372423459494400652,3134852824983638670,3711313577287062160,3711348761659150994,3711348765417247380,336089347386791491111817877,336094070185633119124132502,26861305980577678693015,31583672463447323906712,31584104822205959606937,31584104822205691007642,32173968282603196322459,32174472690159777059484,32174472690159508329117,26566410312165588341406,33649960036470056161951,4143711926126645921,43978947499132458472099,43978947525521274409637,3351060798986621607,4215751927441756841,4215778315720823467,4215778316257694381,120960507810478,129756600832687,402469848453808,411265941476017,398071264023218,411266478346931,411265403556532,391706724319651455163306677,31289353326164871090870,33650536567599693697719,48110946184425621394105,3855534333513405115,4143764709665116861,4143782301851161279,4143782303461774017,48701314078768254816963,4215848693592888005,191337842971334,200133935993543,472847183614664,481643276636873,468448598135498,481643813507787,472846644646604,481642737668813,32174977212080062010062,52243088967314674127568,508035851195089,516831944217298,516832481088211,4215875087778288341,20771623995146403417024153084793559,4486062474086585048,2436561010782828160068721873637,295012731618618168333964011,295012141214655424519869164,2535609505025602480425011155695,899405343494905,101211411194,111411237637,102284432134,5709469936918560072515004448829761915332367112,25962752021863400093065536457970468,19798018802064361204413032713818919,37635699906033354150710,92082574136,2466271571725857736330663039819,262368338432408443389252433,2416692306082340262381890442066,2466271571725911845520245134163,3050424501049752422387882791806,2466271564641623431916009689983,459410703171527897864082306,3763492480381300654490598871939,10385851615283155049269660640613257,393640733709195,3224852227480261517,2416744296976998177242364416912,547623098323858,3981650504696468371,275160580959274943604685319674409390997,295005647258146966304592796,295005647150023187554440093,2476113429001218344078231376799,2535609513437948295185249833888,272039746142385536235869091,113023685540,468448596136869,2416686261453242209024809800614,2846466286233031591,36750256177291491480488,102821303210,3793203032468739777818262508459,696982703330798930958641585321491863442349,98526663599,23762234893601007637427,27894593875670116111287,102823269305,696982703574227489305465317472948042208187,3723878398533872666537954481093,4248716608564269051576838263751,3405101791461774280,309522645683396082896180169,138856662036971860673801454674907067695233898451917,4233764126655845326,77833704934874751861622111485868715224805944103888,297428516934245611226207185,295010370129103360006689747,309521907705489559727772629,110339331030,3119755196439147967406891865048,110874170329,4110115682525797128192438309850,2535609509748563508814213518300,696979375635865440794415236090391373353949,890609250472927,657512785384416,102284235745,309522350427347328759075810,115168023523,101209379812,4228957926297193634582754235366,309517775202462680950510567,2535609512109710710468713059305,37783526058004213339115,114095854572,85080409446555293239122726224929231855,112486945776,3733781919438559667069225145330,169494257635361510844028435956245074931,3387146614605051960193750602740,2416692303573204730794384954358,20771693319789193640304440762831865,25962752021863400147132921242686458,2535609512109782783455913776123,261155133526665655663465468,2535592583753909079911220319229,113021457406,102284039167]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 31127618492450973216901569730428811230133579076344225776619536036827150331154846705521580291052788339402503005046349284158283742017480805348251155246629501461676191632231219774260050034902886672509617982146646381884015300187796170160656520972050038003979595210326093328005430019733911068320256905806922491965112258193973184296631042473899265475406571105261724845555293746404428703518048415297707526716868485572585961929890788185299191870283855897386174735412917773012200440945159029178610393035373592279854363163724147934149879086252802393656583869108661190011198264389126489770108164961497633458756263029525717259378180785885601448626440198912315649097218397481665401137136158281689761835595410202416538515021239444075574219123650960158525690673268528637714682198658120372705966302273607328117868703936167849844101159249074217758071329950909364190422803392012971099373489850066721206956589609631141354324021617177809649291173189952075992723332712844945910840311342208025441089988353813922147246546443362296959198439543945644597158896009566339320620178826768216158698307701101163237546218116402600077212683767114061398668412653249166700694771914304163500509668677348928574629985889353949298831470327508577055948590026869832489253385677655717206405965332486653889136688092684464086929333657019510871927238607137753375713962800423529381448472998310549422956724071013388559384627664842711668317939195882268720855916338429261577824091500255602556981225455492980869345505590321677262933950411177587029711742146650938841135626234044954423066113046710625948531631720557596998975111811741047988780730007727269595081590401909614005650990585663613090879541878215426880101493372509657181177257796665641361547637413999860216404704281334169656754895610450898884409224873448609571777851706740952192645930143846174861186416977673005027506796557125927689856245791368660317535722624554773109902176132463387198262673838769333240940054453787886856050672503324087546164274147268763699607394758012122016051709463119181112881830246229717081312507462137277113452134275034736377054713421535595965916256639558563449478080340212576235694270135308410415766368820155987219586683025084677117511735353120622100701210819390011405997048257619567256899614732806305099985033169577446596012680577720158520245160106351160481037118174923357540440841099652167170884563692225369495686101896350873493510187825328166483671267221619865820507500648519826537184551690105727182833547951574625375796164665762898920825754012898955140628194391724980750515113050817630395313936994108909758367255267366566314757182328815883857165616542527280710868117223202966723683796971240091534673052614488428765749411142011477696174940368758034292608974492092468526173482533998002038981470679432532758138342339658655405554569308824914253346915242524495025819601871864050248851191702748583613118900644314867454782491817173452461606718356469866670304799794570886847721030302054399955257548973775693565308782644107513345123997475507264712987107222175042402251622716175289685044206876426591337264863684103512079375155156381761811786722784082444110489767896881634900932108650397061821065032544747328697966952932956110256276770067271214481375502735363821728874494780770576843699148899031836246258612734821709231822995533273503543106840457543749097920041881374680426225084703787253379424443677128024242557818473477970401444202825458650646428410364503783886286151161368129048941354858858334)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309522350427347328489657344,3837500125806203905,2900663432448316419,9500972340921508462706358147914472418739524614,30992789678531565876407676505527303,302259202013680962824377352,308312096280054001072411659,301051014243997462827766796,27585552831790244359244673040815123,2139420336602033732033748538391,36750112053307322602521,295011697808224134318658586,2179001774795568617424694121499,308312834257920928134239261,30506001942105612290022095569294366,301051014243997454774670367,110876398624,82955899937,92084540451,113022506020,91545834533,3909566521305732135,3441099793833661482,3909566521306518571,309522350517476503427224620,3333000191993844782,4558164037853516847,20528274693979708235415442967008306,86177911859,115169989684,91546620981,111948764214,101211345975,309521021829358088429114424,111946929209,279293744178296237845058625,111947715652,116243076165,4288379048182891887775764714566,3441099793833464904,543216461878345,3387150241382510804090401526860,538817878430798,309522645665377284733539407,538809288496208,102283252818,525612734583894,2139419128709628192471013135450,3733769825604958437173826884699,2828601454055199836,3060342529211794655077980968029,393664624464990,372358007887384040822150241,411048357058066173695497315,4630195248981480548,3981650504697386085,84567299174,3060335275214119078536250463335,116241896552,110873252969,305885389230775280165590123,309521760131528172884661356,547622561387629,305894982708713084797326446,4053730104537191535,36601799413621196592243,295009779743183624014009460,3377255188124370147898277368950,309521021829358072054551673,116241765498,3377206820907361338047855203452,37340551996459176793214,4269795122701571200,308309292032646041167402114,393664624661635,85075865770813903167380887598541706375,4110115690790947402684741457033,268405146561409287078220938,327668424643724,2337496786336146917072230192273,111409927314,91545703571,309522350427347328490181780,305885979526554850129712277,2535602258555117275268959966358,30505982130228542035220498968515737,2535602259293131199588933604507,2228519375481486008107172140194,309522350427347330101253283,116242683044,113020540069,301058836167914263832040614,301051014117890070554481831,229719520333741153487623336,2228553230422868340097043961014,2505891698054791874441326793911,115168154808,30830530399284500405357503316923578,2535602259293131225977212671163,2466273990020489103136084235452,3733733552221550857218802980029,696978715159736631650144885105955707688126,295010370147111160102130879,114094937281,3773371812585659403318149387459,3050430546416612128104173409477,4323598591941186759,18256347678913287934654244387067082,37783417958417406104780,20771544739177414800245473228100817,2505862676308218940559023150291,25962752096817538851017276966016212,2466248598445738116050577986774,4125695326173926617,3367303305168825683815955043546,2846554257901982943,253892933046525748413991901729169052896,22717170371062338806881139238245601,4017683700299797730,2139420337929748923379275764965,3260977809439724774,309521760131561166825886952,115708171502,2476164204180790063686679860463,2060181287704392399250813883634,25962752096817538833002884093711603,3763492480381354750471275681012,2535573240645719407059767661813,305894982168248144163706102,696959437215928667055878524734971201328375,229723652836803212342007032,696981374102783336584288512231770889917690,3724005336778040008708385936635,2466248598445701970702373590268,1350402613336522243860871153350863326156030,76513318143,2505848169197843091267099694337,538817876071682,3405119383649785091,3050435380791725033106872866052,85080409288097755299539031581388313863,27747534777405528507108571682215176,551988664079626,305886717450398385488663820,3405132584231769357,4630248025539613967,3367340786149004507199608329488,2047364698541441415170712255066095569474833,205376111140952779020607747143664014615,35274390528624593081627,3723869935315049428411557352732,2525669720331436369244125238557,298640689741153570307314975,272040188053505202720511268,464033369691429,3405119387944752422,4129922732009881355036944897319,32470161110855148246312,3367337155829698741366789117225,461828554846755164491027754,305894982708768070848746795,253902021312825652406752557,3763492480380868238557358757167,464033369756976,227301668694507496554763569,301058098532389076026004787,11285532917590704403114189287047228752921433403,252578308395567444243251493329087108413,459410703171492704633394494,305890112173789270858405186,253902021276796855387788611,2178967920740494672309856376132,276877220307995825177269580,25962742186043669650287302724785485,2228553227175755047148752344399,2505885651211994240328923125077,261159413819881673613481303,2047288275071379202564536148503400390858076,212689218214041012613627259220384552286,631625224633317973171051116414000811087200,4630248007016650081,4485992089236018530,165507141783267514213567019254441710951,165506411458017094789034281427580097898,30992789678532008598230261161760107,29517763210385475900780,36749247195020614604143,301050276302176912354678129,4179382293777139200836807955826,696959437215908858806324139040344103064949,3179184782133857213492353766774,696981373615767782922593417164850370844037,4120019211105230444888230466970,680645159762719155577314245507704389571997,4630230441943569822,4119961171891440947641649993119,3763492480381300654496773182880,2525669720921750189614031705505,3981527350535787940,80754968555388490218468937678301983233066477032875,268414002115584923433702828,5709649634588562268607797672161985380414723505,102823138738,168167706273830821572112055185643935160,80757600544266084901756893431337685036722810918336,85080734143377154207030551772196115907,295012731600610368238523845,305894244658814945802491338,4238846938763663436497638004171,5174273838200919420804549104320636114019161548,241813648884704646470440398,2846404714655749583,276875892503018377040205265,2069121502376488532259658396730630276257234,189425375231147869802389764286326642136,2900654636356605402,194659638096833835732833755,10223433859156518355135774653355485,3723878398533908695342758237662,308313424697861878548534751,309522645521213707139388897,2525689066391177048127171466738,2535607095586705494855033198068,6277865082452890727866254570046553826132688766623779100155,1377629194755551625061665292021199790904831]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 334505502992888432252291858637279592982557654178797436626159375406561667953639061882113552044710271504900200256794606658252845173904866465630307136628125568950614646937840393929805261879710888339070171547475359236359903632433129712290304451826137256310247894445401678304710883586167270988057814683594521650642111764197713959755441684830826740340852815247960893994036836169412804901974905876077246668415555015356801912555091954108507025570170700495592296944720733937374247057443631520806648719697567255845242431034002889589715685500514140365719059176688290689491176508963862467305371156238857361186754181020128536763177287855359760364763489484982507494998714033771586712402649538544188804529424182381605573907626435965733325716344284669372412500651483392912250403143384485533148997774088668861008890425603118953303449969746858797407681416020416343760896404532319109953972203007355803813024064277511826018322385132547812317395961145777606192754149089869986218908028708804428800695192245843723305649166964302176079177799028100015375870330644486565459053332892458217955423982575816639189891325326515047193169942367004072464515560255364487397573405646308647221294714290599214853607589669899779232623817056973443803956141142332426413002004136180966066858257831518072331046263809490735825846768019722963368551992206037033646826996470236468947533626476053576113599717598577463372162718536594729171270836484086590261889862096374001115931480763076002538676390752384108215485732017423766362559557663358422348986288494938148449488901429397678576518518021680553582052973065541785411807885535240410996703036129498781145088763987442526778518942273076395008034012183937518808243776907755097161927929360050591201978573765575504919910521766765300004941801283513102734582930958779873144612856278919846602947668444128848679691600423615320540321350147838170058872753790902644050050364227443902722384237711140004221290741465809347296703274831905369737923046482985921067522475703534355944801764403852076667603390584954304837081627291260114881312043943907619280615423332962041398463394123771539505890418458261059927831527554686718454770424406874236060124957465039051325901499994730691644862082933058597362958238372497146401475253321756947732505399160629395411667735183175680675078085351241591889825811571699660538211333522838299579483010358006582607571841542892162456424650612556233889137921473957545251568925166136713985931337736193929534987325489179016396230318774591458035618572010469279316622124403133292048405534252059035373431524929222161666700058735458948493345160728460390676531676909178428752627375874448576365235210737630192399712538013668857050837645979077771316224202427196254627131777751982058058318404799369454162944513783522854360900817056449257329944834968671640843743742542986345800278606098768710991371063198085129055167836326251244433647969088457661333712079780016284650538694294257844180693959945693289264497912292236372505222010404561286315401024485840340584863072126279079406445551649514515870812864392927038617100664230972322296841389270140997432856228556588383732862376625783620463681184220571761683655790989544918383591489847294226022190301603210057874986051999087391167065339166845963695201685218719972474926550639676601203243544616222844313856821199309442962263532063006924787779026456030911277458091709618299535520838243327649846874550844935385820987633258309930758189157210861385598576212837094744377232344365777399925573355247020663297836287704177226721802485235774476912842240370144731678666049686637288477725613156804977512637910116130584494290780090897181607318142779631877830352339188481085315033238915528002167359108532355769547526277436973652839376461462391746263590580049676689036562314)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2525689062996543793000386401831,309521317409670403855226408,275160580959274943605189786606227822123,225986204245488758729491309095874762288,85080734133502650473727616095751116339,27666474501114692461457323891496507,3169357432705607112966095771197,3369037809536079422,295011108088938316237149760,20528235079903912113953252200715844,309518217924320462598313542,208701534226686264848368706165713475146,170161711527160271948743985524848072269,3909592909584799310,37340479921228655138385,4125765703511381586,85080409446555291025315261403993478740,3050430545678742395942117086807,32470161148255189767769,37783490024808610928219,33208156686498232374879,25962752079892577412441265538635360,2535607091159018465829089351268,4486128434318415462,3763492480381300687475947509352,295011108088938300935804526,25475914766627096899847910121707119,25477232093217512236695174521984629,137391368826563236611189907637452543640438066386554,137391368826563236611189895547751625636377290086017,151276125046607164623953087647121584908412821575313,33798488866542829999767,83681005232346111800123117391014595427453867038383,33798524890939925075632,10385831803406527768505412305589945,9220166714561269996219256629234914792183311643488265344705,10884026937243248534613395312752691284942165699,19960208737324494452344765805172422,2387020436816935488611519829704,257530865419563517665384149,291385068013400438760281814,2047223800130499298846135365848633000629976,3119722547176363657377157420763,10304702164991478401066422056654558,308309292032646041163241210,1388479008453439567994210386859676165347087,8519565311665265296973209561588806919268505416,2535609509748473419240485951306,3367337155829698741366789117771,2535609509748473419229479868237,37635573774458804377423,162184477164676966329528653120705009489,7700179592930818284975712998420560121403154125110058293076,1388480343035694342769110726371944495355749,37635663831053085710187,20771713134087215055784415351215982,1862194606617215119829089838757845660374896,302259497341747723753035633,2476109802223597352983478245234,4558172851126015973,3050424500902124420003460683750,35274444571820121528295,37340191303813672114155,82955769836,58490900147502390790198005455852804078,23041728506161468258095874416711663,696975387951878086046353748768245974439920,763347065630008483194658151944827688397073157865379825,1050918904524400044521392013726347172648954,3367308141019678125708655859707,2436534410725430145578361460732,864220971407358,226092300171003297240422399]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 11495051728811890208631860749285225826943852511460416821679024005642386076003152921991336509192984365667345174352699338466625832071614144756929183891469486241081087439006663511165483914986134565504387897414764469206566432141423750082533644724928486659890739546218457750872023999737443021678700336148483638651440113928314898731151514154496260778326084551674427914360219517048013740508200804982825503487599453708065223880997106503418388191262147282196200997465791197770096056787051293380267086316271540018592818715325586834571644564513323168572648447233935118628276690988575995563282018099612514642971605117561290945024823972069167510636733360725228198151692080581538014698464970268203047041641512366872831865050617021478582853178010772955550446899129983184657973075728945252098425556821813205129781858433487907469232994721165868036131647551981670746545258240535527273029703358250519953463182679520329931124441511198575039442697401653819743620295455605629699427941165425961588224738454645984549038317832912774702571300193439173867142394708665278883764067962760597541543851404314778788767568102269827960580040328327821882249841784817268760677336080579173566553114321879670636212573118912030428441185523461811146576888635708084491900160288344099357882900198548913563875985373155079341926262118468901488614495781153601199897559348764630334594346385770288101377497785702033027884559770466410663797158645477050520740471682156610964990793352704071056131913612143544151820197027734584859721632863470888024015142359058310088335396755637872825568938085575623979871462401977615378907527991314884889355849050902418584817972909579817940076951225099404681169014422039395581103182934513735482030350284900124771158034728425383066696252365518489961159658927394294706279010719769103242061104071749442557117833537276501943181313099706283926907789133165478531018312053754193027672435880311376880713566456731204350024766932655520277262454812309853775658044242917927320048398045721330237554200991571047865913742136046590805758945416411487549630876693461674737344831412926511504712074757845013690149365836809124617920161797139992292788517047824045683484584114670464236530703464825700291065756894561429512718615541852282450671762022210615380219551595706194140888407352797471916412984430429923213619459556369013593362140462024370148424274665755605812225303135927834049216871413239147756801720591663077974013521873748389602264690692292429294103679621757052073431009935455407275170457399836556058658008231882322133297305491806753847201958168972152107106781411250619511429232236439313924556079248307357382252687149009851325611332734737590063725642367561561571002177077125442769311888174343323657705578551536521206673647097624056951749580521352727969647450206787043987184447588675450471096095051241872775234036648238891391236854576068501885650287263345148653207041206296319032803501157713442245877614242740875059691836750889104756600322634385127488037205060912320354821110090550650131906146648216584824)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [472846642583566,225993748123297664182642430146966591505,4269801720039970835,4558164054496516116,20771653705711036570010122649638936,23041728506159402222755218484402201,4486062439458412570,23041728497696921485452814261458971,20771653708129330787032541903132702,302259497341730100159813668,27666910216103932542079978219018280,500954137036009880975372828121846432438322,22717170354137377332263135310551180,1524614558913474683103209827691860658264206,1524614557614944906539621125509312399677588,470613796427926,1393964741804221002479084519859043618003106,696978715322035523773821349377396588550310,115706861735,27747594198527414205355169770412202,128285999087451177309632143056010090667,3152895787706751149,691534195341890291867647561496891753109755,302259497341747719458068732,1020757327787148053724497250348140473813813410205931782,58441194949686898071914,512428528081261,472846644156782,163513948826715592325604758328233826674,2535609513438380744113234319734,35274372424054317783415,35274372443847674567032,33207039987321870981499,4558172851126016380,18466410986466946747482953167751821452758358404,5397422866262004092265109251983708565042502021,30992789678531565876372492132522374,4594223630059444616,4269832506096916873,51428221706615113706693948881655372661373476578546610921314698,27747218134252147841420,265991427100954327112653198,308311653612226236653705615,19797890041791246993900453969009042,16771385552043762138272065225994148315955730846,2228558057861086761056303716767,19554471415985302552983754734672291,25962752079892577376412468519672228,30506972598331164416485735880464808,2079954478262363281442927647145,3723877190198438995841274091946,261155133526670056931203499,2139353838155034741221621406125,2535609513438380717723344640430,25475964356764217491943253638814129,3477168185889266098,538817877645747,2179007819424666690570567653812,18256347675286510475810356862949813,5397411971244411974065468938074463488388405697,8519897429249222126590923624561370915463403971,4110191854149645906175587260868,3050428136091370625695794993605,85080409288097755299539044776333154758,85080409446555289696609179166680160711,2525689064472805861821340195273,2864621454982060490,2535609509748563508813944887755,1388501613280131897316799960209858813893071,538817877645776,221658145004654001371781383207566547241897266614423679266174715889383882922473,151279871043618473493724145106590477321612292135408,85080409327713050205361769213288126963,20771415989786255937234159414188538,3733781910583041524623105071611,2525703573353618755830309886460,20771713137709564340935608395012607]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16210868609897086544018210462170684696861717299678904682684374409307310941042002544488559410945504046056438946520946270889553014962527165386371880870384632244054336330535573147805100617182274731501730512200497991826704013369232022850676335177018807590124958064820453997580690202298949199970360204115519690996566141700939372400731793251019391079606237610962364608312543998799242848055985543006998713956537453025579254818189192368977075781429181506274250200823756303852638585154480101639043381895364547563283990848151254120421940682428894720278539427117272790254659482579285416534992026613250867566692781360084894990861238033088449778238497956793550740788822697525299883055067223354672223339752285046186378146523380395460652178951920853493169310890389174715439940077484909483766723803481564093068593363597010634386775881986998074882273559752722186999596290833783923176188807339773730121447241667496103225144744208679346623017143911415298767699489876830491213526155924180636274621423067722605851943252927208408300979718881853037593399591814995318709210899175587434829474500462369566552948842510707828681811424152808340955937062722820307339193642538611443489107049342154221813438794005437766084423623920847157940349248317830702960876767883259615897542487527182569957711210634861328705100246640940612503868902209682027659948333633039082438552647585760674645586874450092718547986317367605848037808683751678820094862617960885568097592307111666433988100776660393199106513286613273055385335034674675300896896394349372528651226757990584405055949719487612801330045634371440317902185525429164902324016900961103877522682052774216247113831607898016562944366996356403894038358974450084886302602362168065437731811234767649919093172573428487075108853471840286842006798619488832447475982918581640582714844377506321564075689352742711344316895517640521339390936459764945214042381830661356578689206369956742852415813353796333001607078846825540562521113739608425574721170401738116829947460127375353075254020214398673145094994793616105628500314201046837831931650861731081209805574536294556452777701628836134535916921043070959742631383742258239323339711833632900958762766689678020796718517522416989138482751602872239554078690987979347666097493840305919889427085374656147471081120839453821307395966917609398368954466805357651404634849935363105462175290950142814412570732506875710187995541919519667400498038652256236512558820330362989778555729715002397295173901453282436816231599784335638603521741550875843792915845623032036029754103760281969118855447206256190479126256010121879940234599131403672973595715297409650669711200742787230191671410891341174702397124271801539375874893485320182634029641723187237232203564922836467576194387485493494083523420109143517792314898751825284739170709178596913195389822227269674519182888583868432059785601620400341329170699540575628814702993125631854319369353166895770045103735906990119266216695938606481698888085714191364848553257663969397696339586393071359697237763088123027679065323643818285434415304559646378293610232595750653)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535609513438380735317409569284,631625222767078766673821750669588860377608,763347066076045211096823171440007174093295619774519957,3837508939080604460,265995560126508718927518510,763347065942240736580865681102878890761480998312516451,20690563683795981453724519863491433,10036386238300503490215116359327385528642214774,658845155449624218931520975961655039794039,763347065942240739248732750347722562766575481364454311,763347065942240736590195629139476210277265571798621135,15209739850620408682285936955627833637412150233,308313424697795897379822555,500954137198556368358247550684829454343138,295012731618618159744031715,766340949771435596578432175156515733996994796341599220,4597090561236528538853717560708672259612896341535485731171173629729791]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 95641159198920280351955836600498091898023850189811155447406294170328191210790600247411091957864225590874156010951136485605677413665190966934409110145663322531841312458526766310536108419300304005653176601468336372541082571333015892549114505433203629500811957560186767671333069978096448200661444610194870340938779793187935123356879049350085283302585620510473146399494821908067231109853290020016761373566385898583028948735655609427119458818225431724382168046239725990932356508549674568424524840155723535265617616037239854491585953255446686834237077103461269684724140030840534712798868697482303274484452096618941189610942238698677464480587448882123747998616560526472753330470892894559069780454619137310966752790276480412229106561066565195019333039096837511559820384695699184725490496167906951153309921634117802801540583799578890327648693051090580682018690279141546628127192415830039470848408584604472451626190515473803260268497504223090181545223420810162683522749756623410125731241289629752215197976429415705302747573433203380674916824668707649246077684495168280086683193381974807822842243516122995690253328240765819442152097378027911319504561777643017506613891436626202309161485581921295336632242130449175978116912237549710355118445310485784277027879128215180010024458596482226811328987350941186538113844970027919186990592163864972057885283753951283535787130541993016241505117502940895621435351976767519227200408532071771125026243236418652887845232487955464033488301431646443813201126789852666044105469518521782944365196429757103808159612877427195169733742296070445391232425942218048527508016944227318029811988413856429299504362472770853487570026530039855901939153386843941398943923951589936337313158025002865065882256162915363334606398772369759599555563927545429980473471309136068615248318917238863285648909482612412691192589823901495224287344638266404094203244107411883772873797311943638210799910445990351174528053576182549266547097588394864546848680870031042297556750735871805286881778005393125936101454305909316687536900811253688665989436627643207327489275776135020675026474531484652484669928249461343369008575621796587522046821512531193175314536589319526316451558522316292501250205788342541033845170032369123133048178535898469454514417806760229558672080734870564762932696171970252008112281943181390149075524962290723328587314932042183704876481078525300207603928899658269104518579076856361606106950856522390346612005125119488177652579416240490728362111411509952684089925911885535196025718330811995820626919512888213685613381967274973622137824821303461718395170478038461812706393414423157878803832840842127668616969620736840051865264288106469649970478263806503955079343171632547921130946889101575890036867652197202366920723272486637242411973396183915249165247678877186643974777279388694638962024665842472)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309513495017317664118578279,93182014782075603183632457604975974917904915799145,2535607095586705459666366143595,5709649635920062280537047598425715604206918765,20771713134086034446171294494170223,19473341764272217500552294321593456,278086736225526344729140338,1393966071762393449945506189550689575050355,2535609513881156660471224081527,2505862679702257599573681904766,35274444560822589332761,560817236548890,6253339157256301612997570615034666475915690249344757833114,2476109802223597047312802487708,631625224633337783838457141342288332070302,20690563677750319049711083023441314,51227354376243624196801421018505574561010770841613477054291401,2416730996873926539914798472658,1885627966450498521698982695337182535474857880190546046122896752925335924689648339847435140400246290477983213919646384896773913615871]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13236293351911192880370089016188845038874629294693334142673870463477251052134509447215205396737856585643554129689409487160163797594175954075451594397908899064611604475752016359020071184551990136784539918791252007579499921963382783136158308476975950820571673135385915368462165245340801463621392736688878264964507283720861704904662198785092147715310065434722913841674693451695516128780540426715661507863745367695865122213399823100101747255347165834945686792471846402859165151967646691088751588123341942693446506152262134899165604382690460519739983426798556676204300626481086079352772410577562081876689841721415488170928809319606709981403083765333459301857844351645601339062000629960110456091296687095326336435976368193915572247736941380508658517339745762091169154733426336936026863620056893037484527225391563503078712994923635225113926987072112789549638732249296080912095726392219173588318415147169360348627892812977905039287002920540873174835991933638922265926638004727552914379678380522766993939767500665533473872929423188048722654570709867409984008238831263396334292469599857656968081338936134636784746554213770685565396802330067481714377577741287863631873915552839942201864930418105822911462171971338557649083431097625163072011586442267191895159862246068324882826449442686992066286150089782203125778411082147421626099247125725113664852473295585238517617311355931163821997387070829037955841214860989794898111889914347273222381234023415078707487724131327124985822612489977822982224248218704827174029825741634335804856926408610403094373799529239991333877344899766167104064834727033748230252271811679639680814746126586793781276204437100730176065588661292916970427437351091986092677483095589431425721810376220341110692503270063680388583003576716390776385301892208567500223649966397309805005404795663514109789465004974400851123611046510645731698004792293226163875812635211938555587037891046406574110592232830151021765204555585960891452992243135764956953502994997518336147871572850233697873764553933180001189569713814710685306554114938938699798307112954996480307875335046128075319472154358049121420639672983456845517789914465669969579758820060939370081920840193968868148188161884256716914246399406826913295507025132005221758622556009324090936297668184310181318685169358065984970387758128905437294001579549947058988016151645876871093676996326633881321490461962517205804291460545955531809635930279815631333530456008546923195832640784433112729738625411697694304667168769319691861112406271586395943745279466649724543390556876242085115284664754664005882889191519938436528277869471562869870074715572456049292042461654747149183748102388617665009236323028355698682078421794498029076091997468392238866942552978776087524608643097881318539363744425037054867660017257038532645946163582434569184874201973527549)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309520579431803472500268662,6253339157256301770888588866350113522921508097685207949001,37635916076618324090573,169497097677846010301360746454853230304,309522645683349901532929774,37635916048028336594672,6253339157256301754555035254145067276679526940960333799280,51227354376243624196322300787262622545915867426850464713973646,419654487589653147701145985363310669152174249090939851824272285636,51227354433122712345724849574420044689607708455272755191488469,2505885650621626493338565353438,8544987157869528653132024619104343173029198235869571880020381488126042718448398327510200826535916,15482517843997346044036060255373854441911688497681152480415852112075721829377523621887]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1826022552348223000429324313160001669326620270200873729254211972359006255086262398312137401613724887618694978594288298963990193615353517567833535644032539527486861910093975208178942733629459038366188211403267861033532607104823561244950777240543301455926761823150542877943520390416464464132138554577150140090551094665775241838680985933549351301023233439470868195721576577836405621182113374391495361249969557484257649634923179727042863643273887692367942258163376206653319571405800002154638097020588285646904812739956649927317129871946640174576535625820919880096593170607609409821382998728899816407524355308213188110096924582300236828060886739415491277299211263260245572344503038288159327145657441219001815370143651865161254204446281456240645897840307626552776918236052911118499422974042925206153723104689884024948305267496192608559037477215323050782897930931425433479600587869586315025599441457277679787958149871992848484735962856206944422130744406640846970977040859610329896282238596808509094441703840293415905018532889615262165195091586996268696404422655790345948177126348736690112224817670582008578467054514509868339993572398731093130863181392666173851871520897600206217760108698515232042103523807344298404400244073846995708688898316796879058191956396865982781482850678858979485775429070962659638066709349423980410061655684485495431332954413546292476137696450207310704937632658538593096972643544377192502212679379027363461220826900124789321403611586033225333637724177109016131411740853590346869164967885463723645485203459148381125147700337423175608345594803660477418329838640929416322310428790855508883547054158244082754661866589122740855416586371020381747547048313490290096291182857831332451597979266437406045623183368226030288167830978698084160505295505136770461232643156628004579643709620352662236154964776341961341696129540256080957156370616053308072620440954900500181958921480576724865647979985528399695064748034764481678422301836725944103164764045467941555085988309815872678207708484569567489197439897145267598702855303256361274800516592572579678100307565917303082101797680566706550791150296671758476477674965408370172737276752268215576726761950306209479650302792573366200311517046852896628753618522825343803185474581002788197688681219481281853928549083454031535348685831007099855257892712490280670210802492765624326568022760541858347580997558087752009626039306410037156300946583472787897126151127299388204248198419053007326402533901238102526241081425311676907133520823210577673156734124763709201080729764337865289473999118431404842528152258972990998295159574865354573689496185901720561912187646905032903194408171306385969873724562742447722540158743736792296758015257554625528968094481757879401349595506031323283216041413100575868139287868903918104)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3260969004756770897,295005056854177621121867865,37635663806857926156406,37635807867068273139831,6277865081356184566142751337950961747344009166211897368727,1393966071762383533127007692584784856621266,763347065094763341280317092699963187013885625159426308,36011359356102146695437,2228553225847157128276899799310,5709671412660369677701887191893856704822550799,295005647204103766479610128,25475914770253874358691797645828370,2228553225847193157073919123732,3260969004758606101,8544987153392101593004036647118900000935244780642722893870628637900458960702864690008786240414063,152007589652457156501589657035448080640915859612027,3763492480381300654496773185916,93180765929396965399372441587952524226591669920129,225985878875227513291427751199857484162,3763488853013113595306513899909,8430667247133718657645602095125535509067637136,41525516543454031741221571468863558953422530574655747077846786714313302429,16772022499487229543104469770582475816322146718,25962752021863695313028309848727967,11374605215990840502853080362509074617657336228,15543241068267485345186736448781031075102973816151823575048372172667159510024408572334,83086567334035676691604343548650594737,20771713135295107641551540827726261,1529994602086104729265390968916284338381244,766340951867907128964547728118021031027157502370816494,763344508180647168874503799310745214808859887660933631]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 39291354368096447620685310159649477325115669921537328946011159811738865739788594336429018907711731265444518191532716911946108944627763307612100388737362290715095271121501363199708083084509358533286735886129149895155949660081897596495834119039088502380392002822120758474782797990104669228514524928968326145744790852999714500192316485021472805225251242161227359491256353184185610220690183179151970178665698195591608410100491899112726607469558858422918291877860955501061351598128890008000459529414189082346027117231757152474504820122108346963042735267946802548749656720943731432083356072108175123212190949315938269635964208720409661019068392485103151910132019477956269380613688150701384245400532820170038330569256568018905571272817200453281879074320873739552953986052905406712954420405489069783479787340570279349045100674272960431581454220269158568502086782464997128954004369562254434687606212720185935774008967166217900245724047433675568865265726319899668495841030007756535927136417117585455367749945062843841270398301468887881184804409549032207987081213308060378960862722496135245497932371208797553002345264741233965901607347829263968637391543530168149698881318638163702494353595144029809914295311150493959439120466587242682355226224971564563762002100943965031296824732966391016468067439635047865493117142261752337061146190037376608269644143506618368960454461075263172555649912303596857195302640595915057667422904806815009267227629258301649066607411666671966995521700707444730372200629847777256860870906630646510887010603002317273635130995845774683553728738016195981493744844188168126385257149454155502458874888229713453941784835704341708772242051050309485712922455144892750309535233427764989774221653682580164024502543764177754132742537443914069918550293958462589954765333573531501240897755725765473637140562585201990183878305424414719198849303853672838155662238768012463270251519089908848855249507518681396595180151326048324148767824424977451386350715641117134018722505719552139197230170445865960645449137955056607895591428921287376246356924752494174598783451019971877842514428679792839158999823019485011273198997293843042774321692878659249855093561505933451888745262074605720111992864189572992543616886189472209327219949253326740214736345416530952031102290081449063374221425534281309802317636351761632329484994168366275394122029895807149823662997766673804730859706039371034523911747533566247559175900172541114496326167912622532476693872219797292000179193171686001846712550849324851719230269396272609041301511499611718120445394697419278135914174109916130361329816870598114701891000532128033290196239331617918414709791672757600234866713543180050907947344316996353566261368691348822874381902122744466538008832403773783379720370698158981828981299482638377110740207599336683631075615546239577814245632643874242041832)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [376352563012085800586346047796922040014873899791118325046697404890856508924426,5983536130425501571306703371423194956763116327619963429389,1128513115656149547521669260328633063972963357056574034,1897368296564417099020448951253203682880846475621921602019110405267140874525516378,275160580959274943604685319674408870556,3723878399124258548897529209501,1897368294466164786150443977911169145890769819710128026413363671092849850811196084,11374605215990840502853081248529367464573346490,1897368296564417099015828293235170400057054380235428869718967932411254447165023132,83086567334035676396096139411508339630,1225123536183111917963627585415718670869425,308313129117545159704912819,20771713103860527412232169717474231,20771713129248412454085742837113785,70000534776884384425030313264409233227677565570597418637564295439128737293196776035043272043481703397,573444381025813475814036371575050081102071142777104784709990088842992789931766570712781026921030248178687]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3531043031556322456752122105879037142540123586913789934188490721353767750956981581999856835350182402169686544716385280157716603104446060821413257980357153521745793476933971735224233209055731528708435203163029925458385614894746012284520318227377408822215850686272706810301436663588485724306710360768088563235325375413638429979734068392184390189556419774706916690174837769258445806410455028279919540203892142481837729979773233971470692184111662753431503674823894831418938277790462879806445861298090251865433256148252008542590095502857987841684644900468265002448348391643927867471395303712975458526966193058506411870676564327242022916324237322592343829688399726571827442395597593308974856674027275949168428518944511295787585953575481430409363283435422702374522299267874490907637210026755853599000006513038977353525517843042170029949944627678542482425916091878259092117792713632208268438291934889151861609582445739923546907172718186964097118423009333303179910128821832083361541720962512860725718276877397012065395046497024417267281395297931164389280997984717378255823973757383122886703825174283834573744258825097365258327556452754816826596347199888953953500630414025709224932328173403455062322070477686031306569973170771142471129245072441865921139971375223817786751964253404727471833784608771684767984666516646485168430308896186390332086797681453237099021010935462283426823632341438284095871133227248825711980308036099453093283763264152758229142687193888912344090169986220112255021118420851247307009365877958557588412378802778893139999675546408878629271779386960038815978789815818287781427068617121423364809324594850773234675501906533675700575422816057096811229246454527149238175516687840430878522225676446042182493107897779681300099453479133504341939851019520310442097381706586105731010982989689877978966006965739191442627468418602097907013804509497624796207433377555015843229311549120648095095676121661644466983770194553322800348013276978390141866961636968516843335901317744752730657189934330556404133770455106134516100657643679713703417282581564629129491345455581014977314299098974516539188780708179576507227077471960598238849801726439295903828200417396298078471587258446144896136358600912949844190054390938135792074267321404778619206398679620864926940369317837197395741814421624733491555845778419389782417593906263690343349834388869182099044164608746541127998879940427791242219996058200756596887158011408850541825080517344369387015325472092529747224994872083666834701538984976033793392452534226527808613450443333202833316631121252930412267061857989991318669107600777403664163501371393103915238444105658339841895930122541249571525179636545152177064838015867373901681115159640939473893316731940306757260154106810225521640795285024651534218602969251590014110685611932925268350966666674798346872)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1889951270473348696783902666947495170402580806817422867555148840993042887973839932,2525686645587860659281306330175,2525686645587860679074663113792,15543241068266822763902783748718131277814654087906478644490751088916023669623693550671,3693384937730352208,1393966071437825365387176421834016080831723,3773395991840173693419877049580,631625224389730959715061641844788934124794,308311358410295443220342058,170161873994446093104884662605880501551,696981374102783336584288458179772825970059,5174273840196303125204644886426800130582422925,11374605215989866659956165602449433987077776787,15543241085455704942577025762372868607936922002784501970678492356552823443285516363232,35569538438201992586721,231612340983602151387313897972337666256057483790867286426746013466993074152957,37635880019229707380223]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3528871942124883699380907208058780464572635759432092547468110619576709725331993725124075959985954690193023208261886275027005921783288655247409778877443930070294536673778980195757945173538857228797719559784227175916560511133701085650862543547146831046236599777713189539326051941545133602973172304310053211259554599812928973361123718659465522746651504198028930438165114151396643036187952199565193103812518921311380707919493594762488879091393979419272794381746624045740197292714668308021535160109243423872676827334869447436945365483787349032039818605642552705499755592818969533956272795428748571139006069080305706730092952770057382472954184632486451317848101347244706976334299926339638183536622076966061181787860610865580451377599214402753374038976265728951099829702938599720676152812377928494698405016756122192125847120723844368580430720592416507980698045342235372475840144845706488877395625838396861117898364881822462224715140205466583081397124791374607294421185590910860520956832319442753839842501417833532134213045776776621325409169553049885421290990672412753220841376869617079605667628225581299989216927356543439377533869928927383425989096845388838500058897859646516122602741477662317838822770784127767491564132647120321350881203928239017611218879482955751514063484139290145630496700703762418097879317688635131600356752270020358810906196019274781405666863078592212235251083599419456926107390157109089907922543902893291633138535683211385816922266432097758466090440615787471056728096353104602806572059658209081441821630520210627963831474447434529617054365856232397752902897817613704308233401711457434791470925176461890065781917689791080923201453415369253185020726091839229219157077059264783338626458410165341792162080966941428149605733018780223322976119919865040154479168975470859512989364245514242962411878342016190513575290147396559491333730398908154006957795541664487773550585337316850827837703868928557287090058096803478503502494395009911795129427557777286714831102282363470363516575185128074106598881254464230020525369216834457528730812834184361019803959633976756596942476271411454436756070842596069063655547364150463361428431394032157379028943647305185243782181416368472218633773399091333936932314960269610422220530909194133528429425687818629532614449129126983206854187631275273213168295923220923816156047976624050615490021351015266218255288168128456684052539151986960347450960515406352662463010080131258658299394340124903362025769967277516359065140720154437081705227339533657977166117248478638996107903609685127640510226294617254189819977650298244268909897596523524894048188898582741929729046399067835747625028549369174192798240310994324602584696416892480698094629823180255116034068561582963979041892436137939514177128012456214623377688342580687142787891297179353232441960166194840592)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [231612340983602151387313898003394754466191124341694807420626545467781756265985,5709671415985387214280922161650049456648627714,3333000207026234884,2535609513290770745133011084839,295011697790203145453446698,51226667812222849636602555767221269022501722363122289083917875,20771713126829232270789476226213432,3763492480381300689676313405042,20771713134085296324112199046669954,127330230972053134337249087702109806842978793451495956717657213028080750940784737940285170,4594197233455867641,20771713134087657903736380098127644,127330230972053135000018936594007560235175358843243047383015952939606914529995340501886835,28162158455896462846083653397883219568817413765489141295661611616364373882,309522645683371894986712956,3763624253738522689202814822297,15543241090886109557877118027100976540790768392260140470737407294695919675627618838450,231612340970130407182531327423269053239865763365252164874599851472320824584119,58441194852920746944440,162181069709958823165982806009686140865,2416724947079145512409830959051,22717170354137377332263135847425996,11374605215990596826701897062584696089197979597,2582563900405036628345766850781609335010676370743838734914347789625038617617386613542773573736795682427222320450040801262,51226667812231618244866121640904312195029017303462646366840817,6394118512648831921761956207475718210631262187979842447372750538734574104035809741203270889394734541983060252676170484995229606610416458134320326655]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 709185456721246196903662714860368722958248018882762284697038262969785923964259755658229549776055991740951008400830445318101391473759176408340612986045013555026271074134964213413379485339288839674238026126485978739304931394629281592045131583254348925650449933063950502917064674188301530570924861910027649737473028830143961147018100072641475604850630620816994355962805864684262948227113468293633839021617358168133505082472174772700126182541329604545746644988993005460883154568270954690968743553675446310301862679429223036277260900666442099546485498816488217099584676553479051812848358063748343910151860028926049885295662975127190710664069549366666649981313924003032402657655009759857880093319852279755687698975341518906159165750878407233855630526243801787037871064223484427223481643736831973572291708101837095217135155148276243696682486671945539587754821555596150065593221105042244793237280097419779771243440690006959823020911833825340266551855925797870662197436985066969657020526773465864345642878717589448569263851498973234688297000671489719139531946672399914698174924983335623489657689291490622231067334484236765656915652454647573515501246616082093038603843644100682598587744101548618514022111612835879975249859569791237397090549578883614931261568371920135553931826582063459077726482718910863943149933395083247040735032654996184658354114418475577153766435374518952944339862852748242973067119754569234327481716847090329200351332067085090996274466761308182567150663589116796245323786787164050276894836360286206658317871462307694353105802885182690881145036820010702596020693681650330987642788785589407102937416137831963619538307852464020415786769245830161313017252132632342471487298087332404035158497143974577620484350667254511314491121549650585148622908524425531693568998781365940602606867376958728846421768728259817023753308060784943771237165356883912672899722762730037807770627882999949295313287620728472514183977941565694733984481633698511546839972119003992745325423470983695038119970761640129738141973708292688265938464880347364075735429780983059278480939049292361022175052139187722169648274698805909443943390149344972520637945575175747804171394087535698621864326538288571463928555401795461978030701278579081775987446963369691556042272781029045390676294504433126658514948882849354440161175546262470544776671442879679840731191126064796915591677961216447039697019667929746995746787700403366818339810813974677247862926952246643020163899572341768254631002032913539608716086391896149099383816865003155253896684267573366808668080289189619144641488964554636839731524329857380595039633111607421098956578029348383920247703773444392025688772571782061220417051746637456102524024467196111764427445270475288813117430843876478733236538130699724286799675709039881453520313965119677603369764956518629969929126720732851444487939402505982)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15543241085455704875137648505234965496212443657012783230207743277188410043889642252440,11419370059213399892184681947863272733923813542,295011108016880720856885445,295010370147117771401079115,2535609512847940792173610346830,2535609511667114938090986907984,250569863037253999955964889059222497617,3773381483992360453135567301034,15543241085455704875137664574713493787772251711907587130156484041211499539782330100200,3437763483385798432838731291993668864627239656121806425710382692215293,170161873994446093104884662606686235135]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 72953581112164682365306801188046010474647561585011220545850600900844643196851362022918976449916886713835436017860313079732404860341544855488588392456660840567363984577497654342382598561786658210777646979125409742730026100774074735466383696336153016595834234601693340623113323086825172704122094438914652044644278729140556197313803076703674251510912473163335799529214374600597396595900071580749077394523592404968235876025745593845703376206163922983437648987614873316869444055762347320664571833118847908389683504654078171258749770759437917036809884308919135134078170705914403772910106326705459585481163200042052193245565498164616308755619182622951934860455534922156800693817540313600840730139878173834881610640125148948854473052244830014153079522380962532900323342010985873120589248698992404572781908524247819219866987400017288638482707983092205525329084871247496776695975091080150206568755419611117369725964221340274859411941349946801307836754318195032058097458271635272090630808545075715639797232144929248412834076508297712758561405504427207607965645136605897985930084691738660171966163892924421708271923531068511663017170140417370520243729502110752474384404233427073007693282059061469269965224066600686337738305663659110487349286726637885960664982081976989680456979421174664859377299350466846164020726367055038241732372091771506580443023716824059305195737986115123537210364320946534616334502996767213832097566010346762598235468680681845298611702375477012723691839127690059803814858738222751649646336402515588234063914841283769868240533700016960962385862555337512257422625622392095892296723635691412299648006759540145741812356609533153152721758869605931084832415431801495572954338729791748340478974827516873468759163913790090945682410396328857327125008798437004295704869037601099935476891951635389333631100243299611405930499337350238608572159021764433716912462459247699948818432178519162119122675613399816780976564448004878686394129338763682295278852617468983683622176380219714806630799497637032455695539230217003104337840456613211551414969426344887133501513579764234383782377195732103603612293673604228409903459061272328367398017181626466089080180272711118408054216359032160455257516033076440361498067303608674875871603754858744654745335797235276634093928720860211729172984228415487312391114624170172728785879646074716369822032630512530053209045135578658283385979803739146918823810149378477788724689819873770286455354893897441957347642066574660847982421408458892778967049913904898430324367609011450997453536285890815901315323977916521978000793181928734146420144839906459481445189577798932210983508400796517416807253363475375358451903903305099367129033757138979934652016708919061311588327396189412532510255631309816396912947918610665012525572792667002867968836547527633364640994288604928)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1361274370817997264504687130654354963311136,309520136169443359844510246,170161873717110042143558576968635263719,170161873717110042143486514976281897713,3405132584229153522,137392037848919197154243809810014996128197745847134,3333061792829811551,1897368296564417099015826233549190124049370560276960699748403751570053500894325722,37635699906023689300956,1897368294466164850337173748770147217001132655140410986894576001902113110098062302,3451292827280245308233080933817246944064694903099182290999107761744886,230706721273188838136310948692506052059116297373358084750886515701469159009279]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 15204657765534503657919926404134953565361708619939501198800547600241553265944499567614998693437008169340865784587091832449063563012394969397058526964313876269624592955064382821439396595258017379775607819017185960965720217752374061383857809196363526909502328407254545566401210723910035441140583083262893601730142696995152276755622932809106068522323142887899101936119355296529865269389801003818289528549573921399055941029983033948466269744580785796004720674344153423235901019291369075414769770684176606734900794531271680499906927348800232182792554139355103459807801732499656353563196377786611163805095004386371988089477593555550308551213722335877109537265972076549983985664853080639690450314806310019752494349067467850865634641083262388151026304053327203339309096538541673071723101841454201564829872594691303014045406698947828154617319655814316837704484046745922897251810290238802916609708279831577846451415904456950192940289499336554404883213521129737967827122754211871227118307691586910825961730895798843251053253769183082907164983043227788157026351486852193698804850861564343209330678027087076144354223553964062301823705885940462646649015004533311920252921138001803874770765746923386132567120933183160398169369378988891146633799655295302095101709774062541141330995270616674010114049203304213308861027597467195069897585219932093493386686222995348072513784559783196043652332325379063305004512509220978136271771123662068552834119748956867252538209587089128483420201624226159549120495650344741147313429646485836571545340194177847243331744510330510342388150400439794746749363490183425613174067832101108302475053822667108070675240529855899962245472067079424761284409467711008016185834847613002486006115495599347238626524604173124248251137317625586675272950395523249026778296456036654346342977723799123116021632910764582738533746974718649940007539490831893287711301959629931664516104066943161424718632958093525521492888430118815305125020531856706085216409321263550175385594279908837847062204324079417037685724356712271747719253039096703647483760903828564214605932054475133172054449255888576543782868726994488806772705155197175153996463477388262636829910050230294532919995007800993928296973744115767157649222370060494617419494783722957389702484374240703104289573629514430715378731829490506893269465663580127591815576960467178117224735930923872860430349814405389056227504923029782332523045235754060390659707887724217523060133830250325858143137850018360220717536061023600423450211013674569603939784570787693021409264763960720358129666742850957307996721592179999278530718056774250319548064400781289638844034629557849741667909087148067200730252585520012412795057506566365724804094463182142280361193129819863965603790145126050138155010133333020672575112293177752005034274468663117)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [186099059679777741896910311201289579615,25962752079892577412450061631663200,309521760077484973330574437,231612340633076763955188403684853916431714818256077944825287155384110083615854,279148264946635738951637883774168509554,149556000185673378618320566381085600890,1889930461763205734733194419298243658484730587506288581059256324144554751444528323,32470161148238544121032,2525669720331399946787579735244,294999742732520198994537680,82219102181575713356296507713233089415929840315602,119371237729899799510038190537791432286540180352823509519924311897192102063202477111651563,170824053766422892413104067108993641721,15482362219429411374153771224059129357707706558486694740985573597762341504985138867511,227992622692161816133039199182010471091418181921582571870258464304587918683492,295012141214655439283826021,295012141214585053358763366,295012731618552189046369648,2069078975518809018046887642090999889407346,252568654493521373645191966818897374589,218839925304473509805829503,696981374021653712680776631060791145672070,1039009708886288962079500432641270001119849764690240308104721159371663087870718250883368496612,275163582785617728869485053829187284453,2179001774795802811204803112424,62231663556913259824655816884038408256858012585791677415221467579128422763624716977898097334724053269813710171647]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 69337750874938699545270730355673688967531235682621320363655668114408583468319022739496856821608420909414780261821476173671280214438325857663626935893980904108494399418210515769664311054407480092669498816443981416680766003433348110400795037347066267622889036843153764889715839027100589640768611581883868415001166514326948713436365749549084176313465457915042001646035866994167389953082850207392539697562613585445038938019687953496310732808054197689961713711786046252845474019293470864858616968638896223193029955460470622852087950023502861558838524174555025836787638928644853649751599577164742575907104737139706874359145070442524468061644160880250303646682120067375959995150076646843087469953559945800931369172044683854582549470875445949325815758590244242733032313338304044737231162588091941110827507118739830560881206297440340111660790794880520711581819153601297496894012478279890182591173527747830808933062280615311277403541210527105863149967773741208219174170825111000334654704972921275411295108670947065393735106554670693059100587982424071905985275038048734072740323206995147361683120114699311957806532043731401827853319176173260798636465693724269923268404901294720847438068820800053898248784163115256050524000849931960948255295208956848638977983519503452730042794013987449791802790167303324720258503546524425122728837403972662097431701234957687817995011711332427471813823787439873773386572502031408455307237268261970870246950634976648082773736843332940725797358926160450977185347655209423905239791254536583773633683738755044460320333634904689258478521396530828032983554443886189414088152830705137464813464009586755132268697479958602104000756251781224922233393806472979301047153724762719770577647741278653181026548110301305893087340026599477851056934934298416823844653077114127955267800472735162108277843102631463526990909674433434051512099727637363549964473789257700720618708838742217752123751542158187887924733603616533388649995363452878472389875611086039365033346929496390354384761506653024211926875872298672867833553657807484401427962664800188829993180818758398992290419488624009351974483815975844417894310773891966166430335101071461727605192514521213673597549654841348771789239270620885877917342926295040037595502331460211902519949003296492077535694425398489518367033984635271223211270913997455118450392104657380931707768678039680109823083569269572277648189268398224110669234799068400207991497202694947625686728468894837501968797127104234455385555177852029182665455378157959184140666974369013652961244079564686919907144236731621996320097291066545689384368008969414010846867822160249136905257420694726360975193202761790705157154405592964381963818873095796117681312776878457888474492868375960556823999081617542532901653960036127243208761325805224081443893764062982325137090602373144080002259357218835917199426793771572)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2047282292328552606456527005912323101601333,206900552393192304171705722410760188687272850335633751313851347174854176343901935978425927,308309292032646025866489418,21842746550680366231119,138857820750152151669062108607569382749871649369688,252571899154132694743625041960933305956,3621195402294603365,33797804233620110847590,10151935942045171105114813429602719546227456330443517996662,3837508939079102081,327668424519479,2684411477176921913,14273865442630990773737380889439085324472921918,261151591571659518334742335,265991279761195515935076166,265991279527001735822716743,1889942222891241732867724750299714506026810631967908375605752757141966358665375622,538787542871945,769331549593339051851163840773287593623180757055975311,4679270297392220920740266408660976059579859510292332880247813614225017519432389599821507825865091140953452453,15482406683591678220442363228958697462553859755795405110043468867257041383651123802076,169495880515330683609313323178800852957,28162333698842013055032435415752474341742311918495699842123250943797014519,213351479155282403686323939370614927359]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 11121041702226244857391560290031946806410603261791803474004175775321879307815468476805232857485299897688249081296950999701533462063345622903349005340723782379342399078115913022581802910729863608916884947173497344387217671062300286836649309342120710361037893707966418745414762755312472879668846748724792421288292522363899920010919961611754363515888711163473367678969607079988070782738964149800630517178188238614491198244029430299308291029542240415945535124493395292899374650039262287995214684905549449518693711011631915961543084272559524055832754903705472964936684121053256044343483416070616976366211756264364576258921045963751238059309567208244125067214721266192824536438676248508982976780046593614501099826808094449024586369295351260858789344958191544682658684250500962706655376257067907399976318195914535112366313342433017929499456837007091059962318831040439082733116149563995130014444631296361722344456811960474803753021739647823254340159498415821972140027316621702551635814607597205510164816714980209699789180148499378373857300410322130865376167110439094733826219141264599505776975340241027848370488826222092903309083904245204342490663606621106938724889010688321105385753708590990646856881514435302886820432545656161578738066606428710212088776874829448041605084003959900227722073546879480044695614518670309165633609881612813457283038862218154722584778938159327555953814998599530960396003001228750249870790166300270213743509639398759952779518908148937894750945211003619077360810816727965557305452859848878402936191327365012240666528562685679843185475421152313237034918305670856654131451773921412226588090841434628299585158636710625047569776934314946295989038247764961023593168108431656144125813268824163043244289229948092144446727321144291570485092799970230470246802728729068382226646860526909425223888675791618288996350797838328829985943001413383338984190376858265257047101845987332559387988564779361730756909683602178767419417826379617545799081878087712610209455699901442002509609324636607151536087309809482175969409956297861333175574636234928650566705799661240360971909242342464506717696480166764574457604324479287818278062982129862191544269388192398810900400684884911022130289676676552069329505764758159896180885719782293176359428060663694767530641118677623399157161824477186576065639909338379472832702655949431285218843813172367207229896022952416822543667767510682501485638993032449699187240275204084473705186435825497565648922757720540285407355358141886837856162129781775000425741120670917095626258043264131643316238937544971955272471656616911639564106274069650526324036875368180205474368612920979328787818889380433404982842531486751805441109189980018083084120683169697760552554083517394159402606971825835248970555478761449585207112337670655914490601120968960414322555919630299118162888395198956)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [994192927688988755394411464385007273938756617006576361037364909515988795974350309431913361416,20690543876752105810274801710051433,3050424501049752422387882275080,265987294813891301225672969,2069037098021378679838680594278383458595133,85080734133488141592932745272254673305,297428516934256610372694499,70273941117489721735487111728262214983597787821286989035717749419528303768766146494760921598152290815]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 65277499873546010653320848149565290044578049264114246464431123327604658248684238739680138821049682752874239101407850506210531627904802272525443573441488784776500724438299660552279144513130953569082402324002208818378087835740634841640062536103523810104916626084352894147216304533408143367662572172352238999111067339530639069604462324330449947566655583072502212095150828099431133643495362979295465313530406926471605835154626019416389829982160548442823794528828882010045223344572431785598219488771356662858600673833018045872772202194314066130875702201078841773979042808350762930178321482375346145357763585115575851511834153518890985586901710355755143468300778720336378010702664278986365333902624563062079225267944811684968923724948448824811494397995238057044817130615255594711978198229442163293351438311643594190528298228949302530770786536304573659294023830944580301580495518366540740081075926110888788058794032329498808057972773228517522161185026604305053344154252885311002565307227738643136915890057109021996327320894963739410640916593672469412472316821622991469929820032097443891047210063711010743774171850014145856591350410756436823363790910964001440548564440706270403641562853442537706847278062617220524230207195181281762641570784535224013168469013627670591412055626370024657969686100686179188829471246616141193846186990695510756292848752070756490629967892759607924038929375739130554462306466752680440445293408239082576999568517604135125724521734009031769531179585640363043300843471289080474197350017560414227223439726865810151592424321417788162689418119398099755090768925884001828560419580064483609613053851202797580508522759331488656759182894172191735593635920526093692018679389213451786600098859858042241258468366309509293359134480120475381452639397501006833834592422781344545871407895987280457472388293835101459569260180354238510390381618215304242209355070228878501006237542276512897951393707239104981533904786040412680852713626889725766121414063580497139097015279244248477455282967921082811926681281849298612677134914059320797948072350866008973893878812871781910439261113305594329375791269609259652150471199702230646492419283876364853335576437019067633695498843701706619188260635045837070603969211748762943263896926879752153971112213138776216156693157754759271883400484292529921299357304125746561091771193465751492755084713091446287221063609626318589305968079990377724156916076267310212720543020361638117027759942624476044637598433729372339500300380519611773763055216126283799006793072769126739313182376321175907262529748034182484065380531078370493692548472939433940392695073872291882573367802134849101433057274994657077075570296956486728714315737424431451845056494207492812826602591578538521954789735664173824856917400462246599137378821432203266755673)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [34831632655246777528939,3405101791461585516,25962752079892577376412468519678573,332092512809590,2525669720921750205012561244796,37192869922289237242688,37192617700917553017666,272040188702045547884983123,85080409327713050205361769213288297300,28162158444373108046433667478100725174848924796816746371987368283824337887,295011698258590702987817952,83165027326534999137756602308004966281747757051560946550584300,3723878398533872701730917692397,308309292032646041974289391,5068889622286866371479582645114404280320011565498827303869446751826931,28272990841079769638605187164002858254634011620437978952392688576676738047]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 84986889391959490268802979486232947151063172629422198153287229061624477144633414342732483381066722763551237943514007694993554586973098280730130659787722186277602493733517434221989306099403170385145266778978672092857599597810975785109818670847022146904259175191015120684739198426031089973298723357622606623677971865310395422226781378377020575782252093239637047232113228074785971372171657035282036615680482527963408619205628642205685627186026396145717919355381619539040506905049505392466956576044929259965255300943008087033947960675182579604818072995436816419591189174174861384180237716463778695199273552856039051980985307005371726934126246133157300433029381778691485878314450150390790180116084851406799437782359841775238173340531328286520227702723294272214112663714834595438942694892057147103745882303857205826529750504866225790648058530191798914994372603234714964617748830083589393808735003412196632492837709552983959703653199132166532880724350007182255677173117058778989351895774678449088965402909538640243445360670154650401450396110365359015187773183939259295855714622359969147181887872566136346726665793422664834993191069719773339712385659347385301576450656858414087241694108051661804753068499348183537120401277298076023814468605255047047090827865622642851913531262057918598092698470313781579665077937273502192449555734800569670326320177529041618365157505395534723280552345578844475865067947397054917865552413911338308032935925956707223685875850696672584235275283000418694409948956842644604791150333042388253596178850937149682397925683138384916059423591109985377570114978921320961535379403797582042094043151082536926240403487993139799359802158925153988486184401977908335019727264355232206253624570257884539688707163164706571252873102755824900668725130082098461279121148220290126578812294480536039807357081799401821538330487864527396312106593724321920303779384829789320388455778188045291618487951866644582969109181644008668846034255408313384134219741672585264360904624027029218383418852232520151147818922686762310122805921655283042204614731644731582127436863306759674769247985024425790638103711828590745888524483265293853601351718905594346461407495650186525941408910188661201192374607361254517376419310774020160713696147110439096155514390468354666910146495161666764786631671692094441884879600248698142737304511551449444791391621288648692584042927774563003268216534885943697761381433783013649938311010812384888071820422480643651430613113806364529096135543442490190234421979023255362774179986631386361414680261677137049382897134522308478653096908423192702550143447616000431841556772158174606796801264475993160127903680986319005962327693896334500363685691690857036817413052867092336252547677050410646546478713548824330009949900936096691567824550578400584793544744811318489902014355352540675591329140565462237612921286462529392347500)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [25477232093217512236695173716685841,19797810808792585071708579990483996,230704401976339056712088349307486394985196097513121528435568896692767781172402,33208084960996975359169,126832057677197104549118926545080692654588181267038067408213240947674166312272722353337568,35569466310229545759969,20771713130459698934467073844196580,1889930460990169598664577191040553809995005672007192795165672570849747470943139218,15482310340050304570548726756954798234630114081053632249564756849379775998516099429856,6277865076971010457507698964600425760420801829890138486241,573444381025829781552142124894382607536011913132785560787172412980839136603931811547506655211404089275903]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 42807372043190646122703509195984276425600992937436201535617452620439477910172184850729425486498146756747404409384239331441744775769606345867417282989088346136636568546642766532619718490311530166120757823608273427431597504844203478614220866044946431947258267896876500086555949008072862125190619979633938982530819159299726169508432120432089323833524576427111508795108819335836991484359139340522198943106491007899760673665364823355199113421405955181353319587099083062176427263943604267305766526152578140583195289483365295746200617908633261326643375218846007478366581151988597428038330757230276613217486701675858265488855521810123207835217468585706816387702139447710358890816750290178635856117560331827544482939072504147082522147001994040810568285068167613081078952129274904621037344233598728565376723528833168702935348152333857658994552632607346432783093908926545963677149005185325878332930039237134483909772711410391174647441903288875966085065690654803864724750646975766509977303327495388859880535336289451358159331761936453754675540911213263782546107955538353263454419666771761386334971600773619543836088296626987264020621372038496199517776770878901382222978631820148500411267523517711295253846615985604511991269956746421481755348209270910655595309111514127680280663243190337944124200850542589208515495946663297291869313151347433241154044898310609717692455100683766346547954585239448991315487928285073425087766835860010136515187859602955069123292820957793952166991284918898641913786731307711568289658026341285153795531105927515029779107535718990418020907910484175969125854317010411965040022068892331062161884709225080531051162158244291548082629011828207156068641168056311575846762461209064095730777578447090557206112588370133739795685508149147434363080824251368200448448624823416066330631470598022743939052741988444414241573859902104577654575203324988974353196243437302865232323074831688323363292924417848758830039673012921625638752613912854136815605246979837191310552773071464800241482537943109196325009102177258563208434908855704020845470696759347510710906636144235965523347247960838584028298815605002105482248748964040143053356843498746898446551746739607155231766600436154992561249459154210517825086721758002670644804868285924677531937745156037639837551889607895216395566617827385423018987962488316788065086566733605343019455206358322795201250779390891757336685192557997224088514084266417008837676467705129590565485873505875977742280032808353714430024737633153294053826077120171463257420698975737478496164283616052637876204271717418765490026779285554796129378641688809854399424323238802657745501612422542048227785222662346943971522327665935178469468819456741502124234434796731432201167969739049833503962910521772310202479000658285252659319401355693)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [230704401976339060930398801188992920945344390357870790639601368270578133382818,3119749143249679667988829714083,169492229374514297495761654409570432681,17000242737436561292489954011988909477297553236693882919146716305843946591138823157443,2416732202847023942105776174789,464029343233734,464016995137223,36011575443127452579530,3909335605877946061,3909313611885721296,295010368921859365391840979,3909388382434506454,3909388385120892633,481642735679194,3909335605878339293,4017487970317317855,4017421996933461730,2720464469087762149,543190959208167,3909313615106946793,3909335605876373228,3549128999011890926,3693384937729832687,3549129003306858225,30108635455094245340915,3909557724138583796,3549129003307251446,3693384928871462648,327677014587130,5932542738406790152107244171177707532636960509,538792912631551,538787543922433,464029343168258,538793987553027,4197618765568030470,2416732202847744535641564788489,4197618765567112972,3332927621004277517,3333035391398328079,3909388381899208464,3909388378676410130,32469800785501563270931,295010370038993982719670036,295010370147111172987041557,2436561007091605847881825433366,309521317409705596817258263,538793986897689,3549056431244457756,4269685152475920159,538792913155873,4269863279803905827,4269929250501572389,4269685155698980648,4197601170159843115,4197618762345887534,253900693057180352771143471,3404994012745971506,3404994012746495797,551988125054775,309521021829217316309448506,309521021829358071515526971,393660598138684,2792522055609628478,2792522055609694017,3404848873453008707,3404862071351162694,3404848875600492361,3404994012746757963,26861179837974454253390,26861179837989486638930,26861179837989486835541,340889142703958,393665700837207,2720464469087958873,2720363298985621340,280499716879306876570187616,297428516934245598341314401,3188794843964258147,3404994014356584294,3404994014357370729,4629964329794418540,4629973128034924398,227298716170479831587108722,2900529283439933301,2900529283439998840,2900458905568950139,2900458905031948158,3332927624225503104,3332804475701966721,3404862067592542083,3404862069740025734,3333066162691520392,2416674169685748197033971169163,3333066177724299149,3333066162690602895,3332927624226420626,3441027209422124947,4629977526081435542,3404862071350638489,3404994014357567388,3404862071351424927,2900529274313127842,2900384138241259429,2900529274312996776,4017487970315483051,2792522048093435822,4017551756753844143,2720464454055376818,3296967015181268916,2792359320372524983,1862040760768021310176846821307,3441027207811512252,3440890868369668031,4629977527156750274,4629977526083008453,4629977526082484168,4629977527155177419,4629977527156225998,4629977523935000528,4017487967631128530,543192569821139,543192570935252,551988661925846,543220756854743,3441027209423042522,222465965343991384744146907,261155133346521670568654812,261155133526670053709985757,295005647204031185825707998,295005647204097173703243743,27747218096864454391776,295005056800169633320155105,37783111678449780799458,309521317409705588227323875,229723652944902799149250532,20771604159083880686265386021042151,309517479982482315373721576,309521907705524752689805289,309521907705524744099870698,309517775202462693835421675,309517775202445088764475372,309517775130387494726547437,37783219778036588034030,309521317301597208548685807,309521907741557939702282224,309521907741557948292216817,309513052187373504032684018,309513052259448690256656371,309513052259448694551623668,309513052259431098070611957,309512757039468324679858166,3404994008987875321,4269898481625085946,3404994011135358972,3404994011135883262,3405128185109559295]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4482411949913746425732173754203702219938566003625991941210858917085817998069929526767207404088664171258336074005395197017435313114440515773498809996792306698971208856610251681937244243285921384050245311744597757025719619628042066586644233354793334302468981618520763488640269404044411866026506605197952496413212372913196822389517154572162869812130053862929720121205933543185077832540074453236250999309870870493851128334515842777849350684216526910213615379643585025854831409899290391887716398184969922014280479866001401840483500122170583753431121328294486483307941813756949295793830910638787486492379974872017851429296604715479953919739569838146232418514957166863312151792406532545520810257044443894238934412352018478160709849242457100392038578757075607953169593936531898299895983578449745627825772239044790290140399551156468284014075088626643565043008392855352498177824102296318465586995271824572057236661460004505624898034788663953733836121265400509246814925977826222801099693607248623244257531395367407930808040073602120756866794898363076393089426101316245613128864839362012863981496096186096827799968134488459880845867604870269392689324102070428868611674251706196230127344196064552264433254538864548875610129243437358084807380443833189426375712722123445621449495193209773494303259840791072955580314889110468124952987774731213796772828181573685130980913433075023885103972021082333938952905154779062375771847551467681609355159930138568884475280423234366104273297124797079398368293753617557867798694404626967298196089876625115176321995923987458539161995348345484988013347191288640179619182607702108864302339383792831106655294288014944371303717077633583030754532879355055035454482893430489869823405012847907198559166673157085227545359851795147303219897133274316317727768706054584386719729226229238669737629625127980890030362346878454841262985964421333306740247983220062925154781705420853410236670489863199358897395905787140815507034523030136324895692171475638643559483479336209442834754305513555424622511316260756618963830031831105324171948465667108039697948408655498243361617484112756650716557930993951347283549040131421491583435578598938913699460932550475572538650466754141453296870102331509973305967054804320338735944255232484222752166897586416427724209050440548440796911085868719237296370773218622225366545012892288936911406257247094599614862254857250630713940210967110784909653968298078233094322143133919070159990822448370337319383130076826744588499324246196585741458749991128227164516119447414607760946424809776005868750995043296570508575798172490747739643829476326947242667686042881345433176627596514155036214187733746104261428087519973667396403170165741585224029585182222337460630192830183218767214730332435411031961282711758007291531860897739274793226509037767302411090135031689799789373140811510428778528642645288126120449706632068270735885196779867760656061747804514285596417108655696591533704253551750210126546514673808734855568107710113557222547734910185649223631328572046234214998616175961288702820077671475553434133569303648480172286461740196143661594601676830976675634691279499678604676688781944769798956977723486730683922469625857690480650349223805925243397834956373873939970263244792117262394872164920262822564199483370484220405300859174063053613849917461080881223233822047911054343214066541920290133247973931191767663980)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3405128180814592000,3404835679313475587,3404848875601016837,3441165776610736134,27893656907024627021832,3441165772315768841,265987294922175630145370122,265991427100947726281357323,265991427100947728428840972,268409573888082164520531981,268409573888073368427509774,34831632582670418065423,19797929663126354065530604550764561,552017923553298,552013628586003,552013628651540,4522135253719857173,552017923618838,285334240503034159461447703,4269929250501965848,4269929247278512154,4269929250499737628,4269929247280347166,516831403194399,4305958048057800737,4233759698275678242,4269929244057286692,295012584026615990945003557,4269658764196853800,4630221644776749097,4269863279804299307,4269685155697145901,4269924872050849838,4269863276582680624,4269863279802071090,4269863276580845620,4269924866682533941,4269788517574785078,4269775323435251767,286549955228785302861953082,4269801711714318395,4305962459794520124,24794892168196845516863,24794892297939217594433,24794892297952102496323,24795396701105000200261,223678138114639618760292424,223678138114762767283828811,223678138114762767284746318,280502669871779273676961871,309520136601859309996357712,280502669871783671723472977,2540322671742040146,3693261792425687123,3693261792426211412,3693261768534931542,20810305314711457544282,30107626648762680129628,30107626648766975096926,223678138114762764062603361,26861179736819384498276,280502669871783687829600357,268413411711666180753930342,297427631382417280946878567,297428516934219210062248040,297428516826132819005356137,481642737186922,3981663682461055084,3981663689977641070,3981663682459220080,3981663689975412850,3945494130235160692,3945494157615642742,3945494157615577208,481642735614073,3945494137751353467,3945494157616560253,4017692479480084607,4017692487533475969,4017692479478249603,2535564777426914143719394916484,268409573888082166668015749,302259497161586142177212550,285334240503047360043432071,285332469507516692287600776,227304030166014491901704329,281713661005989285024020620,4143749286165002382,4143764709392562319,4143764709393021072,214005550966207418919860371,214005550966101865803593878,33945342142012089972888,3134881389465745562,230931693140413786476230813,230931693140550125918075040,4215751927169661089,3711403721937434787,269622632606972247679154342,309520136673969689182353575,309520136673916904034285736,3134819809297479850,3711348761386596523,2416686261009979831313793169581,3188924607005866158,23761586234516103379119,32173914188796843178162,32173914026069122267317,228505427822304281140050106,228496573277049315358849215,228505427822291087000516804,228505427714204695943624905,32173914188804359370957,22286062947366245021905,2416732202846951884514156230867,538793986373844,3981454772028717270,4629973128036497625,3981454775249942746,3981454775251777757,538793985325278,262354760872077488655481059,538792911583461,538783247907046,4414004872534046951,4413934498418931944,327677015374058,327677014456556,327661982071022,340888605833455,464033908144368,3981393199377561842,3981659301863241971,3981641709677197556,4630186459330001141,3981632903652063479,3981632896133642489,4017696910007613690,4017696907860130043,4630190858450254076,3981632896135477502,4630186444297615615,3981659315284621568,3909309213839210755,262355942148269541637011716,249912469606891006056734630454732568838,3909584115639269639,3909335605341075722,3909388385120827661,3909388385120434448,464035518757137,3981659314748143890,4629946733313407253,4629973121592473879,4629977519638984986,4629964329795467549,4629964325499451680,4629973125888489763,4629973128035973412,3909335605339502886,3909335602118277416,3909388385118861611,4630177648204593452,3765255604858534191,3765464512067811633,3765460114021300531,4017688098882206004,3765460118317054262,32173914188804359436601,4197726519855429947,4197862859297274173,4269924863460915518,4197862857149397312,4197726517707553090,4197726519855036740,4197832090420263237,4197832094176786758,4197792495115188551,4197862859295963465,4630212839019919690,4269924875272468811,4197788097068677452,4197788104585787725,4305953663701498190,4450068853925099855,543207871756624,543207871953233,543220755544402,543220756658515,28188912916191249414489,3909531332636326234,3909531339078777179,3332995813542213980,3333017807532865885,3441165780369029470,3333035391397411168,3333066177723906402,3333035376365025636,3333035391398721894,3333035376365943144,3405128181887940969,3909531336394422634,4630107283754334571,265991427100934532141824364,265991426992848141084932461,285334240503047353600981358,285334240394947768404556143,2476107382894164710101504375155,3333017803774769524,2900529273776126325,2900529283439802742,3333052994590620023,3909478559836289400,3044734649991182713,3296967015181072763,3296967002833041789,3296966987800656255,2468265085220174208,3333066177722988930,393660597942659,3224940212033042820,3333057393710479749,402469307431302,402469307627911,309520136673969680592419208,309519841453954130643532169,508035310172554,302267467199971058545211787,37783183744840985622924,3188911412866333069,2972668238117616014,3044796222642993551,3044796200899721616,2972668251002780050,3044796222643255699,3044796222644828564,3044796213784885654,2972595670350182808,4215745300034664858,4215751927169202587,288967807336567059718388124,3333066159469377950,3333035373143800223,252695900208876776013216162,3044734633616619940,3188920201175382438,3188920201174727080,3188920188289825194,3765464516363565484,4305900887143365037,4269872090124401070,4305953672291432879,4017688111767108016,4305962468384455089,4017666091199183283,4017666091201018293,4017630921591044534,4017666099254081976,4017666099254409658,4522139652303305147,4450082058265377212,3585298547746290109,144901349133823219849134191889670355393,3188933395314915779,3188933395314260421,3441156982128523718,3188924613448317383,3188933382429358537,3441165778221545930,3441152570391607756,3441152570391804366,3441152570390690256,3441152553747691986,4161781306925267411,4161781306925726164,35274102256442300447189,3441134978205759959,3441134978204645849,3441134961561647579,4305931677227497948,3441126189897169373,3441134978205563359,3441134961562565089,3441134959951034851,4233768524702366180,4305949251964778982,4305949273708509671,4305958076243982824,4305958076243524073,4305958061211138538,4305826106662468075,4305896488559983084,4305896475406645742,2436561007091750084027724610034,297427630913880183925651956,288960574339203587943447032,1862017788374426322114429467131,309521021829217316309973502,309521021829369083545401855]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3104907201011013718207733636175843136534960443164581066994088357257348690219353662982533369897062965773240129477653540553966759619083664775711231928360279761378759141573398815097746554372639754128335207739494440690777615029456244608195295111475887773956664020292120270194237869274527674815257910048962893418038826110003731982674091668017848033061885911550983387984161096605417186689844227879652589550838821425325816626247335319623230760703425986425921912976296554436867268885723824257378646354038839261358069823177536500611793050796735790089148277447587633271058580561246109994177327973311794827951927027719689044952180901791094966891294830674374839634583067838816158557399089537281834950216547092053834303252461253762638060673484038702865746885142492067732079978690376015891168865449843198140549172634652382121898803728345489081633987898649037186553020826187450372324717834481042270229738668610481649719928930459410913058597580701386993484225253339201288967467564679353577545774598205527189636985249240937685659878018305785478284610813564912271851570189144318591698671250997512635967171524365328123204268350388155216047235031187415774346661796161547734090945096111477644086883581147228512573051832478089431193414638603707199925325808526488620694143240847098561379593229288192382251593814694128088520631469484332045509867360882515594138160427820659853283852600897311026402920556600048063686089931617178901874523561337085751600707645678503743828543850178995175830141926905252990219858290510251697552172590444239671245371190925184836962112458562161146613490341908262456146269951391917653150386813344387868475160259988910433209071174233184134400688799205985659542430809474080339062317390270571891800390733123254932963184282529060594586931879219239949890512549304196929499372745147470178124953377289036512567324038099588352290980585095611649244138564436264450716130466197437864650068434061720512002972634901355909756421248000636085083426497146716881227329187348544217958444822692555569777637818322979160271464986337009299370352605513783358445885136608518212381139303538370597553346002791390807819881708611687828620076598348912708399376229836838286973416338160721104352556350000503237822079502178909307833130418236861551268517878867605619911245455912141139097987467297378399357081324907313704662870989103654641934291483180428008601601366117694538640581022243487325498012300477218619130094330963327965579659757332408034823123554322023831715558554365422392862705112714927061379986327940055281276048429129004228199840408991647158420786037269259040994104342981744332042552641071016787620189507774895031189084082342344607759422872620703859497534958124246122265894707976258655131492933494235119279659479090989724145971297255049630186772737833095736941779640390321142980002413724170101462869840284271628871931983516488839490557245331429635679669760852155103336949999536984083768082038214635932587004680008893075539810076207027899019925557021477173112203011818768693016392048670903505653463528772228819948553305122955636564543001546752048771915496729452693099252360357838277283120060320225874325564008990507233391495671764865512480038142457645034940760614477939442053785388229522208159768804340085849593858132799416182859900450442501662577151496427334878483386662351529657201682890004867897924171237126297771220018749960741463733862263996155525185488803229719997511843798768922279478081657083551927459882134232510650173102646460331138713859876636203715449360001022198392868912977798256142905299600163935556105983996584472310171975988623089783376861373907098626034181930355446534843521600648340362917250343731755112989618771158557355245385160109272188173898536312679551728389861925903364398966804923719226008000829206871607765553700581651968778025353362331847926528747619232782468366398937030770596517826991611964524292829407980490723591886615828763090826624067283211583308234316870951752895908505029650841088165690762800294841124000563328136406417561810791527903702565025680833910270)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [309521021829217317921044993,2139411874859382312565744089603,2535586537648440792181857597958,227302258882196275537263113,279293744088092273029691915,34388009956585591945741,222468621639056402794035728,227299897410698060177750548,227304324917506126621850135,253896560878381844193491482,253896560878381844193557021,295012731402221048802196000,309521022027578026697701922,297429992673582371053255205,215210638998255837792582185,222468621639056406016047660,2139341748600753815682359769648,261155132806010540784630324,214000090081355298722167351,1584749446704686358186202905147,27303343091059478247997,143569605772624238988365413941470870081,194656096249905286654736962,166828499292906827820227497280958904899,143567333845580147722294597092966447690,24352170440183073258060,212689055726960237283932125161918970446,261158970233207414619781713,295012731600467404611926611,2139414284445511014554293713495,2416724939404651450613618489945,227305210361248067991779932,261149820359863701973776992,2179035627817570763241108290147,1393962747637560196879402538445858148465254,538787543923303,538787543923304,2535562341126368820440664423023,78926708878845472460338135218611804324455548238450,19960307770096206695849335431412340,90257583720652679400533420603284093122781877287543,51427118040398589714932668124359839456285397034778805605644945,2139310312545325496947902659220,1214212565989171554521522730409712675338902,1039986664816535571641845415120086405626519,32470161141624292915865,295010370038774063212280476,170159033932141251440337205470414125727,28041321078955369511587,162183503628755323419111549355014142633,287757109908769475543448236,20771623968550035493797628031810222,2535598631334360073257549314736,2535603468218824695829374122673,20771663611648611601989458031819443,562780439947682562615588708557621574108910515667909306,261146573588835516111665855,20771623995127216659456479262948037,295010368723722972020095688,32468071220708540955340,170161468177813165923924059079623654096,1393954106114065040293544507804626042174164,2367204931050850553443844569813,35273904049691459271382,295005056259511152869817047,7181498804399303655979861114876764692404943577,25476598186909184560250470242630363,295010370146974803480034013,2535588950776776772254004558562,30506893262559936956522621147298532,32910720952708175346405,2139382852079269301783479728873,1891728350055127197271007902445,309517774391616823043767024,2079954477524385385892320918259,51428148128861814917894293123330921935452763555930767415098101,2535603468218752640433017273078,6277850110828690433699075037393116337434977442547296254715,34536322565486465268477,34536232504485276039935,11419342826653051267887532238575831983011674888,709457110850014017378501358806312535241834072552127256,4269685155698981658,4269685155698981660,34977260769088261110558,2178967919116730649118830902050,4522067079435598627,126955472542069346786373882226288507684,2535552680641041085551484877608,2179035627816958242905461046060,2535552680641041085551486450480,309520136169463166354864945,2139382852079341359376980785972,81484425958058340947725500016845742905467918400310,1862173330936408461899694139009012557724472,265991427100947724402309945,1524572014448781904819577396587117108935483,208701371739604289151116393565360372541,23761694406671751461695,2178953410826303723212551109443,4449939106989620036,265990098719082874792459081,16771358268306999891045338330023888647910996811,20771623995146403237001125813041998,309521021757291681923480399,2535603467923100116571523136338,2535603467923172352289665989460,35124870803259837332312,2198842661361722366229431204700,20771604179638571621174652308568927,17850580576883501996406935320902497,152007588950047889452217280987113897710596408523619,9946829340583293572720397065254828850918603621,2535523666421370264075031690089,295012729672812405223930736,37044827386399963757427,284125609867331494414269302,309521907543375366842170231,309517479982480116350466936,4269801719767415673,137392037848917198282014471860644151298013536205690,35273453658931121896316,2535588959633141468272687070081,309516888839801699788667780,28272464918047864844650323731160644501726517675969413059956999063039261575,9634466441362873593602173404437335542629710730,2972668251002780555,199491209016354275329719180,20365975776477002337445484609944463,2069015164136825738992925865825298149948304,34683860315545277479827,32617572777710674951062,261155133094205713235590041,2911881593715571317563719273948248486775325959509730011299842357345180,25476598186909184560250469437324190,19797810808779008123937548155894687,33945288105411483810721,126951497169917125697488933090860088227,38483200977826864770434827246468926041702001998160914726742636707527867029922171865744394095473832058270823627775]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 4357752927755472961622277991023875627995557316676152845706742237749787432409580944569719335529523229846867670300390291591502704304839004752270740784526316934223489863733426227950374333825765476200361295992150282985817244990849226821238848408595074113832266269973418528967124882490347499075517143117222702692575441854797065599720754117307368053853058059137898663014134246987206412216145608704330533204135250881929864361767803743051593137916963609950205235475443475066859841004909092795851715548205666700763244579802615408624154712843744390933061141576701582104746655518278445451584611959557734119101386200396406519692547667127292393787464023796476615427654780716477877489882568163026969688093419699170630616434159111648083404135461140115774483908304139969377382548128721826270316693350349565421731633957464792645866763946555608924909707910329378964998446358114074434161955017166183056943008769276833083350894873948957382888358754201670007869377109465918847727154139106152239925912910090661695607436135845648562233184362187464209050235783877803180360394264463447296535773225412445197611436151863610686079258975698282146067214588372886521993980608055022528895400146434619766977602451857575838326382860838675432006601439989289639310532536051908116933247262825246694599818505323384208797477013048989001971014031060633908352803495033049500645508220956008167166293112401701420024644000117812274829935784016722151040880005792859026505331443329442873582183054819417731108184091771114312074955648041667190729626017971178281232398633526520602773568729062840201982309590625586159928910327326082498581021793109432173141062327696796240352747067903764098769930738678402197413600888595852998884126928688496944693020357629591732230086105153207598235896953952247118702013346588681837729976752917881733164896709055874417952310689589047815434754337908531783760961541143872530288878361433738618711523322526167020183829210112525622073749323341629614809129544678968364413985103040789372077111220697901509902381738018011362570324766530047267319360530553745253778923123251984203734515712014064370955549804471524816622128981717406504819758981932460786020571567435527232139036679583159187176497350441401356358920742032836264823676026279573683236751986164469895872608876569871977216925213156945044670345013619843154414311364213998253668457934074345884308991436220015668730611384196516694364318469860872992452186168376193854101177582193523802747810755283510210468072562773403098749095716555964289875876916305565551479025345185414201367788390383129873368784034005297222988981137414642925052313028736871994944375792376412189862152019865773308302947911487686941880639658795434852455750773907317388264839888773937919073726928450481901999152246104534921375777567845442298152058680595646961384784622649463469679725277972715106797904139007716018040996396142098258587785176371625363130730610060186081898914888182129050200321652286506310548166931742086054682566672166628802437525924611482943328768072706950556754804709088569295853630649261638305183398830202071298806261696206107675276578739914428963635807033418949456183957949643168275845941012896931399254984572684079972627680461993714102884501016486961796604982799516805565996133432313570049760055557687317454117091954370842133194271784310269)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2911881593715571317563719273970027888540947105477145752027792870095907,9411458989377567362186816221710851927569906724,2337443590205144230533671566373,287123064924724094276169424281807764520,20771544757314549063708646326680617,281706577618392367849552938,2337443590943013993482053631019,10385831768338971542009828029905966,19148654818123022965204587353259058,2535598631332954807236491754549,170160332115287353573304142090535877687,27585225980556892089276738820684856,2535588955500602562142285216835,2535530923371389792445954538564,92082715717,15543122495354658030161480912734206942196006057452161206766132890656775156170892917840,185467815363475682517548811542551276904023108150319847899013202959944390950001,8544856765184765092025995629720103396776573384651937429429379361982664375075806094026367784074361,362052183561494450881140498775637932194787536833532220057298549998,36454964027177931062531,127328105911149190144382089660256697841102721120218267961953879494022233426904687011052910,227305210901715202279620020,11630656348353910022767661863668996453879653522962090498871046495512995665034051883750968280626626193027483171689167737139089758071438809,1043079801706653969315294781899375646313561657002208027974891520458075015012946139005735288294,38482852294354191501201855518763389888143367901493240869687989167242340348266434836194719390140829660912919133695]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 318985123260478599501292413782533675783518049586359463151082784372971091300299952108994403718027472100058475459321748352068020101108061296550331217514807789734490078083037143574991609428505255502017364454747354159739495149497236081378207658564525540954429727099609224800754733771743277246285203222314039561655722993433145681789011177147406331957142709081895036238470161608115974075100671984188389869749755655008670384957193223355459098494699963873411269484087915535422909061464352380623671034138749075533402577341253941340051191268830471801787120218079310080136377688070832310731493056181726288684535146885945267656912707475133835387991446571028168935011898432770925993243515207946346774877941043725317971098785375250243559685223667394889667796227236562490640462239629112934540642501821693392272940249442637934811606023017759272892592543131230506798763658103803519944731795416632483233405880900328854040005807956890381051119181194672464499548849686003572305606139800715850185542764129844010583722550962993821389216356078122746235089231577345608281416690353195900746960549587627351320901356887721417734445262725761685167858461992671508860187041714330825446711829773505850778763464988409917068986180725587539587216619163024193790052545952438116228436851840450139953827037830261889831420256728466645771408428093140931470663004295091568008587045183681584573428297750304227746606792386353749189045881453514003242720951331458614200868959458726802042075938021047922919017450181877353687562998092826927061331509797614371619315835269578420830449281397131685115815102567999613656988490292273505839539411931473890407078181570517320403190132455625255858819885567043747893999099948020265135516739249678951386949846929075410086473049846916406513062501491948943903099434636332380870820564367143986864874619777174473623481311486153297491755313467185968281624737703621439884013142733977152363100594648595537657284570813524925637014803500828742511212362671251183196862190347873885486990569863686435062742780692055576498332777168658150892294177091592727657504020505625292840396785904489474092577038081444532080391490001860965051093312711859838388643469773064140355550955228510557935523056725618826987239199340748354178193451511399917367121634961975690344696742247983898242846559047076342145032699230032630439707253487731869190581362963811014719253073489102477950689844266886736622075770528643939884023651738408638554507643560811802007248671331699576352797152906565075499942236864746188422428906873451615900126402217815469526394019835914769780586009005794012656671739898201833594401004947852313867165422788566495937985110466907654239339393757686830052102796394241689061019215270948490035703469714627834454965045743264018337252163406101459172167134773013169787091170148167002816281892865504624617925835472246795786720549216459471988100654509449804809232)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1043071843624134134905393892958454524485349108534415223089029606644791843147229877207277125194,2535528505667036074293286878795,3783433712218764044866278080076,696981374021534855929304634939154931465815,227302996751809671010336353,309517479045548845933936269,3397021115976288838954561257156,1257898213499792208667982184137,1393962748367885433997987246779476648935115,544515597482097558158281617337400351571660,3783299521305050677263134080717,295012730825764712262680271,20771663611646397596335467165925072,227304325025605711818473170,215211524946524076824805076,2535528504486444589916928032469,2535528504485831964019036929750,2179001769039679858728206483160,178940502614072778361290458,227304325025605710206942940,11419184925000570179506708031067646754269445888,122302606976210525231227183333777129224,215211524946524076824608522,62868275123024976572202766,3763492480381300654491941322512,227304324917462142935252754,4305947072536493843,4169488446050004713983294324501,20771663611646398244932978344476476,2149291208982562845188321853246,223676071773181737152855962,113022582711,102822035384,1348155320678812942419592555680727175737374494142011219593738127032265,143571390723706983691033610798794293196,2476107376105762890976389382093,303463109778391991545774031,309521907561303985727094736,288967364398536516628856785,278081128271184132114956242,2337511293888632119179957649363,19960208737324494362259564620627924,20365975771641299059039754670260182,2535598632218290407782499499992,295012731618618142563155929,295012731672674532231135195,20771049441046023515519247469789150,2535528504485741876639500746721,309521906696472113339318242,302263924560206647998693348,2416724941175538743136236748794,170083325480215515185737097206733677926046692019350929450590955696875368497151]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3935165714163795895761392586094618626263867309002237126460153761390353170003336283730982799968757250809361360522258304059540539556693817958111518312916880943391097593707550192254601804769814221176068513448679443011279003653642651867020578803953194123476421640716100194991797848325740645702415755063210881245656785979971160346331731492527634504307095931673240208583322822118686249723929904879647733911009062241247075620980094215469357038624267184851582753587849288553368372347843611238753873638183175322053485888428407889587795346532021838254791535051458135967369285590061430415701131693976993362598196681868429673478287972840211430075463245766641961985505407247977971965852115450979662074873639328044296103396257737582594112615855126660798627069702566177219327741224012893943895472344843913003682100970568925147913948376313300693386075361071018715792100709618890693751312293491634364190859030329033317721702005921439129904147856457170112628613647343002851547288171940835550007335132155801773041128349049455884637923261842680605399905022604514169200505886198466333041707696253634062296992601794725583767200368686612816017049948221248226458268367392737700969457937709379393316573129356465706626470618782466146570989512292453685907653372259531753636827735431062849400503312932435117696429177163947851125812031693152468215093847932216947958564363459526628532072184234628935755286695406065458170091602091976056622083957224235565351680286038334062655221772120181840224860271358104661305726485235275330527896108851794128307934081990349200087800006055876904935752606543438131632674445014605518139831990131367623785748132614062122210091298056340004471386762108528192730822317026739495026716634582890367334238730882075892936368793469756373043906129126467901895020602055100483669257557281200673091211457453408109581317978006699668705263874472291951090561305597447014266800894779081959322278563173512804436092351534688095333114580144449929544891820176410070865232380336098659474204309596160480745481610602278986779514196185632786704560865574492099336237473915948106846444816490661814553107544515026971406515352741230696373153085750672192877169199778850792876611489899040851985409925116439624447812285040850704150532272047864167398802247736413236112441981002609555813864684071172472491465159090990272266416492713311268958322317495716302734717540631771942024724755959182002539214681226262120764166867330867807138720322596209659588975355429610105972227993970944292920732333495286247277376767924966580994538177469985135033148838090570922460503090455383834668595057918070169668028232773716103456175944664797936111244608447985780114684486890416209544490735714291903059099719297499632398603085070752945002540741970483175396107521725453141418123947336645946463003661839187348518789936797180173302210100311320823598049209548635014842073709546776372176050255776736388257126962985818319746531097905768517237762543771005249471487201356837502289680561151203354711811609330045705920873152994021985842437104129638719876257)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [13694412907353157367212975223313266556402041691351017637629185252959338496,19482031767178800021524,227297536119247087384543254,282921259344760264836661357,12576401373706770079071150592114841,3138931043004400961904102830811307803802461404718333345972,297428516934219192882282773,2535530924109241540995827777893,15416493375809273989673173392966069,102233747868205204607995561505198965386623313644447218655118565579736035246552,1862006906713001397262152909273,3773388737842498116878146027994,120326261811535860142928527912806450988696748748453556786283813080972461752823,84416120135610191061536125089752269304,232499848260185924459512919639972861721552046393292853199508347588638306091513,1227308434265026033778542655802351096863443905976615423]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3179643606809704216082230010035939221384578427700784790700190427944118461032807999322993391612979150128270717908760301992382612185970687801142865336439661183047091390175681113648602771985504591407692804801117741880676280989018203748131452999061866822214398232244181179277256983641345194548246417910978495376774209307466115353527688837447189348640800209840695452457003222512759563020568598622381680316227277790221321305428525918322086674580373566494194274653919937867986240565088065533459715020575302636214210537009574266981847767040475140242349104169687563793552345166601322605979881407504376953502347088733316787360006601286567967564799659204258629034934514934507587315504477661416975931574099155247249480187185044890984000366153197605205996892701347915447996171231904128044750312581463616254716537925997603082807566890432839750938696834773247098006315399908118128041411448468994857056718184159817725140295615849332444761598066733316835566638129032410580090969338983774084319646766864975219789124854787982692195894701770879811346506988068466061053810464149770407165897249340870707737633960230825759770822985799241003411057255188073783512616819969553400586709062094091693001070942501692362831670919344360617740138105293923817499622476952891718742381043312222108935164171949905798394511527916297550692099861561559792398941061338877549811739650143005557576665241516015338067973551792975912565734182692686473684901870062804171923677427754699307553547109373227883578097303081956259369546164201149043053326151503325233375490309122934993127719951798090862614285672014250553562567560999123416000133809188421567782627391250760618577065494843203138818986495849819952533012884686112997616927386562025544701458890124413747426258505158082862653018039459446387037832166899893266465666122679950872052398905567992389928049919449381096756321072926723379956934397434372190414714915181931102954832142433277237412022372117627134072134264537645869305219283945658334319168256641407208215599030204504929731732916738071052446252345951683196188836745853161225414023965437588315943121742924045056709576783677594959893539033823663117272261967398166259722282483084210286187127154918507781915064429488020911904264853606332158956532032208951383493758264731727744799206896316610819434469174990884515286597826063729753759329541355987588520583455352324934562230525217657007386797251831162939141714358823051565182347768561950685055418793079248664517330580678582032412934546293075783805558848739551379453496476096095145447499874419892514659228950458519359324892265266333534284532965223251296952592344469661972257108323123842560761978420197482302972098915115704416574425758729787646334875783804397814341820146732016298292258313477811399282814249583583496998045813809372953220848173313776356310057823108759076385273500995147965903699769004187620)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [85080734133473633892783487789265764908,11044088387000835624301302216671734908405306811408214034917197750225486461,4460671775902895790023562471369703803987739262,13915538396499546927656555849459873893241852428945084876878564735712379645,309516889110017677432472318,696982703574168036743981425088598631236352,116710520044937679098224690928823945574859659055526271304707842347323082556222,170158709047117440191325819968521388865,30992789678531565444011534742176590,1348155320678812942419592555648058739041490564970712186737192941536149,27155877354625513440153,33913100087572523981766689873871771,85080733846266708632088552369308713892,1862084287411306759111644627878,81488440516912331826547758967668107009205654569899,17850540996659252407963183596749741,146231631844632595875175642670782006205,9679661423422504998686059097770961632594805728,343941590068181564899798433976059603609082127403971092464561341419,1214273716805753064185319942016451041313782,282921554708838226303337463,93546052119475165388509187247396735442284123669500,146230333186070364498531169832508867583]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1048599316462145568853322410629265168587262454875923348663480731486212494522811550963479357188130244624456928694816945403798064285265814043465386422500974826232768841636062707132470200214922784875069899561183705270760358686755797774855750241447884675190979374835262456176323537498308418049276836845544931410523033163291305465188040241580430100941130855217711634185377031580328289684675666660675741776109938119414553684631867377912382189290663293419231816114807264205793105801378859095832330498548627409052934392567745356948170326671441881642544038018088505605218194041349659489309037443996675067404291124378641389990525384189824212464551873698187416914372545355268610911128788050589990332183432090948628813400625541554876781205296114717698913089801580454228840672793185816023591867923999195431261520561215960760044178773144147979173643683752132391231620281427542914161503471793637515141294641938891819964661433871573644239993534948947663831662355552596928760937511299517722374503057802015159658397079473154735127939553597681510679358133630489599666465825598211499022986162888869270476607889041392835013217473952168569375448210759702465225588369527104249359552140264439517715571296035110063173995544507299614813481254199805913204959375671150993355937556592587437288497436467915616815278359690878266759523122662831742784048950828712727382939592304382068441073388332553817653503008935473959751062712141224932879027789608747832216330098340679706490695064676779705973998976257884652533678380659649136327729652564802836769886491024271553940634980617287536411146137316011386515613928031059967489869246427040595298705398757174181218434886745579594461091971780829809925432539656972114591796672814891449971132632440329026256897191305617554313364202606851089080011054760317528067444589954156259814046832006236761103005731539299007083064202858042570688079959938875867339392217848903118837181782670148672720810911536587477550785261938021999812170263729072754725487530456592264731093861099209854372210237989645166962139958696996996562117373703224191906198837279038624111057233199699787707238003546861551424447510942709996781504320478494726727112069682602505154307980590262910590138123804121988796148157160416347421109632105762945955113167461282980302956885517898987757716607480259756929454842299396027726519235059052335629366635072106146432583522762776653209658541636562267043485257566700118790261890454915934233097879539295379360850525185333695952861104656900595384797992631925692239625142280306348523307644287760690387918528706590370327704065983160674586997943564287392618337066669658016753162868624754919542443711137199634238665168044821454459007354466028859967122473035886066624496661813917949654277007709708741890326731204152482292821557498884771684330266329289735872548439120656829364706395171543158245145670333681366638661468)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3040770503693481200893739446806577176387853348836362208359,227316080436576925349198851090234000496,1862173330936438172460636988131198399988852,27747218061667197404390,288959394504172196780885274,2367161405736433252528250471707,2452280242648726821101116951459898338219425285338680575382,30506011840789780536712614946063767,20771505126306263556753721259869603,25513108663329202542764340754705459677375546680172807809713574,309521317247553995839915432,1393963412008169172878099115097922611332524,25312241455693160506132926722737645411999563439076038257722827,3451230280026071353831440774014507836721756557814702654937537589331406,631625224633337783838457573740635560232400,71114585490603361001222136836059583641815167373716339882903007,11419282938951288751882692706238960183345563107,2070073923553399467178153264612,421299389349075267984132935474863579123764506285719335492242916851,28272923423109337215840702572673378245479267391916793511154542786263270910,1285060424898693453858036526093993832138239]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2059908868271610007113046968031715644066940769034657831892306579936813128077823141999648008307684573794048314304475091946641706899052403305313206376390925675022801065345099029798794733521691337491247624138981824944773303302877656841223114632143523707747232470505911266189182619657402911803511399639698268798980373415405508241482597027277673358393310355379245725791665039120226138721908809879294496382705864758671296753208093180091965701804880832818491051089192395850888207438070815538667932348109785010219830492898597643688335748746803863652925577511341440044494043363614725326843612517154759481933704459265396513280204009195203044905493683643855061398949184319505749497509972930908325534296591766640349565049080386057318791612800806418435190121251121459251639692485274750960968821183306680272883325956954883014435246569066600725750068577744529525008825857054593023533864560657619418550162821626160583767160075958831620130649082002904132420234240024507960808069588449744013431593915905431184119627533027097978186893254685918708971393826802465383241797055746199964435602466961959346341306974113616531387545983063352315103179514069722351809697984755815821184480595546704128335479742386218696902409795661863226988911566435360901741238996395679023113774838773223186462899413144560752502246873357607442408423641478626738525702730752890750973551498939209086902361833285875617648015171007446885594031687861165348044577173980621592611002855096921494290332106335672665637463248610518664568036430194250591970533620933727383773786242125786606280222412737813380900111132809317217625822937942550400155830776743228710920981892438118187806001087736654083505405378657926424072604838150489770544235328315100008476178329845209707909706277659566768978762158539184124495380427917760022995710879437583054465350284057082379518014294648932342530165997436588750895422683716016007569192366444846411530798421780707853321399574235417641519985101776554800865209004887197326961226276707289188622322041719301985718114651640117542472557124845016877569071238097559815705075762616851929360507619618628482504195631872757476604015360025600661040018093170187023912074733477633010908962770100230757501828160430318948291073703339173815430539991287254761498550838495022140553511144195098425520450377861655069512815106219040423179647050606774296587165595788059678975650231759239159871126733162896358328772746135536338610225076562253813649518402662473614026088445501454729005322286355314874469941817238956596992189580818546533823505732671705372795324283327081464104613713907427116725791818826347379823163557536750379884849911050693207972645381881655174897810935603043019695347181388563063551506371595569317879280900105045920192132178922765149150636315682178179137421987174302507272921462609799752410839110523343996728933256047997183217602798248929100998401627741829153655595694572105892888133713143941153268205179100024101081049)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [309521907597321788165473871,29856974733472189069195594652206734,16414742428857332110928372556290399393195509394,204716121522546432317279392719275902767,2436547709794907636436384302896,225986365603534355321372514157873252147,1393950782881340836688520320968166743656312,11044088387000835624316268724813340887949254927653216116453317683286525920,227305210901653616742778850,309521317193286483294439396,6277832133988982747872121217471539470392836554589160916966,6277850113384979818696320394875496629699526732247011477479,2198774960039219646396269217769,85080896432399607344208680686349731819,1393960087964307098277453822588628918388718,309521906696472116562380783,20771663597138697861373962836723699,309521907597427358463641588,170159196122080137613480484889288034295,30830530401702795198805484865243129,74901997563,103975590020780489202354173,178940502614059584221759487]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1106060256899621390711126946469102184252494796703987919444818164612267704471733338045601943773532512298124366167579688125196719130289637676000786713753093867789301997770698849142584881547832321665348698957003686595823386496240092776979434814051186928867718146873403009570535643832503085657917182577386011490527978520581073327041035951190872530338863587855501332958163706742433409630282190416658350783352789670181503277570905983954641792654575146520859040103359944124766142896130790397115138180710158477167329365406689410396072742120323543145820366970091717181880576124583749816814777304780882356754251621690644667316224490902855720219438218189049156707608212700464605669938388498505732008554687875337699174553432973780645884264708801240056320060782953028072980393254301158787109281699161696151529265378242955839924624610048320499844712641930631719406110660481253740604872389705082792539768275664551908568375496782114191319235446870773269358847914653907501172393716701380649712060298408193259065684081941430297658896921929092458766037351919514253001599781885907166048078180589174003056921484174500303044328173059765941425613064841574878437685572278612878742784248031972639883205275236746397110323031608225337779936227274413993731636202796994965860449673421694340275603011191310488475573367011867962042832664925307339313256572460011567442589316366108728111778592282459253985364511966332851526841572303919809218168810799824077825867001321268907848844495734622994214409282363996718134287119830862858319628315321871703693221216997943967250090298773946557033366769131753433166573852106012739698064710618447043151768260645603692720952478250557896060670574956374401921267125389431639494821590683941472692325502450021180764774364266217186356621178297375381378632564363925326900298288707992824951765199785309444340409190741128604993361402695575071792089239285082908594654796986510175618683791522337345407091261392328351920295205080328699516124489467268403946764780544426457727586747203892621555301221406823923207896129876310659646212377276629796077494652519424429341079084231032956824830530898933173518103129778832845144871903873271128426189060065073995656107780215866865860146096519323737198000068011296904395815106723654760806773887678935012086836133394941588840153129450467128568509677499405924202908647539164645924523530386848626827057890643433408804738891948255597974802099806752403842506922481284138091448971301202240226777085248582980673430176444076057400389454229340336776180932304994481595263539320296652861682316117875842294823378190294435351515480213630238685846248575605808122207895919594990584778242941181733778013246476225703849560902352501689698865402383762714665404460463640771724227619018264758230926054739025064552903537072628040760996357181777426600185124999124146221741014865582104655472827934954866260138884229437844940325)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [27746569437756197062656,3050424500902124420003460171777,11419310161540560920952526444180803385414961155,27747594198527414205361766840190980,79292128867887865149885001582980814853424988866570,309512756606876443808942092,9679214949693342913804321482675767319995140110,691536856232048346562072438830242864875537,30830520495764186554722439661013011,268409573888082134455535636,36454765969963087644694,295012731618341065364523031,2476148492572930182280358283288,691534197045810772610402836180081796761630,2179035620733156281831045220384,4060590835221856577763650652193,3050430553942991833956418373667,29074789135630457391140,3724005336778040008700869658662,2178967913803419855137935214632,866419994675241,288968249103578110230054954,309521317301526822622414891,649557099485755399668599183833021793344374593699760179,17850590534816694935412564659423288,284130922385447976535476283,34388009956583444465725,19482031696802539784255,5394947053596163663183082302991143850674373831785903081549,1348155320678812942419592555746061390267324317541585825916426628778088,1257898213499503969488221259882,455783925712684010339977323,3733781919733707576651456399468,198285677884097350955354221,114737691882038942499511123993601401563862595946609,5352723363244993950427315496088850133481474162,2535528504486714880661361870963,2535598623364970281461831846004,34388009956585592342646,20771623995141681014752196869769335,1043053938044621009143543474529470164374273551442630261769042501365022989429353052764907915387,170159196122078928687156436324649289857,13174679517986043819581322361335675467524767054612025671319615394504635650538991667456,11419016117690019772110856084031916627796216075,4103816282623949409550538404564868031792597270,170159196300359219305725800727160965402,3451240164504418286475506887108549210007685505595410943318012058683702,93546765754191942646071549159253527438182148229443,37782931523471180515675,2582517101502935231260728623262898601304622309438349839073619155001535872440199435220600992171318079841074838788821371310,421292759527842894636036369999584776966064355808842346333540207038,8544942325170769805167870178501060925545023243972512992529799147994150634247794941391923279612372,8544950486745316788900834866614407683185945786072700448249769114185773268055174501304085181123044,2582544194440733828303522740015494509271293229915472215431691441884368321592235055461099720474972557011494266468789537279]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 3441124029158359051297052494299451839409519652701579253721437389635165808148550965348148392186704600206227793827264935054537746638670728822702858555342474008746816725457221382538422589348225772833423890428061717898622804240186335615330755889682880248176849487575519626791922520345816150676561272391071569685814384816492787545696951750676145047760853269452375246117571214236200015797804745311261959877636572503169172718864282327906156793371805562255483449126704628326009332972304266788589249359691645671466333089668755686770816777553332671404755174346144959759650238267670986648206675337786837645147513145340935783780700729307509663592378560170027409996819880742796967278083451123325378560110913137588222420088682890970781730379314413934064371687221875436223901527797902982573834169715130221873419501732859210679378662465563409373655072624557611189365779809889642675602086595787293317638612722803248501029442651405125203450070072142405241696284818139563158339739148622083880961009966675303494399553396746903558299174436464966862122876898422213337459642441427477165006082877616326103339493603320584592225140742845690073491128845042439864241136216710570060716408096017983668503624025169426479130845619615967109365440027963138609064721483675734666513396209128521566513171652148583333906790303947467758948409114727178002763510659229412298779018085502690132144091522288287077348763115686460111426911136176116481683689240476829287272588030691356619146305925463551583908742825689906346594906644304476999738387314485253402766345648221766056193063615728212070879042368275866558954616056038981983071467951558270645448973217559185216933463655490259879977535476571865765258732822123391302929596202754481271641261038595946442286520425184677294134817656313006531517622987440487958701256752016713559585504663417669360249400421515550373607794189995065766600935304301588777866661910718679800589185989900882599001021407303771601778605208148844369204773851323359911826198850595755334739245145543450699913037193256859864226632770698293741588764618335653493525726343082208757464835067887633758133091639339800840504845173963555230786501463904239049086972447641356266524856520778794779945394971704814458763520212049719699226282106374005318898799458941679055806682251828729960065848642330314416621017718124085488072808720090897171550487478992881694195404273694684242003229233755986244226230890544203772254590834743175168939595700908468320073559491052488045675640867841831813435003492885238582903465298585102572778272076984346893241980174691317108899208594085986859603731324435974164841011666925135505227427282487288967436017464708527257384691966715008423590608954831384070857317604572155696336952225590238790910449248878278897431692759513968258987015407834509202311011705323000773171958664576494878262313076544778868206256018458883707379859630104201748530216663718850162268322887320151540791669489962098868129583630511586403439847575554600866915297836615171413474247766108833564969860357861070565872538)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [69792323650982480591688416510196962118326664612427,20771326824241697713866615808117394,116710520058417652431800010826157453118368809778386576020811777005521503144745,147559723748140028630487319772477279025,28188894899585663486788,7589447144668980026207353641685206225717056041335313531740122648784484586774799207330,19797929626853561205993386574236600,696981374021416008849682349984063517510586,10385792154261846948896699537214406,196317581409072536785505063019630389767491924236014463797938866010961779772361,5709671416650406979207696902906889940396297168,2060125672098058715791563443158,113091575274899304303636456154488709080296305014334052729296695588282540641239,19797771170528532677318195191368665,19797771156016109621097509833821147,62381254576234942648309920763293060472919662642186235246153797161103553994158437204540845182017171309356545887231]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 140979741206369956172577985955612526551161656820801068331007937229775427269910258504030612223025820292405370038908732446965448003135386512489015551706889774080404341077700321498744564730649519517652079993984580852212403786127664455038789020968250857124211561650764754295279001298701263455497162509117664543268724508432299029819144300347455662319415891480368836666910396744604810641973565033026047197898507531734939691066017930264371858692792313471597879102996847225342697431806145516356996030775507634464445291465289152729744013432624573779873589659199590407725568991243732118176919785445083393106585705818804579563835586105434728100398812592824709830787040263383941404556391189650366383289198911707006683271896959926565150477480882474445475226373874985778487298508828827053189439265736110371808578920765483165514485558117447569123456169671609111692060096547986884799249726545310550361474197959950458902950053979244313175747052460096634667910089875474718578485294408092456102510869668608287277727389596817593213793765884236047882597962203677570664297316796683669799325814580430959337015005097653036645915569874106848243637487060776970535905742551423656351363801868760116253688254315250184630220492851240170812659819140433658502101548170955079191478105870534076353661569033521416689670393875533636059418343696631757191881388730526177222429836159787313970577433549538279136698891563608437256251460499663331468887236959260908880681944309908666597245916590077760549191600994983284087142160845315441182630135747414001474368466871805070885059735936440661061621112167391927219322623304785601212036482133618218496477493053214315773534682788991744148931593705406235409882370627699280660417993464394587464254174222928263254539313141511697195444849302078862283197382069520972472200734425731242733121845577496362436617983071486867556682181699609904111006545135180998651713348892633332170654155352256814934893480272707054145249717691661560984087778545919099876312865648569667613181839859852854641734437487892933023280407310031589006040441685048470707983531982069370077956307107222463665169035966996709291290882800221421284482458569087172258567280895905731986029275146135652927313248911291027642174026963081065629674274089621856338189908862393514178786373421355818094417022350747125655706614218557552470510008058012989625997544079219841152255012709368146942554898905145839095664850991862053099064980554768181835092741802310110813650404164349993466152081284417960377659746128543659501330148109463566937367865491696325811158065560526470154973338486372090197266616229280539143306848460686944827782864135708858351684565024526699715859403710243379506754189065560809051200669189225764309302145641280245205111104813604408776553418134632094840996821873852446724937590042659279746047169257501813175795853612429543350631856466449172277789941901201)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [137396409470041825716845828321281601306563267218449,2139398573428091102713608948881,1039986664816525633058550292581130206596243,2139382853850444941256790133910,17526081856871222749514195301321879,85080734133473633892297085828121545884,19797771156017880778713777266511005,295005647204031174551424158,295005056259517751550954655,2535567196014909728527961312422,162184720830924629315169826704799190185,309521021180690184077528252,1023752678069262953091712638919869113761945702653283526,20771326816993160454655685795007760,1685161236438208787574698647108129512486875643146766750536306174086499,2535598632220019807642335726948,2139382852079053137811956059496,252563461552855428174528744739916139882,286533720598761378215677291,309521021829358086281645420,658845154313809281129093467552465317055862,3549230175824268663,18596551996449538067846,13175087102519337343227375849535209936066449513417422834536909421138362254200479567239,13175087107044784869755746107949554369340784894074344451051817550717465630500051897834,2565165311656255426297193713134,166172729059495779901203433767468191217,109424287097255580611527321968150120020063067238040032480842102570296932973684164374187513,222460651780793490417143291,516737445650044955397591260805380709807516276001446759157318438399]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 80156020746536245094997473144479761231592108537559631018645606223464588682393302281904445251443569175555971825841796033681901176325191363104101840302652237821369297727661710078232660849530172277569645411472472226234512457944480729737908508107273689830302882008752900296110731483852271059505029228448329562055184464766690072657247186606733348554219474733572009471314912248557295180040878466820127410797845888489773111820194870967236307058425709285942618971709042185378518131279933002072031568072927813457812189301437210469856679134047780089217510592029290296088464622503132197451896730723720876013092596061423889640438796323273557240940459865541870160561477691070742205965690149978208946183180796872806764413231890084465111750473225374813947863325870665549871412323008160815928946317457629716100690366589900281157281342340588438970607232016521500029417986600190804348509961799461039190453887858697922883122334338123523694149014345073152129428389412520729187262096702411197630882763029886033750355810139003930815926467072897063422392281677450768736003905459183464164403853327025812616304724338383808131867176494476406575373394632963711182697955429020023038124766327269721675471508887559748856329299729906018435009448925512978159763896608875617312041833626419652710425908650944282323936174212577280324787314878901884219618857573181983251016014842225546999981304613100666270217255877104941136928542949692739538789757730446040058020756651957107961722814381766626644893852538840623278646391461729408306263952904305881804266473283696800275348148108406219026965508063193406507844039190301025717563037650383923104660630859620364842154814121997908832638807519484967345659960699664464306185636137784141061075141466816528312779094535463277336217021103638059472147489932053721089559744078232081976854564053265829160957801792086455785206586151999540179607980114568866426133867213867833470137802145033973071080938073114275799528376966807386667990002519396954457519976664494840752260778409816594923305303390350931877348465945607471889313740206801978960715571261247021716037727856482790136043688038879161690863459262659040959958369791808843982636940388295414799793681648900760557291478787738685137971622803173635535848109213633958525234798254474753338660975580851855315879474246218527827656910696074522108181644273075034912939216668799024358545853520858993941365191384341514489273917107198195714025839714925018705133677359731756423293519532057592887960387235934308977164273857205409124248937623829570170054406433118042274212675842489779020359596330035092401370037322471282710316542821260748910988990035904408951000854137193193104731505484512140272818011853359266234254837405666233186660062823515994028833478551071645075946353351864771514267166897926234591762327093713485424744288630924811507327048901312401982899151187625268435874036196575270776196898226100053976171870897064870161098739111357371986064903500404417893070688241)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [231608473969928414310486682777603586582201962951331458253199075066489398775359,652577296544666476773467933829741529648101934502563394,84410846095018810664357553767239274056,93546631873488192781522524812170694313410039860827,1608286997500214351074310847392909869805552870576446403377210476770600241623879282,6277832110603886093028744183067021930236176124573532081779,20284756968898734161355306425994879,295012730663685696769379971,4103816282623949518504978340127244362323644067,2476107379352389847955176115905,20771366446794585816978299490553671,32468539656637070856010,19481311094466365247307,37045277922313553989541,196317139414220319764328101629483142849834106492763208133247129904328808222719]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 45419054540705993851473227490110934085184399776764668609461678264188993439171870911762386059220616009682374535364602553081278941692705010026783422589449498872054219882634948266085354257707023030849190492916693605021193150610909608841496533880610857949880053105578041765383027323886359403820815345551853888700931019098857988424734444685653190004171897340939163695160102443773631802022726663623663691248816124470583332392093676725352646267634703393202286568583499346372239750294736797357261158617344979168830879326818239944768919044675715492851173607821367874125954060525493286231274005476342224826609519393739332801416268923433093433156563763585514840865419786595829919928861875003192112348954900693450280886544954351990989753538773097159450519717661070820103497700992331198462972640484622042396821053775138598111438238667247503823822480770723353970154167535028122671664881833209466317919915972777291855348556768533293354601363608799913822304601279741372981241598163358557351436067962561371886139266867057478359283534921863026624425785065302872629109653695593249906017925843078974782737129612196904971296013230512220162260040943328472978216449161514897848946564623911237936402211004474829233153356818830834593058360335770531015962372780043124862055530117546658246700785321895025445037828344032406849323006926072977307746216758914639042103429563319507726716007229739181010483714760709962771629961133174971853555610488909782997064827832338665469039861698659974389045712499653256464450102664194907220694608919432761515925854917317729349591225619603159890556779559564024219795647793707930235480007905339704729281344205227397083071666204010468566702653661200746499373051467157554884947835710750980878611781480151730449788576666383286521122060019602373401519677388699108256850427358979119276630091859254094835106393833613344474657137285975175903114048019587497744098730705132067242944111533519253822467971752611120191315845851558317156895192724651996932630091424439057688760189354360904067310062195917806358576766602490088518837733195597181884673110356432675569335797556421668286381640311321894913548522419344809902926505749036980827951087243715354372328148911741285543429245277659231215955830778527291118073345090826830915212084700172208809608560936877561742547200663544014363365442917428692505610677213598948497684137019081730719290397973222249482268234456798853221713232109649391973624016141411545480404240709562226812776210024940923618778191415612407149685146657310126061904099715810577216475905822427161059450822105363624965862809014528180658270182563280391242833276928936682245663873090041812736594581512981741935920423743217247756108106430715202300842580941493468692300117207351604392391400694407180450932935372906069649422402935799353036926569840630123419065589389541863490980423220024446730554351536102482090508095408975253288)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [36454045292853947486217,309521021829408666232442937,20771534851374907582130056791609469,11419310148911515955226479741719239709822767268,383170293290749654633127671635255599727393092602843317,2535528504486444453575875580208,30108635492477640692025,309521022099644417903317321,17525824338742845138919611322618193,3109858921119466429900986962263,78926619545193590821934540567921553098445886640592,20284588605422479766244762825150930,1631241343103907507985364616934090251139601354301685605574098953589203,261146278368793577884635604,309521022099644417903710678,20771604159091850724716283287851479,170160981271278016495393566037111689692,896403259117035646062509064476982137966758486377293150105878729914139421773495488019066671589,303476393019532904718553574,19797810808778860243693994664284650,1254875836789107744757041045852727698283658306515637851348075675299715600405431702757759406591]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 37507220194538386825096747066307376632539272748003723943481766388504588456416220474241273265378403161146441809174663486798507417426616577713977138770640747284797021176233395658946615186442099828794150363509452352750355067180305112984917222947981170536267701907538507655449118642379594576667879311119985944013968427216847445075364636788658012587249601932589327576256107547454894947802614396335619768924533888626658246566052596340104521386400535728224604121227325861379007949754418892210297744639046892171014491004909202986691260547707483585586038838191743790207307543249732862809466737536478231341496762544311019247859762290851396594323249076412923851030389662342464364379912195830538409487793233736915965217195623993797648785761219763480773351803146730964336736598431217121794830157766467193305781464424375523565275643604634429815056463873694010388972241717389417425393634071287413395160380540181023749106354413056983438019719561986272532792943234477978901616624325912766317550751729241736191147330360072780205766491904000637960198139936149990432938228378231670287757720114505062353804527760587314402515321803266199660914688303415503305024685498050332772437419093286676839618745394431322530158408408650589220771655658349813540931287298931553516109029988422227681208649577167941023641868727563468025837377261097781988297287591120444228001630654317985346119373983244665477121078755751673808958119156729626494693796599136246736669323841344477024714324461035066375556954675953657506662671858742267891330967755172169924122683351948359832283353286507339194079499755647738389357603756924352401060329303646482719440165855647807062274046745827180846226943176726504827065345691297031191729174732810530497587717731200922206786276165465177726266597022833109375172479700491428234630975397544439296813278369388161728695653567222877545235111573945418658498474967472798994832283489529594015317696948914284766407185233421374939583176628638214756351529439937531832935149192529893487914721596307703849191595836730726642499490363793112546638050221204939149110176249466182791219422846887442947604383686196046822785054146898846583148855323663510725024202179107597507940694564656852344192975937498173674036722551820066420254203117736514395212669529882726961241216760839494514200671642065400866006820804622944572289875736097672787045633491649250263661381676482823885300506670508111278059119057053841389258122685195077562110032435634856256133895816712461076072354104545848801022875374792312982760167741293195611130704424996978450266746130309876832331943796053412956014612257502721768882164420133209035138081850709373384161302954955315392338384791312579384853284085321447446121562836480563583587190921913047493351882083926015167245740059125150879024832138696036079012815165506424746545187320752107621735724483103005411460974246421531591868324589742336620516379793176207777)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [261145687928903215474299433,34536322565478410048085,4129879201086446822859093987938,170161143213603510025399855116448649878,164569741293800408010204169402595384554116737980970467330533511880,79292039670351588735868174031178817455720921617112,2416721324433108794108999127864,3723878398533368261188450538298,309521022117447692461953947,116928070857639294660488869704176333834568384664479,93547256446837478030520227552928802510721870943145,3783299521305050712449117705130,5575845144786969644191123156504014011029312431,127329563120331348764156976664283451812060988826986113761276912059702361869825829742203827,196317139414220319764328101629483142751832119880927349229235762243254435861457,613532320289746,63664963551969172517290652709864024861238821487053889945286662892383066638777211445990369,85080896432364544363243069945636606948,93547256490393621319987862389781828618992077132777,13174672095529879527484182780405091941828189659633832069263994984147923810044940014588,3451279662038239588126980681367585217951931595683287230490789884351487]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 365332994795280959168950911394348381326466129412443730036245765763043385146081700147780043208173210383572927374638335673319924489408153700087573621106823167944012685737348355657905037218434403492712897707657947256807223282750015741993933975051021881356984093824265286265848863636131535062102236979998500076761724832487351692423661948878329894282045802706023615347089754302545205958157463361346508627029784382951397660024140937572141226157529431301551949867060966296752997074774124305396957780623972567693831113079742856909146736401476170630778622042994149746170276416449057748116303179091229959901504045202998995661930405085682568857037470667909702005548741440827584638459392016192326767942041334458345379941396358863666742409554103462178616832570809775531850943962320313400475369119281545580555033058842129546195610793057871701223119388131121901007165512624491787984842118983378690195121023034550735252219019103058699882645457117597548639573804181442312849181698120538778279960623258933976759915909725812338497827500202853758304366708725170444725036305553388756820836913745742957224620257551450390050754108937036174440168520549350158142916057126540923859747301249629106030751623137407151374243841128930873099361457263401229613723471580301797645978787690224102839533982390921735781618367637954731084655702111734730156920406534904646380382499560770863354216402865576264875827409735277637852974500767364362390975846528722943029853446881278012437708107522690076940329331284249456497941410436272283378605752294006735267557427120517571652446593343989403001191880389397411593935921221467114516146572470748422579343244266728244536933915893769320008681622111791922853903930077565201935878612308143037877010758090021463012674699185776539314036478065725133468678824229201111714358741455203766172575823844301657038109620971089701085243818773808771523188495917693745641621347337351717526005062058529148598412533995010331129925385218138286519077448106185102472782327927552609181870709342965376113792888852282467183646408304097259580881492834731384260910359861822693814363310545409770481528208664497733849581791145363347075325779265179665266000089947626527907894275325069388824613874160739177351968009103416046571369034565403444282992827743226769123596300473022489171996751364428689840862937664435488289977447601322525339215092425035451340026860900906569446147942885997198971380078477963948140211954042464078546088098554351097171625922794641923687856658648303622697889580766145521722654360918417905759112592039812688252605651564744569800836016941724974534626782429158381661359598522819811196443640049668117326584483482020956434380890615686256305485876776051823020330325658275820580429407486008010969611447536696927072547010960934155541395674152645692161050725484993593956260298357461050081492822965788684241855507503990655179783932184368292071474645051683244689228)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [85080896363042316620249683705732289635,14273685695107717237237790073166099473943778411,28041825482103433352302,2535603468216824822681478059136,3763491271455481086040912352468,261146278386880553826669782,298632719702742254653101320,261146278008532001342772624,309521021829217316310242714,1348155320678812942419592555648059403655488458637722032207941932832246,261146278368855160199468535,17525230079161642781551471453066744,748378730923669764508326115180599327231717352347063807]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 818317166350347310761502783562628403337141784962699132189773066915043013301193446211914672444005861403635754327876101417541434644220121392957956580177202604063480836197960434629715045369170673420055102876558346633370069014215080194616690630809559853287335493033991347562968801934904306926806488221368437182726406011454355376108380101462647755221700309854021144130792883361186352866064151542441119684952956898561572611881649536727990296991321084272101268141031861605623421276414736794558797169340434552209074278115765010409491329478411463291323036274202813170383741356406840539161996002475105541042854691348261206856223433492252075399799793708941508590240296211045271364381549043769830402434398299560803445512447279467786251949758047488247468849159219273162298036997415355205841947507858048327336917920310233117754870643842630139048005475472311421900607027987147557218088945440468974688182938715125090976621152378055801703434105251601031673676979619647202363386039557979784038457977184632221768987573270612207467593925915387131458560338534706170041828150908295843401814810284129735695684390078385005274544104284285524929937264378776667106428982670290489997828858455603364725673355917124821567311168173038952982445532172743221509657300345099004875904945623931370956640113098397578174576602119505382255411306363880690257864560970258629990647203405380357993686846013120937912566434662966283708994471493851440931101140190511167322101884944276183897355553142694172878659020147427463307403984698950320232760722950753716102255908665570781008730333235253830606016355578889424653383129823336109387637164791601173768647793103975582276009783852240568814837051433345832438223970526019834693627086665901948830550891125179941283069737191965874007427400547693221271434109541913268356595969777231700754887679309518323857712965805215228105761569622271798605912864854094773124823517677452902488004740925264041580542635242690926018161335338287380183834994985078176691686930236317065403170195446381849465210088948110093957270332483658047056744342003922680712793476083481229228775508885203946285848663431440986266412150092429347693900088304199285909928573276083088950337395129669185413045503178099997924230640844913130926205937343273332068056968187992257646010019440475375128503787477635694613288320904324720924197253133021538878056661338335439674679452989921941302200806386798580101182261558621757875642746345038044306924182688333653812881388780561299096713970854259958398254552111940852338613096025557458258922444301545091902235941993818842368744376494619094090226891229568890992336864646308313986148207786275447792506054609117426020686212220062909795289153085084908261683441168810601331826792244562914798076586138552032159531144421873015289588506694334193918440689461583716251204051295648566762958194918818996477837)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [20771604154251128382402736617575951,1348155320678812942419592555729727836655119271295491418712291431044624,1348155320678812942419592555729736476718261136625304205712200631997969,1348155320678812942419592555729732489034273781877685494291019790964243,164569741293800408010204169392626174585729868934191914378430928404,1523401556435304948806696556586001759235084389742476537096732410009109,2386233390402098653427525143426215654629986262497804410156656942536214,2386243263429442580663778073241310998733016158912998211635837034190359,2547879529787029261004043129892757694043224639705885265420803652081176,1348155320678812942419592555746065378032441310703811219033396474959385,1348155320678812942419592555746061389942716627364036977484602466784794,2547879529787029261004043129892757694530051998676019443148554925921822,2386139596642331344683122310182809885651202246553463296104446071821855,2547919022699923037923630260335118357899084905919094333949427916625443,2547879529787029261004043129892757695016829829163659533323288956786212,14246889621012161866052910798386888664036189752470319782957568657480373797,2972677039846905382,14246889655568561087866212259052423476361919756500884814415698118978983463,265994672646913230212191784,220754732801520181379721428202566567487404355335871097188914614001217663292969,27156814112127991043626,170985300852861695640740833854107187705163336381188471197831061824651554608684,14759124775379198203440,265983899748374183834048049,14758908595999746709047,170988061605323596611504344483207848709337664864453476577285345209606677354040,36012007788691680155193,34682941583427567244858,37783183533699854128699,199028697465024211719886943759251801710006558593243147496879638183727023150652,37782895303323702416957,37783165730425295492670,3723874771755909417295556695615,454574852319145377717311040,171898319936353585835727358045737826896705448942272155846865221903385838638661,3367343200458796814512662664774,2816179416145823735473568951490725899028613000317154503377424424095468741502064199,273246162682239038474311240,265981981647278481251653198,302267466641313578116732495,297431761831604795537118800,253896560373899528607061586,1363726870896875223576226257223251598213279478229710574146292068445569944775710291,1897296818102158646038949836897617039047503048522148661523309084683832651275195988,1852792849433173496104501942018598951729093683270919093843520352440789561711416917,268403669200385184256382550,2816178511520126578813819548769641771584147991989502332956933059634572859772393047,309521315283707463119885912,222464193916022786269402713,372367009952535209028408922,222465965307826231103477339,2371537792149178548788175484587395232295387079215890857970408091250030354758784604,19797870205722967851818104183510621,30506893262559937262784989069203038,289494359217964036312377071321318268716483240738270459548963584204032228611679,2535598632217677814875058525792,2535598628087192530390775518817,30506011840789780482614443030926946,1267801729533547841065360971363,27586226269962689858565980731135588,2139310312397661472357356459621,30507051718885260921359753093502566,2070083603224962338983527732839,23123214749892437849155330336511592,15497494193489716553466154861614697,227316080436573298571740007201904580202,186104982232517322365671068919325677163,20771386279225018552927245278467694,15497008931874649060930056977274479,35049202246809978369700637818115696,10385831803402543199727897004529265,249905249039367588420074943899864192626,658847813987012860915527542335177017153139,8519570758174625186912928211953067431216076404,79290746047453670875028258608245027209988977251957,22529039199842916147858411875490772423684365787258210244668611468949247606,1685161236438208787574698647108130178317828015344117710918870584415865,4460671775902895790023562472090288541533787770,166468798259211397866408752834359345766735790904021646434374717971702707541629,1185850317191569874185821494643578323516713261686395838724167868929819950834669185,231601848643921384462221910464415667163178294698822698334320906401097026000547,295005646213179894176732841,9946818448222453654384628770982570896504182448,59621786596798494791345,4278468282136083506145896519346,4090301396164705704361229637299,114094036660,111947929269,873017064445622,31878153758902320125623,32468593693245193639611,213510991308433585332652406960883966036510140845116657841519883118666976483005,379621450313938518376634046,303472260372298475667936960,1852872456494524150988855647070792424665742806385376721731297479529795001988044482,261155133040171328833476292,222464193483615634893592262,10385237520851306538986924755703495,2535582907033158461037272192713,10385792154261846984980472942712522,1181544793663738148657753132429191517099724,22798696191397717548096695399405262,23070289990940811886609459022924757069365495145250021966418218742528530637810714171089,13357367940259323917993058820500994780615183010910041114969861776231147833250713589459,941271192344216480782421738971175182790195355324815226842430477349349427219945173,61151384498883296907039192653349934807,7771602015993960856933198923467661542711057599490129456711739464332708146872989144792,16772022640385965053296891967515615213315118809,309520136601859292814431962,295005056259649692946290396,2416686261895964027211686237918,2416681417779997295628741400292,309521317301386068491065071,295005647204031172940551962,1897309488384124859912709851963468832964429773547915018301564486806925962899511081,2535528504485291532071268734773,112185955726258833685704417230725757825074390663549634178230834773269942523757,2535528504485832034396907984750,830088168825148799641591194895739940526604264417964871762471389116875377698035595,896795268175947656031964956832437329795181571259752136841938749317483928047736737,170161143659307871615044882826491811746,691514918939515740540465743231566949799845,93546988728967511588187221147875040384250915903432,483832988065439154488893978761056751800528667159263964288718636903433810892830746077184085631075015088127]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 44393080034336059368095950086780837088074095634102870934168009753007053354180391380036510697692582003394929830804366527883710080124917376382472177697455347836517909886510495623206841093728308462340686027806372566483995240621663308782055708575846424819603633868885885241144830721158271965989138255272696756802993903598339928632613741278813968780166960974980580021131462200579946287475073523859231292928415817980069714241715568546029511358267675385118730366097681575608499071317285222579494834021019333116344451594505298619564795048035068767407915046323535779429440357780655848090409461267849937208753913867662487189945755272450778721332637552209074232848682854061112626507141100400303070855336461984574637244300682992896054486178030207945142268784042424171677785942718464163185961404893408874674167818653968361240947794457048047420881036915145472556985869138888084125823290183662752185134813581263240399627881865947402527750108575098369640373998586227041468112049346693721632846442049799656946517295173123882574325862144491467486982875610881589546231113903696576168003314654411006210902890711561320989774802547469238111792507838902528259023607797059701580741524001151336011335368045754124926640729475160051427949524023467427343948830434904848632499356577661548880133675558580452376990491732501798252962806341850763927382998671761975097546207579596600501724446623642976276374128296015745016732228067094088102980674570699472316761928125361303707311844217223276921854175298590623930303240666721867951128955035392028006212592678790220837204841993575711755230211694747718949290272692984666350676830276564477953165940930361856486307557068724025995601486556737193834023930190424035211811024132970344250826179983850785581242775193267670347066394172458900866513050498712320178158786869489709593541143986489918673051699788990996390458186317521876774052477202402657222137626898956815236373352962195655652006632029860994711559166052972556781282862782611114187959477832626806712758670057422923490420606105030315261450236512346132916437289236333883138436059768934802277682535908087265067864860265775709200811446354417056120515356610490071348912941675197837817941236413049292938478655535933871201968582028151106585061479634721200753610411600161382380204547895196669054821707592213040202501946804453823459892296326005069951432019583530027629756280084764568948919644478293006795506270555028627527271470291993128213276240220397753023577560265593078001818822193596500100106866322830018518097958603134051484207289459559596694822691382767086213146152299689281620831732405824665431243893549106821191918074886952253687544737325003190461589534048714848714964348266076172893415698181334871126655447770312954330693512914513833443498752014577767112713885579087377680829638669584823679436393596142800590830938618173336176167700812172941084658834693026634056425490804323901890735685382592639324466493206958250779136787646954343390247319694332381076391768168307858563363380365893747468929504656827048740040118447090083006630220996998011960090200197355330046509084012353243052797910851900373987412120952091893925781619713547846166094761401380530400880086282959168310212258061616783212567583788228745869210710690062590373421743245294751784127936099987490708960226072676564878060562858514699126453285921952786622669305652085690785786805)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [81484425963503523594717684719114097778333150369918,294999743326995349807454389,1822392825456517861175964883128,1808343163385811495744004290664237512557754358042574392541628117351629107039983850,33832327020620519832999479015528685,6277832110603886093028744183067014675943226544263516444910,2416744296533159259623604246767,33945450215193973840112,231608033296159659714381258865095395042773984819131057375238174442896570341673,84413604780030732745449103128043247917,27278087715276986877856486627268740858431237900125808054367039085315512623,188994001108288169607600809794932030114868345722220921941495320112691037013456466013739393,696982702843496172789981111226475985131920,696982703330561238008618054999703496415642,1348155320678812942421054146662596337173703095364495656729639353735618,525619979147716,12668108303944599452461950083371580066676496838,159231792789718922321038125449984411873984940043795047842205086623373851777481,573443013493447782178497034817411819769628243759729708975747896645126996874725579320536114887478273530323,63665024260372054571324118941642370620080398182221909243989290704441413213737426438216181,100367099473929917360499226163857218038,3138931044100571671597332701743412222148750084772083849727]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 18406610807358389564479964690456394405548489620828598261667088554687331779930741288208125878140407972583316258729791740695366733131506221081940660906356480807975202576436263470291578499988455748925466044612696141598596105611044053635824541498367791135026799826170841041320731456438274616807782999062431901892510056750627991523314501748258018127887520233423429830920652067869850237377596188038005045965216943521182752267098671750061075363291597614946530306989468742626396984894382645416952752655339745424985207512174510300514913699154233973459150510675366068798336009187318313403353332683461291280582805558042161922510155968035848707094560043351397592355295058601788774202355985774837893809879686273905721972005685795245251268778117465460466302709870978440022362008745475484657670216998870712836309692071592859277197689844791409686238357052713077702190050005167200029364767971564412506453730867563768611163893207993327452703585568051984504507701305506984605119040087806816785074304589257999575142187851053635465543540260617791894277531379393808617837400601783775624178234458175158817981286154975543400121340133872040582737358474939876902390356706648773302484858033549888819711073080360680208674268988612094010140557750482326766537919341707253452816104826003759663070269470183744511481915531649847351675957262664339124434355474773635690584978274109195069187004767975327771607960638324176655679113913581242233581726108484973795428521551554314214232367381456641149972871011894807288202455073312723391632257282987158216172764309897994430950017245372654144076517185199099982278976237559039049838491842810402906951194489847719348788965492216210927742400346135938818301463602485959909492572985198297752796271567172477937035281727251636256346988883699234050369752818931347946758649170997200643013084454331274310151457785193740143240928330006649882118982598278349293193438291043831890191947082385778005020953375616009252992698874958646387570196463176057251701453036582722852829541313542896541135266225431662161430250043431943800702939591777426479450043064036330606799902894801125907281368121583957220894631984246086783837991858523612678831858695137663478664606839256837609291426605499762773755302916683430122993405789318582425011086778414236289416989232529987517399744094148323708915927951463390687724992726466062637467513095997233590093603395926071170807587685257551364756486111440914749085457721766419554754607843490841935666070043959233258246980698660707565320125258982448925956476265206236358986568520916036063895695358491012108984251296036439943262928995063824596114729085547027192090042717503818936995376937105707979976620460297062121193822178198023647008728813619263255240659678806008037563559143476206630376478165730737323230066913827980847285349546639567062501598816002733971975703006137610293136147971921062059389509659533867056650219757191885188835884394846773715215698767588214499454912652401927985274378364)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [199031347789544564041629843458905654987370827176741537635419905463676041320969,295010369642523277441129243,309521022099574049157307215,309513936550057976763145053,93547077441907800083267032380534490709768914230112,14136124673547753449608799598499050631866848011510201463394150165327797140,127322398706113799226272535229457354840662803492589678241631474727291306896029474428705700,27666464560112807523665977835051941,28272842452752722941020493393243264631315666347392500546738371303815306154,211696328729285062639944643114191071592191029789406856577379440925988962327510,90473172066310845434276267758975298428119710777594871559780747396965132819444,956092577999516713014931007573077130738000797679231939954646154063271361255726079]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1607668443874109787185213584445893933479403703505184713156626000705259525923737387153748640015492461377366962581970427123102280631971788935383976275790201418285932752203561744592007723081135094058208789295841661897486710758383335940078653098606435895885834991242435181782486511047841077667604903831658253696678152814899423649692157457768371659525921394496083587806947501200345398308113462554052013609985180578394472539278566601043106467199256682994940164905636986972174367688275121788425406155860734237008387130945193688664164917384326553186080412839510781090038844882536454035311416355881884140243195598231470201239992585124030339832859338328519247496040772429048639236084896850962662285712416806957339432517171130005831025621625715609924390289706497706041145687794462861120440570726738374526293701238605446650284048387481347708259311143909923361890527177507462368797489619985388566801287447751747312792564035071376456336215071087690442315691324128265297898523164443560034640344067705170351407619726003683014730549381872950619004332233582826593396642455105366070179778450821822437048252221837278521626106968845443958455655057638152756348004846993238525019489483820843461524152145816495756627647770486997070987536379746421949758049182511757954103918296327593581746425853771495428148244074018024231300881674292841041060680286561659705423619057890232033901066215180197576904183128268486888263082214233029105200587401485542635646751187343307031885654814299300847316162151736270814289560974033957675611355086663407540760429054282030401486823023213494361572325176550493637560501204756129731389797543245937636276735959397903307668887174241672149664679368103811141986624455221035533098891360506371939559361554481256210281927283101786818315576909262971201577409046159932822823555866027957060588145050991295778429362426341096165338832891788709686750124914852577096510837989826458630754659602829056060629056285705535041083111437795198295849063393693182338954061513023272788378076516882012066480945264704262809329060375742208537414311852324613985323818504244169592291336566522269161512078689711715743139376243997789796530395711588403200624021673565660433518891530600438268319700744329912572216996696681531865387578220959212844476446239442034514231146998995490504142111457617636245088183672594693136559557433554244815662456285343711613439580286132257950164930883608041703098914429178468279038416450266399644700375918419657150749216697710420217387464573938810722276435779789091512239194115744524530805675723071290079397820384604874225620759660194410314928985583408363063677113479919802780921718144028978445288090099026491055383155017259834449701895724065561781752205983563918743656186274085589107095329024610442082302091082668602845790947309323703295356985819063425674939796029074784875489510378684237573077592639809313042195674240795268)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [309517479477894423046937751,1348155320678812942419592555702505246976836505249798421300554986839291,124969809334626825328578202993148085176017418509567,20771465466279922465205423906446634,6277832133989072081524002855875134124920010528138126220612,1348155320678812942419592555746061389942716628573110371051821317905769,3451037743136575694125388135307903358152369586235056172713837756308963,1685161236438208787574698647108117549029136626558648675201551284985342,34830677716178141076991]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 9005259461102176860770051518664750358417951166418827187112829988995253839178654469344380672929515110716400649461018987438351249812491012985313313885979265014807785488238092348814300215893981362053564023744247439350468820736101058531879971667799534133902185941863845419267384833829556801972229027526532241576085078645634368886413295914896979072183671233226669635561997125967101711849878017407777861557101079867716061292139538175772930803252802054135519453490561789838826040719899711277298070035213874830768091132119259951831312396140527581018134044025834453607887596667119933122882378745787863773775562697245921005546964925601942185738459355055145280968559806512888110700198484302378671179940218019783242806955273787192988470427978268157161174446492310613021451401292134677235640080092579383018085881728109023789620483932067664979409668450931374871871147281666890020821136154031108920796156840650599226829362786544039849313723260857601740910929513444504773951637356787784720639980161663624796209159963279498049938053722193915706884033395864718486653092717702748868304570343433820008059648975126522096070719201576457381000906735217391930305081455369354915240325370303608267389537697731797378498427030828292434025921381767984927839730120367941402968988031727250204063964210483880298465590224167162207988883208227462646676700095840216401184660070480749947953518886213007275295540473361918595297908064858456559566827357632004005529631636182038926033620378278367749288456716571267086903710571092217396615384405737896836327509421654809922928927471922923849018396272536799573305246614162002789448762942490263301235570337890040081617022324437543371978709035807861883205713186629179628832042566156357504821058501714067696511128347926488474638950705794336416483074418976177963307632227861411678553358686549220534962914385424739392345665054724977827802794200430251292060326575357035362403884220639835540732579823853385197005309519817291969840040712989306606344651968116323653814341384434098075495829302121152960039189176330337661969572339313329690458883036131922855621763902512945445839439934642139540107324911986630527208465364963592035289746907600957536507474491455595325009600694234117639875062788729318543440149647914794300953050832857180568297106721965170541879555247667032258234048865544315409253282320166944485803877070665738377936035371002729153095330214837612897830529136160537605878727500698568835795681725602291798501049891024019688538743901556736363641446018153286510754530635492580631621710209631011217837099264265472456972967566119911731222245872511649668127387223683574874238443682480497173671654480340224493612682905119862167951020176496764042897720051866245411967433982019700086515524857203690178439553344163324514208603255996238237391650456710124874815952288456465895608269393484866526812004489849999302468660817)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [295005055827251350549716484,164569741293800408010204169390631926815100149862895132575644409353,1698641209771784107472032333068499256406080247922951431729811816603150,227305209928726561501765224,2535528496811518125377856495280,164569741293800408010204169402595384514491775948739909102159945453,2139382853850444941245515849454,2198811229291168968606778941167,295005056475738919154769649,36012007784290412420851,20320372486294523697715906623338913882195786801456485356268761316038172447,2297877871588480788506247716643,2436534405707068896059181260581,295012731402225464567684904,19797771156017879625717491373465388,253896265442083553451728685,603024821746150417685935476077453039527040150072782595359221776374606649126224580546123685681,19797969240934818338162183346216755,1608287000261249898997706705469104742304737609817362543051411173256130876059836314,6277850113387165890703835145504464040411108080689647214530,60156637784120377454146759329219629215996003684162532518639055184556350904951106201669866689545789383,766328893631932715193753310297226063654921273053503444,81123198933824880592662964514368260672300180824034,4037043623478322671858107940707137827078765348041988223536610784024301189039332141740493394195446306808422394,27156273680172707110908,5709682305686148469070956687170133081766977535]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 89577834508407272602512267223072420213589473819373823946902858632670362924867447134685162965057373208551978783868140051313886445823020789411083071132725829970122830660222527207871144089953476258314864536929557283747613358438538895491273197482788210295857097217940122822688444807935276313882431871562845573629366490883335031579239554578022944609855467368291376500993471211657683940480319501188889639140978840198987771810114381264860006447534156272861303353963270861693590971095566786324307607943329111766315727891726660326591325803848041665255809946283202734717830301934272888390275045432518486070143320849850642111651788648843896232011986840238966384063603956911500764207017375623607170368891144548075813185997728490988653071070550308949650756883521401683792380313022112820201402098399797015093384509602233706432051714231410472444032592029865810487029482424922921670467299017472551848246025241924315849062175237087789410774052354581553242102222539017320128499663858027169147736430921323034526391908351338341195707399623873369968994200666338879462031044610234855746171945289641815468807757411556361764533136227701557248799178068374185009846908894345624310384843103644132976288827467956374726728031218286615586558974591895643482794458692333606307606600601506803670465093701894021490490423902264218788582250368768268644144122561619142658240848118298078123804275233479918047891077938755872501250657054388244338915335280064847876431000179983595617078372039696259798502533699799262425429232949688881087027165660031384649336965995911312299944488581610872490653161857585098083535897031900337210643286863061389989189862907274453250556367805404719069121797996781891928966883881643605023510809848533739979145865531203548053040037935841059955105501918545338231661696004202552314653910307605809957890997551726775150057283580352087881814518364476721586117747082202139712908250027419289626975531909418987940763114723997695255801904692665314992946249483898299377297805255913972130350233186890576809272865181921092370689344741839026443347145592374906463042779436533964933258515711194509229075041293570000869354166429481770660054605235515215421682847757045079005895949055907739661438270748944046185766307724734839148331821788939069049764376392184885545960743043619008117115550353289708269928399324723690606594405131434713753741763248188889243872502208048336022165179115159852374100202833671362479836662427706467405411185406337689491440266211024500521517720304257313314781877781017112444048379177756877896017879623847319827602932129049152152897705036704330777083398771417384510306297589174180743278951302560152210035616707820925162815411182901229860693552742577838583379342856517395226305608785411041324534130868333874419217417103049604173386037790883974432036508001151299936040660263948818442144819991954489062500867146495508001519288166102686258863955013927725311517136579210037570949697771425113153553746294785236861)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1608234531528819387879634222905134360315899819338525340023243098157124479512371265,2139382852078620761446905831589,2480514219518374474818836257710021607703094076709879217882449186021608,10225780077765292870779139164777660688560818872898835079405,20320089400272098603150340851099292663840485050334075735210300576142352626,198285677812033142665961716,162183341310064618347615001227897135352,28381652659265902927399393470822693270206900182248695964514042410529087737,19797810699976127224593879537082764,2416686261009979848927722758543,294996200885657632695411130,948678265785539810376715477939239582915241873916820971112685313051330413328490981,63664963670543890619973952580892013001408811893883671680402190248167161220470428525552105,2715789082839074826552597243539574885213609153385802328697156652999881320246220285013190489552061148359188991]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 10721186509597277857449786465831398706898063807310870846587360589868129534471016712336275928643206045718414964305770135400489292198934363934185505553662501055480805595573974692628517944044260383235575140856801883102826501092363252226665532803768583625394977553977823273540953710948289295184611093052874244976338368265831979188426568543115768603661918660677739714156331165680563678692596864344596284195732137582111268792923235958307002029417917748167524710696667243825330808091889809178103130235854740204352772656435513848059405025754580832793595725251829357748525223149610633212158932968302950984879376052856761650491669574175964035556602473924572894297735056722285685478771343924058866428685367187250288884915353270730829334779198378833211899069646101290414204720463664364143774517773470404352926481915802672640944822066712413948452354994501471496904852502480799369726345912919830674382055269403713350547335365071722104057486943907370847085117201522615287295467611538302474979958781714371250258039480669694850800694168778544722223480390858282286790887564258504370957276593007080397073018380029530744633812712512986960429002165248017921934664440229530360363430417849692654568686810853966861095339201094313886489069306925426092091943839918178504409504974912306138893210232804401992979849795744769110979718024118820024841528146163631234111078238520634769379635932334113652371994193217844085189563850911959810992266806183040059693728427267284227326561752057597432897416684082847861451068599165239511805834528507663444695670377213938477161197784793489001690431906172998546152272362385620279818704635012377993006206753381272048929897299028360174073170685018984506023240757992420352475437868497409233156791089249157554454315227996819083157393092751840720844682671370602377742337136652468019074837022552156302479116609994870921014519225896487119338308568614467511906798883863764117605125073642878736628284076549163137511107525041390963379915276327504498295409750679999389019026677832618303345503679922979438929813274859235626757862218224289971573328011992495140606060243692667664238867531745000170932969965452817733382501344166009437001471873445101517183915246324303095435949849951862734069205389198188322515730443254403405474925792440342600453890250395730245173436085999219530913192954798118958930606110303512933917907955671291090148505866017944747088861696599493965566402027961309349776931518528870268589868235182644412026637387737166290738958768647856760702398023082928622063588804675460036029660090639489914827708071372889557363503613996579843350648992934302948330818753016165299483745319573488918462448922176665348832852021507308021341630005716331681426790257894630185678785764656479287996528457419736605312589639228431301179410115550073164207482867739974534141800554518285740919110043802311725041395948981955601243890760545298496748012120)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2198842661361938574202359800469,199126140515613709470869704215585728476789836146549620917043094178,1600854592772294117780560384804638067508442720056647561229580204870396812065923750,13694412907353157367212976684904281094000173903882620937214602687251899117,960849642111849721524388820393734623423938169972351785,46773717415495873940781887388436037970868759585578,63167093939933447388834074361649667415354377877544439325416184111073767759050843156013919,343771570060697352728784059138965127986250561314117007415294729399215692342132,20041041218137597158871465703990239,1348155320678812942422150272890612459346036282736546780902679080231930,170161143768246595071960188640453223420,17525824326651373333515260754945023]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1149314265861063206687854944982988696956494320298274986341228279378357303101526745527744383470919586712612434855294166235479352028192695544891635794059810763732480615168319933324469048362088946703375960278711411035239410490321410555118537444449658470954543155980575791970648645909990593330268647446168549120689952678378383248148568771975333208217118467400838541541680223572540374813078554236259758101511805614333088279165990865183408446905216837674892105375791024357955684974950244810122516652873359073455389450314152408756958546602804274436673556730321042304942909292343124714405448800106358092249653199056878571340596922597998947494788746761096611714076611162192090993773864327471195149412358716487851300994604245800248990760126979905819729900116736262006623940136848383269311420830791187557660397023896048262568840975658177457443653173806102134347021114394110942030567854154168395699033519045533294398193989187650892919175108416418192133190540552356467775035150828763435801959845129346940332840746964783867423245032795658305311711365885781037307137620628416040472378707218520740104257095677568732273304005327365949821246353513326795606170694152842253221094755159741368750978179686257791151741879309576307801738985356170476300340744904699598668606920994048702949717856872548268127247635334336758735300798047856724973567687571327699238427249069121036523253002604756878889597560868187248227558370189292331979271765358669660427054802812266621559753893770855233315982804626124152307855251165182708863349109904648428507638980985370274783832859350710440217354063541852966852225744038443620815308374385902342581370004976542807832357508700930410976467979560195707254530137659470475821084046434029255192972982557411674975855819691879665045937765555213193092285574203482648069679391043863586536676276200707969412684224405124070643453315992291779931298400651580430696493079710436567519338508924677246954693309677749531924481471364651471463932747888578596415719357856129580473185320940508496863736341279211998727600476879693337057312053446594281406318277237787322609983996990253363716108141629941719365037714949973655935490696807940097890735623754722362122133976216860391877096986731716443063462464121249081763565003557291635241890205154972242464594695475815537007577931406433522339412013575998575765518370207884089672193238688582989320023096414045267376040541520615873624742792437546199797997386507588495094337772998980840150257633313562479161199664759057792688083523008417286456112513282295093230741120928784448651648393339400492659291356804448707344238537717676444194772950973444207767164019599733412939502376540958667300035333499915082805734040743466508817300590772894157923296698660667916620899393288967906602989137679260586006159277810750523773782047623237121669015217830449336712974860621107258160759212753371097263295534197556569741637735023400)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2139382849865011472601759638528,164569741293800408010204169408576910495523897376807040873421497508,164569741293800408010204169390631926815101359379010557563524769253,401523201066122052655930913670139840589666347619479944108922004991]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 36013373420460382025416236929345902309607576719154849762523347989483013587989685924291877437547825533052157143491885615053367088180106568761185021238999874326941881396030327565310040898204927763813270203483650680279777524726085109492694159918140802495760939325419977573956073120252700150886134036332986285116196448471991197846312097294173489751849361953528188450792198507344111554103546507538242828982287212216262487880789203662202732949920965513448013824694966467146906876876419420559051002585991350521574865453995805082809934669597467039351158466923552168755688432629843045982377475180490896848531552983510864636141325586371357795621784027841972707811997594653582585204367662182523551125139004699872873665240701291082019177901753704547348269249612884671245272042480026849511120911652563876219718050255937545318155388878998216402343169951264809524413578673617922704329506260262367295364259495029031102623255934068286393048138181485164866551120273970582112923528715136136571080598536661797211188188417827797374721378446350291096258282906816092906247543210775913439944733819907216587654778373825843457876884710887432352957898765815116859321010789980097779832040162922057354324570085000094396295827397865083124173183085866729875046764464082131651041372583368073862494552463894215836999527109168727518154694545167613364713002496111820347564647594668041846784302484278762423083473564847033371671887627730617992743190714757880574796054802255275850893974295482827070885792837737066965270262336980911647470228050534178002186856069478687893467400810116243186630820308606390334464861600380982621869029929110514946032543165920252670376822715819339762587242613835459366404973677019529793051894007768016294993326826854900923077038771584539957578005117999209516633985089159572776313191748436181397741838604833037072063508375811943193472106879769115102082517206070928477941445502379356877659555009583037527131441510685588037435074423532000543735493426987835010570568762837207540941573347615563538143556296907489954480845984938625707634473878095503402236413919150284486684850634138051849170489364899366751149498821880120630797960270430330069878806088693247008810934853134573966961067624907191704812600077382036326629629787070839764966911263275599372778973345728378390991729553554492515103361222515644990564603798271289483276573736230965696745591160523876771792477896421286485361250850154662700653753430783752070883233042810674716175497291686316235831516493439254854883435561683730713781834040445573485638164921363232134418920560324550667779683177075098491754122019319355342085268231580325655326406902196246783582258100099995270329439053946890723121546279496548379141785366020488718022646243038883232657585884630587226930902698870913402671625165290995563844940675601156281971380232266767728)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [20089079747778370118433126146317373878796404886457451861403157,4460671775902895790025980914169443346664711702,7847317132555608342754781127698286363026113341847342867996,10618069070441135398666672552786045367008793674755295602205,1348155320678812942421054146662596337173703096573864198202037557683795,948681884288328476507822464547487612732347010469832317778807560559906408211048022,3367308141019678125708656043607,2416724943979443842336330507875,85077488393303639970873769544018355815,294995610878112840958043756,63167640463791354711082073635865692759832450335197243618174781552029919278331929842312842,60703583956357234142121460366817688183351214539783706183298866649779631575772007023126340119969294053,249912469606897050685832703600873989904,3050424501787622185336264353678,2178967915869959563756218247108,11044088387000835624301302216716336396807795877461139720979389973061068784,9857963961106388952739626698129518198727960565,2582552815734470583887755439995756690502954715989301228842811250966504789508103508510671777840972330875123650768538855423]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 33259474447093184882176194401108217078388177149725937994588228735199973638319558355169609824021499848242009166191819727437705169125258132034854981905530334296600489769398667254557139621526021540260369475712257414951057490208275733127339744120230126713940706871751542035403345348631744533957182052884993922708502340162421370313313246068297690284441145729767849331725694440093300546572760594940609653396669417809083566844300823661986606175119777629609790417441496623084300480343720808130153455039592951962714567644843584771302686720672211184413872424928489047262672677714615292983318826724564955937877824232689609258014389759205383422740731962188447724675581356078797710083804123928774746318145170193500385844553138031682399590278319726843761404196639512394550040479235392290240360333879841490509158110800756010340786030370201527855592640074783435631112622136847751288989569647376476076370604676430643196903661372961126406983813360003838174904576724427125397225815239467736026276543871264113144331239435100940842797958045752602050675571782313647145617367017458235338929174006009148403779324493938594895829764669611784779795144867757545572574535960791969333179266060493617259282537805899047167740763954732479461832378567081280451460591687749632731082680281858315671660846249726525728895444239981950766477377235999205299136535050282106694922240425190771581392137878064504914248947126077720065452006074699468442633486163587504092261066951241837407559288779269013067672806774540735869927528122214631398115749433432939755470370862658760726163330766227991748594800092366711681612172319242739301716994686658051903533659837007717791770268413580100838100652412394863377266130078825780727672432757121058577200632647753180566698746942912262537787928372972032829734354825142064378468683987884013935523105059049016171042623983010982470516285664064817417534966285110443158792333176326966918450057845437730021548261784905117945855211762610351623231163964161071868512396043483084367510798185738759307560555560825393795123391221194841830056008126392907612566596994432894404371014501335121662730065121929331972000934722133289593457835102291443534350938120989263498287932496111198442401438321949729028718545477733315925417070287858500125871555194586920548797964907540264438311607742552302283548480467537212534297208825147988655914447381664712060451422103223799189231351060137802099467799065186683923907103816369905261263284652025134061476434060866428032488416085342307261014441076296862600309290654092389918119819863150502073575817989796112552120631656999548555304553356431894818987516886096941101714692148725392404845351302756188393538152636779713277325274453121567903071689078446655558745224137064940261899836693876365948997385635313544370072538638430082262363570028784463207768590691390852560267539944730851265048444446966636663036605646069500922)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [3050435389646270299072333768800,1348155320678812942419592555648056744469310334824961703632692765157556,8578325284180245179464961598543928290345152471037370428481238211859730420663827030341036984658151,1941312448155079949420594882916,1685161236438208787574698647108117549029136627768017216673949488933221,1617761369770332188088031109390568472345043766711665785471190463310241,1712121183105359427369365662195137179702773772190557789155053099182586,207397146328299493891999896983401686189407495568107683690847363279700698984128433512147455]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 11077627486390257622764865278385976942392162524680121743708002222146278640682229329538338424584352551710036703710766224839210781262831338316548337633062132885803339662052645754437756558839019046791493912114449613783872724824943534816598647572071023707079645360208856501669160099470106350955939815911977604867921048493662620159823293986648404093187383306258673005377058302536662143772146268477912337844064429059378805369780681789260555430697577470137186859251991099917318382049490906548397921673696496855525300474994285563626496735338523187594975261229501995329292055496979037038441721803073671434902974399649726114723766297940135920834383662981378086166754519744908686840632454637631157420923940990099356450005430004949726704390361543854244978242599196493117156651348064836372780259691269609596295762590059064320654633954514714346354442950879615920983212013435284539576907865825293765699016590008978656493488304611593933176162726683768279831661483045097379138502957984668496899122159954413433022504018212735107647552314016373294833643377015087819008804687131267904889208442090518829032007735623339125973325324569454712351984433070861740996482381633987766243057588499336404156889639734193742872342928891725245570593995096081342843761953123120518363753799130249798994531338288655285150657561274189226696347455918067252930128635807753518680089507754655451444603129032837016639142688411458971365856498063689051224983999786856746115806619437874564875540690279834912811148789058406273234073479942713030138501178144698376645495762850692133178070136661675130017484369810188149208175175175710283499759661353292537599763143760213101052209745626050187203797840564837701345142970580056070915951729689629510896776443806272532151870087753069672239892344926287821080624243015264117736294313568411467979095397036494038669052880027358424909479167206371343251533108147330408074717890995779238023486408187300738141583210924009487798561116849230382099334964009054626969878627833915556049864285995606224113364705590248821333921415681982412399333295508768858622593311607741665477064819887918224500900013167985712929197271121441534127332513586800701873418753895212082464389208997212084820116976018540433679208151656011608821293837858812454785094766488445160562358577413292650375692703029133862519684178690510276915403060164927562634368308540527009346815014890511418517867006151187033467615548342987805740055242535664480104053844560932469994621933176883842769260647379842292848566628274700636450981305736003700834891641691383224285059212536074979630887105671512964750419259110216909113197302603171327809989834657607878736446807921498316471845158532509044868943094632411282311900925295363444027044020892177423310157464392623536783554157601750071506329833322113464427729433934542280720032890350449430401008496818301774382674167118569884827836469)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [164569741293800408010204169390631926815101359231436604973848357408,1248264169649083602390031636325398033091413957668924164,696982703249649478249851419846925911845695,164569741293800408010204169390631926815098940789501565356793293661,17606716251562299090001936396479369,36011359208764097850250,115805341938457353984855802161363001814080381769818431838192946266443140459480,1897307679022302585298507338067871978419437158965186874113025185399575451676077021,115806115203654243619519240520631387177920126765487111992294229650718593281020,856088472525019612935008851202348847838590987615235071]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 6113020391638857832550989520508045295826944648550997210930971102109580748523896468396954049740503428734064767826494817133293707292537784460685499784475562811771392869244493266007175560720639902398290334044128466756285338375831001893944418132158029636843314978045205892511311557619088360790314748579147390139472831569968000668414245749464781357623751114866993876617993383612291786453832675216760023513062967021608941697089339077703895001493506738367691577972170724938059280445436650779379288945654907965725922499467019798752990501902972751950448468195833784136457016612351488417957223301603855691592608998261012764265312236845169069027381670230612832365874004457213561782288563813535618217822580972922296291676647845858259273264390663872846815822522214797051381899409054003798888291008484865227965199974027606766151354454112279065305446607968010361210091485437128143834432020189557192509107365503621385754077441893690449351047294947118880448550115045004187462093647860260566089134409372897850688164425613984282375347430994409775384654446391599976754639539056619265418283159001895781220845462486333766082819945905870708526220819464377168790170439253101012486815819509998917893499550049371731001863273943885334566751144544763779478317731425224334148974985289666869284526456621812388518091718825179963572665980537252439323228746368529739398795160268870284850271600420347085097722951881908462884227421123939117287086238802462169674930584311375902603334304524178372124984089003088842241794980549316098271472384492337192303711517362130340971379023995732480410600871147096801652951247671118537973983689035824294218840643353590836973558148837140983519974664665137213286259734592390200543021602425300597627724751428729539888092198458956238695054493816095283489265900694983526803026826493132308452049998656367590762653012614246685887726949818040838664393496122305026966974793977170439873790429329381870246862930349225094613119121187259006973262460938645573007843456012907960046911774950268973563828887229715432360885678693749170024215744827357211509965801699989915553203433458022351689794173801764049217091055253610469869225376935244200504337171160983658640283642542965899584268882099190391991644238780609385107926609725772686767835853696665086725194963982783676645059062931138962762200920456069631592868272563009020955149650102383632896845984483556295151000495581946676127266977835343869284570604349101398945827281510117316175766952514404296788195206185705562649787912847234939114692044235539309870638205628271965822558594115591913972958739865473044217653694434929835615628615900621455741272447199854487541601789087489473407870219634189451330784968913294372229310146128862387118542415819730168700211360088010116383898443192754208963677991034353750836716741650240847862603504426462756401316049008070942919938055453221028366968446185014645884971486205910546775186910471586479628545256585426550849672573)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [210644672416862151765954488493487182011668987058410727370806947122,57695566975335097143532326171961046531616027067173406845867357526810029490103096822623606,199031458487092161782169688083438228082643449808429157943284602955630993632725,113091465022203991411107863585499136506189729617951272710433260638957427912184,69999399854463144634246042722749362158912878330653926403870885335115362502987144032426086558291095039]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 876780305378905761435721164418691260918792589592967045032064038380309785616614868431104103700623241948867599458272934572402716148717333896486927838665181386249139370359565050126062465527397971560818394693277739038826107616238125850119761786391611843990322172274398056146536173421333900907600607239740340568422072535139913317202009018235438976101577795716401462700858529459326997281681580619713954315147570639433914931340862796144951410793610510444891594681159614602643073875187853202754723588192851895918589146247459868681702111230477487768196978887875794836888464739356135009203441255323783356130261354022395626228562081723057326613841417985036447321160257466402098488681700992756225435422538805798747459386792998253884651272760002974903685355764595592118617800695352104071110431293381620582269262436147709299117771114856857980479518259908664055818328758047549501743949876693198493573391086409058578018612970785515225639688849168993869282521207196903083694837858340645098394760158722856527547959598253525776345152724543979445085137463654068494598111542881630197779434488176125785113450002080290099283761025772983589500410977528635813778512566723498603802835782199620002910343733351570322267248876341630361831360300701406975215767701396713764734607123684666782960799498281874308904786782178364039094495722373259806751208676623428706865345302462860839067973023650583881212885329708918519244195749388051901759807146408732540739964501408018926015101858433254688132769290087348912579777220747841172118189940490412061735001381202222320293043852906602114739417086633471514479762413663912977036392341376371862419688898368418678404679649807208911007278775717789193365261254687681157480254424315652961011004225940606080499829824144052846969366500808818118210104777555609726052167934960560512299504842439029664532524833776012958785323825226378786059285792130362997124877486465003788603298595291503815523892861383001397079088954635902258139006524792697371121696129612850837455785158163206708541048749035384627836177355888326128425930900724152472651669427837931935358346194475762707771127828602474549312975955878467653805600886914011524292712580299592209228700798083012505554116172101879566863927600209884177887465308734549682685183324923056555023157031774002894882562869693538367844188456039893807540611723407675960989367139913730066953505716579426877951486108481695743631498198702288197759615153100287730164936348393083794480837734100418542953042229867219645695180782090864431075556995762770436468787093838694169635465821219449030107693567887830584116286251164649941303383274486602663117227684286582969466208644315161263117770689690448916888658558275477354015118273583412505551426753468762841184503146731974911722382959741598173353722136463319599916854076109082502003995176446532677883903821160544143765598311039584)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2452280242648726821097793719032882553563816107783223406279]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 200 s47 28160 (Replay.Compact.unpack 200 28160 136608338314219151443393744242177563146757872334425269303876492227606613568222317746082543921753262149698495079991228066742120791089193227762858915216853520838047358943738343230567457047700805030431320627117779796576683572160050531999282115064967186107429578955710598929795076166573198095641838830343549429669327426268445975091238971599871898189734073632643495049278292782531465436181983528504598232502036592526646784228563150720350981235305121787230260902642748526164347004856461000331141028015363948248351232064042596183819259972062019686569112467941232111510847179957530610288004714564580149453552673725848065061693866700374936726590839069169514046323463578645153542361208459799238710661378470154881918456745298822072824181562329080938452031285298482086488709761155853805549696681220826843170986028690819258322345971699660676886122285290790285746768734944078739972386722804880607447636213878851676657691382732157702388038578044489400389348579624103512482499678704775162425983892105889816796398336939756802031583807972393269205106826995578466525309448305402542654349284298575209073973322724)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 1371948559695297280515485630480 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28359
  rw [show get s48 28359 = 1371948559695297280515485630480 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have bit11 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 48 = false := by
    have eq : assign z 48 = true ↔ Seen z 47 0 := cell (x:=47) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (1371948559695297280515485630480 : Nat).testBit i → i=4 ∨ i=15 ∨ i=17 ∨ i=18 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=78 ∨ i=80 ∨ i=88 ∨ i=92 ∨ i=94 ∨ i=96 ∨ i=100 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1371948559695297280515485630480 : Nat) < 2^k := lt_of_lt_of_le (show (1371948559695297280515485630480 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1371948559695297280515485630480 : Nat).testBit i.val → i.val=4 ∨ i.val=15 ∨ i.val=17 ∨ i.val=18 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=78 ∨ i.val=80 ∨ i.val=88 ∨ i.val=92 ∨ i.val=94 ∨ i.val=96 ∨ i.val=100 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
