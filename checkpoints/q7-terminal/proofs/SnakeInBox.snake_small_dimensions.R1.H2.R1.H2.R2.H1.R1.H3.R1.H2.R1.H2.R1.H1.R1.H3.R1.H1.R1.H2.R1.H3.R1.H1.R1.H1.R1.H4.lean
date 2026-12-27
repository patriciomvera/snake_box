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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,332092513292300,340888606314509,340889143185422,393665701318671,464034445496336,464035519238161,46981746706,49129230355,62014132244,49129426965,62014328854,62014590999,278079800105610851337310232,107763146592281,125355332636698,90169885888539,107763145674780,230912744001565,230908447985694,389272487235615,406864673280032,512417789546529,406866820894754,389272486318115,512419937161252,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,525614076891178,420060423622699,525613539889196,420060422705197,525617834987566,525613538971695,125359090274352,406868431835185,420063108370482,406868430917683,543208410681396,420062571368501,420062570450998,3268289863133344099724308058167,55572860984,58794086457,63089053754,58794151995,63089119292,63089512509,282920816622902522117689406,169343313154111,486040249208896,486039175204929,521223547293762,450852653797443,521227842523204,486039173369925,521223545458758,459651433074759,490438295785544,525622667874377,490437758652490,525622130741323,525626425970764,525622128906317,490441517404238,486042933760079,552014168559696,486042931925073,490440978436178,244119770468435,244119232548948,512434434576469,525629111111766,543221297156183,512434433658968,508035313406041,525628573192282,239722258862171,244120305373276,525630184984669,521231601340510,521231599505503,525629647851616,525629646016609,516831405510754,31947657315,33021399140,31409672293,31408623718,33021464679,31947067496,31946543209,31945494634,33020809323,33020285036,33019236461,26577834094,26576785519,22281818224,3664450022650534889795930886257,66311590002,67385331827,65773604980,65772556405,67385397366,66311000183,66310475896,66309427321,67384742010,67384217723,67383169148,60941766781,60940718206,56645750911,302267762492004626020765824,274910391472257,266113224183938,266113223659651,266113222611076,274909317206149,274909316681862,274909315633287,257312835670152,257312834621577,257308539654282,556419732115595,547622564302988,547622563254413,556418657849486,556418657325199,556418656276624,538817880297617,279308438048914,266113760596115,279307900129428,560817778692245,547623101763734,547623101239447,547623100190872,560817241297049,560817240772762,560817239724187,543220759761052,279309511921821,274910928015518,274910927491231,274910926442656,279308974526625,279308972953762,270508584964259,270504289996964,560818852565157,556420268658854,556420268134567,556420267085992,560818315169961,560818314645674,560818313597099,3723878398533908750322635641005,398064284766387,398065358508217,25962752079892577304330685226324155,468440545136833,249912470448792993679520171247594639556,454574999821002989960433862,468433028944076,3763492480381300689685440237773,16950504684325989337030410764894259761806741712,36011917996005155180756,345287726633179,252565733509590738456048842824274841822,111413072095,102286266592,3773396000105323967916475683041,36750057930947762262245,113023029478,102285611239,86176993513,113558720746,99063206123,468434102685937,111950074098,102285480179,3496097431895766654288593293556,111412809974,3773395998924552176819246731511,101212262649,3733781917667420008022474756346,28884102420234740509192335382581500,32470161148251430588670,125622187925696286424631537554724262154,295005647095979992025796875,696981373615926283982748220930853237166349,1938453072505124126963317885607733932200242,250568889313218673551303019961871634742,2871565105841789202527629633104667811111049517786687146944093894513036,297431763849446150641553805,3723878398533872666546276143502,30506576413988409151515737287528849,101210689938,696981372966819852023694786069146845057431,3723878398533818651938318455192,10151837178515426547203820084023100074241556497272212722084,2828570663971066277,5223331519090192744499740217537796108926642558342981652919,112486027704,101211738553,3733781915305948501027127824826,11151728447728343269381988608708802159084147143,3477198968457204168,3763492480381300689685441286601,2069153403848387370242970064074012760347082,110875087307,94768959948,3496085338062165424393195033037,5709633288407771148861822819547954363815989711,30506893365331175986251955941675476,27747505066844585657975377033466325,3763492480381300689674971222486,30831174205481346995383677681537498,138852468925220766119874323716672135773411310473699,5296942202944944102029592585474422684871394942785450283509,748379827763641386437403256827483097054560628766020095]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 222465761611455636655237125980739705279699822242330492133045163179207479544104418172773784514746646005759352794708032478156929503155125537784603185612988301312084468579456366131252478475576917244271430348923195253974489628512136051403282641347942514821984639804259309280054821590000768593037524875704485637340655264448766662974231500550690546537910954024343114442082257038489374760538548350179297622185937345218368777963973805353396951811332735866748122414136140099078436052118453733266983740959851552962470315827977905495886921730112790370623419962556780749743246061170319517435245550237435819985422607708064403309048522600199049156815574995828595063458983373355502378894300640746600085246930859353209561155447618516316360323521259143331779126446478147203052123550392768747892346990902940586605590561997720690812174212947335993017424630239225243346574058788469795007594058205921418653645320247357751925223707721233361251592154619744224603240871011219941550329330577052057164760393077881757090089623402244367631585989634053074134806418691328389155106988048355432114562627207919043914413562172382163369299843465598678460377101923283832466840419570852014463299438626355283775894882315583647877326342294659809246287879545251208219010654988008603560834944433302315441174251365231748624762737349291517488106777394362749279018388900998524703330097259618451562299102978484850513695378861261830065959138145902445661549905319470010821827943218470217720166987161730491374517616985470511232010356193001567560454184236237722340739671417764905299044630399782851587549779048570304946000649437289417123223330738088102892341312225406452824769513179213842718026033954235992456398126260240506987681483579654009093387483550561299262258443056931890636317782455897491200941107862054693971675081231614289799107355891259893725997760298398580412669322273620403690205833423412203655781800607691564308154367200684722513963211197362988526334958333815202501324174330779447237731941351003518571565178902048595181398129636889773283820642006132617434599569835686709361346223757541433069347828719842941004903610658566697165035952184536624849138325601848524402264473273852238143852422400521122898631589897607240933988866878497073434719947936088960685042891771657003763228076753398190775923873643204027570920238116775678894172309710696703203953168357603168104458842686672371482738091703955798645677952420461573053024697043544680420272329523647265313163502684615956085574496093958540010892913587912601403311579135321146275211923018592849003612016568905173049243380729870446033838346899537904201266150238087674442621909493250221531788360758887841554832805476315928136100375892593285725397758959432107910940284235619453194678876867889671783452485692741986616197728352964308196916846439088373356759237057010653995580499086637675396922441897983280227149168206750763523532099305089082737170942284812870075422720798093431302240556857373432208049868079709372407584245882611308944368937391756778420098110665279637314025379500572641792931458181873237377819213330962523068178102807435868144272682639880449028402318292324804192957211649669133841065395775302603635264118810958155344646227714413298877932132654726588493202260238559259138033584146097851516946363621478739617880891181583742733176764079733688613195335160961037766184662645762754054441436845832482737469912587667619877153482412021219844393202909906576008212463664747237512794208404334742250464346254271664397097516725247951026130156103922380325745976172232684762742218137644224427423845097835848329703711790026435725855566837613759163298273922705694533057326694209382296570771853572211294556511901499877172434731464113493070116307955621205548990466)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [350532849834154889005955280870011993991181849965054155738812289615,32470107067667943395921,3909597323735077458,2047282957915789238776467919671210595226200,111412286046,3773395996563080669823899800159,696981372966780231897218115868670190162529,696982703574168056091517517974264265314916,11151728447728343269381986394721140575955849829,1911606726309908463647973577319,1029134185441127756155801257091653763109579,3763492480381300689683561157324,3723878398533818623346989601522,162183665868291610893845926274540933876,350531844590639866944426862995562840691572236885889481160597738243,4110115687248704104596461589252,4179440331810156906986159477509,309521907741522755330183965,3763492480381354750475570647838,696980042846328713859728990309549167383372,2466237714718169757560147809101,2535602259293131206185735328590,2871563460337599683248570131095105783184600517514829484685934323078022,301055737060873274921718665,114097165195,25963990111823803076141878122156947,379621450422038109478523800,3369037809532736409,1875126261897764675827015728389430896021272491979673163287060501129662226995123199]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 14234639378471444219922274039926437525103672021471117596857216179374884530600643463834589221205682732638224335518051962913476063995930157202369707627205510395634111643350189717212530399151860633699427481101049256609437995149298621999827617084852486774146107468607571302144676083179388921667715537080775487829665928773201853167244150282422658983824720751245556044796376668067854942325953740683590901746047231683337479343686961437874153687082626321687216352379127794686322759017289044154196903727901061801366374382873105192120598000229128123248673250859680343378790311165139404182429698715202547058854791127595425156588484443691263614913868624309658588740744441471034187055967852735784241769918287199906940107912065363383321491777398990063328570447503837753056950357007585115045300715299240024740846943770488456330937675254666232697219950148272545093730032737542635671814369480185136976536914042897998938979462311865332073905392834841513104516979254437192690258677458722213818442368641465483350065922446122358871461704257818402418528863505935624601969030891464377855812602620175434070642780845885727194713527525817790784898763421471168334257155558953932619935064024731363872908405815074143019270451870918347897147224481038621794348983066047967017643831076238909261252095808144529144183448254769791288104356773091179143137542971004359185493301615451074954894797916801467284704273252829987897222864710770713301991258486754113342411507983419599648077857464358023479068633106434403152552142144389574353886755994598293673600583708896319211350880671280148081310260141611529407363732898854031932506668158841121254995579945225048105852647719432566868514134590117018145467383204971820052445316240351045522539323933378063797988201607141090236120056783640259390995049320708771727455178789399615266485807683308127282861182662627163692616365389795443648509507299410868764292408734937265434966295286512589988514426311611773362588192819266926135382490317324359998690153056990933538070523934953273768362920130310864404926837787994775018937656638158956213860169883173108708339814214493126475931198500553021859156124202160127356679328423812625953608348855403940440147648312781949191031266184437411482737295264093313637717201829919976849088885943580708950836558753569404798951266708893758644118107957813470423519780864771095872060724125731651829350347842750867286174728419737508514450419203061932935058157159089203328637128334207455777273202473325733135253209784322046203823595699517307798348657812405519356230396703399372008467635275349719110315523834025717641868384709415155284321682612366058096969804275158263563538227492116553945888142272426630940423761367578802263038686335683469103827852832808929106510024439957854778590963503778298657985601768469588818141954818101976808452506433231368642220315780509390349549931550120877773017086161321368745659465317155478422595724361463688493446203624)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5223331519090638650497400732051391343273755387290649662503,3603145811899356200,25962752096817538851023880478266410,295005647204097169408267325,6204263377698957172592232683009017152691430662914237928632,249912470448734965240088564069313516742,30992789678531565444011534743082184,567352831907020,39195907280,24795162540335207421137,29517817253581004346578,29517817271175069603027,324003336069812544786797780,30107896891158669956309,30108185121534821668054,39846372423459494401240,3134852824983639258,3711348761659151580,336089347386791491111818461,336094070185633119124133086,26861305980577678693599,31584104822205959607520,31584104822205691008225,340930363831959589640279266,32173968282603196323043,32174472690159777060068,32174472690159508329701,33649960036470056162534,33650104151658132018407,4143711926126646505,43978947499132458472683,3351060798986622189,4215751927441757423,4215778315720824049,4215778316257694963,120960507811060,129756600833269,402469848454390,411265941476599,398071264023800,411266478347513,402469310534906,411265403557115,27452034198080779261180,33650680691584670012669,33650536567599693698302,33650680691583862576383,3855534333513405697,4143764709665117443,4143782301851161861,48701314078768254817543,4215848693592888585,191337842971914,472847183615243,481643276637452,468448598136077,472846644647182,481642737669391,32174977212080062010640,508035851195665,516832481088786,4215875087778288916,20771713134087215073809799312282917,2047375332365407694500056957029581749097767,2047300902819092778700789829980993794872623,4486062474086585648,2436561010782828160068721874280,93547479530522019664624067250888598668719336363405,38223563444901229499792,3763488852275532137509664200081,2069153403604909313644324564816465576990098,2535609505025602480425011156441,2386981745581888718978416481758,220752193902517006692928007937806236074952060672917189311619375009189503047152,10883961595050997543516239848597647362413991409,14814480852165056313965195029970209558350753938763223063099140247881765638637936743935]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 543064543947282444806507039830399355092825709672807718989988248445199642484826302193488250030389675999515285094849759146436026895750174991446731472996008797985157149885109653671298486612097310758542740461388407829347165156667915681437182511497974487578864837196975432116444693342179041595249098054033463364644937968019187857431709368853800602588427236255555049257459035419247403462026860284697066929279479958496843576722584049003563970424363039078861047403489378062587027616452658631164895444179335841851274642228369192520006261326908131234991683904710309680232693667607977072623968210394241216111284183711809039374251360304117289453517386256062357746818144814054802525125960472082189063711201500467318355543489169554987582923781651103906259363743208499208362427729686797536418554593503699910885398350434575374575012259399785498542731045932919181338178480979390335563527080135500596405852771858621729146788899261209914535253718853426884424908595567201519741994671507374463543941527622494907541035000899712815090251359874871194080988880708340846123922927009946899447130028922281904506630309709648401905222338834365645080927426973251934295513195073469858029860212935025123318337061924532136420581710424769768908617359732193862990506735468031669684061536590860723404889463051560097629352125066053160097324847270057438135570835198120712701437666132968319555115845073329940638089778937521826579769323274755692963369585832310970574259825445677787238057193854458899749332533603584122455623888938612798790262201988430196569491471527038549018613024294866916423829213506209958020065344548806697637636896500605183454674555570077178697991857946836415860009523968273061305742139921253506361533717208636558283723429309642554946308216899818612037033281823621617665656020727536266635809541365995148681916243255545345134767038087342579221671481235973963215878051558415770476887784541298239536536930020720161105825791961151818895635164602439295160359210596357565037472803805949890798797080313083008134323268730962790803386175437675037419672692008787910403808388920082509925570324065945332586018180720970549361113898237121164583554773932480077944812742957649728644631246554261411588179932018581245058394299498789884931343082177142522511931847447094062268160314735406341980008639786424922252769687108779315921383882952439972843573608875283941935889874679753512616804305393562334508695104863652820314617470160083918935350896655736532679150184091517049273303747400722192134394286461964225894573720133806434115907238496387408689118810469101148961998175815231814493736340116833493221018893020307784744177178536597356605678346405193964457454872011187164301793739126311894169382564177405699335425401419014894209036708112735462051910092425113682961979098431235868685025870418630011511817189888706120646345943934970273561717822513334081059087086861408591755249807301244790623814342887264831374053794712460311775646431348714107579793461026965532420864505536636431536436962307359392267206143464088109868954391397716292713203975352154676678716794357511627578963002919933)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [111411238406,102284432903,3773395991840137655824617051656,475969072020529809918150894198117849936356312407905805,5709469946223156043013043959928746906203985425,609134273762836,101557443197612856434628117,25962752021863400093065536457971233,4060585995976298829747195680290,1808408306707100241120782612216996447753641730619037530354395341580143611143657030,37635699906033354151496,92082574922,2416692306082340262381890442830,301058098604396090381244059,1393966071681323238699775541481266995041954,2466271564641497293737410827940,20771713129250330392972684065052328,4169522296563682141103287572138,3773381483992414502928971339436,3050424501049752422387882792621,2466271564641623431916009690798,419653684047074223209553838654693453721373265296306092198428022459,301058098604371898172446396,2535609513438380746304740890301,301058541002038669656856308,3763492480381030438512956446454,459410703171527897864083192,3763492480381300654490598872825,249912470448704741651966412563463018253,2525699947904613748608421697295,11374692338253528000999674354067571808320526104,10385851615283155049269660640614173,393640733710111,3224852227480262433,249912470448704741061580530212209956643,26947289294740845543570313468970487802118171468847453885597690706444556194,19554352559233979247999911381571504,36011990053599193241523,547623098324916,218002235469401622465695805461166823352,15118200744935301073817203199048193265857872813737516354566598139863335597939965958135,5983509190930437834755897559795485332643774923799872411645,275160580959274943604685319674409392127]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4500339802339049351957901674464528908109451710380673981887661890985503980768199197560240116704709340045032711657754182585249841395664668032969623936912849255089454453108871702362347849048834232779399006537788303738453245355018381489755080271509761539672758369659504468800932868815098246310412067540859660401264287749779899889048563917103385283620199842741430710943359459382439626100965674849012138015370472858786700064392773035131412478309096450433601821265986966831615957370636886506599335059378329742436312002523490785243512305104807076037821185713743505687567590127875750905727022619914813202587512160463021094873500697500186716297812617151081975884478664889408962588957788166290236027138494240585417054004840832033286100092929042950302440521885046744582690902739142150736715797872443131676086549836019355856835105773765333895464659551081389995480529546609260028503405375647584541227241734905488274463300436703316217085250076463209826390552262862253750566370375422778376956628088805783478094360561685195745317993657302259481179052379641253441104505614282182447611084467379324545889038177569195798078268140827609124936322746648131636279315326518672052084202390965350854076564158740572679360064026290839293883849260583421097439859250036988344926429998503467030458331387165747438970640550702565458940490691674815499323804872978084826970481323672855443925555149706414696686684994984959804319151972304610037047831764119516206261409384814596425438230644547825003974296860768634126296463122663980983173373706479446475860596467481171412401504999689494375365552680328658262513623271999156871949504180053112354565923535045061297308253332904806446358661639176030873920520568085289299079726179519044690564196585659623009210048074776408405955633893808766448357134010384911016791779799409225292929846192617112066083729607555682808491576674586591905772825128179699865821127745063173640429410305975760039167686032306903120551902432537000589535090928089932197174217535294313904016273032465860919609170701165882335766952714692725622287987267834689646047501343405590967620157148686306416956484077283360253017682595670199112653118885970268434825521254353099060229109259101080297184193769989264371403059962116234392211408295503805494860034533950526044712253290618227585120258058892494224590769327478994363799047467221399301234012110337370153880580362073465822536644657795585400314593257962585724039496092167658063507523909172642112500823309673332183969865622116494680634070744581681956207034674953659063121915251682662069547603211144768465030477480427307056607735017828827086493005723094857982465071769193425443523700621540601343490027365527583032263443697980036569992735851727719867166592259961431845384396211675862349298731814439483504466719888870605007338193242758969935302070884320905813981499018322335878331726176689643482629836685502921148959340910198344241095673157740822540756467233401122077519691899854657256)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295005647258146966304593968,295005647150023187554441265,2416686258943944477469627553844,2476113429001218344078231377978,272039746142385536235870269,113023686718,3496097431305398786334775842879,696978715322273219143025261026268733773888,468448596138049,2416686261453242209024809801811,278080538119499985328543829,2846466286233032791,94766930122,4732828185575387422757466780819809280328038175441401977040,36750256177291491481809,110337497298,309522645467146318597036246,102821304535,696982703330798930958641585321491863443674,25476885445823421776092824539732195,138859159774919820159443671214320273509940840896750,23762234893601007638770,27894593875670116112631,308312834257907733994903845,696982703574227489305465317472948042209577,2416681425749873643331191478571,1388496958548881500465190639003944322734385,20771653702083816029053481523878194,3289464025236919622017860530880186499282003353130202252673517468391897,2069121502376488532262019579972065099389403,9679683183549491135212634941925146715546360291,89527725427305452134571307645106601339888252393983]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4720515139932194390028754670597516261836255800911637835738494615071260907892839001088612468108644491857237404008214277566198966620665424187320105792251131918193138279905679975176126795016594253857738393467903265623658100814243928180025146809545017030491493409669995057930689333101585508603124807005117911942624867509505642125509271249695543793799202646633378307586380210203255280810203617696760421401983832199782266777434963604105783072658996790910083354527061288107731687700884212739119973780041694676630648174725110589362296336422239147521789259124584145781569287499328592136376836272359581839271512636498262124340496975329646401720328967313394359153703209010716078145309081674239798927518641702736717547343216381064723819386058776654033390684357868008829017819585712908829468918536370826023766828792780919353517841753938906000204841644078439746407880706930419181253971863511269667506247627158135704488504522042347558496615308667243477327757373193315140683143403535615986384636908688835592285905203098508638240470552412246286542275928717654739459795745585394532625243652908607095006345994006638967703217937143873098090566234213368255673552982301971239760280648835689433773668416050998819803370215207905670014294452343118249859058796829486689136298412297234881369946256174381713998972339524740221180737139548110288189628629730107084252448384780532787238790377171140380404334594937863048889112771155413273692317572703475854441957369544407890047058422596535175968959211212878664067496321960590091313743377481094398207361662911039345127298199785714288015767657300796883084243511479428526514124720530565701632164944405392491272449815062173956113703164705924567678616609225915983705723784824579656822509945860176611413226663725052391859593817803408952784944249208282936832525033570533597206235977576540624108257545757155529799686167903218406097978337107512527081339300956661764870926552652415133057836115231950541585292106833976372579610633927233232059860055937294362035297350182253510495572373971836104311697708843638718281816678880609965294442660210087032430454024273898444696430694598635353707582775002170680498417582886323760000931116558064870620963188860048644685106803258359162540773187733397805208291625197523968194210076606583724234975714668833954148295686684192530482642325125806203840179894306324408656667311150076577421116583568250105841606318937897923387765873764791565428313639705331624898901684358550431102384698682609574123394266290325332199315374423220817864957913384503646257359251838897528952450116916139180376996812918541463439970365251816990432833438045003407500967011925403656604513401082351412969665824481378192365477110232987308022505745854271296075020810162696243504226364637683018400042846421040686604986968757633592633949777011402576048471816814455395696938433875629379459875965822398345980270954977454169322528764158036758715173886)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [101553901350693110162790913,3405101791461775934,22717170371062338806881139237853759,4233764126655847009,4630230433353636450,350531844541567068484690263791557098271733580252409978877017987761,297428516934245611226208946,295010370129103360006691520,3733781915305984529824146791105,199041177062680434789580146424335453075616640876140274163939863074662254779090,20771713134087215127826616226355923,166173703189637101787670385428721015511,309521907705489559727774424,110339332907,101210495788,110874172205,218039090035794125860344827033948004744657316354381412303922246502109455457140,86178110325,696979375635865440794415236090391373355894,102284237691,192230716915729951419931520,2505892906537799543916030499714,2337513710559841927693408279429,83086161844310805772005707135419489165,27057717178696835057998895277456540053874617515993057150068019508480711568,114634300305,408130129924972102787198143720340885901430680966655775582875556762,981960764637404456194286219402356281411112877166779443923080880104872589305205055614202551245,309522350427347328759077838,20771663611649202150032199376640975,8144432535213107093587214540990819798828603347963183835180073510988989930771118380802839100398575,27610301862153841019382386501498092338969985787949244882818102646392298490,85080409565404791746280773473163484159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 389259627338459935923954553900008853745033373782368707009677269455519052450888178181608662415131818446562444571613573487123617847786576266620510371401521639536319335198712512755170926144138623264116428675616886855021283580997560407151112338892076730180045406622430142131099333804193274678056710384325267791292101556898026168496862796869951988743160861792187511535379907835211045703087251989580473339879378968503668062443232627226104698645393324714540610521877426685352409019254814215035170471748417559487522338400273006876168389430797918460796465172253240113805333040781672966943069144162175888660113356999818895422156835187555334159695247036827722867969547983828265508707005136074238049910870595375668694393540294438082018160577271312207493539313480402740071971890438693289979102244624594469048138848800453498552815840449812541876830957297671514658675584524289410872389257378996481987322204379724910520981374048991112529349244888765918432281407357624795244355303090947977219406954208368633856019257352455664012147943473554705648912754103694370927541390195730902648859572515491421287974495216297696940054694274399302229658660139410175266243330561528128676309815686218821286389629972105590718193831300421400079917120676887937220415861269553554672943479777735304286634624570842021568360606050077988186343130485513402738835381811129805052693345640696290507688550756457552213150526547902551325825686398326445582658281828052077550969778704544030640624389563890882810885040078487752894790619036755250205545752987887138808866464153724016000165948098726293508015471769725224725352461043593205972430552794914167778493592076925363048733958281418223944718154313128717779749425763994865850701004407695612539308756127321258336358770521746709557903114071223424670705940017154303682389014131001435669277338259119918431503921364896774003864088172658940339522233274420298414173623106496833166527694521519574727092392447908768912451902606521971676788164228810727937399754240171728615208088173345066253678546544894514564031295556178684471628780638170470239272513976331265146803635139743264440297917467334964692037606832241397226924145089127658598555289432067824469770111524478816754187398922810331829195887501957023892185672229413562112388563755956635822365910117253850142693759686146850140448734276732433445983179332987088559705682767238679854294793265708527490211995010132698670308115496566503915853282607868665964953378853646077149545871011022203004253157723283839677970743151428741882637797783744930186855989298653978995679102346592722560205900027306145341249717623607236765842903682682855989600992284618670959418517965135596905208217924877746847148396083814294599526238143627278666179849366470828823498495058830619345268855152672213552882060976639552687989747667930813699538787574277443552206875957409816790529933458070925312978594994500072422964838546897499341380)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [112487013468,115168025693,101209381982,114632465554,2535609512109710710468713061654,37783526058004213341523,114095856980,85080409416844732296273599627350252888,1786176225573225479046537648864612297308687981668641233223728291422827332237401552,119867832146764512662436593889702239345537167873460449243215976047728437768153476240645610,112486948331,3733781919438559667069225147885,401539473202064225906274681542918804086952177409778998615488601594,3169340499331282292443806965243,2525698738978848183778019122684,3525797111177821447951516573181,696981374102783355932857712861949483687423]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2835665835750652581752457815329278268940782994388002244726140648581285316766129336317417883247013332710366963236643597640002294933558373893598059572568252011369286096939222794161374401273654512936471428507110266230700082755020668406384383957967449575685085327150294826328228530383994408881127329700241769846631313734348089339490239746348200283349696691907064379811896368236094968928011355509322092044028120256640863397165925264254571038090893993980967282870535269294270373402010192374077139032729993778046809782976773726744635714006871944752389268386465959136818434624750590803802583455651546584796504618430700980167765300018809561509012010842973781444814472687290936682187997198643654217499315219987150508992026262054678229011429234881743197740789727221206513380673258746255863347892288949940529030803657840019468734601651804337176617510896683428190720706936776953248792204773440490804832237982430765281670461878577607423394321312854768101917667026449790458106271569534654380548029292024970142120071838794878686492377238726827815774176571561411871216837200225909148063557366311507982010452021175806320647735193791488475355388736325450266060502079908659774689459002640940518565527459897195899537954053386443719290596406789686770356034871879998076100542030607420858129149184669455059903423105687146742048983855126144575316842962976151056072347175536359781507425217200364073634468715809126687652017682748789018499942882642466257000761408666058801848817135211478739666299621933964507755303203260681414832311505393158182028200229450447996731001757064949262652432264398798807458659479912441504900044804591131532285810451992410861333723986460401339820661065326022891392659772370649670762980711279014386567753837927111279669217310355788139227466167280838544114405154945383091498556177596201167752919305120999795273684972616605482200715850565928711219670928911976076485987263379382174295867382676692671348677206960426070839573359237079257696529603694968076511418186767776279513017491489680346613536342470721442853013578342964098225459445194407750315192555044695957630632901356021235041823368537731135001560955665438562898344127027355642955588082187213320532160460006326439358523570886598122360341589579658670366600153437380909075077002926989781979412357370835352603869379909928426097728708112224983374270254183319161018056096289139301779372661168065860338736777167857661518257080529909561275149665116337505834250090383723460061594393898012526987958648057584533565195305072816098345886939607091511130873997627939400264918596426140424765744986527207990899845554399879259404166308528201705778711128498663626099864349721862857488095698653155618599611304009919546666390125058839594076897765050510618489290364012536543703097396650409797397699786854731289254541935680502583291881)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [218038316500978021690455705337994439733915292660380134172239194651518918860446,169494257635361510844028435956245077663,170161711675713076072135289223885758142,152738340438469467284614626496440655161901146316494,15255386704402389134323853353212505493435358932,309418212948035252455962200676579628328884557503744482081928064677083093966557,3773381491076774974126438883110,231612119709788863677863683793841309613286637990822117917579726145611030994731,1785930145166105063819816536892293159362350,2965911747305921857291485234681000663857491026849006713625976521662263,101211873080,3535711512562530955135843835705,2416692303573204730794384957243,218038316770577488361962103284664590604111599396751578397644919462555021352916,20771693319789193640304440762834903,3249024097402100890546584774186534666078351910098853797770097074511844,2505891697611853758122102267878,994193424708631250581752041337444304171071661951540242598126938644355319569088819412955439101,170161873994442466327533942494955806719]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2834223699414310631779155793098052198706611569064741568769665715411258411183094131470504406311031480513310837922681030645713803240976845749315530341532670206461264566477573187421350592592005989799241439513505129641202841946394229459020213269462612425027746319286696270976153823850636241870858937914294845794464054847559592052759564504301474714781717036550070313956046123119483308344838622950934997105842364348319614340026743517271634625528961500488495084509585112202812382213857967468086456913105927807770845255450741192731589081136996700594417202928912905344229543613158053380145103846274712117492998278094307405919732910585807636519853940159622869372552185739773440535701989719530657986438069148021023296984902888285955085769501642248281211983169095860140716219665209811676269110745597243417779219337508415350387693920515156807216875705413849883059017511031754447222174081937164884715544533648605796615901343143544810531793408875681134889958899851434054269669922919511568140886196676546359642961310112481365579592509513255066020386344146462954906554127754261193372640590020642506718588129880256099966419851923004756975297759790841012424946512350114609817522910388410567401648921588882588088886835930150678049008405094202292360239015592373539007484554008818601571968189857849643003667227237571765094462959199284416639463558440934264787476317815275449340493962192420102018645668317316937848601193238740780067966446268566058046141302574261318940743869134488069978735379817890138421895205755178064885700302430058791325839045352645915973115716894815921724432919620786858931464387662409389880054803161299260877732449546929945056096135370727776585073197569841601684505982026069226964954520178261585064319614571669239657977731907989838758070246578037824794156325151498971624253592962444135821489420789336832014777337955498068262846185612769990159722684760603273491869736681435254836959903621825786098247770817725142011966660839237496812286666697483576515168154891554715378892514266366686255248405183631788049233451604374414989496051085983148440013632816017088518549668925454245332946042549702287570290786530833546274666987333562157362134076488392680404922885847156841939892805335560519780204351761194415959243594523553215147880480107182334908137598781946853846101685038338338733605080863179337970633681961553351965447810327405946847305110283115639345473539598052485181809978821876281284914230086367931717345292081864268679611751313834720441920599491499294454715946516201988131301458666249384440408190317995178229191095262926206278134154993141387792567033961544598995709478893958376998799761284812848232444119010348199482595168772386955355905425826082824521188839063935235728534272487125149279885914497165433307585285465360462510794566539028393208298877374272693288892438962912652381165265662525856)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [25962752021863400147132921242689545,261155133526665655663468556,95841591461,2535592583753909079911220322470,237277583079404843588110059891242180780,113021460653,102284042414,696981373615926288814909220071280999538868,309522350427347328489660597,3783299521305122734864689209526,30992779768962932714081447766237367,111949291802,26616005405918010103026790290840076725711226666180475686124694544446529902,696978713942792046971073328147257774088559,2254171977249703566162127338427866926686581,13357427253854729076754859486739862823745567767435211790679939479300408645886746436062,15360804570674743903585335900617008850548958710885815431909100936387976520628588126703,168167139277537778100984269539244155385,1125515574236752004737390338322190943862357064348377598,4159633288820155344389445526015]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 111602111100459103441701437884316002278190108139596074803896246027648899342345402655238907454288810988311092637712892146523748598580115742957497392795421187432661276549268766811868716713771868399345240526019173772774753182799241158836299501333322704705573493268247514610956229567857092309761662922506973835122465005289221267807938342592492817039465655516467518132029279135818016032723575369044345544430253932099073989401755658727338571423525824145305861149827504297423314714651925736742444885944496349163167644450283406686764462932552702573729437768998307590194974189303109733290822735254182860931831334114127535310524016945896783922982185057763721497735044393485602180417308796276545792314451712514895638674938980058885937970733638722925042019519210963700762383066472175411257510190363834974825978594111568382022312285473456968038917559163172965069362688995952307904280044892525889394704960884993856923573306872542260809103077301833230858495264970994683415867254100202072796606525243862464080861686118481664654662278943703256975632274215365266701335354534601678892335415233192841607724885267299690429546816094433767607011297819641623146572615881793192522422695783538240778365209109216691814679688097956418130275844220046656327619652987461442349976675343745653338619496108642784657635926822894689154627015227023098801482288711018617705897612924178761268262819383749447300008215108359760389307424517488279235733429194828428461420987433823627799442775999081792968332016258569582632982695215341028909891267783708035646018371732672377567249234227121111888193460619000448873385746341291942193667335283745211268594930775833888327161732357826831176449351823977678167706759370614203608163992636750065938170654167153683229755187577491362229020312210881690481062969285415203132714457534901709209757057891762161330387182150349494999242716167699850214127991995497135270372651042153354299531171996534157829287665991996024439471467808299755984221462843100563261541540903039694154591945383941797816182520595649883390477993737913145566647337352789541703824982580480537981570484402095786987911387711232060457640117997246835844949063365852911128390039355803884998429856294231987709751716977731081087916560315964587591435210009258546738002147578962960950977302684432238110737646391996223061747156965846882510154027732709609274683994496781410140288091285458778944030605861287044049389825653795375701139911301633997817620662409908938528469049349035173043180095621858439771991728292064384964888814834606341510233703608434957895418551636960955194001385220818920216859109933202421564533045870179597113932496315386088393889956707445540604494719835082784774679696493515077789218230699296538067315514533902035376356079309524169541745652664270452590569730787497715006124498731020555080697355554501155897078866132004758914318527367597)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2871492693596138678371685899866581059750469491465129418001137476444884,302259202013680962824381141,4120019207563023184388766573270,308312096280054001072415449,994186959081450889306802305496673483845940711732290975755755223386828896152171474490807689951,301051014243997462827770592,461837852023855283334390499,28640030164507824100883262134854382,36750112053307322606320,2179001774795568617424694125297,308312834257920928134243059,30506001942105612290022095569298164,3763488853161065929439659827959,301051014243997454774674168,1043086268305176205491543741250982550983889903006916863324115406865076185898925162870736036608,110876402433,82955903746,113022509827,91545838340,110338548485,3441099793833665286,86177129223,3909566521306522376,94768898825,3333000191993848588,4558164037853520653,20528274693979708235415442967012112,86177915665,115169993490,91546624787,111948768020,101211349781,309521021829358088429118230,2900667845796963095,111946933016,20528264756611389824956225522443038,279293744178296237845062432,111947719458,115708044067,116243079972,3441099793833468710,543216461882151,268413411711560621195207465,305890702523649436389352234,3387150241382510804090401530668,3783299521305050677269577540397,538817878434606,538809288500015,1822466579672259847426824643378,114634433331,102283256628,525612734587702,101210301239,2466237717226872897385677890365,2828601454055203647,2079929089491877701312470164290,3060342529211794655077980971843,393664624468804,372358007887384040822154054,411048357058066173695501128,94767063881,115170386762,3981650504697389899,30505942487128933143565311627928397,84567302990,116241900367,110873256784,2822616937747872391401367610194,305885389230775280165593940,3733781915305984538622387299157,355471774256535737616953890336148863829729257834968065801819530079,309521760131528172884665184,2466271568035752169513573983074,4120019207563023184390914057060,3367337155239348846021986362213,30505942512520507894589773817062246,547622561391463,305894982708713084797330283,85078462236202976420017857306657694572,30505942512520507606339600282035053,388074043542374220093334388,2525703575124884535462131934069,36601799413621196596087,295009779743183624014013304,102285091705,3377255188124370147898277372794,309521021829358072054555517,116241769342,37340551996459176797056,4269795122701575042,393664624665475,2079920626715974224237244031878,2139417920078073660926666220425,17526111601279579430322238547600267,85075865770813903167380887598541710222,696978714916476474264982386933970236351378,4110115690790947402684741460884,268405146561409287078224789,327668424647575,111409931160,309522350427347328490185625,305885979526554850129716122,24989127021736596126433122361942940,2535602258555117275268959970205,3763492480381246631094869959582,3763488851832684163550658044831,30505982130228542035220498968519586,301054408372735064688075684,309522350427347330101257125,658849143215008607142232011218002022900658,2466271568036058535243105215414,116242686903,301054408678979835053253561,2822658046391908618701372400570,113020543931,19797543371422103634332423969350604,233350430457794278639739855,20528274693979708235415436524561361,3763492480381246611295070233554,301058836167914263832044499,301051014117890070554485716,301051013685478532941751254,229719520333741153487627223,20284875799048671740443613452084198,35274264416836689208295,25962752021863252519084359211197416,115168158697,4238861454876626951274250380266,308313423688925805147923437,2466273985887697764501454627824,3733733552221550857218802983921,696978715159736631650144885105955707692018,17282524576943847496705151156921335,186766919199966374946741587135488009215]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 47284373246088666450583598664279104875097837416688933540128577189637045364391359042029293389866901183473946565797519742744326048400589724240648341323180900911080643036054892149268951323469102228260155297720167661857869797664793928172049842442910747817083724253438631417401124484695081062720215112019443036798998930123577907146355933758169418055621615312105072911332988093416310008986216523209055566050054674365654927555847408387183691930952036922252406872607871963244532109461194183632548542316778958816437351767129409693446018601345202190331227035713312643951194354482550012317406077262963914855979770797260728131816227092381177412281120040198420601200592594593581251649109912370850406851271762581498818151451525456210599663289737647617727654460089070842323520534739124890533997173628043853091861853958703470578357748399222600985805937809446333208740767735348317843141124249108354184607679638304893743950754355408408385170016043305565049407525790725877436364129521572084092619055174525702848754324934656725237759551881394123181276857956235346663078443908958281149355317759762649643529995844639384239209484345309488893678010204184678596179446669695947491873056594310927357423879413416298064301178244546676209859623289098451588464064327519944256567187532827043951372456823999083115879991411619990087473691379689701682427064145709149681557746056742024539131818661150248666225948028903958040733908751584935364315813734125209934026585703007818828157709636985366630396838082628555970440607059064256260337452573794148826315450734668459112537977686397676593131593458544919386108069709923566310643603619754658607172050797737856339614191043649847341823704051285544386569241954464323114890881407459748630851049281988034460110717119515876871812606655526041284582758609801994074285476792755759901634328259982185760998776266434907485691351865993720495994968258585409709458983799253091210465474663552156083044263346322387482431343138732720637428052393443263238853868225855486376589159844449213161406452959436134862996283428319129317546919987828986590738262306917788460491895416792382282861107476588108827778814795059564381738517037272382569022198150384557758453089057536091206895073880998009558876060345829587067059802183953467500613405255056558112160161399246228841143487154758621465576087137339438838055913329772016125209852413113788147232408733335405962224626260255851521166212257540102847132644461886221285688830915752935854306923803205231732744878671796760005274985573432133798073485238837283587247927316736629660424346410574748738981808724011431189112044285660642389159566772290961802896156114091261502498921437806422662558317211256151796031282204261188919687694673900771006352557863768272576354958967471449178873274188133048551955000525331074798799253707128505277881659901043116184674107343396157857931223484841987283960343501178183132072491259958546589046330153708864664727431619723795067570107134076222805246478133347150484913048746234452297681840985055728115677542664451090598482485504456133889920792660274547957021910005436762979330065830417090282665651740879944252671294027872818790906225374072355531683025205089054525712602202397487951246890984313272212268354722661859647348924760822774480818537529402402495339873988156742222718048748)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [295010370147111160102134786,25963356247833783017090301526057987,3050430546416612128104173413382,28558890615315806443604149726618631,37783417958417406108681,4159633288820155353187686032394,696978715159825771800767841024046118478859,80757466434856693687353100071332443910378389251086,301054408534926234663265296,25962752096817538851017276966020113,101209515026,222468621638926662837904406,4268572012277268817378808964120,22717170371062338806881139238249497,4017683700299801626,3260977809439728667,455778612383807453159629852,309521760131561166825890846,2505891698054629703074910250019,25962752021863252519130538968065060,25962752096817538833002884093715493,305894982168248144163709991,229723652836803212342010920,696981374102783336584288512231770889921578,8631592633838380870664563633047163689021517159170554307629,76513322030,2505848169197843091267099698224,538817876075569,4630261234711536690,3405119383649788979,3050435380791725033106872869940,42789458244605281860565378949345136583043046441903713031955516,4486062470865822781,551988664083519,305886717450398385488667713,3405132584231773250,34399838300349620723728113476445254,4630248025539617863,301054408372735060392059976,2047364698541441415170712255066095569478730,205376111140952779020607747143664018512,35274390528624593085521,3723869935315049428411557356626,111411504211,3773395996563116707419159274580,464033369695318,3405119387944756311,32470161110855148250200,3367337155829698741366789121113,511845829367529386793741775046173029704794,461828554846755164491031643,305894982708768070848750684,3060342538067312797524101571677,61149356139072222536005628373580260446,253902021312825652406756448,3763492480380868238557358761058,464033369760867,227301668694507496554767460,459410703171492704633398373,168831915574386437210405419417130968168,305890112173789270858409065,253902021276796855387792490,1851340786573205404646491160347910930572396,25962742186043669650287302724789357,261159413819881673613485167,1747770664211683744557226639642155259929719,631625224633317973171051116414000811091065,3377240671420984715371491239035,4485992089236022396,2466271568036058467073384293502,301058098586432271553438848,36749247195020614608003,301050276302176912354681989,658863765453198358746275871025054625047686,15745023091536398202709564798879574753651926158,30830500683884164928902669937583247,1377625204962054981138424988636404317824152,658863765453178546869796416507352331330718,94768243871,696962762638974782829834699979537490388129,5709649634588562268607797672161985380414727334,168167706273830821572112055185643938989,85080734143377154207030551772196119728,305894244658814945802495154,3377240671421092814961251067064,241813648884704646470444218,2069121502376488532259658396730630276261051,189425375231147869802389764286326645953,85080409535711158126107503119316821186,3723878398533908695342758241475,308313424697861878548538564,309522645521213707139392710,1388512246455685037051962111004745424446720,309521317409670403855230209,2069142770024421090913625362110526580729090,275160580959274943605189786606227825924,277154422952952317414545497196648342789,85080734133502650473727616095751120136,27666474501114692461457323891500304,3369037809536083217,208701534226686264848368706165713478933,170161711527160271948743985524848076056,85080409446555291025315261403993482522,3050430545678742395942117090589,32470161148255189771551,37783490024808610932001,4486128434318419235,30830500685096632955806388292822308,25475914766627096899847910121710885,25477232093217512236695174521988395,10385831803406527768505412305593649,291385068013400438760285490,199393368086580535796344335724540634421,2047223800130499298846135365848633000633655,10304702164991478401066422056658234,3367337155829698741366789121339,7700179592930818284975712998420560121403154125110058296640,1393966072005891313583303992896390014182742,37635663831053085713751,302259497341747723753039197,2476109802223597352983478248798,763347065630030307128725737301248078416684394935264705,305893801954709855540520387,1889955792828811986888701787776795597529177575877029788018283106091014784639870435,6204251384978551227838904606569369932136354685520014091752,231612340929646055546288273662816708294891068827313495495843297596880213124607]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 223004248627610262424292124029938523412644696008965851204670755456712508617179395239525276047733915499929844904796022246469417972530840504417883107575589599597650969514005749553980309406848489550894258651185728232410067575474922150084139181449093548085067147111648987194915647437279845009654829015391079019448785111818178687748934856747588332405683984226871626451819833125734924820093855771321616761665928454917078783898319619642389404422074350180397442096906508312421992034930407282295049373069329502319830454441010743424796408326336852662306393335768911462900367721671911382429800240003354136426626719428686841146030075933801598568683731878929543531869964660943909716804499032535868582034707661200337220206645861510396821676096340669213832490697989949116841259202212832009049265767586082155032460060423343489970256799575290528857323530726555751420687648218394601554837530567601556070938343753239118995878783547060950710587513504890376907815552858704780947661716072200676997624534464510798809284886690199462544205657677389578943141980130825954464183236969220573486956139029424997700088681072660457557003286724326487053653997464661510660722704852310827185397794227208558202644038115312611760703849227562518557398442107014292167614504379410720206724623250754310828814647747211412121373691903349912374220830332415559329646226828407236137157485408024417880289469519689618551234509669873706223987376291763444557649922044765006848724483706568560843780550961942468820299299344391193768426337597897500046844140154970450637675151905129451841222341507925778477195925801185638785317746311708001631966671755005084357621056188475125935997223160202269748099851876763885073003406739913560712730649817454649463263243726734159329096032065913622979739707818895770405598816938454365430262141177293787622962543278249314749002597161731820397046776054878968299548637990442134713790563650566521849695659185555403351647953774016543504974117415450381409955579475286196141847158215854579201761524866355742567042262341189560991858260691346704230305734202055261107269547631796178524991338151367011908203067812135377960289262325715007019891678765168040549592392399559223122020296804520402248239821413443437470527635584866676444263541811871088183382788509686654327796046903867810797208388424146946203368459489818635212683783276477627529065944023384109862556738116147127242177595446919134227598590714870706812218846676951674282776282002815452496718675204552498908797749955199039741527759115758391329934525803336275859444068670973384547457186672789682294070695446003692584269980012612541531312597279170689258458546833327354389646503466029348310590985597253184047664931585093658868456680260920724688974186404716329693894844814653642620262962775575362150812447039798508597355443161032922678250790570258678348803796647331439665890606498505586796829824981460694833399467169851611208243912071178899262917280352826305028163592564633022928765110425034884061828974042695273126000969478943954748820470978799723577883534862212680356363608316261511290585049464424528951005698702027154288454096067053800422633542076546144666981190801784213149157590197330175754449659990552795269283618705094085676489623769537788807247331211172797030077831406281802358118900790487155937)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3050424500902124420003460687424,25962603507745050052967617268819523,301058541002001273374516804,51428270743479997838819843187676236007865879743506146632541776,3179184777706134175467579647569,35274444571820121531986,4558128829587924564,37340191303813672117846,82955773527,58490900147502390790198005455852807769,3367453216250228667713392879198,23041728506161468258095874416715359,416362875799573563765402885118205691335720275080678554916438550237,3367345621852282965716307158779,3060309892199630209352917985024,766338759883163532131249006029093184024580621872015113,3723869934872273547238477408012,696975387951878086046353748768245974443838,6253339161641029494331304275859559295892443343495558113236,102822356949,696982703330798934589699265315005591988183,1306768704853120661116066561832734226917337,57052504774708742659350397026964833526997794775363312957925345,15165884363526664913933218418854405305583413221,3367308141019678125708655863782,418008983081434657056441001135690782389047711133894883160007419902,15165884363528206565300101828493502802110851071]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 25141095326507965547262710019712682641589760332034666929077075481079373060851016624266563492222511918910378320973317425530000016587237357072666319897054687206998187189358657281221574800638910709701346254917902040442711270643492289417527521552538841838063746872855987710731628813806865627172012851657128391728243733200272612084377594311263358733636418706974866519806045447138232546364147059382932918554369260090098926930982295176477078263790474279760919455579242285507303569347747103556245010179453128258346835344365653628830565389547808292764600978876033750605938384356036035118065274562458087683918367768731342357353958437984772813305538933512604251053492378368367760008740290406477513645192753827872386979443858156131846378989254452838924051510633880144092164632288010787583941283583778967861231495251499744852380417061493225417789153793198419554369910495629473138649914699470417360721184735740255533193961243171950453453220242476854688332113274324114964905473377602776612830199157808122597908979496288866465443907591419183066721717339044106646360899602510340963456060506602050610981849327296578047993500184230114937175125888146789132442795144546372037635656186939809229804406379599776662610938037691131273660960705214402269876972752682102908756622338098226273308580963173654145945947245230876813898792182464062807693656185077274781288248834496900047980837536345571089567332762682715482871787581189399359068955594930543898096876820101505866151273614538088930058999956029688344336595098452902027140177347445535417564608533310829588436453353731395327685066025458297326995826046938805624849663457861181081015403248047991256720870106954957754891032989077681626966403223436621548957093186886394841468839945474490114552114180965376244601137409859916394173807755542785645403912282674969108217381848829767975774252863427122670065451452557005146282595491390133547523964744496861688492013617226529258542109506865016405229382312435241089366414615217966047239274527310890742480783149890577974918369778968574837359280003217098672634336394474470935763018744749669475412218663072463788043633765588518798076580785231421407259730545529285882035947493036525386970976412391267239585239229932244147403791813431291411804230016778030237239833430197672430193737733154755060699096658965623357410378900868042688805113586549371766913297296677132193282098239801335480939985890750169258485049408195683419341974016840035831718530576275932808539132328329440196834617713820357682507752052926283838935381742084531884299975975364807118305001215325383232839150786904348164121407258348175323774753623199032323867318707316627998983707213023246833158560273574494100484943975494858764395177697908559377602868339858697503443888691322936303101591498930739908645168818125459490093362805025838256837321340119221381597046528354942704094055684783508224173918175731176379093358760)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [114096777404,2436534410725430145578361465024,8337533101604258737481519280085587853652186604729096874189,27941626130009994526190290650374471179409833977483912125297174575739087077,3410823282370988293881381592161869751961272214189639617372074776078821,6204251408000413807721820411375875392536475330729702337006,116933869623135073519203436460279320464718253664755,864220971411957,168824288368166573780761043337414191615]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 174125149857367115667475601276537284732344959103873635785350658439265697210665827897799739912456546879230765455370597790418667931576057666048227752500209361387526312996439439933558184667041541494848340409540355527364806776071258341816231693254748343427348956690016811931943386391378267531547783442974844289242887461417717247546144620981586224699342713439116919531389880595751145260689677109198980925734819449860475390320150833191468516443496247424009922187877618437867624989733241043898581977033256498705519907032441091309948908530780282643277532656455294914389317784117507991018106131936260413469955376619984390945422814093291582758983885165656543839334716367059000608945671996331262642838430533262860499914253577704104922919741447126887983814925145795885575472998748073614565935992325337814432563724464509738065215919569628577578884669768796378767616159016778829794397427499817176884979760651560489255641728019886722335013972830016951178744711770954755209343231844093661310943356094442367763784697182632060943157337641402216649992481857206409377336310396779748179156369498488144281127837559182781446656885093094468512896796875498863226283146667931957727681235527344976619032618531964171970466058036028152020693354957325665057065263976768540229007078288926365969282572137176290854772465997890485409638191292106146415032050223972522059949516404239447073445419838078498677582287869937227517844107446558664370680635573759657981328408163766486378609368160343423401737934881482968320748494885521293455920387956953712254516840007932245432898909592412320357373930147997970261402383420235886615003904684831514033984017028041231761443055457485562220486429636092123421302323422332538412325730105723436869351477134280133339087713713339174796720704185252436917889079035387053734884580524100121097661150556714136216870647415233443341171116046391226290824626265574161616309804407349993995933635171042280319230762326211871170218025577622670008957346245607619057184211442141568446624211447514259656308685138277714791270795181062475127728315882317580293897521441858357448907551895224910187473066116767584209749845469069717019390059681986086778886804723652012794050776519767011010085297829711289692529244030570020387572775931430497223146626743962029457834353732317050818172925280440540128003473360068453920641777305956964358750395385735642690554768505519235717621248762685803017603292380448950305766863012710284076727146470732481780463336607191534482042113761739470230568789587236624734608890075745287133113844282495837597022266327441528982113599658462673273786699853136678237967507588321120106177495943307093967238071268623351114704874275876207321418106579553030718456760026782593180117257975926104283903342859615203195275104271437289886878655972053092810725213365961500958596)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [18733644194633106411679046253890978254909221383,472846642588234,225993748123297664182642430146966596176,4269801720039975506,4558164054496520787,20771653705711036570010122649643607,23041728506159402222755218484406872,170161387157184811581522937942889998937,4486062439458417245,15165900697084577683212991300057834766845225591,302259497341730127272028792,23041728497696921485452814261463673,305894982114204948635265801,3410823282370031864011496626123412353929395934416734575727711935933322,302259497341730100159818635,500954137036009880975372828121846432443284,22717170354137377332263135310556053,301058983327531287866420119,115706866589,3050424506805154581182138690462,27747594198527414205355169770417055,3152895787706756001,302259497341747719458073506,58441194949686898076579,512428528085926,163513948826715592325604758328233831339,2535609513438380744113234324399,35274372424054317788080,30992789678531565876372492132527026,696973397598874832533676277728823168510901,85080409446566175637804836508893457334,4594223630059449272,4269832506096921529,4288379048182891878979671698362,3496097423040248503044232195003,1897366487975846542962225387559492851761057776987739223406715881929567163679648700,28558890615315806443604149726620605,27747218134252147846079,265991427100954327112657857,2079954478262363281442927651778,3723877190198438995841274096579,261155133526670056931208132,25475964356764217491943253638818760,3477168185889270729,296222099457449857416768462,3773392363734387113647961418703,696981374102783347463882910898697907350482,2179007819424666690570567658451,85080409446555289696609179166680165333,2864621454982065110,85080734133502651802055275002784918500,85080409327713050205361769213288131559,2535609513438380735317409573867,631625222767078766673821750669588860382191,265995560126508718927522802,15209739850620408682285936955627833637412154364,308313424697795897379826686,3525801946881099906468214352895]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1136427361338525823807069348992505528316647308133000826993272622471503972061262432997674795947266491399872615702764979782301488072484291171880295536623692392193329381031587023655069728311898205934246820072728214807670869448302584737965641122041794750158617531882390437561497385298108395623918281079417716928676879311032962970462320061461286205270341010153268953234559484768714383369804968599585428941738760160531141280544860502393694237460867367692626912603354163795852288721715510265975070256747519290233422046619626079554052273179062180936735468335166323272424958549703598822865996306444641666036811187546092832498580609029054597600000728502985349244605067125739337785046457807929328075334608243613648034590666593342926835660024294928295578005612499187415292243922620984406696193194944672132005306004492265178427723750954420403270887142466880569297127856647773132972166652130333325591296315949393588809545602936865616026532461725338323660591621763988742763904449702028344483859709327791899341396196119668892957284179564178723838652332249699585064052920448136740194384862138999139516812789372787715303170211775843629534252150019132649437668187862006362992092490287180053243409085904723739172535469695309995721979405433961258601501822187612439769667200022008438327783747360064837655045737501822578406055534747695816519830177774506037041965128944399241943867224190830991173035119995330114551408899344137022113732911049905008726595504983313117872728440891195743716016835387326208195541239854084762667795060559972710844084577016918729192134596202491937508581670696613472089601033559470427522409416403189588767440531211774217586555794281508370008093555733028419858905336624973642916731434612550918326819958674849857166940059224890395192794604782038091420420788142096870111068910912689150143188496868945234588556206510161405616693583969604020683088239612181012231523848810418018103797481569838109633229180568859565359476237748746900292646923776187235198020235841412151034912408999600914160922581981862705231294393948057705369132939860192688696207972512795107136731200952390817219202706893902668716170196173626642111112156139012389067385009873649401845986326327902447547867248643726164545613349945983135332274388060629427648189463862369363389089723212169282000026872326481662444558546327894463761227935253196952563079645187037350682742792770716491007234482600685326365599436181789780780792753715427529123930832049988318664804358262130117323805903487274602344526983632060243213820776629402403372763595389976764427816760147509063733162247411545684052446185623304231659126528408816591137055134998470688036253721888920564216227770634284504370549836878560335598677639146977947449799424270700699935262222365859850704111206910685671617983457917513142525395456800206001509884515405448622072085478492713720986597938358255151432264541045019024733115197460161145675674990090801128034173330393093039157832977439796220563469330877793300772808431354846692702601784946299379243958510810104871734083954024032320134992)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [24340010744287881665600222415858688,3377255186353266526451082472450,2535609513881156660471224085510,2476109802223597047312802491400,631625224633337783838457141342288332073994,3179141250915274771736566311947,3260969004756773900,295005056854177621121870868,37635663806857926159382,1393966071762452872272037522319671197084703,20771713134083672740419935598292001,25962752021863695313028309848730658,275160580959274943604685319674408872996,2525686645587860679074663115816,308311358410295443220343849,27585225991437814779633172836822058,170161873994446093104884662605880503343,696981374102783336584288458179772825971762,3763492480381300689676313406518,4594197233455868983,20771713134087657903736380098128953,309522645683371894986714171,58441194852920746945596,295010370147117771401079869,3773381483992360453135567301694,3333061792829811776,37635699906023689301058,225978171401102459143261777304692010051,4090336455013078189851198172229,186099059679777741896910311201289579590,28883300214535773545686455465159751,27585225991437814779637571688639560,3763488852275532122107911187529,309521760077484973330574411,696981374021653712680776631060793294466124,2416677796463207175065404615758,3621195402294602834,327668424518740,261151591571659518334741589,29856974738309073029393002677152857,20690543876752105810274801710050395,36602664210315654474845,3050424501049752422387882273887,265987294813891301225671776,25962752079892577376412468519677026,332092512808035,85080409327713050205361769213288295524,3723878398533872701730917690469,25477232093217512236695173716683882,35569466310229545757803,696981371668339547112164735785372838669422,169492229374514297495761654409570430069,249912469606897051128644633362182188150,249912469606897051128410437382244674680,9679220397536312097135555139133674070920834169,464029343231098,464016995134587,36011575443127452576894,295006827147071980487453824,3909313615108516995,3909313611885718662,295010368921859365391838345,3909388382436469900,3909388382434503823,2720464469087759506,543190959205524,3909313615106944150,3549128999011888280,3693384937729830041,30108635386924524416156,327677014584478,1793002668812235923491782825284995782656960561453574739026745611136161,538792912628899,464029343165604,309521022117658833593445541,538793987550374,4197618765567110313,3332927621004274858,3333035391398325420,3909388381899205805,3909388382436076719,3909388378676407473,32469800785501563268274,295010370038993982719667379,2436561007091605847881825430708,309521317409705596817255605,253900693057180352771140790,3404994012745968825,3404994012746493116,551988125052094,309521021829217316309445825,309521021829358071515524290,393660598136003,2792522055609625797,2792522055609691336,3404848873453006026,3404862071351160013,3404848875600489680,3404994012746755282,26861179837974454250709,26861179837989486636249,26861179837989486832860,340889142701277,393665700834526,464034445012191,2720464469087956193,2720363298985618660,297428516934245598341311717,3188794843964255463,3404994014356581610,4629973125887438061,3404994014357368048,4629964329794415859,4629973128034921717,4630107279459364086,2900458905568947449,2900458905031945468,3332927624225500414,3332804475701964031,3404862067592539393,3404862069740023044,3333066162691517702,3333066177724296456,3333066162690600202,3332927624226417933,121358284182924625343902437578707675977801962404261464932088730585579575899874216240098579,1785908872893099743615150193175081664425237,3441027209422122262,4629977526081432857,3404862071350635804,3404994014357564703,3404862071351422242,2900384138241256741,2900458905568816423,2900659049165958440,2792522048093433131,3441091004450417964,4017551756753841453,2720464454055374128,3296967015181266226,2792359320372522293,1862040760768021310176846818617,3441027207811509562,3440890868369665341,4629977527156747584,4629977527157009730,4629977526083005765,4629977527155174728,4629977523933949258,4017487967631125836,543192569818445,543192570932558,551988661923152,543220756852049,3441027209423039828,222465965343991384744144213,261155133346521670568652118,295005647204097173703241047,27747218096864454389080,295005056800169633320152409,37783111678449780796762,309521317409705588227321179,229723652944902799149247836,20771604159083880686265386021039455,309521907705524752689802592,309521907705524744099868001,37783219778036588031330,309521907741557939702279523,20771663611648759644268030440975717,309521907741557948292214118,309513052187373504032681319,309513052259448690256653672,309513052259448694551620969,309513052259431098070609258,309512757039468324679855467,3404994008987872622,4269898481625083247,4630186451814722928,3404994011135356274,3404994011135880564,4630116075552386421,25963356212774343754119191192186230,3405128185109556599,3405128180814589304,3441165773926575481,3404835679313472892,3404848875601014142,265987294922175630145367423,265991427100947726281354624,265991427100947728428838273,268409573888073368427507074,262354761052225871796809095,30108635455098540699017,267204780931709796950388108,267204780931648221076172175,30108635455098540305809,552017923550610,552013628583315,4630252431102324116,552017923616149,285334240503034159461445014,4269929250501963159,4269929250499734937,4305958048057798043,4233759698275675548,295012584026615990945000861,4630221644776746398,4269863279804296608,4269685155697143202,4269863279802068388,4269863276580842918,4269788524017233319,4269924866682531240,4269788517574782377,4269775323435249066,286549955228758911361658285,4269801711714315694,4305962459794517423,24794892297939217591729,24795396701117885361587,24795396701117885099445,223678138114639618760289720,223678138114762767283826107,223678138114762767284743614,281713661005989285024935361,281713661005989281802792388,280502669871779273676959173,309520136601859309996355014,2540322671742037447,3693261792426208712,3693261768534928842,30107626648762680126924,3981522957050457549,3981536151189990862,30107626648766975094224,2900659046481538513,223678138114762764062600660,26861179736819384495575,27303361114260523232731,280502669691635288582139356,280501489100014571170835933,297427631382417280946875870,297428516934219210062245343,297428516826132819005353440,481642737184225,3981663689977245155,3981663679237991909,3981663689975410151,3945494130235157993,3945494157615574507,481642735611372,3945494137751350766,4017692487531310576,4017692487533145586,2535564777426914143719394913779,268409573888082166668013044,268409573779986977370615285,302259497161586142177209846,285332469507516692287598071,227304030166014491901701624,281713661005971689616748027,4143749286164999677,4143764709392559614,4215875087505731071]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8066686786057341973970002259888838131741522098029915073307276903655480998494257780554849342297000174275935308891615293870838688033199529425619605023010696081954214819583458968265924609531944491764939257941125622469032411517974986409148790310605831790721549457068597741027637064951520933082408113624691675379343601493104218357564428383453447373896598367358565298638656466646096729558814809119795451748326180701603320579404564606000296691681219823336976056193452316221502343617791473054899980633017780818793183037169823115197662763101331401555443834889384949007322348264136181974156382586670700059189805660119332552026044466829458038396578427303870856654086625372759131789389776855086695684472605058545188423929163301562897453368117495598321954547880707282689912566303101595872806492452992999855885036696234354489899223279474602002167701149910400123276516157542277209614545165243367014197962556662487709724823447639635891405833758244954960093133888367232047000352300782296317068731670590859591535094091245876424389663838139270067798208669881857311986122179891153540264074211288334498675290272498494711200910158348699542105555226813717087993352234057272857480985315935196209613172693091282317599532753426812594041720501770060766742778195569551507475420355000760755904439727581701581824317632933788566079943885966645376922042065967319028154998322386544988902852657247563456699945937148650592724988840949934907242955041156277585009462396741995056601939208682843670173470199400050265353671367360680438009204772783294391317334987256752619722346411444726404691721757973072624791477731558997335610673301265696407442133176334459801218085982219807498104987168259961164498011240103136909356188353935727214414055517784616094715012905143076422593034275510690880310432845848102993032266432767560236810858365125800551673572689942491212366782140529559257112361020876091029653866628185771924196191958105949893908108035137645045176261047008401935080267081866488128730454335775555816149979659145067017317427951260657832431406424457528838086563209092477535310366751732833971776819767796127873596135596332579479558722756182783644251593773254425631729713607504031947870794656646092741656726150261953040564864507089034037187562617633121222785915802882629575630174073080916110423601472240895308524348154599087944757124244484895922625070857951043297726878994999856631661612115996111811163662981119499572397836587165534474237660276891144150818975697980654504606888196539814198776686769214880444969201570025519711892985269183470060172433944540290980013931221009237035884843261468272041607669368179770148132226171567097115745470288200119582556431433214883481968864349056087498115169886000302116282593591595895091211180577988069758879841382867544704929910199376739758083761698149350036740447393585981586705741326697084544562955361135722264601086145308187801343744785529420966399784493440125856258306287014835716525987269737119814678935355664521783426604342390045866684936774022071944636279612001870917278322897560275749788002380077668543338978761119803264710962224071764777409510161621909574931679803578623351170617615890463554574796334315641046813162616021835373486109198092138986463012752495351617490779461327638521319570984672276617600059357266697747481850937172312206019119619110741873219870849888586321223862601675117731012278573104967037537210884604385539205312491552170820594092420680733886746949193354149675125652005172873442070088425202264160889963327284797360012116758031407890160368922572983549069661662701813544506359334994822205807215730397083626484022425225621855843844846843639211152602438894297171966042317300527872781140852857720676700102938782408271366089579375759974081945012925808747582202286965966255891120799234555478093580136364363698173569712471229954040445699123911849876302168817176427554144446455294183458948745389896667725217704066747161285846)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [34386910944130993794563,288967807336567047101918725,214005550966207424288566792,214005550966207418919857675,33945342142012089970189,3134881389465742863,230931693140413786476228114,230931693140550127528685077,288967807336567059718843926,4215751927169658391,3711403721937432089,269622632606906276981485084,269622632606972250363506207,309520136673969689182350880,309520136673916904034283041,302267762383909433500446242,3134819809297477156,3711348761386593829,2416686261009979831313793166887,3188924607005863464,23761586234516103376425,32173914188796843175468,32173914026069122264623,267204780931709796948553266,228496573277049315358846519,249912469606891004285703081991514893881,262354761052225875018034750,262351219097215336421568067,538793986371140,3981454772028714566,3981632903649832520,4629973128036494923,538793985322572,262354761052225875019607633,32174922995128408387156,262354761052221473750298201,180149575989614603318111838,538792911580768,538783247904353,4414040056906133090,4413934498418929251,2047282951019700642847627723934077074189924,327677015371366,327677014453864,327661982068330,252565408783059526209089332650563087979,340888605830764,3981659298641620589,3981632903651667567,267204779508510738827095667,3981632892912414325,3981659311526522486,3909584125302156919,3981659315284618872,3909309213839208059,4197832093639913084,3909557720916962941,3909388381897633408,464035518754433,32173914188804359433860,26861684241140236856967,4197792511221313160,4197726519855427210,4197862859297271436,4197832090420260493,4197832094176784014,4197862857148477072,4197862859295960722,4197726519854116500,4630212839019916949,4305962474826903190,4197788097068674711,4197814501453868696,4305953663701495449,4450068853925097114,543207871753883,543207871950492,4450033669553008285,4630243625345494686,310712384565024142766681763,194651372189866627919556264,194651372802360576362196653,3981536154948087470,310712679785004512639495859,310712679712929322119507640,310712679785004508343479997,310712679784986916157435586,269622631183768794732408518,4630177654647828167,3332995813542211272,30506576349909879755054851281399498,3333017807532863179,3441165780369026764,3333035391397408462,3333066177723903696,3333035376365022930,3333035391398719188,3333035376365940438,4630116081994837719,3909531336394419928,4630107283754331865,4630190850398170842,265991427100934532141821659,265991426992848141084929756,285334240503047353600978653,285334240394947768404553438,2476107382894164710101504372450,3333017803774766819,3405110588628545252,3333052994590617317,194651372802360575288454890,3441156977833553643,3441139385647509228,4017564951967117037,4017564950893375214,3441104198589951727,3909478559836286704,3044734649991180017,3296967002833039091,3296966987800653557,2468265085220171510,3333066177722986232,3693384924576100090,3693384937729437435,393660597939964,402469310050045,402469307428606,3405128185646034687,402469307625216,309520136673969680592416513,287759176700890805498818306,309519841453954130643529475,3765460118316265221,302267467199971058545209094,37783183744840985620231,3188911412866330376,2972668238117613321,3080825021809438474,3044796200899718923,3044796222643253004,2337513710559445538330243378958,4215751927169199887,288967807336567059718385424,3333066159469375250,3333035373143797523,252695900208841591641124630,3188920201175379736,3188920188289822490,3765464516362776348,4197814496086470429,3765446946993745694,4305953672291430175,4017688109082423072,4017630921591041825,4017666099254079267,4017666088514826021,4017666099252244263,4017630924275396392,4017630922664783657,144901349133823219849134191889670352685,3441156982128521006,3188924613448314671,3188933382429355825,3441165778221543218,3441152570391605044,3441152570391801654,3441152553748606776,3441152570390687546,3441152553747689276,3441152552137076542,3729418120178446144,4161763684406013762,35274102256442300444483,3441134978205757253,3441134978204643143,3441134961561644873,3441126189897166666,3441134978205560652,3441134961562562382,3441134959951032144,4305949251964776274,4305958076243980115,4305958061211135828,4305826106662465365,4305896488559980374,2139414284150363155545570815832,215211524550189711525490524,2079920626715704056644019040094,2079920626715704008259601805151,34979170574622059409249,2436527152446596538720227438435,297427630913880183925649253,288960574339203587943444329,309521021829217316309970796,309521021829217317921042287,2535586537648440792181857595250,227302258882196275537260405,261155132968157723046752118,279293744088092273029689208,19797097653767791632988659221409658,20284826289905448847676945359843196,222468621639056402794033023,227299897410698060177747843,227304324917506126621847430,253896560878381844193488777,253896560878381844193554316,295012731402221048802193295,2416720103701300881718806065042,309521022027578026697699220,297429992673582371053252503,178940503226575527728787355,215210638998255837792579487,222468621639056406016044962,214000090081355298722164645,261148049256180663871877033,1584749446704686358186202902445,27303343091059478245295,280502668286327467560153011,166828499292906827820227497280958902196,261158970233207414619778999,1328608592659095868902732495505557891362746,227305210361248067991777213,261156904197888751336828864,80753362874498978831708436499510416357050268135362,2535596211121753634608466636741,3195117361474535291382164741198104544328306287337158711381338290794439,267204928253599367701540810,32470161141624292913100,1393942805972002060325963785051956774318036,2535603468218824695829374119893,170089951170190052965105675677198717397715003993224980493304149514566938800092,261146573588835516111663073,20771623995127216659456479262945255,170161468177813165923924059079623651307,288967954964510066754924524,15165900695090572202071140444275536405828612079,2367204931050850553443844567024,35273904049691459268593,295005056259511152869814258,25476598186909184560250470242627572,210371393944979154694844409,295010370146974803480031227,249912469606897051128644633362182189052,5811884647725564313022856570492036538696352490661207748607]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5209502714663163857145237914140750424316374637583049287499402853800840353326044749535244114241006858340713400763199975410572566065655705927388351344774435656801211518540000467132215194365652778822883271484481122431943535093314390720105760665172621038818715977950048753275841778105494115729738814968518395580218566864190001239368293018517233040785165319225741886127705783412980962950395495886751536117579094382262913888802510721636525151300242177058058589347636443804405700413236992087873060091803262321516020042065754333819634312039654820581542656187380791455589336566804364141483924779731751703678851453738356945618951072960966642813026166447292928615362617041002293426793034778769090753962608894184406201644366928272720203605731357213846244672730805866307282518211085762275880248096853877642786920336650998174614678992028546718471770497209934953049782334419707698700089226616635400800143621684374773185746392166223786542157285193898996124139752441430712118928775246080161119652928435072209031542739178287614522476111818723832190133753444502686020085333488332234876786376831638805277645146408125578793497218426272145304071509415790656266213871298735580575614774328594217336868682975125192218317447487837932443847162231105316456096995764481936891268624543778254569162380415690730008594714222731731799916134925567851691586147817904860724414868646453288936129544996629873243215194485453546424587924239977631436033361945528565950554649365822338160967887328830436031660339228852181139967526058384382844840545538151038602296264925014240557536106168917778437673893525663925960971717910719587920715855212831053834383116319602129553731083907963276904124464410909437471915879994375782047076713685962714715505040012605573526714216558932129432920822368352578021319435130583805356373577970780286612946484430772582252543212640802903598188273204758823053483705262425794393644126929179009303311477062166966514914538078773631396105806230713322312345346224331118310259833934259524590518003494421528081727066138517001266170710978237514738346018368645520470358534119075151779669362995766863701284354174869677878001428269467558400716867240189258100929021893651141701331132696855260545090855362418827731962135510244714050543029142193849233057624124966123550669309156573728256052776676746072744476296146060961272839778002630584168067106202913487364105628463966376786297039353165352708506559631386975802279868090988133601038414109880605753101902646847580434021126482492912124847445596641669274007286790171456933808718949324135986501795015067613769487267504965139603885464656952171501724225631357197982701418296477962348315597096579299780811032472841380867062941140640658505000656805113323459637762645192604811881577721331720539300782873564591718272721551497927306153399300547173804079042893833886337439058336646721469560335927187121651643295317168900159768621597657606922525610222221353324175820182917321461039718738739594698492160310063442889823417615373630519321451856008202622917862468215839879462581100063242627474172291158304436554321915863463169877507222525164754038479371455403725845739252454979246274085806571161222024205771564171857107280637048699766069572877282650309478301508402079738738217056904966983548129329008547434994487568833733125540976776118535418651833358845156855065321861843343891230166698990923632034183767382711983053559143223116689972344066953670822899767037953831749116740891696747731529514656352278270242260307894463412704104738031261257496713111776219448085945650919115128332157388458083572713972685730398111541746368077311907384684609092370584266399922431010895063323269560398649363224607083105950219832761509543240653589969393524301534315831727408884419997887113804009726250187921729224969390599822488584460087670)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5811884647723557055392209174389986481697432096987428040705,1039988658739559828049340730197534682591237,309517774391616823043764232,2079954477524385385892320915467,1897363773435877300370821645180950099674027636176157052503975001557305759969193997,20771663609228546569633141534502927,2535603468218752640433017270288,297429992673586770173767699,286533720436622982919663637,18733469952116583471795121380267018381922283542,2178967919116730649118830899226,4522067079435595803,34684058707055683252255,265991427100947724402307104,208701371739604289151116393565360369698,1393962748205616195613820747478534190673958,4449939106989617191,298632867258570470497595434,20771663582629964478425108410544172,309521021757291681923477549,20771604179638571621174652308566064,163513948826649093879038051512513998899,94998148853501283988833311826647708301205781934508228222714904920098357562031212408746050,2535523666421370264075031687238,295012729672812405223927885,309521907543375366842167374,15165454163532204073131578925150573191020294225,4269801719767412818,35273453658931121893460,309516888839801699788664919,2416657242362676021826424549464,20365975776477002337445484609941595,25476598186909184560250469437321309,33945288105411483807839,126951497169917125697488933090860085345,2844440588831110875483796413678761378928809193932657065789786410856546,2337443590205144230533671563452,83085188219319142924822189584050434302,281706577618392367849550160,10385831768338971542009828029903194,46807490056940041001631896905911239633395267596222755974459768,20771524916416913422198791711764857,454590496238999196008198566,2535598631332954807236491751849,383446958546452834520584832971832039317188985085408744790108451302,35274372424055123096040,421296978794757594123740992011902180550518596406463588318211387896,137757948568663576976222813072478850487014903525887]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 10568506758851656708556304033148879441793405493666038013138692522795120917597915774424728636447554254566042287686412834931584845281998458317552056958724017287581719257052444280142012410063132212707155874046074392413973712565711741832774875496427354950785729747052073054236230112383384893514433543014409820755216157406021297912539072942112205121505363439921933265520022913145413351326086303580885164489242836288516177985322325027952102561762757441928280075863321107040136164120723074485845363278512199516723785828700539965747956315207657817977650117637105724321815589449085057164575156166898580054785968594856155521895345329642438815431645363503037668737303480929313670683329751157996339872555612647350428247316859842790322735329036409285677196919069634497422960144479279666751300728597260013084717895728667359755372590071791714414818058746115033955083002954835587691583243578477441936524625345664187325506119467938848747197087656133845692792704597813817997385961964636564533162989503056150218846976490275456794463738225893753706685339302896629459363924510260172598631917965553605141239255132638049588429267203329270006799297165298043776093913547357680100031025228710725107381824427446607795417983676722602580673492439233772321441278211907605769235480463120725809749148564856180628738297881873255432356486085731526628794187862816076247785454269481788685240180149155246542468763881238795855245087126539433781694528152313015214464808259652735699418530857522005990692845536686450663295970133568154439233944928083457162905407593375699675838405913893132581103897593126373127732299057397953172882290428778847358072469278923464401984701212928259359405394127510906119674669231857643207811161715123040113319468808169795869783892281964728885346296012051016340932479877311461700770202830039555292200720115020347077611897840417848289341271785023756957221060934790027307196203265592922822609848712221268430939881301361125508950615268368050831465572861035092149927131547702122837487759938882692039733374872848327705728686719868860767807960929217763441638963547324132629124700815859846705232920313703716616302593787879069097487243355472198081814717995242769838089001069486565308691665537381596666054294290565231868901892100749732412457970631417586959863638688786185877153872854495175406373630807585568235748515438956663073617296236958808074801726776231284708134851915922644607041333328680138559298514442858450374283576841537859109071368824886344592863465462743133270140400091867952526476367160007432838714099338742511472130787969265776925884627618152845966569218309426219260173128862181082646719087008279334700388780344524644702807257647788291124858610944543012092700179907092927031844420629246754622301478446990087267994733411772412738410169918016733621394862192969057924909695555853562186323007959154694180692776940591648202928173709045353465768965700853920067674804511094318832964434312528663381397887092339944032068375959389771425199969211508495111445218223517595898325445317377832490083434237)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [285332469507463889959432766,3723878399419406515654096597593,46807490056940041001631896905911239633395267596242549062808163,27585225980556892089276738820682340,36454964027177931059814,275159607195621907837771331519640646262,227302996751809671010333304,3723878398829110705291095978631,120326372252957382125524446766233754997282239998899612895038014778457033159391,1257898213499792208667982181089,10304702164991035805320445764055782,1862040760769246302469631128296,1143454043727507277455777829032186898208509790233015023,3783299521305050677263134077680,68696821881968798515313162491912001977168413209349,83086648750906405624236197271744295752,309521022117588448206271305,295012730825764712262677322,3496093804675423790061448999841,76335834895522817545884864991429680258954283066256039495349158,20771663611646397596335467165922215,3451187498515377259206747679876112425397044048296559602076120928760755,253228318989209752806616308317693293497,126658752133123111562750985008896374958007942285301831240945851403889782436860,1862077027363117149589393519615]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 158476386363130518334433907484002047800738526294940246201004406300886153951761247015500495932391774909569793523113795624227854609009931959786673967414065939017458873897274540284369799331682615399000123857237921144815909194935320508896019288044838120861305134591253176200639603088029336869333319079891137146398709624358160313454377570195285201062547944354151212946352709178343590036315230169080421642717256519420199374172239192060543494651449799905756398358647677045806112177789445767334043669189781817840966097814429615048203825213150104457085899708397081995062302446712978867489483400224645793939256352675120632465190332370282705123360818972267468047028556032529696578288672928651679527311594454426919462496640941866981763761073696301358837421191864475441262652584255626262078651489856345039260906247104734428528799300906113290972109445334301042561505425452659737829875078646398115683918401511453767143334029101410463987058675135109243649171669051765428441658584069426098817381998512708340487506363577458134216658355716489082473129332034887905610827941006455622378058319369200237950683422678958917823941586939145857873931654005440018020458366329316656335954176127958493245073395069195860126890091998804150385687922226952583831660962700305054128656100806007358639924241358921123372673893433874847546952841050931644407292476138253558164906248463929544946142313700161740775178365281043516162867000990253346149858739562202331037303121869138693695124105998555521260681121342444930123369714212029935702234385939156854314569770455382384449618960575727360177782985446510231233665231752409170831422073554565735530265559635824728372225198718015312374643220605471816402877016591273051316420905235882068777370259028482422704495479157903336885438737584718795927064400037901024836888917201851879341790971297448577435916529069104336680163879846967458846202311583542415641240606831229869535414400814662961363453443209223338304236670550467210916021749222305997088586656934772576262729669960892027357825298244600935628891081932503910431401687633869864637987907237994048399704107768895666864018280821130580857358759957093089401118804156110550546628777757221924177995268958803107219163439424223271418914594535526671849648440074412232153036976010507846831479014919531396545893895739002215535216601197465197911757416450632131789921861673366057288084862803159351188385284634113901911342036143403654050625849943567068474858307762392109798516454449453580270180211406169554176750233956520269301574994138115499009996315398388218112709009280446838340796897630830876412727126926443422048739260918758128916951457109803597514600815733815761858013484027677689753471866927735798810099137581572103958800932908491511009433239877005506735516957046115683242383128698999916818780800035731002657300181781483173881072670097022962238398109375848974351207351662041424579114694463156912898592864421519437645465)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [229723652836768020453733376,227304325025605711818470401,68697178672112576322855961288889438056367640949769,215211524946524076824802342,696982703574217560394462159528968575792171,2535528504485831964019036927021,1465880603761299216141966259314,2179001769039679858728206480500,11154529808522818220220155643975743493896557257464322789118895234796893305,267203747914057069894874235,4120019207562987146795654591771,696981374183962498649080672349964708361505,1941288267277360361779336328504,1328609252161371889694249463030917960185212,178940502614072778361288103,285334240286808576361903595,215211524946524076824606189,62868275123024976572200433,3763492480381300654491941320179,295000774993570393043645943,20771663611646398244932978344474104,13804854330520644520453034692772244324450642642389862257464462600879355386,730410297170040907490180777378391969043854575293478397,124237496777701817242437555316016489390122786239999]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 38762648064825360256137541030324517914987880173508272244147439089345145711323852990860810375488856742480962197688794435434793176524400494299328750025906832114306256243407633156414990178248742767003050027985184090360442121865201052330458155422345370863569606013347634396023724166252207057542753493947115125266960281352804799865439647540502170403257590848336722979662586785815726428877579436099497911685933062786861379797643301527236225933296634602722733958936996245744473811835603243419542300914995334290622262182598188120230662544771623019355271786994369118000890840388376405395486789855520470955774453582036968129805740999197327784311314956108015326727665020040935042061261142199342571556680976154157160555233043170064564708429873083559618183237296158736613969667742060697705313405606950678921186607552586554620451604421482086414303535109677925538364377635392357303545018250019891006223655223445442129225886537422934076536922210514242831070337098457394502303423402414962722347509038376717708534797445250895350544301860888711095947930443154979381476738475598332090976692252588295839149435567791761148869977583140674906439351442311742262542859563501064682891262437240100471250068366682063378228694267254111486966649104887435183387981162162655182002054689423349144451143907348875704021054411524540466567007871204940872329567637382987796242919449367045431598246360423195415769241836811673130550426522042793946040896915031943879232054695333266388119137309896939687572920350900190008748121707637282690503401635671622553441839399415587082068692600168632189542749558100389622231790109585525823683386901623069707678295819798166393800279498666902309902677682857550991760947949427826746259566224637287060013632416309235601892332077794429633243052654497880873443022772393425412548375857582213913688265915606124407113950438996165206063049572405768207035207229163093965394536756799386177968991710669705557940939847619558474977158393910908259113328879552016455835707546788925693334534708366346964836775239101678303365007166376347834655624895947968087487082361664522960734422730465264470138831733613313064560236798838358264974087354543131189400355458971442807462163780983936382700487642570840032851102187083586155609359038576443931734773721124194807706453351328153748896229499380034657429015733286538509317423516504116703254300296717643531153053000232268980169342733440452437816263747711909846329751768634615704112583574553690602615516163922682089246902065440183727675486746163254790556867010392490480973704883944518880966330123283168606680695320269185214715657020101848390799432649326004939352954466066729142680201553322316307246978042120265677975581379341609886344061166274309760364550528995716072017431439339928435578672479039395805132068748728399985397570836598058341059082915065528211099231307190764256139531830350215337559556113787301629376351991509640565511468872809656108116389514)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2535586537500866839592181184020,2416686253778423729694073828975,11463280014083619186708474530286363114067736177,3179184777706098137872320182018,696962762476675882247957647493331069974275,17007264635431466117822761412868784134387957205476921619059873840722229066,4209121874843481996410426242909,696982703330590957036026642619962600994662,20771663611648758941677901268858727,50222846515958803514872560232434873930546914263500627458799469,1215480427387003910277363809636197176667629213791417822663359357595995466830591955,3525789856442185996880531568597,80427462394490207673849234980856182746,220751862510898654634263786632449206293399850924944221241932193318125219657714,114633652211,113022580724,696982703330561238008174828683799009474553,2436519902286258062873483032571,2139414284150435219745000011773,19148743957060733803192125590747135]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 623526614735174048724241840137251099070802912386382621920151158142452942764090682104748341181699976639238754752252536290553559546538487199228885564052185266451025693497025684791626827908005847717272532000948733110650504654620395100376875209446947580433875184887171527856046000348797564986814147484873911023663477031253568421402411176203133934546357559195602419358804202616605570998369596180575283681311560462698767123705126775849245008340571909166793468043427753668216256511671222244343758001426443427862732933347308547169576349475721241740993701961572467608639673743046395825123571872887087171418422516263499693926982161095551925431282843506384983026426956520775696958740478848672355871047915247271132508242477330541256254651837083776172750162028491595153835889505537533636968847904446547812106327414814381973487477895912683355065231715538782390104747094264059703642629080541111008690187736205106563169831903586020602135236468609968076864971808400834275988371622681672349730112139470319508951802657553715586742945850399198586062780321565611785451097872018143347285290987810705347183620009850917405869599561986358333462567695492774462946835705355283247100121557457579139330664678655649223153496120437813960972556288427580271755815099652479064400361544149519721917562577727433218076513095831486625951852085854149103596239929865888653717550306596092066891564261497932435247484393382682498947239905601835808205115275583772173795748118371707476603965997100826074700276125369660665252999725095150690993011231887227285094315986745666193528955549075510946820336087265322927332709203071768596940025230613544627292656818181755559866160841479064373489330312535166432189303334269646328549598263629236238880584825490053480461723736645134835056138367811307750652133838201259186749990986809403058149665013803995772291273841478004635049073567936808349060858873333285401874557099278613436957003479513390025020970236871848684114663421407178554661484892971271302959498210492939463961529985287581706310395437073619602465265893304471284113541607735831048461278134634737159688823631591148769373383826849622749474677945798686362309703795614750459657409438124240132348764814943140329071092267384547467875685637899992327476284460230211459933869458374677286020639101537745078278556513416829793964413421598275021722947023950712935594522828372099955552417152373478857100241865329964538170880264316348396529880796229268829582254067690041116463448455819306743217006391632915981847735891814429977824398680242684799122703126035227242411085348661006229501431436816873604086016467679666651188099933452057773284223184527454880706103021686543598611806231838358724367777744178424208728689026823121063805357217736135681145499929541115011688020941917003116635078634603698644014951138709976465452177771898135687891935879119368)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [297427631382437072156178451,30505962323187913631267886192146610,81484425958058340947735403537750429844417142536371,1361636939516945583522968218193419548424698049089147139414153280764132,85080409446566175342656931329540634853,696978713942881193163225536401619584825574,143571390723706983691033610798794291433,2476107376105762890976389380437,2476175091301586310109243390294,166173459780890634394043350048433977689,303463109778391991545772379,278081128271184132114954593,13417476072424992624323404057901623317904306548453709916690071172601968103544634620332,383166273804522194394666600477856074808883229535549869,2979432867695171972601957983936015035732172183531318185032981616015807,49016220467679779853934550610380976330742632195004479655262660,20365975771641299059039754670258631,170160980676984584779034500592588044747,2535598632218290407782499498445,3397062224620361103849827088850,6735522032657550509027478393101805600363002327,649561485061255619044030425394459100043528422254459352,297427631166138928536861145,309386998651674049884158105978600319337618898153803853784660326890,1897358342810338661362616315215435661193728206959128520733466377361898402025847281,14085835056707109714577787929938104280047103173628655827881801422217563620167273702160524799785471]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1562140818449536071227942913447093377706434665681357816197736112683347506234812036559418930989984073087949973051603558022996835428670557216289898843588115128759713479253589387596603236710447842136076237665758811601768499639555026126818299959408789591902870666288468940350195176869862875981762261481662963123324754863477957585843263523508952172122710462437330691159696127344391095899801417708141427917252866476567883732503132146269727205417012099718621252607169736602692858534475067519124725115832268645674867845400189589619189500513285102963398508999508639160902152849795545334679007595500913374907332153382883901691387769976345190863740726805296272444835475232484256335995393466643468994731971323965244714512982739964945918870759655661066369922474385698722789886804372513209468103578823067781297004500535912401241708926846527715318583118380522878431430441178351645617909458003773634242390972761990610158553756632441192965187685788107691888879533871835709687723375363079334639539406345735456670100994327815122485503985687619295389489468840773449257081421053429733832105021873606735643626010689882001646846836807277280030488967689798669432681785467834334878404455206334158515989141003769710179838579428213498413268283644115765680174991288473440317589846331417837361420678093927120563916218102210660635293481867914269238528958160094225254642739546547745672464958485907943888175270421248094097849053528749962337723697144467731176948354685667202066251114262441720319775242119453328745617817346991190113319064341346214535286070726417038371384102194108218579878419728377314145711567537718892646739228829545121781811401534023415872715467206672768946630493204320914803112837954610346425025819933438387570676672356283860266493153553601355601071736688552313701635767438125634028177600760753930022369161486094859043274385948885891195820184265909054234355543296576292514911620889757392015528798062467017830224338810437022619346146675960621856973381879163687378089797629623658682373759744271719790093153089541662097102149482474538361518401917927873088877656292073499029130049976422738559542693004447538083846914573812190325818277699321460529218941507651180392213152553024137482724136336095675634220371497932253368714445982934429448689263041157654907347724835377608668426194487668326039151552461525814833852624228743391586535863797630924273817383183549178390072068586384798063167987472733301392021464399865417448384512339353976124558107548078030024768190476897933326181273225102250681589053983017737628567188685944800646502370323221628045475039680172986334265292710568544245699453327842139242196138123545890724557991234012131283929488196715852584714264065207806886756987324756380427859680782833146066444679974823169477608019537587641866188894125437653073152618373511694138666032116682146821608357517374799608699501399392630831332475791196952496948431708545013)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4149692291362706362119788444307,20771049441046023515519247469787798,99064265426,3496097430124626995241842916051,128988983101170572015581946255177935021575626865438,696982703249649489134464017534816590248736,263574018381736817709792036,2535528504485741876639500745511,6277850114117960733676976444306396600495555366996237368170,26122913731888301882220,199935973500192715656509132882661691682160232628284942314149533894330625964993,112184740978458587134804611882809583605962580090129475302130760710434804874184,15603000810976157098072721589164985771770858519455212577181669326401827070643259194328,15602993400281562486303825288457153566994384554365449249676262563318340963455289408480,2416724941175538743136236747751,1904660468516355240914030366034781518757028388537962210152563056382701511773404137,232502498746474184909597094541165936059559072873805777449543607884854675520490,158923334785045069418574235884389684037816863977438812761999948323184088803446890204107513550483465423942892576012540796079586137474995469311]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 151375450140338917665368350634946256651487084987474232198394085145312167778573380166498487840189135673281484661254236087940172818756369411246169614860821218679554187098315274306560519441816434553526377983388436098959014843506068129970977151999982365055803472175105897023296395443600309815549870114486105866053250134554688700986187112086052501539069921042968004699953596639596057688605358495177702759501335441784524477188186983405283920709059058827945956297523588789359897105730007455275282200218604913404127601190639287121159152458068231182580591631328267517037261423311226431203175825981660253075935113541898706011032983985601035483019786922721790476353813589270486461506315122421966615058724331496794621483342462857222183290136380265598876173586117958310387485972856536802735911830417263239638370493278103754996216033507579340200694093188761755223477325619805218620709702334517041341248466562143252141871311197384367089409630045264623449702244029371315701317238164075353361308909336036766705016795245496968624685293891453563791507011288266567066580704175358741467870265714985520104044569682803535857239716899157031258342007759093343087224940704504590363892527891187004372449998629217193314848249761822976252963077461961215913357665106224755332348073470828675610852238074435987329103221093450202543354529760684044464450619816060986768516900196819926940080730346882199550709026124266104321717780885719210651737837290043644783090635329902968107407179501310862895209726223609981623155273942434548282044075872610280758646304801192246555415914351959993991029311306329002803777222445303021428264847315035792611203001800028095241698002648412185572650912190137558943030433630295909057585827513794544184894715767711555328730830511892710166071008160132316424900457133056550037110833244950131011019853340794163507800812597080164305211418828333701555380132776341102843537587228389761032695305775735644795504732837218352386283267845162112696680088238792569007535331586291908614630273022387139062762728287529408142963583173829216355315349056013356163430942239710779700182240754138325563626845118343688115032197021449008147104328678249040716228006118384227613895260340305609284509513598624035445264535240073059816121057354795487856943239853408966400447190851898573217826843915578852626745456712704906438581960540635520768169530494662394318712280828635407320569730496975942835053552917612406935778700580205863497156270498587714044890873332224061092947375723182255543003215266422895561378328914919830579294156828075502110042308323200594870987578399946082850014470830394736095312217899240483374674121708825090401699070705149911289275260860115301922527016498868748330638099175438690386395227428753004422095069932998873110323308628847940991451202696612414745863984268523983719245404842259416830897747590291094663886060451252824445659510385372768507452)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [13694426388971995499854078598975779248774729014905964773549005668113071209,227297536119247087384542338,85080733895789146349864374218261544128,12576401373706770079071150592113885,3138931043004400961904102830811307803802461404718333345014,15416493375809273989673173392964953,102233858309626726590591480358626269362540368199009345592573734420675421158847,1862006906713001397262152908224,1111724383050488433448406980530170149146356466593452430462516545457887956391050740,69998298306901016474901776022829398831997889325341828594258272841292655857847051917209895261771546111]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 565359973725014432040243221672403857274070075053553976738134636198009307791222662887979098189431921176884709003760239800053732693353022437808091398961187098653105558976847944441201168673210356472550934368605782745284572507118322721935765400855543805846721631066163309578124138656362186279649149090873768986381662141889175988499818554607215017133892316025676456776089624372810479165296218731169009304068145211979897637695537011384228316429716156143776690543723549105900760170487494675637297105930190854966509572178021319963803659293380806944739015568989081624112417150933720322250150159290302007479833667239485867713009481774833379168765996914041638516074841344096558310678495532085900078419596066426364700588860071152368327922363821985441814414619529688105304971136931991522571022152554452579528902033749685670209483419197196593170431808064178508855442672556407281881040633491575563408919839363936461636952447112971545275260412021659214528779252282507003424253362069029517092218317961089098158768927614320183033119728642990190908321995837600777683695331465381195061323191084571732847160276606303566833396323037375245742043692787006932354437144143858074937530635493386158451406417489462931594015771013430081736554594271393390068664553368136208965374402096960472072739296482293469166572689261044347590553277883260302791104631319179227406372848325010008264282329915254865327353628829696981957241891077297878010428063110789771572385818834492096422933768739746472045407926774676521132340761059606825828566160795502520404489932452446765956667410684125943934161195887415447607465424556868187295632163492405909819752273597881596971636405499152145825325468015830748351443986826376422724755965828190755298367061223577197407669726334578492654430727143778617466428142992059204628134628194478649601529599901358655478360754137156840144260049419666865540264547497202424642095875137588413440205379548108402727301970796755820106827564243790666806868034588827854675863228014002656135025832804890317689166312669419235880940104988171854495822868169636517110736861187261830683711062916156331232860143993205161235130710035532864018184599855502433977636698487639552437068463244965228971135246432140198088601437335558502710890381846840338094821385812672166011173316077180990377394468193339397770395048357847310811867284007154980976847378424235392102759847117097855633774601971019035969816501394802602517629397545148479671902565247469135375418966826480866904998701924199339141407452826648517109336060552606326767370012057003485417574382480086111984592124762884151395522582109014493941260175965848047665083899589896693037699359514891657938472690660993341836564787274212709597787585331615174397091638277043924544355468802619127112881376203711399311865436625989685531930027928578138295029279040645640772871176517962793634010517607613)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [11154529808522818220220155643975710825459861373535151490086038689611398833,2139414284444898456829077339829,1254888766950428199279857837329286662562249929990233017671288834342368027961230986438768737978,1881855053772030354344215723709,1862077030608663110708699840209,295009779274655323624324818,261155132914114527249055444,30992789678531565444011534742175470,83084620222713725097865675327979667183,1361636939516945583522968218160751111728814119917848106557608095268596,696981373615767788967370575634322064129782,33913100087572523981766689873870584,85080733846266708632088552369308712705,1862084287411306759111644626691,1862084287410189730055487110917,14136138155166591582249904801127932748055705230627025344393323395137290009,146231631844632595875175642670782005019,309521907597407550073159452,309519841453954113463631645,170156112898653109205799771462936969019,2367161405736433252528250470205,309521317247553995839913791,631625224633337783838457573740635560230721,309521907597321788165472069,204716121522546432317279392719275900744,1938403226779879984111465297202994679824203,154870071730134526719767997043048890193,227305210901653616742776659,309521317193286483294437258,1007320886820101421965167302425823148818350,3065350297281411358437516894565238291065574287692020629425,231611125426809310775407608791586536669993875631346039392623861491725571866547,170090061908208836297370426342673993476782591676818782282558282764071848787902,231611788749442426261462639904933103827998632886541672157620625042431879036863,13252714622777399417458256050756473502105096373891873328256568216636243956,34643504541972847946087474830393333,697449047531612249055030399465207283135517762928558075,43591137189209059891424610706149404822318725288431871608242174,51428123614927877724487404023538746182220531980131045566529535]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1500942164750887166210147573755353148484906823219907911221664366550001173730148436157936888864153900375202125968791691585951108794364506610564034471724927566805508851336058246273040438935898993537013070674488091326726289557456773606412815840708829566005067966350868645825934554615882016512321415482078014601024679927099027884539704854170725284685552658440564223802325488117297538145990722513473679736429085188586863511146026872985230526558168589837659591927708648129222065844206024592777586192906349384803441241124666087685334299514820170503095031998101324455545521941439470045997276004574146421746738916800564363965265283127460168689271745206562894967248877440518575071938042007329241808624460675079825246411536422496678970813843236730113040923092920042277355104988621170197213742789441423374970987419682644020803318523883986792124191654994384158502448240598270795957341478223723032392761944994113972635928676777124017554631025517908838881159800032301204835921356508264984098589670599024442518737180144391807322296988655921698464820761016994153034564555162155236610170102857649628158430974257286448911440498885574276422900560651745944368902998675333283680532868566211446850968578729854035872979603286762536279139628560426178591890713094204548618123466754415382614267888186682397279961490752843833232218462969614364777557848457462429449113485177839129824971180178219522379151538033635141863315435392814875207773325466762920157888673298899797671081095000859937687442089127529087993654049840204715457535197412673731437581293723530951397055271250800970852402690438127169535717392827228424104079192375041709624330370787779655371362525897598800985481999221749389981159453640390377195101953223652179477789569607156536124265359537700691029240624974897059895309428439110707748944092908269562714203853766819478446203295538744165775808327973558261896614727438293889710819601903583851764182009388611751992529048792414600877982758465292633958084625921748185293273289853357181610236714195442572982769821740509628683886199826606514323842847922940282312828929744826907192496825593171376012486984511757246157159048843482785172594276067086895241549518316716536658399417253896423471757616784422400573323705895305395692689719375349566383623789520393692254098752831108163715962965326286335197964857475977876035691949133770392154054868443198248760471302657087189019282526978934665787255217736348231651536424545680020971835892721034287868902297368655452748032414489079954196016352720708756844889503408260872090762407181512307261827849168322607831352148255567422911804740058220535627115869912154009434309608976799187256933191325517600207642917242310604742391728725622054158798041399662053538702564012874438715270696760992302696055001487668863673516817229549799482694559254572600423041590942462287409543218031134548501941426307434919483646119945521403673401072041520857054652495571706845693719363653883490915310294735776152902959774650825664149276)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1617763015475756764826447271820858581799938522203597818377499954004037,15543159517154688260366613055346286434430193018854004035253975781616422733933726285899,85080896432399607344208680686349729915,3733781915305984538622388879507,20771663597138697861373962836721854,34536322565486463107267,170161468227340440968850270882579366085,3644784427818549212905823813881,3773395996563116707419159281914,1361636939516945583524795184584633399616224057010175674656431070658812,30830530401702795198805484865241342,11195671072365865904995880018847867244179865914,178940502614059584221757756,14026033739560569249431737026956454127039137462833485429339829481739796805,20771663611641675229852597520712057,2156961948818769560719787573561251195272681410654409267999572158988722,11151712076953426178616785884384918095436235226,1698642855477208684210448317081917473820849955471219535820810784752123,9367738226266406352966997291041951548424457965049062769151]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1228866906412755484091079702890251772975920015034857585893230595687238030767651195205408356079888956578193923437001331609868158787166684958011771498351491685064553383913275265173611770375091281390323499053282335158868428580738367476971161813463521275351321425657658481697800787078695338299033568181321041004832389962859879622271431403827953859019878180607802859211793544991266212729956347936362059284811144855556308300989279568087905585762708565726213609291210747754107937636757195878360211448045259059562067355509616959393830147315172789247037571821853840282971154754609791646769454620873311562083652503153200207788220219762092134179983042405122707262633713874112598000548401688947282552734324543067951474190349852328743252437681011965449772493144980303104766278308901981065000679613601129077677383818200805572149955460385836645878269532660797723078766244015667686706531398949566407824588987389430824750721799105416692086194771557354430025702796336759296590341507057672766062811975599137679307264899953097859638322279191958946388634817156947339563487573257088328559594749092082637629963607567937106670265949010850902726326918243040406615007401469520086140085715143397959754658000490159428440513465008473524788740157835330968666073289843390845575643550516073525576922002914798472441496822789618037092805684917521231396255155969608453438614831030616415993699797707979053978922248027670469027615031204661788216830968351748894711580360121998491006489510398817385804951293878205838688625585951342573354957593778501600348721139366596594429350674493851216284885737676301208771187617978969293085787784634226541209423228466315715340737026982918460105601011959057290011577176706425455331530778511426491991357579798903480364838406371356771720247041269653650843429826109708889602016413470156697206769504324011813862095375008439940127104709297567278595107040102977888496023377735062836139887688904327110671003717312440790730318760726377025432288180954625860178319910438601758854062448146637557247623135051545743863138568665089114061493641907993246098619842705644393504817474984877428904089967288551771903184049493047284766015731970067347562080512828868460588148481167938221779691231236695566686103751735377462557931769063660198692304874372090786328769361219645479247511851689589049499165402731557049751682706220583232231115014686426500188197908517030578688655528677538889206405572193941973563040772712143959503975203241498652644444073196562253819608797066850216550229787818210838894646339236353064053273085013325706979642623136153292380203964487942283723032887276434967119465711748803931548316393507918665541311119842359669873523694206149476522342184803766106160814112286570639223927833303697243424935931475248941212328173263420111666225268227168303674564822090459602286635759215191576649133393532760242365422992836459481835105641005944907228980419535737235884614139187433188)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3050424500902124420003460170255,2535598632220308038011507196432,5709649635920062320170476981802441039664005649,27747594198527414205361766840189458,680631866995914133150873128832839021380127,28964152526570973050110250131800608,3050430553942991833956418372130,1393962748367875472442148667154574142259752,866419994673705,309521317301526822622413354,298631539093010370434974251,83086567383560532555861096850407834164,20771544740387521481586836091716171,107429590488650641525950092285620588811619223496067540604303688742718855685186494713184861,2139382849275256179978232545888,261155132914114519732601441,19482031696802539782754,166462282808450553739603523078985631602195418050318546719569668031617794458211,62172751016539882711576044071967774717718712802481819084585252681669756432872255724339975,2416724948111604731999782224685,1366659066207492733503303657719018158015278,1630522697247009148248726059038686249702763990209200536808987253242439553456948062,46773628212517074228457896424602584938600830124895,253901430926938898808390497,1361636939516945583522968218258753762954647872488721745736841782510511,2535586541190810320817108829104,59334182650896031177767060653284197839687587681061055785101435436110807550226228714743319988996817844,1257898213499503969488221258678,1393934830117289168279579051821067371824058,1938453072505124126963317885601132298519483,127329684388858105156713190342088267659208556402515998791626202688340047858822980273587136,253228075402195085529418194936757109705,34388009956585592341451,170161143768209113647870513212121170894,30830520495764186554687263879349199,5575850607916872214105294131506827397848515538,25476598186909184902532839894860755,69792323650982480591688416510196962118326664610784,1339510256959229231974047556741453926679522,28188894899585663484900,79292173496614144412711297508615251931025323607014,10385792154261846948896699537212394,4120019207562987146795654595563,13805123936569936906954235505110396922972250696003125936938425259005199344,2139398573428091102713608946674,2139382853850444941256790131701,85080734133473633892297085828121543674,4248764971648666695385163514876,19797771156017880778713777266508797,2139382852374705366970240091134,295005647204031174551421951]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 42363047376455123709601173252757758540822685926163882613232538589719196461069987233286239075738163177145508663765512170257279736298529297281660399660323731781910065393857775679563872088528076693877401915697924801078964750692899951252281509881467110286618783893386748580840523577852714452120253237960814445148233106204079603345010692370588979997309870715914270705429112953508088721462313375070978755477937507325679484883762705493747488193663175443736243516181763402771729468339148822634400281038784415142277675701841524098634874006613790225304227331820211210218938041638619738004622484231896745721308899280362773857495162794614128656028131387915390548664589471748562571948636411955789832887706661480701244281236140519240385722569872095345432695518951310823324428175694008364907429935124696986619903658903376506498462113014442357432693276299178650295904569675531860835831788813710114038821232959619953196521618839360387242086870988338755371552191446770827515174410097663525000678154363574013390952557015624641957200739803911322331824253317817539637450729616638130132593308109156737690455649585368069134855624243238197061916524806340311444368023686712494272791265014821704622143715343917590527921394295521486708656548141995832845711220425173661324926762616586662133461650209969288254488689720520543153180277765928021767261363296145938354340828873700844962953251605392002128112670175002119107543457731389038901908250934490121218929506639833142214019602324710189953221866548165004341391604668107737372450686517907079741390090120754237645764706318691250325731676392370425336623483758319951537074790222568135892650266511509054822567755036360833111447028948969697924563513682005451851851720023954174155780928984112218842781708267313214587788986437775644821077376911165092361625003019956626868529347790659202296381321273015695632395475994811261570552991842208661977477129094800425895020666260558339562271256109468020762252778247235725720597742190662942708786590867309631898950083583076054388483859509301045020780181283222281683182477202358793353278802327616419245246340321208662285949169234343878367769476487346673492942330512828161131548526037940514898949861991921896088824357022153075523740552215429595803479452616176807685761166303560810292753111632850463145035265181521913858648500829206608924181448948344044660379233401534819927068381548509537619937431072981361996367296711620615668642082282975053233427613915216925306471627750818241541161363422516926234896098543399421963319042659853850156561790678578605185711195553289679036916786164269107695670520820954597356799416575945657665681217414846300248693716212853078374938596146749479989574383188336193684879859713779771803024071251959999833840456564285502647583350971674427141904767884372664225884590140785534876861417132500183203397858981931435194889454472193248992006375240960302637106119055184896044305510593834214413737809330545020236040357476883789216986847433519133585637375057636120657440565242323381450358378130874834172)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [295005056259517751550952448,1053659382861977284372964822414612722732122527027282946,1951196625802976387225718539268,83085918346450797260328316356655072277,309521022045592426819372099,295012141034357510748783684,261145687928841642823140434,3763491271455481050865130685542,3763488851832612105955277456500,5665069909635805047686658985144252074103194839,1685162882143633364313114586520057331380025951197907758339018627106037,80392269262707496457683320425352736359682241512717,2535567191292615268062612571410,3549230175824266515,2535603468217977810164298761517,5983569022246630793257127687058580132088142249197241517370,107930313543839316251843771040818207043532828584628038771499305849599239767072705098171780,309519841453951931620279727,79292173447603514041629025283044369253117939434930,2822620569248778707427927279027,107930313543839316251843771040818207043532828584628042759264462467724087686558262023570891,492794154251504425507998828780811627961202492414257260938682932204631681292483091358408577668410702448084,170161468227340441263691931287270999510,18596551996449538065896,2582557739482104559939068986972102117834440629894468931999801111216060255491670074489066750350364301636579637742656439807]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1469452694826164367664301900857744609535843386601020773399783557600270953282514720935574774793087479983017456426922008173775030535503327941695054894649732766682220930947975761010335127106599381098004189613384879083488054623513091227431275956321370834356602100761886195699865036853641579828261540893909146367164098547911657199303328486577083408248583955223978064054291795700156109896605324241224604880019555384322591593727634815761092439534845106334998536763647274898577220643452331428316835785747265061113550109304054282182965219108421182454393507229625945510134662708893174683548489188987779919022118062513911500403444729399535109062306223966357637518292235228458855094895500011971156326378327027453867731371929364972619164352080755132424097922452354230592913605424400251891007552764970768911003313129391588380092882315206580167447818803849745845129279161384734274729812365274560877522173178817999441453520982673276028593087388622618865074695735583396048630022861429665820992306354186397300245595037165773975027126136162433560768520122790888020468120264572289263926687887622029465987281656221788478272509358087052064748995226558043121862014677717729092616482538110728991868621365334108663451435638352669182271434866592664724565682101189807486245531170164252708546949369450571059197960910414484486198121569453856209236618565842029273151617491902198323326024900907196826384519024396448439748681044179539115369405585287897046834166526753317330670589137530896135585823905375671865262133969063064275612383924633132428032508902242946068771930502001249951676266927638212843777502011970374032379518683941676730962757162455354973751161290111006230875840443593758544960809197293018528636781153952130692467870526714105455412739370422468456611723299566949773307399100143509954184927776143605654651968448248151003393119382759702604215451109506303371812619348054046072684779423371422522974550131484091421090646559225377364637252385614965620433423167478622937406702784563026152366352125859803263694528722128449068407238937952875125623429474926005015312334826564550595634130210756938542929974659640730190868041204765874341338539072195145484547307234550945245893783988474082552219106324157586498997381237675600096289914641935938984931483325030628736525166283232823145266920113032844104347440518833044545604613445094031466475604435183061012387297848403523504068042468406628393375108029530229412300656446272630173463655589902026369322870216207959968488886436148191006077832055833905768322685301033309527098852761934025371630411830519278528889990970651888863905871389968137472208198130068254337227415059456815351466170099512991453569796274397652309422801757463350578673764044025849758940168329864121457930289793799547015934477014408760411293402375654629560565598894977700856004329593150825704360935044858681383616484761267134342979629578133580389753975360321504194535257285475880705796124275926399564857372781098120)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [550786627831498394945886440405448672619686140094203437,5174322843515676861567346148466867138154087984,2535603466890064579184571401780,8519570752193099205880806783759863458495907393,5174322840856977451371709639765039052998985309,91515125595663648237269223270398730939510591374551629275386136154281034573568911045969526,8544697836588016396646368574934531325692551529913719761321971140437730395074991972758266761594581,421299389299984520455093349013431653309871918438795209033202321155,6277850114117916709369285306512331933640334888129493649158,231611124564053170018226159720043224190453855477550749392458565398913525892908,24795396738501280450349,170156112542091316681658199807118722880,196324096657625552783144978167580318691446856976034500693987947236541499328365,278081128415299336834926446,80427868042687119805151450560694208370,4103816282623949518504978340127244362323642228,170159033932141247012686231631111538555,696978714916436854138505716751087646558100,32468539656637070854053,20771663601974991489778396503754669,4326856414346417987546552209272748238894057396,309520136421534974927128501,13174620210722687230208888049496495606318442177608817799877062703865623910032580167654,5709682305021290874266358445008672863321868266,13357456864058079096852331967816160062500076868068674642385038734974790784424106674163,7376714369698196048181419188276930636174823204397209993411692528019443390176356940184660308281343]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1025326740489104608945610810243515755228026906009252243504833756897368836061626458568357031250347000169272732062903748406637689894408147464802534786985514488511750207891205849643935310210105999356341879645131005374945931695318926134803194555941545798987561824436730663039134972147585104207796563872799747854000502486681252701309372517426386370811648346102978866178673712243018948099080321483150269683711549396543228597146368022747023166944241281359065224157977983612383086582264741052013679723530837820939268628187827706251547640145886515690311166882262674189039935066380547155623118888493827721351621530063070599964521930128408432647771000411587322910874093924421626409606419910883250371077457263747432387669370642838368291268038145215696274355189035774442299980826456358094632621097975943762212017362461987642861140594131967043308788031395874783764119185782915922283507562872844828584144121096914549499525880277544528502843572451279091497137554562153599137951629129608107298290340878499058217627964509782940971562149229023793178888854271838286501995566184030838043537597744157726809766765545290003506471787984056816891142227506014581750649189135232657801459940617033244573401448671951782377359007711970361321102284530272462849707305791282690536544797968252944560825344135196119467998198256835908471046186728896239048721314525545505821717689216805719251787180282964866731887639622425251254987337234645567003993867960238726940405968510037534358154028114772450376805964479056842232275659610912965498568591279687199419943336494693580539243228007457682929889849824342478281739688047691085509590119055359905842377441879224345482283931961409957753912462890413667597693645246722679749638496434074326130016891912850582429730745996144175556498140195053676158204890095543488492400987773500262674552406274935163192630233704306042882979899437803518140344890817428474510844445046346878129852657998829675265960864264170424898134610322805563423436757036783266270277776475564381741313038468126519094452642484451364423138471957559997824697645103923996001777556372087026053459646742359319658847424021827966286258462463263202474075186601263078207261725952734023600388189475334684652287599775928379454827179347233166544881479650208645072537347025704312473434295214721855836841182277361858748874620832480133261243792554900425175631563852946237876856935290889353118020107207813746813291339328646702557488944252516930212560082699350103374549898123019635924723179413017392531525488067568864709928428256505855369420994276050449523062193881716231196365166563193276104745198089163423851822872890096680922859063353243896437460535103124820562166351620386936971320449185966440920866550695059706326406807278608290296810425320887965037302793562342227529581774794961859646934372772330081164693195617135655690886025136824101089665464853511618193058959675726162602664404908110231287692)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [696978714916436856556357355980345995970570,15254035992299359008612283017775115,19481311094466365245452,23964494559045646802058196134382178388980283103037934946137660916437764257,80427462354880965514520730826349496482,2416720115655601801582084769955,261155132878006552507336874,113996200985547455918515745578244745873096337222014542707838797269316441098640,94499065006711674379013280252171088407655295534152409137257361080111534163195273299511709,933856878473604758884480987776980958192372526750580118188698007118703396399499711,766339124098781596247067614757545962562179412978846159,11419342797407276596376876159631574066673535441,17525953121989682695357399925803477,20771534832029731627527569276619223,8544966783031913289333851116646408658415906363745823088122154981458402827344810504180349516138985,6394103265269746264288512180557822472557915724325585980793768147814591385344090016360459525948625536258223183161481958086326905158964589014687042047]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 326810117153281973675605937165109979304789247196667386012007132319366094958126363770994565272943246638712342325276307717787292793961388048604183615213341030710282351536172338657550399974905283232652942509692795020462332202558686170385243509844416189277800290697966431114005650980086947653808094697828861512681975217042472417726918665225893899756096157326781117586324552187814360681638423668540472551042772256966266588533044473384922357807450809036671737988359634645146464042995287401116871056575926077957389669718671355672634156761761572212846634100516298353640032044432137680149446244867751992639322763437690191677634018422649101696799318381806057783007542213655930569619606334217561702773088961658182588930660842618959083520500438848751596580145184546026169099635766014269413856484845580641470468687496586015123647340182191568797182420992334817285569148176645413854253203263318788063667530659091677612277988660076973979756132100790244319931437051718740687643717469725222227700836216184179448717404645253941622072023908216576445446191975318123301610250779709593128579061572462831506503197215749899529586963253014853891260012154467975963701653047511815034698818689880559004283650786607810324715299736131451224542517692625135305984206445378466338061838307239318716362252270677283696466629844026555098479913949431559330176596471643532805483359530158617907293248162931606590931480666908544624139180609649235219810593284254121508861050954013800880370909072404345933298018499194882960321371550011847952353511553132585707633366079847564632492062497536875211565988629811543183238938697030234318835541399988638552045385667012177708916377052024868187892539444274802348612832813236140599122224377172506930523195173571226924379891263689264299742289050597605372164228491018312163858829103951632359851573072341113677099919585600729480746109912938929947845865961859608655217934149455159328670299079650726059828940158599950457551825681334960153926218675864905995495685628851205609410276024321553446903540075577379865242205864340078103735221495042245907812317543802055415267552295980466975465865343682676530725648598109452120812181239390962757252103862442910912754074449535061955409159188959101693805859929822131249861036355235519723662128866677308430682138947685350930661028755817447797596103628086983704353517643077221112645475212539944324957775486799289651395942783218920461106156817334910144816955729555041066676835691298971718792175227566884213306482077339776313573153712713023153041949605948337228674680206110604294190959172973349298031388998315028973316646300423592036802806029763362518500296077297822626084909375016855088504687815642185073956651521475692519625140741243036964043762362676436124449864846957151040828116969483632511432224776685885425669298914279249171365596517920876138252106860496439267203242205081)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [170161468306633891232992272972762729057,2416697142818636353835506486040,84415795379343029986775805704941882179,261146277720231247856028487,3109858921119466429900986960774,23854107057416998507418932041286793371115658201232408076804545496815389611,1631242988809332084723780556346018070032751662352826613376811406609324,309521022099644417903709103,3496039392091609289092491398118,20771663611645807696890254180502503,91377908191418926860141600741491205044857473787844614321749678912533952613357,94768057326,143572607906006375960495949711672101874,113022127092,1006417132293491549231547000959646384876621646047779432310094982210194920150107347508680772607]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 28093325795061870835193400877226208773455027984950503178617080838341545865341180908381636789606854689670684994688102088693445657706154319963193039346023183177158034208219877057768251109625743514657952392882073943254744972259046488139581347693321175551976658131821137161871581998734905547064097177525462878438741432189348295447885701440267520391334074693856464590300165019874817214880245111357365837388383922410161219051982226380539036058437338562015747793317690632607891391263222837155123352331440283093169634602566963665152411480416652431910474502842161594991109780056152479830537567709767988662793877140636515217390352883207520506636454393954869102417514172199642234828593383890306409086628340295517464160972967595022827325834634466596953122686329264227070912862831420396603803619253088225815522171236944448853938735540633272473926103149552387729134532279636196343780376856018873107738502297423346852317529132921800736509927712633230287158344595502404559180787240686492355650001553541983343710388512705177576811885027282666661923665892802779330088505199220302894034770178267352192696982624378554125936645748349588549065213371477778707382075147005679655931979177766605758169052114324769477589631952285722207536146550748899004412616668006852580161336424147421150463010405053139707314068694996179051445161967369981546349443862984945335888005105919971535960149974860881236360359017842592538248835375385346674447350998190577711010289355231178517766539266587686908214096455669719716978703031342120317650009219826891623059294221224375007050377462547458473587734482639581835819707234193795828831202675233409362851674200646943658494278319626403826288571943334185221434666788928961615293735587542146369017410110135371016578374565585777014446741676870675115415906073778490048093471004129734837857236570366253233736675278086599832814189937610242500263302616878767933056128625563646603877995902177212193805715512703468863713139821397298936320180177655855585209036787886337921666418987787663959654242684260306960726526212312829994896954338508389278154590608804884890431528592276653907821404321375311170662091815902425187234558400317182318363329116397911119462846527263805858734985994818598393265543375495238590167984121651221535166148725328308631151262561302391414904795914584368463503650676084994418366253450219741274587641135153599230022948997620357532263473494371976655599085665014458670554819447790235112122316432539172845901540219453846398995941778908084307296904895005178801184056331805265123477745416178782905305793299060238692633519426537924201299707786232679756382103532641263859050735263873477653871479420163050450910216709210410259567731259373160273503837247260066608392103728929988738854279483157538293649074118591403036978633904019721695090333984711271639946614026529674764412994968515634268259679146214183493947935106095181942369074444)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [284130480582260752565325043,166215446718377146426143581330414277704424789121978270042986532113,20771524945436446331783037396208914,3723878398533368261188450536723,213351479155282400882202658588556283163,3733781915305984538622387309853,154865447301103006554910370269152431394,309521022117447692461952292,948660172940285691836753552706210078981779671762405589660352243307774018505035060,116928070857639294660488869704176333834568384662840,14005837207231804223877458999441037937976757564,696982701302320283691474797996245011942718,127329563120331348764170458283121584453164364489498806133964235614649497789646244895935816,421293561427583607262889799490857700335416697309768352422589123913,85080896432364544363243069945636605260,85080896363042316620249683705732287821,3179184777706098137872320187728,4278475532591515821982742498641,14813784162815633208599897055738233725971759536580495554191104408796308475179734027621,28041825482103433350504,128983229176759195554655577680254013733726623255923,113089366675625119911551260203190270107390726201701928352480730128213136788860,309521021829217316310240637,85080409565402373894641550811883785605,13363142564326048438057210317586482027721689782135453228746675254362000888,1685162882143633364313114586520045368246894623578412711821458725293567]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2271377221734455903623607435480503476954155245467147749139694291761209959610507381740560557284414815489546633234168952067762030449387915602272913818689389611748415482594973091334752604316156422077466842888684340591516015719772317505513727041433369155375440734119565999017752424550620505690884345214819763597130832808206652087691010417841162224335325819721419015996010932811328390665547008386004841942919089089934344243050528115087126882831443459670903055327479959466056227266597679242938755773643184816616172322063266696327658054764580059168436346676153681303156385393183954611105255922916684320083374932950121157902553044382374910778777389298962289006504731858365072485966926304850292242331022118641913165706951778693842333115009778017216108652300472303460682885190418195548909144025389413697754198866405381092902213053377240116942884683316885734809510348230807694673440382335945735824706290920455476837130027176462322741062531169687847716399172793918353350273381497366045675456163447780569271690395680926953501424360105253862105146174153332034469599560494664219029693047071498838651642373660339457290904941059098289951424898196833722431631589003139139307493567570086727899607458886436752639896623486970703923048093733643937984860752391415352650224925466047660402232360316315297795237119556310779890858463244611123545048925431924557960596647945188905997395781406314394825832761856381926476348188258329094087576520736933048968394925910247555365983309290853545204708641146709275210728142890058544203548090130682459374356713157842140713909872363617056754886353368764480460960588462319470498284896491748408085498961319835024239817333446014240834275723942587886964172055592329696283237772184686171254175974174512953120612546476191262730348824210263008986402015134478576852511203401444950356460814995422294704043718327068895255641273545792361528454875138860181212217339438232423632866625841645042500078498266810866494831224898822679786646369447052305311238375166068027177607677366827070458199010240499669424863915563840330036599940198337098294212559758460926367466225527612863637784028841412917997334526454826854232783638469120126902086841761642401215706615736150262349015251992295697855861368184041876739210096044165973517521078030160607976303657091861774348320093202839802567754099730277082697912113676667901065749831463307661977988813516216503717515289565256371394678544163477543840440891138359847134461562540962688856916902798665586215587854981464957610020163941407248167050499946860386630781825811302756461734656315782084037348196962207733358522371013139662411644801700696453091678839068800535677481178286556445429120123210180850405036535420949215130929898492367304161289089724322728676932981046844560981450512494856354365607056749213132904642435058317918877942104663775723939474834998573106706067894880025082151598865996902666829901516689058543089766031330915130366897304413354361666156)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [11419342834629717435670828586998769538481212946,41964302951368771460967628757230834796270989445419528668099968739425013378,1361636939516945583522968218242420209342442826242627338532706584776403,1361636939516945583522968218242428849405584691572440125532615785729748,1361636939516945583522968218242424861721597336824821414111434944696022,166215446718377146426143581320445067736037920075199717090883948247,1523403202140729525545112495997929578128234697793617544899444863028952,166215446718377146426143581320445067736037920075199717090883948249,2386233390602990428888552782090694649725065992760017684205460984581850,2386243263630334356124805711905789993828095889175211485684641076235995,2547881175492453837742459069304685512936374947757026273223516105101020,1361636939516945583522968218258757750719764865650947138853811628691165,1361636939516945583522968218258753762630040182311172897305017620516574,2547881175492453837742459069304685513423202306727160450951267378941666,2386139596843223120144149948847288880746281976815676570153250113867491,2547919022900814813384657898999597352994164636181307607998231958671079,2547881175492453837742459069304685513909980137214800541126001409806056,4305953665045810921,31879288692395890233067,37783165745836175871724,21990050276291109506801,28927161102461859155698,220754732801520181580613203663594206151883350430950827451127888050021705338611,27156814112127991041780,32911892086522309955318,31879504871771583696631,31878297830102413659898,34241048387993196056315,170985411294283217623336752707534491681080390935750598135286230665590940520188,36012007788691680153341,223463641323122148699038225540354754376138953673819067323805022106454700740350,161040381697284181687284324476599366512735559648573925104615131191929324326655,37783183533699854126848,199028807906445733702482862612679105685923613147805274434334807024666409062145,17710892081741086609154,41964343430781685105224168998738129432076080944114996706615485314608811779,3723869932510856096626624876292,3723874771755909417295556693765,454574852319145377717309190,178940503388830470720081671,3367343200458796814512662662920,295005646213127108222668553,3367319021942404521929170276106,309521317301383885305696011,253904972629681872006565644,1096909331431312239001996565412872464932724318138047656357246411791057614274711309,227304325025471571130568462,1363726870896875225221931681799990014152691406048603724454343209453372657228730127,1897296818102172127657787969538720414710015740894835985078256220603653066428927760,1363726868135866635599497549786851392729181746655036727411677536304708161636552465,1852792849543614917626484537937452379033069600325473655970457807609630501097328402,41964302971115629691410004492355868711941864428605532508153805299010129683,372367009952535209028407060,222465965307826231103475477,30506893262560674916357562076778262,30506893262559936812398633757200151,2371537792149192030407013617228498607957899771588578181525355227169850769912516376,2371537792149192030407013617228498607957899771588578181525355227169850769912516377,25962752021863252465041163682631450,2535603467923406563660082728731,289492702812322425415200728083286984743062372861455446397771101693922689306396,289494359231445655150509712424693931229175613425594014496099504024447382343453,3763488853161210035830299447070,23041728512206097356169020290256671,2535598632217677814875058523936,30506893262559937046594613693665057,3644646609242095470455102656290,1267801729533547841065360969507,3525783811222792113375952391972,15543174363871188324416590423078245616756079857607157851320300473783167900975523581733,249912469606897050685688579613483781926,23123214749892437849155330336509735,28558890586301144014957681218441000,28558890605644399886687116328980265,236621487644023482079281198804541820714,2069063680390487091932740121706187107225387,15497008931874649060930056977272620,1685182629001863806688849711553961039121877809582252765658018310410029,26043852017422370708912691553783598,10385831803402543199727897004527407,15542714817633432181331590361312240411260662869424816143557411377194950398846785703728,17525953113526168670173089348996913,249923746626636680276862799100389773106,80427462463834197409779274455895789363,658847813987012860915527542335177017151284,85080733846231645060448787113307688757,80427462394501091991190913708939300662,249922448552422044208484159472370601783,8519570758174625186912928211953067431216074552,166828499292906827820227497279347478329,3723869934872273547238477418298,8385886066379031834405316965822379625117536059,1685162882143633364313114586520057997210978323395258718721583037435710,1363712396775184779362186112268729166307429261537634622061964155814944380761034575,41964302971115629691410004492355868711943405901638930349389067489300860753,34536322565486464946003,111947927380,873017064443733,18664317323990500346945531636857097606512412301594790323874554144522129239,32765308862096431927129,379621450313938518376632154,2139414281346043652611454685021,286547592640418585009409887,1238086335987229891461845372769,2535582907033158461037272190819,10385792154261846984980472942710628,80427462354883383366159960084698910565,1181543464516921523384836721176510664724327,20771366446786321243175550312140649,615302306143272260712157404348997725376362,41964302971115629691410004492355868711943405901638930349389067489300860779,83086161735366037685794182992831172461,85080409327713050205361769213288435566,7771602015993960870414817761600302646086720112182502144035294411468627967288142876527,884148219986052566163649123633578052309702272333935184700063593029300285056392812865343606641,6132267613422418729684835611243946478689324870517785271030176572047059390610857414515,2535598632218290407786259173236,13915282272069293541051990786568644063917778499909084153159677192265944998,84413848238310518483601975983714881465,295005056259649692946288571,27666464563740470516304002161856444,63664235058546186205774460950128013257394136400749477216123978274320017996901264864202688,11154529808522818220241108462823726181370159946996055603076960837672521725,4745159612787263920268146093499244923486763459842726612381364954222591]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1703465251461221622855298090358726133643897634805075427946708474334405415378425445788209009132038135144178051405258736634521191334892136288271274124762700110962476962680296521768788866994438134996437064129775370829665158847883329084637765821340986561693702556157863738754357627844152859449095763815405773046664723468931590500565275381047848987717619299471522138331285485271385089708161078324414515384055907783233272444712692998357682265083595706566957734266386824920918713948568107394936001731706960637535154761939915911560205858019039729672968202605528685976213714141109174123742541219136539983263200960836970343826480420682225882701407077288306188253696353708887939660673528869831157808177338957091984993736936064160311373323100842367578721359792650186821215229414003133422576092020057670433328188315145788658731992954465056092879519396722201614716208565433618794334496304746888106296836420922400341071271014482501652582188474838139323856643318366703096509342084481936343154447365397136052811742150884912323988973370536755591741652829670559089061373524651166347380666106808586498008960606713467004201095352168984447380952039075811320538566438106161014345319636740215337205468939245954035973320752241874161677683460969945259461937581047860680787295557872445324764406751141263077303364126734370227259375399108432103511601066547113189285188840053707864288375655961789542615132116846826828579545785576177916292376300233034208176624072278475894141607768521651179217041006259758899035835114075333794945615217622399438288406250952297561272155640334036618051916596294954448883957383952203884267541845978011569486610030431336051729505410816755068284195645276792896424420370025369946394936425714660174281857246938015844847251931639684388828617378148321501305824183000722645902072330795507294391786646628106036217448704872101232432253082484945181093661743517061033350181154085889341196859527101210215061447558726574280690191480585909055312855719509969384490142150185148616244740180437114273292273473243941644498770289538507968201960894116785196933109312658809050995662332922537156876958608424891213559278759609082925079099109123768121763887708030986843592137185878233959791388840758349689751049320578463946276667825422353771795017368538546547540205232327310577391489635786255283920722827080088132710996184953281682768122589919430628551460220610939307974309151234693464215047848685862590515335648609841710525422607904747291056062886665840699357528406512929341653200755151867686198817120141254765396267510411464606851212933547182577756764282434588781534432004666092336067527828192094010373396232677152198618512548902716999620407154562275122158575021739642899872224632036921472356158985127810519416444731071893840730605975533520658804727059646791926456362545006337391537604680046828881251568894770226722033031907247191793950776611636773499554723175521073457101609840010983004852921801801349503000177843417660360304826091875415373821913206713131170360103281849192190478993681479615762064209138073394503282539803534589084015815180807375040364833256064161384944949908638543687716649748064396142514375086679602634567096340035806015727933365866544236625696720731409021602645703489450140648426126357210145350110492189883401996535844744613253625695979537150041998774709215084260630860712701660252930031226082)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2436544082131896858645331496965,2416686261895964027211686236241,2416681417779997295628741398615,1361636939516945583522968218160751776342812013584857952028357086564450,295010369642650810051088486,309521317301386068491063399,1808323262062347366125640288060241705942030070574799863365373978123446927929528424,295005647204031172940550251,84413442253358855046443572171821961327,20771604154251276929176833787711603,223678138060719571755389044,309517479477894426268160117,35130401237668093864627041675006070,2139407028233919880201621885047,294999743326995349807452281,1808343163385824977362842423305340888220267050415261716096575253271449522193715351,10142403245063246351720633024172272,1897251586154894438016346722151089643987611789842114417796788571857556527617560820,84416120086069619899548297712387510533,33832327020620519832999479015526664,38482008208450019021696350341043796616118806249225641727309754655886110977969996428060696146510044746074833441067,113090581436906985300583706654481794617858471648344392964121224676191221469607,1897238919296801006013600863226354280951344821610992352084804762390067408026096075,231611124564053170018226159720043224190449867387826070888977898118994922197462,1897247062142836786673980615495715642565472872546482544347810944560824659956879864,3050406367162404153156858171897,33945450215193973838330,4505229696197419605423880725295334720962875903]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 5053122481228539575586288397507099451007568585672613641310376089430814285545452867953156332916687037400868154541694392127245041832528503259782199395775894633128823580812809214248485267252014043372422393961208407947712073034206950791102513699680404616584801955560655314261726717153368278994829372781683503727235991357116363532113765524392924576751541322469282128011047405985511185245238281071376217186019761586984310597808898740024678520426860535385593883690116243097752399684136138792192582604038734775138889293561640893977670243171527531375371667309088795692484038689953490967309116158152700484440890494296066147533141515442467212736070407393722124872495805902245323044881144168365100160684637165229073383050877988978896125648413847827921774040188779550461433164403259861962745861335493026341007038974953465606718384483216252193875087757185008851730682122260819396167439147489262891953753204550809499321055171003679521103261755544930168229147011731056468142160323193587305897293263615163385385082219726845096773104242152910842438083091666129256623813495522249035850713156371200291197216714015076123865948881665927423289822438416132373179673257651220078961311807336186621182564542115097277689817728857858248733386821302465292435308658895215822095437443321815998018616307236494466638460253361256244351002663374036207812470070452170760471360109158073256262423134143714021017184106763693408604681708802297356488559531121526244077843760539642123016053742519660162396207630857112776516377593012564332542703204347092633355095389376506018111143703547493568015249448642611540061479100100792279867075573905321515987222265256837080939458698359906313524358112323381937479675392670100447315638468352637345433433608392111601491213069678902105942763121477468869160534292238346382116735515836723350180176601893530622559432348588712090766075015959907930770964542981307756365594221162831308684823868914933483783274932563705314757488421559011251365579215645129034670801306536555411923573905135536370289148990518408779452106698183841903704616399941917221143399868403718325492468492209724357796876520533252162446079462133270097293207337823809008034800708490561904954499572545410264973211458770769086728311571112333507724325831805457338540064669565297523925859334390532660770478682249228179132102051953114209510982926556042242903151366335785896272149971796175788744447959832069239123382724070963300713528795164348924614693781495003487230353945531845438474225444504862029050502994440093799975510250025424556570991904498389157132419294057846730300544451120339388059948392428929476408709165975569957511510758088479024446836834841236009914161038272231904724855969446116243045435764185557255819413762918392525300398206487346811036191545493795832569049855185929948961735984994118677104980143333364120564436715341446721589824850489540900246523429011639110827399681558975375429889923811056846805691653028715186169902690953622222311731929849872025)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [27278087715277187769631947654907405337426332979856070267641087889357558380,35274372417458049733236,108566238189792456027818030574641677675560425717527986141706397496280086631084,9813509478675635469787217878783928962962313966,696982702843496172789981111226475985130389,525619979146135,20771663611648759716404789316113304,12668108303944599452461950083371580066676495258,152372072667166674903189932434683358156762873746334,1361636939516945583524429809175288709861026650311631576550054507467693,288967807390610255246840751,3763491271455138766296455205843,14136138155166591582249905531878751413506920854418887833761664406797833176,696965421338355267908352356020572624933851,196317912679418855104416116728994210933119681987837847228246160039530280932320,1043085270137193518745188729697141939939640387297555068681515319680643743273500168848406631396,573426060531034551333065848326532631298080386486219765025256258911117194243513486356128934775203702133736,7771424136726820387526685103769246030082507478224860686176315824449916532481813795829,933855973847907592351704241128660577818157761945977490352806919602308958228993022,279830078457582651348819818328678355967]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 619774673966661466087743686373437800454483227911651709837941122106107392425291492579311878498257195929585241231246080071028131718104652671118504708349989021196177712283188333569888390511632184319073063107094272677684365756618915907250006172108046121760298255109053825616075514154122824575552095043326894108056402655784101597148336810735584267082740673531705284138427556200465711039593139930964805931077538244509278942257440042243908729367119915605035461808959535978033267771583475392822740236437725607542929448528481551312159370218154779330145705294288614583340891900364335856472773739070937136341896463653280517307857504105741851853055242620860564936669575144576922028350392165016098094656993243368697749314373980113262069588365664324708314584751650443847749413546231346638130429166386635737123987877921668479844560535936006153845417284433758206171538957901154851342064962431821134084474200241950978620283640728536713118438953740267317635813813268102888342609100916580179581188438575881330555499112330641833422394169177390234415046538843284567323811595243370000406000693166121533082677582567495656311409897539955107448975905799075212920133931836368152842190828186198988933988829797068718511564243722526176807690100395471668054894306693078458033580652901473638565294579725495439169346630694469555800171325122399492368154321070216060842141407563869886896617406160782834528044117802099147277034051030339860417046823766914482978477207336530893242863486777456379684073830821392965283426852846254743700834678335389732254334559125512235812749298529540316717047857280697354598239989475955642532065778076414368933731859156412757766720864786635240294685463066931431049090808583525834034323813222491970341624921172615415888260921369378315471454112240763089427824811684415277040018903784359302434953052766959863186824993650479679858076934100096866107898021368450842276308188816090094294763798401291502774284259551791603361210290899011163624586332373790122796815938092287148661976539985687691199488239186390006440962901552319807830977924483255521700562724891589732998950573551328274455511012756759737291162090847719832882082617156627457352830924197004016606644563528247667938706825010802551874663616496302016057488576867120180462383725258439780396729688861929132815324850231246517486863372490751093174081288872950565992782301363787767423384311946168325217070689512875978515162477720937434362308478192389707180681985034822184771344518122550555947535199452083525827056956991952205399446959218216259924595809957040619705878981470210788690193880944932487502715890190257503139213616535118010999270040912199152515333397654341798586487435720305412042224210227296124544748145041506396301880623517838350244729018286865610972865542693783038496596899108325491284116890388665146359721450095739455424649620388222819490957637668448063398415299035256307147921505294784045108130346567088729248724)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [28640030157249989430477396732695554,4129916686052077215054167692293,1043026084543274242530028201190184038589250979731631801608881947365335622961797807378486416454,302259497341694917129950304,23123214749892438353622262155465829,2753332193642307786440767526022,309521022099574049157305481,14136138155166591582249902974161563324239535335065148599313970580481529127,2535569610030743232707168851240,1808325975939560185483972705884278848632761969928096831465995085486737079639627050,127322398698703105625525720244331407718960204693956316277585040755703476688363973517661500,116707869464291251018537853484712257876867552734620294714936192109393442133354,11154529808522818220220155643618931570719823809149197427983352634395481460,11154529808522818220220155643975765271967796719475430576320602051656701435,7577424291704621573079508088752498069878214536199655708159]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 974337849917639676039792472132790857361978645620584302584451112654069829169355688191366323648347151699625036213287898319095829136278634797339992100405096865398560737715447145705080624282881567912182356812345791068434538594734537487608560017424101646694748015769969828248069396574199493829914919182080978792335431376592616957774817217631647287513194791760754088396405944689105855034150920416605404145572264136202688418629924712608292699204654422541727148375676527589758202437450813166672701099120562275871953671342935707103944612646858528935630415751881520416232066580207690664729409032208139251968708220847275381329975678730727488544075074269044897856052217450409658177615016219397997999943756203867532459373405643621619932139018895473373602534863923225623125008728343998095970662857591491423049981403682864966413589952663504724671491619474198362393080949776119762140615597125553318564398155988921645942417535674086414046607134496616183747661987135892626508720391525189949806434259643166166127858765622029953688237243924350099451927821323110006485932780864246452591166460454922236094935369814500540477786617360454317091975867952598955778257156994472375595129715430142615259600369252069612034507265411045473652751441106985775224985163170474164475308568620077556567366099536154267076730960713776738767375508937342515805988109562196118029615443515453075000688353170066810629274385812680810383409734255696673666744377054881680581951300423928803948139922882441806908128458094625982646396194013999124347789540926491774794325425530888805056011757938648390002491803730800882305231441370782160002679036640145912867517639500133731617655122206052260196575816111327615025038997955582672335209592143165467738461700931338472973630242312749793765976656032205106757078166960887807212598636434144069071510529139752337147951023007892387625034531056835201762705425719260527582588832544134905165392160422645100712726574275191426498861721256929107726920457056607127271230288374418915688536787886424060754714662856138344062811710730861531749670811892591684921882818930661885545857282446434294192769573775498757832641237756434959317291312427411637754795508335024304890183853720892841045143684341540358029749943349661685841652413891900474413237716019648759768128607369858910566964170213078027594168781802301316073380617074641939195234236706519532734392625672732716906911500734764483819234047225069729685256384035726957808874405989475335681110213630775936978783395536669351795207140539405549211665882838374976740427599471506583834696939781741632130145263550880606630141510976977847126420700705967764592834614682390492148828944980324055979216880317222127392871367064412969410577886900664715678117488827254600120947663654662853026361437707221334897886735251954317877013502830017415769943539168690479363190479866182986246826475847836176949449036789490456196838351436085612951276624)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [164170043321144034932062507691821127190,426769706041897716916344421,85080733895791564791943529023392470630,4129919104789538490809800611493,231611125426812606404567217143080294707686982986931370345706018017677693572793,166215446718377146426143581318450819965408201003902935288097429239,227305209928726561501763321,6277850111192816587476113615406644949098430960112747173695,2198811229291168968606778939243,28271238199336292906697073126473216310571122336336139205473480010935457706,295005056475738919154767820,227305210361142496621647840,166464933402578600858290245185493977935998575207514688970624984878405755492345,170815939861624886801785171514247370746,1007320886820111350874842474993263086295039]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 616045435322566893527034857386773879438701317802827885554021687827538574540264519824447974286664696405042975975379620951870103696126499364329320222171621221797492534363162837729660737955067089068582282447090374463511608432161392756341485677689635953707176440520651701945588508519701395462172259245898483756685993256240570310547041645783482964068147559927767294531519057505716436452954947668535570906674864947598136851904840153837699972071802915722960133068895318112147480873410462793127677302948480565967364016699553411246979199251605265490157024614466145266200853984389399223246044343043087588692968276377968027691469665923553071500725971793981837397269003746687315867721527667673182067777698359904571733948604582486199277838750044610631529354879859751631446118933580073973490707544122827631955456929810484948463144863694422169554565298891716419118780099731630116259121938580337383027692271621980566421391166209340787615512069215166895375248575073121025229540513267799182738605406562738228206567973238790535152597028191846734147843481979922315695481788025551780919756669094292585778331046840365345785861041086947120132416970263347287945393010934791022021801164703146514543473968019728208205842323898697369043874381753335186541159248251983641293310026813621271216489843709915646575488969228907883313423602948236482689713668530753040601425886395140805166814688210496185033525247122408397867068788227187631792485458829771870376953337138985826967129913482751481613781543810280845809422477523336725323735534699522685074149749784601243904634874755370105208411429265362892660045074625248361546791313629401933764383506236786253139735053021266562872010111401965577670142018861528657711842271332944970483516267258078293716114450480077752854587958279289133943479671604147882137750289968046403141616104525608703762449440926548720958186181290617951619742519719394763750046273581240567688166412146690921286433091128991443849921692677986644579882539914554410213155207194194041597165525578016281107392137906662707552690518867953671228203526653469078717262563583487163248956361855153359319628989348472472449557532131888758680629765388714964062988627080464937828382108357730604395340302834214033024312775307966979229242898601135639701736121617268352874416344045697469671379846173286547676206884690492604170160233149313457227342906426911167134013381369815846626367786592270305275153185697902995400150247063821869361660805728454284360701203539556926582461855034633949601710717693881690648090889626107315727686976431464674861054145885610615454013331488352768141838277785513224751593785556290748201246603479818227633772106275585996533017367568035108675912553877805007714971209168316250221374612716960823569197590760527097563969130912632373792753274924788711265112462599208583329077102707278421355095639090353924057665272564340318441582721426828200713454976860464875775685040068370121)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [36012007784290412419245,166215446718377146426143581330414277664799827089747711814612965749,113091575288380923141769097257864371549433864044902907684190546970639354452389,261158969836807070031829416,166464933402578600858290245185494156352858503789940346498309480152536348514797,2436534405707068896059181259247,3179184777706134166669339154928,948671028890403899636484100671529967448038868066349259719428480937139202565495282,295012731402225464567683572,12667324224241945682103595378206967505166162421,222464193988045187344390646,948660172940285691836753650791912832116057787641247521797569957494509873846704636,15744827061639171675635524499796399400222349823]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 2007042285483852715402141275390186955255193782214469601483301473441486165427814745823246129619407359542882106524164592594543638137973908001468848953517497618051780975964678295655049274590350018882786708552650947754450103264045463579237912980478273539448473823868103335350372270976624614124396042297771204688655267784902956091110690399222697874262367939450634170964348929750502889295638645465507889648916151343534281118944037075242593200832710866516345601252330692855234540005939697564406208023137625389255774221675292629612657788938106004705972851653937409310893265803227725495965132782064328081661839266316012890923343346152550309038930197941105305894454525105946598497757516813797564104980001908615408379549894256152993784418737971254037739431681744882610031254490334179987464972141481490596047168086074209572050865871871029946781793254184957524665877616185752344404067233297247189787179340591826441473464090310213012307686446512165714111128605534848970788165237402695280953158849273376991590959938352219143276329187218874991159738365672469479528437366349240190107845941614860512754438367671778412156211604917354287752695090071505750833906943077824073680418629675336439137261429150886660114803329652863475725365949639997063578508510578458528904344504459501591466971586876740283488482638279242526637173049445836472023727982518692768417870971641836672564385337191739999935516956981250844887669333529808200606661549927786157216700585042474892201191101654789454341615266917352923153609165093044497746123304707736174900414348894162025479925957353370984916262300088992937804257512925832534719823608658360753568411668175444737676487849569890968639212608484687720584001750521959509437334296497238166670466945904397510675839544278746584453812767988891199062658320279019023141598572998533928462782446225164644446896323261611140648118066745777056961484599954621775367683335061210924021256968692921290810107852382606171045146379808621604668536500216937314975001554297319625570376442089934175649768380375923263194290381563260841676493755352326163010529344591308612781715306781287833726141737902930655492474299480800089943803559931344851103770492086943258353336232249657288671183712041570825572312296622040637541568121758387859954560166320225690957733593426408228376984526117610081140477417582499899795399022918014484800346027474724066650768957571424479336650257891297356388466629487165808528988486637270213007065224665504154595737331683530171202007970025198459703441874462161870036664793423310156118208073921198887682550690298653993188264980429454486132405670752796350633358096988902283166061816734001443888943908748225325048781798578694134813730572440438530336236097286229065921409172364324670176738336108563775150257501993992056211856462987581535156018918047127232390213309342866260797262719702508355818255461207239554645812459233951050555330280)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2198845085706867772596064836110,253896265442083553451727375,295010368489570968790260240,363681819483016976195998354749394298458764087304556383017228065304,27156273680172707109424,46050177268081698867385544469206128499927137455639865547271699655097997883,696962762476675882247957647502127163005552,20320102881890936735791444226761805356213172373889022871130120991296084654,2480514219719266250279863896374500602798173806972092491931253228067588,2198811232538048215144958810897,1039987991772624147320492457863234379078555,7771616840095260338387430308926328719280048171051554611628442181714168105354200767393,319346676223722640128473811329777231273516443380376676347225518649732998781861,115805452379880521472009042221563211577836805152014781974845589403771695422379,230931693194456982004685740,13363142564326048438057210317586558255624583794925857809532577665415011264,13363142564326048438057210317586629034356903350126258191450923473202994130,20164386052951814584863843632739022730603261717360277214500978012641301434537539345897020769394616648102020734658222785453055]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 87766679003863667746942836679331458778185153495999288587747479942589597010978743899100791931489348386107694187060605603009398806630849640447882755117154206126196060802374115079717882671206763718437549192470579355790087193342838971388547422217093413787484996561934454954622752224480229448659734424355924142659227354581104713821063604932295501699796490585672400264060077694595241759304467224801841129334439452459656917020243109119934740236907633557286661943633338683648345156485226881917707716935424442170493191499233743608382393043163427421937359320691319035617617154685599378361447416447760730422854929526329920134737903736095441716506435052306852735807130306441770797118422775293559563727370443314880409034188737816786090291166784948947403543291748282296535712837504116576260991313559864105524982946548796246293030258834327640665741422405339258669273588223568714777674877271845870938892853063280187020009779105867112006910830135297690701192115896888121607963289136967704590911725115792352869387213297885852552295600120449396056761538024380943614249967802847848881506129761164035518322703170406801009528012082106038596130718939569573109926900474782656805963089732520834874685522231929280253826684661107934522106838210353233049144795997842521433873991704367708377480419517189334836694927280057654258855733020291248328325742623587722232863552812808053706778350965861185276845101579598100989746965933646175343100347607671359431749132951556108006496084375411303531914241496078180676637168741782574517884559046423343720635892366556661702583080018633558257641044337833592103484569901529647465515010722887742729485111528314492242383420515308813146215713834892526778492365370811015506280082339100589509407918778372681688618523486905905371793218745603638542698683861386605385542187771419570778946535853637210152130297595159209983320029558096965342249629903261690143398928871176397084748858011806743708820152792311185712720275752283538358701656431827892711971010216065067061381042917229227660790251236634699291876743581214037839701939576628431581020063269874420290672356302006245028144881692488995131443525678030085770979139041062180963728212321128179234744066581964264229241189475557098464190100543460610664890315222430890677875593205990340283654315027178335303874296379244717972726603780425063917492913309026240381838991360572280526313139055384199272325426370516620819480514100158367806842170719919134690890023147587340828799887146907794600254728708668114579646952330133610482387154165847038986112640942951316520637919708346299167584439411020570298489909444701333755207247957222220158229655491228921305657854513191780294881615601688274052397829549408868093202395940062454750796503411711046035184402248050796234260412760272113305656516642264755693071047028403800746789827086091545270361338864964967692626792685791993010832525291735576415257962080250129794646567370080915092073774094743642343367413285894460586405138405)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [14813784163718160559185912627503719886753127416934284541790723799005919100847679233078,199126341407389170498508368694580823556520098359823669721085140103,6277832150430876233182316403744021508095803793814592314523,383169562317026986359300841425904985170480688686849227,1393962748367885430362649093452349230243040,170158709265010602108694607722730970340,166215446718377146426143581328420435671122453280392001224192449887,3367308141019678125708656172384,15165835319660319678611587906978074874130226607,231611124254007200725113698829788080617193225510387896413711426750180308966904,15603867945372887558419814988084902041238558537291905273375816002500770496040241618431]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 99964279319756883183421771259871709345190657667253705525924756999311699964334242107811975222896328112098124008516966463984600918891336786857805600521928780550305604403404600657978522589103346397807008462367817728975702735039539313447078418581566250039946286188780823821106427864800196553849986152638196509168348655786839703042994878416985787340834999845198179271104531578494635746022330204920235796070085459248632791751723097004276548707628804592108650334508334286003946685167359000868786752199523773809203439045015931255423919602782961311480528048621647321095832013237758048381533511605527987550983362579839258756108145651234888408474476390425645064640873670080374241775272606528688475628997854727420732041096963632981575140212990084588227889989010031496023401016513439974749444575145790603142188549524444278946498914486869644379980526697025454807672128179194192014141132093749447785211799395774203843870031649294583912884961937652175725428471941096545067873072045587767580616662052576606200794130955326275130747589954828299227879138846058378993589211052546565139304356679152977991530615934596635492608898811460291146356848101982204183227820500092361291476293291632675072041279211323603603916795949012826232651019326498616719097587657243824631503902021617761883559999565163205813988009911014744701038348020256137773408842394756949301883553633653542145461173640957911840312984998241110356785419529206186758012417223782355278433262833633285357302908631963223651215048685064310564376545089514448409780104353044494810462653739709766328255636698623644256398705184145065488011370260456094694029437440230443147696046749774361807449303941807755444197218927051221202535610970952320520455167842030057005393025521089649031952672619063337670583286930002943866543019356877317050108955021920656590553935008009880418070554210231516690616645533463160557055958119643561554658221482109852268848516098831262248690741311013142221304498065440083882016811904894956822265451767345199384855024770754701448982571310048720932864208660033392390251807831463367460169880980942594637196846605993130441830100947685637422975592823028080395161020456241084104108507901676920865244182347173426421861019267342547059369509183690072388576901422310523843555973584313926039973673177452913439563062806638677647048320214797105771428165073301511510230990517540991481123815702676676074653792839401886570524177119712643264789618017149320509458420074453710503825207120300279065451014333565835336437456874010007023644520791624800753708292292278058846795832099479244772115631635409746395482275974804127129410079379633952440035034200258182615633389912815448931952348514220373482089521665449789679218782165336281968384307089280320948956447929727572611275851829167500516924874985126390264781822930518391229597992004653307147814096646680)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1361636939516945583525525935403286887049679415145684904239784337235544,231604498577514281783877761464160473089630764485899660786872695352594689842792,220739824638442520344402428289580385832325035465892421789013638214667852734160,14136461700856076500473068855654902087660534525847931758973769818942103253,46050177268081698867385544469206128499927137455639865547271699655097999062,80753541307683156268069753742487078745753686793947,1808376632438435324821000852067069735042589931783324722346197739441220201450987349,121354580399721785452267329000546984099470913424876180372092090686791703896887162795351951,1525301725203140587904637493139,661533010392540417477579946904179229968588654043258773,14929319348884749020521912286863262,91516825690346669480158927470854770575933217684835013682128996063962659368151081245892526,121359983447578288261245823753975337011430012618897294135135572290056290224430389781487550,300472917660387304650471775995068763486816622398530001293498084222717896886258301583827660704556787271536638009958399]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 26221123029633233521383393412815369637121720255408277756112781794151581639712908733025139645125027767214479641983144324824670350450144608183172681929316351620443223909705108149480510207258710398476847295941076951217928768375205320964267940784336498837974581106506723485180894056733830065887388205049032879053070618110109266973645388013927292563901498827753093228188663163600394572461714580188884801297763442009339795394789666994350301581093151585233157413050268245860253034199583042709745358764094129462092073373741271086443671638101967898907091602874471772804949026346359695962943184874518682184717096414870627596482807353328092802241842042458386490526324116731355041944591614316367472865754472194267375932571137002771679866331336711961260863519304119986329042687775992624427693948771462829509248256058708636665122524863354161640465034968774629518776607725666879443442091360378094688511453741165745863707189079478406942851922962010330300089766959167105087122005537354156655241621202420580141065925106303864225438828207546310835812455955183999484805954084335967235200349629471374133105547379574946441488166409836590152201035422706934257051846504909612231733359127365569412894554791438423658196248647170005652620670990974934516372003648483961568028634129179708995906838975437270162299961602597823939571961912232795314797052831304941276432488912705491027222254226056447498321209950097720566367742539723782970607344157785298378943583994920171772993866065371371802890499960931343245071666601551842018901040689970983006112358591593172602903444094237100593143600096914532892081877130207546719975325456443572261396035768694528230205439955431144571334554463011554181169974690922391136653339990569648981325846533902976828858761406671089239677808588341410530737472791945460683928678664667068936214047399822893682920802831803617309195597954457028369534864722473032306177157550595102102879669571405268694158208305195030779369688616984263645347912244121010096236867715553230321918148326785846036328285074140944701532903342167966836277239558107070366421354878623913969996210374762695142330801434494924309604641186851424388004034861761871445176240596183072134143779906895991943350625356940028489094813156398121795527703635480977574861814246777334944210623296544530895519138583424102634965195395411123642568947431614227089850781109880694862150574837400604866936228850683828256756094825740908664346964383609279369901416318287676123730624546870658338496798469352396369130964187182359214119709709305766876120319223653446300764979349357141171734444330799398576026735966966363533189661167269230678352912911058688603461362953342137233915011507605527831698443653417467545466081542891016732580101429767772746423254495921501739556249223606146397846961470672343171905761785977775594291772890593346971978732513914515003645018736084118342837118461260904960)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1600823837707364977732005000528848600061657489025683394323847067024670561027645470,5709518951538156823169855441849980536287191090,2535598631334360073257547161703,948671028890403899636484100671529967448027976372151798118765907142087265422041194,1361636939516945583524429809175288709861026651521000118022452711416043,948681884398769898029805060466341040036322927524386879905745015728747347596959987,113090691864848533949604305609114000139181928051592373238961275424182825541879,13804854330520644520453034692772315103182718719540918139151111990565560573,3367308141019678125708656042246,5709606065818417434160989838867053028926087473,2416724943979443842336330506557,85077488393303639970873769544018354497,1808325068773696832452726293100834700964829664385659128192286265599810258033861084,170161468306621801532326334147916161501,127329562327300275060204584426762521240990100623910950788132098748525304632452610449891839]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 57770346894654674334903083434885397797694133761128864620280976949582086623208858483849271843324138753747978678151812765949728453448319692405787012219961848317741224476322426162523859332809752682014282152289481870040988357120147246584588910723286411445175294304668194184057070816293616404945835333136645467446712288675672406777255521561159634218081766554120619443135348700204797114107954183529970868986579428761182351997070914110370873261881922767083754174676998783466447511505313226088404138275877638962166854895219207610791101705619109816563438967461018994723804052273757686568120958271911331567794451524884231693822846538391649231930779240437615947165305612035303480246010354973495981615154678975476336986036968726042397967116492309208072718399882852251329146536218849528973249238689590404689562198609157853519962839113092066870248215329655934140486016568948618495893251545746109886163572555005242757391580661464979917354837501076124416661299575258932308607444076482914120885066809242996114600499962429010814452183703397422873899487114507229867760354491322268007773206114830274296370099952713345195277245930379124886188871481420366983769080800668073580755944088914874949425128545417297599172453884750587274787792364652812272497176888368318008608235182550796971663224711315856416442582903187949551376088779708106991979663700419105966858949837624813113920609359657780882539633584559073462790205342300743480942234199253855370970363880132912940572293225929503185017158341280647506417686130300854031233328500678165162344829225810974787835249810706164357384666671867492079349933179419200997302452511952599702539664384246972609540815815486272545961019565788149606838309392272892466740615019538736675235400148627395151123074594243297410078151031414795825764951241521018089781085743720325554049173739458710931848393207587069786261994567205994424491597163031980567905783311983299302632287053365012921415426683063447652999573022838717833928005104865659090817000715333297602924089763482795003345931089378427399923229388246308586064872735924768789353820219039740595981666816170488096086382384604090173811540635707598904558646832805287567695598419324887176724190993259123705596762533137848240307273879166210881892838192542177891399244662273804164892666663279102100486416691329368196463943161760780293475309651937717395263864772156513746867715618156371082697525704188917680953544954725393756119239880374696384224078093762757487972509952947118685252626028632287849926227730884468990671686355108378026362684717207685922386371280319288369131165622892364829222706969072128310586443849028754802461672713605608679468712919894227821849487965077948452731373103378131795350230713974770995533851599109810924065565986606073735284589258345672872949424443024060821138657696491150917810794456573940978592967718321910825976653273877911424903718354771863216847070061771500388089)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [3050424501787622185336264352301,2178967915869959563756218245683,3050435389646270299072333767224,1361636939516945583522968218160749117156633889772097623453107918889621,1881862310573575060661037982413,1685162882143633364313114586520045367922286935819158224476661941953322,279811905220483191107787495941193786159,115803243767124718241791205164331928241817067552302261127752884888834731565874,1141355397761178214550743446264229308423581405506994473933646023076136611204981597,1141361732239243194534761870040570551125489867949645021002329094117107810204541824,15745594767906829553062685224250269017535079304,965618717806984655306672893098526786678597086923187257370253524245582497555812040862888780690,1630491942071490300388897870221918544003265082314701172061475002050659538979414963,1110787995878109743920830162261934053548993,115803243767124718241791205164331928241817067552302261127752884888834731566032,696965421338355267908647594013148694209491,9350079774666147379047811890630618243795967323782165871633477502621063605652176397299,933855973847907592351704241128660578174980570170119176245846042124142763097351165,5713526544083339774477242900043038884253346116244354819071]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 102705655087959757420999726508831299751204053904259367110998262476662084716743459868167481656747106651618996405097110507650993299414562054215628310069386408514044156863789903944941838012454766567771762487702426295819065951378221532740115854161898585733879148906180013092233602878797768730427967818111771764610813925295600181137174490138909138806035489041214434353090147496341774653584783160075190040310267965784494552909216217790159234485164676060484428049162779222466732370169390645174866233004192139697343032928592955783634413806370435810445221942394234363869568247495103446250645678341670524247442489726567884002461154261142265326339155269306588146915035750103285474335140049690202424667311161013266820668000324022911147020901396853142158040417531911957440172531435247826104058293007010494423592999857558091742180644215612711074099497856565774591935171798845059140728156640582709443935617957696551284607922499104270393772175560304980798171326325816585982101788779861578774544997180183398944590706533720014378753934688775699914862808657584805864922561377642235425835322922949716870852836794040188679570624310953878150857504514141935262594736664986857309269631053017757312447421151633705800088125473432032280685828397795040805498988429513621234316668955149322279397012495552974453880083660465989733600863002555481081185633224293978981946978083835167683696465676306011263268548074826436196472275159015559986147726830470414567346826106158674065861550128778159288483465593791559142237175653588984210178210340895661357616168709660579389554155790115031859479608118164581709201267672866362808455239507242508354928805941510692948804760810861114662358658108137066262350695545094181116808724495729319270676023287827265776445212104122003991973319372271672583015375776730275880435483233432449456735087850955631012918336062569719967568597777576962962058674213127982297491643668687902859415202998541991304912902750070134773016129272072739996933667201407658348295985671508911732826123181402407952020755268853994756817085880343870194138113383970435970622352226728832201813445800973633488650206960799226887506616527595046075175649552578165761024875793248028011576975020321709123529045987139906550017009422639818610057989457819343214610716226640038124845371497809638778852863756543114448629367609776070578766503141856721180579261464005750828270841939487685071288427549285099514032473432338406445313865209896174386549536360182978622690639724226579495839720217588280237221898698602668145396569618550434622521279537718022164626576702372065967028281034550486721290284375690500779683623954503084107383735842648682554405557526722999391722066625967877918498378408908573596419525036361456757932296726630395311626540830997506516367556680355524447462111253350110116613464681846414505159043914387132419953077706622466106920706469601448751963558713165365158925782097324)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [166215446718377146426143581318450819965409410372444407686301377992,295005056259504555800028617,14136461681109218270030693120529868171987793461938352381262286655227848141,14136138155166591582249902974161596000651761492604397455544004664558249422,222464194294377922935285199,948677361270284065365921327209772629666537170229246082803427288261336100405143019,115803243767124718241791205164331660594756413543923576657535803402406001272304,13217857995825008258182637291823108946204427588814610680862508321505133529533546770486951908894207]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 68744405711326150751998076399948439456959370037650686449053560773877593776144504224743414187866252479871455604235375793477183201678387259058881601674927364618932405023950821690790716177750579217244074320802685327643960649469830982291643673554125663663804851369666717860466370359116986220438956022509010550930678574510351205800305260286150717895468496510128854919467306263083804423835570425120084055285130446203922788636488582709035326498690191944611242251503340163723958395702870199986646758739795742419149254477269916839384725870608393713146766338429029694555643255543893573731353972708632881517898572930311013095304901953406348879077648618828653034658098925981707772780418782483993444176205350450491967732857083218114446551244093726022137998604705492867481198327997276784005023987134865906339149961017005381858917673328875386771933084347356850370558560326289758534840140801432567602115910652108452109302470350786200463706316016664653495558635623988154852126060647103584248818198039111049975977172680753689443942446571024259731573106936799151027925635743847057808317962516503948897606238172125826881254137322874600607289061176461951884790399331610048298254018166339300668183860977356016104642928397714879590212561260318871267787586798785876044239157184969595624310866944669254904498542307347316151576337865554772040058972618632366809281830762830339156784221552438291756020958068948555995883243757478679541677328630373389746599324736051404261577407939310913943946630624110798849805146181015493511934727733299181265380311743264244605303841643045144891708108893794948886880358227369648303610234207020864507587901801085841433393193862692495242360934624242895372886828706041298686936085038201161023586983877103136838417941971775310026136725516823139014572561135149630171111437640602476153619768548327982427389004376600970141669360428693718870848243915408064054924559251158561588684369912818918468603270236502498217761578232511596328861366894703969363086958295026851800928099320075534438008453568649157132709828054986248630306922903603474680647676685960042746557110630534509738471823891595125667366243788059318141212868527755645961464916538538148543903157204277750264235895573501766631050351854997716571241619789289077912524788531948632691007175390877843706622995448604355731482047746048634590287951513104522443229436503127378471055580586821804738058023198692652790097034150859984842805098471613607360105264976931739140888809379331654992006362676286123637666961378213141965482284694843086301875172003922921046470903202743295531371410497565042190631056736071002605386517157282933526050468859643256717061662366139629464899644033195753930844340615103210686854588102791231374292098295502381811369934265692941080389402843813975306209666809891984647573914745351112714024293905377716440157250091923926358078653476538140539744)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [3496064786028084070518679201472,213351479155282403686107757792408135390,696982703249649478249851419846925911844603,2159119771468162565584593774360,166215446718377146426143581318450819965406991930509368069246314346,7771616840095260338387430308926328719280048171047566116295174805977274031035094558572,941249479229097455329645181326109275940650921425519005455505727780626734203955083,231604940626324243565160177425570779085926875038949561847762081430638136813530,14136394281242550393431206453215168985200210740410730162536045905497450460,115805894091646716068091438045207646488808950545859760416253279088796198135780,696978713618332928943856050526468694501349,115803243767124718241791220130840025175524158724980245228605044905944079820777,115806114947529813366132635957395239353623428981346869868623044289571359713261,411425155550775179553198145495851032483096984811981787273857230834,5709649632595775277173896615959456927984936949,948671028890403899636484100686496475544961690109464455027446123821139676172019711]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 93443304592838606766864335263792844901794178571261478515497825524665451670799356483488531567962949123992973218734697047953822098383823922257500107773745728803013112708325489454460101268487546094571565894700557615459709436360929145353125337637674966037621597229505150619615641266856865060346658753435261380645655744558162245432467165685353285797843544960336755040217314487444030816324373708680015688485043500991162870797164962868787600651288603604672776389383436541773528611879550235892042486030837226005405225941049681860038174036995314444836258059516052516383837392139253504729533155376897890124248144273325455079220980188786418724787897171076226305161491524623952280778299374808747162633498722824390935633079444136095654969235304870310209991897509942773203806864584338284027671412049927916434226501356792811968685172644459788965648375554401385014481900180637344231361156660689199618751953770598257362457119742975243852755307898225649897616255401651083459106745087254518218006423534037769062555919682388048938347289034082084858958654059875037282289417826712703192137674748914640735177014903233821269996048197545224166617294955460868897111390917464275067252987019966537395227294570885162314987607036879698225917842847439485690209277335135260767367942712099731492654219462064739864117267607264732316161252387644145698134672499217536741973667479684328024740204270298284552471903098162617696353002894282995190857436719648478140656544191417800618198093611642351936930022959441681477216646017032881630232918599755224989864136004345261363235148313748006957898800421266266932840650538545464570690180193423185751907385714153213866671215401395573011853804037114208762530643922893712214682211616642712798173458422361729084521174649553011291785779403054206160058718446342022039607917465519077124872203865700474768262205654747832274803155184369045044048783142217684190243105020306560043617502908064357762668445794248565746051960135696601496176156972729269263999135494842763911141047056576817017653220722525586699186028203832235338037574019077007642319111953266926528072948105675799870395561170300251178153630544248865371232013615291627855752030561026009991589643163150412861086167183985730201295102880045602091986809420599889144420553284752427476941936959606038361436855997886124283475211149983159118949757524115726606581174851547406126293826893293785528860226143652966046803184842007340422291011846186403732586801146184340843364398870804631306338524725651341151755556619894732283434682136531662607515257212477805401348618589679948996539167084907479483733118138450680617018149680452984544221533763580570552540898382232608285960449709853878109976283129365613984971450312450627150615029212720902420355746276014449112034806276915010432923473455740021784247518184939571137693121624414259671203295185574634166997302516251318445449216985352227778022648963959912094467597971789280385684704320077643092)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [4288379048182891887777912219694,210644873308637612793593152972482277091399249271684776174848993655,57695627691148672908754028912254177807137885744996406243828392744473119207368449782344073,205708359636673994667128245424810225576451041674784036584803166666,38483109219955240915580104457048904618906303018575405889824637918515698939325769515309525281586151233024547777023]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1064207011043572181595911649413545835750482328275730609999615589457378959539282821774939472913078135092373338703244615301501086731912555077385119181380498794750622872115781945493508694009074450553466557592630282102175699322373154975786786765131406309488155821517917852679756101770209277056663775900496226038010092680118251732175848831414735101012466540140462788060057282230994341670901461325541089407426914907839054219392168826942262206479301880647759076718647892404245781965672033768939720549752513604327459901710578804746499193697197151699965248092223184867016259815702677743599621931851757847749726200820113589725359692326337232027569775717656243878661677229241523934281232287259899645991656834872788164362368161269407486090948261832691754855169003414930716816122417280274964461920204410858869311369924322990414865171664851700763882085327415089280179628005547073543064952334906313313654403744493843079024579932585358484176626622307061224216883391729974982859776836017199867478199060908010925421492390333093155334928995240904547974003661212158860820980708601798765012574009624185266765835643813954368816464079281320365792416860575886012676532085614321436838356633627591019641753678315517556307017673530375450168686067686250081206549812964816381518701814464812508363000341034516016357470767250352347306407417127656169214570665882513227352873559819809383719702987290507776193748587050712533144370941552824890528722913745799198704856603500007386147055183560771738853176584020270559898342246065133995884239247143330158950794374069090263476955640970404949398162134727490418756628182274153472527273098509071360214512419813169839285815802701523293860804547474421325292446337914235787222559545316569957378622028972471500892328937070570384931585898920586628875434660400499962185357253851849570713655319636225213962364682641646822398313239140308719854379160384908454209038297610473058750228365401156641401212656958862840838043576886002723603896400310874335686908286032233788316401183692855180356974530237702290369533650677949549548654054643908516450780353818886807924731425505683085558274291464436285213331849074296843658321603188945146549174126852425350538049880692500979198901555270445960503614372399621792257381350729130640177673213098999392726553953010297916193804755573131255998314812902822618242464762428346303661720334883921673219092135681583875216343802343251884057404167314244770253940820404979113071645247707735104552115955082865226025784466201488640628861916821283093944522608369999175142695634720177531065195822157209600794194218573310473570550006807665269806609467180169725634695627404772357799527556104893532877839852383329195654894108975286479129760241855022498451639432855712322075068593402477449524101657772185921124439601978648103748156957375894882004533550292454406143648833493)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [20289971523239397757097605141412453609058470586553666227038933,20289971523239397757097605141412453609058027864695897197800150,20289971523239397757097605142872836629003884944630885562608343,24307414722581685851868697350412698188051769621153829642988248,20289971523239397757097605142629447713760064899543518547176153,25110883744711180989639678396583279489312871118045226060639108,49214954408596035122769109781700718527145916024787118590159750,166215446718377146426455802661534611786303953677164347064844446674,185962304948819522161268615234122587473655596028040501764898843611,1419773426197176911846304112425742706944726667437150796959458447557956872427998836438569107978396769983965168820215130530190723279862,521544376124920094410694559464796973011647413265988636956565796627186930318330386751716223996,1897360154933250295190047288947880823245647263163078674960748707928520595868511231]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 29424626364969550371988454555721617113465614177407270430568259304837111939454687530746111619878436185181963057595639604096011673765192300489805259081365675929416815524530777825955785061806488890225081296798270393728603646403175740279296268346673757532296843444444522304692425900447405443111424973412962007986589382099101714079590409170438341847977595594628665367376942100709676468608729619733698427273784243107893778986218357427306816401597116621217777726960026601261541932049243938710960378051428112628941190726473294464713557005883465708892303962459252471966466948355245869593423940446101646117857898846430183772310067335681868882778584809426735914089854141719498948970056990040080172135130577476504709854253644852589114077296182468923078969637618491254065272541175619664098894914115990953614005656736228069828417126094171165736634939312782982727081742641219575889441797549541227954872056715429705727189927738559338551584998754554883877600917760510081696767375006127318715310474346289686507970408794371694189681010162273172639170122173211284009530754356324082717278185835746741765876870352895489067306743884846759257578149104569191055885118966019022899982922674833303896455399860201319913410858519216950929350083255353783517875174736678389107343465572870480116656481972676899452312788095759904976712079731242149569352432031040195001398084657634957610068496814968153029507480312081719142331569176433557022256387747279198437186026773362392723773016204584655479497490669754538208197158079344185518538671996783763828518844594912185572429476090110280785446129551980686643115751178901548813349363376175210021605608904461947596252379453498784012833269893491113769838856610430986098067118929434277208699735302265864604754527445242219749534723285082895030320943341532693045614543213483510105803164835354814727786836692108414249881636513268232070783559566390094348152554969362436520899109420658659422247296666468894227118692492180201892718542270299665941252991542759344100242583687439010580762215630462936394320028734292547954661537919112020440649451056006424105505953174763027860109186125813019649001266788005258821413108835905852668094463582914000078738690346708431902160860272913492231912410368697069344297644155278414098480518106422555297104713700111142809723642965420882354980634807173771626437056208101178673547407346746964166000638666160510875615258962486177795186766111829358089605270967710501130763925634166773988129779394566327134723435225564555646556001092371093363290810302133134784874644828023969940775491109803773630312469030759628460872808378216197767787114443945693379833116985868580334811409479478865589003922517312532090820827693026749757198637590186040574488790712748875134607544360718593882266851324350795404525479389158457003995325856323349802350705456189209016864397103019783345056220827045862828)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2476803164457934296520703752613824903449340189088009055338]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 107 s46 27648 (Replay.Compact.unpack 107 27648 1333651174307751767976696516058624563345356628148066568838628742934659250632345084429452883541325923114821232170596556672103262682158003721573076218799807162413648893354729611661907155327885385324736115781636066413304762640618177308750413266911021626335023181131248132878217902008661831806569246377846824854048604297228319466450484152800573400365933057653545691697189225495681131718793807923572184090955402676915365456945674448501351082488171156006320469111136309016788508301190855405603074580658264972378421307838750726701451002968188125859581677985829296927838546237819074164436041371554844195241088)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2718827322437791019605732786192 := by
  have h := step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))) 27754
  rw [show get s47 27754 = 2718827322437791019605732786192 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have bit12 : assign z 48 = true := by
    have eq : assign z 48 = true ↔ Seen z 47 0 := cell (x:=47) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (2718827322437791019605732786192 : Nat).testBit i → i=4 ∨ i=15 ∨ i=17 ∨ i=18 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=78 ∨ i=80 ∨ i=88 ∨ i=92 ∨ i=94 ∨ i=97 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2718827322437791019605732786192 : Nat) < 2^k := lt_of_lt_of_le (show (2718827322437791019605732786192 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2718827322437791019605732786192 : Nat).testBit i.val → i.val=4 ∨ i.val=15 ∨ i.val=17 ∨ i.val=18 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=78 ∨ i.val=80 ∨ i.val=88 ∨ i.val=92 ∨ i.val=94 ∨ i.val=97 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
