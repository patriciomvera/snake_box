import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
def a0 : List Nat := [39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,464033908625423,340889143185424,393665701318673,464034445496338,393666775060499,464035519238164,46981746709,49129230358,62014132247,49129426968,62014328857,107763146592283,90169885888540,230908448903197,230912744001566,230908447985695,389272487235616,406864673280033,371679226531874,406866820894755,389272486318116,512419937161253,406864672362534,512422084644903,512417788629032,389274098044969,420060960624682,389274097127467,525614076891180,420060423622701,384874976874542,525613539889199,420060422705200,525617834987569,525613538971698,406868431835187,420063108370484,406868430917685,543208410681398,420062570450999,55572860984,58794086457,63089053754,58794151995,63089512508,204529834561598,239714206650431,169343313154112,239714204815425,459650896138306,486040249208899,521224621297732,459650894303301,486039175204934,521223547293767,450852653797448,521227842523209,486039173369930,521223545458763,178142092431436,244113327231053,244112790097998,459651433074767,490438295785552,525622667874385,459651431239762,490437758652499,525622130741332,455251237245013,525626425970774,490437756817495,525622128906328,490441517404249,552014168559706,486042931925083,490440980271196,552014705430621,490440978436190,512434434576479,525629111111776,543221297156193,512434433658978,525628573192291,244120844341348,244120305373285,525630184984678,521231601340519,521231599505512,525629647851625,525629646016618,31947657323,33021399148,31409672301,31408623726,33021464687,31946543216,31945494641,33020285042,33019236467,22281818228,3664450022650534889795930886261,66311590006,67385331831,65774129272,65773604985,65772556410,67385397371,66311000188,66310475901,66309427326,67384742015,67384217728,67383169153,60941766786,60940718211,56645750916,302267762492004626020765829,274910391472262,266113223659655,266113222611080,274909316681865,274909315633290,257308539654283,556419732115596,547622564827277,547622564302990,547622563254415,556418657849488,556418657325201,556418656276626,538822176313491,538822175264916,538817880297621,279308438048918,266113760596119,279307900129432,560817778692249,547623101763738,547623101239451,547623100190876,560817241297053,560817240772766,560817239724191,279309511921824,274910928015521,274910926442658,279308972953763,560818852565156,556420268658853,556420268134566,556420267085991,560818315169960,560818314645673,560818313597098,552017925607595,295011697808224143180173492,398064284766394,398065358508224,305892473645230301950415043,468440545136841,30506893365331175986269552153202893,454574999821002989960433871,468433028944085,27585315141255268490995351576252630,36011917996005155180762,345287726633184,111413072097,102286266594,36750057930947762262247,112484978920,86176993513,696956778759917285346620280948422588240107,113558720748,468434102685938,111950074099,102285480180,3496097431895766654288593293557,109798592758,32470161148251430588664,295005647095979992025796857,297431763849446150641553658,3723878398533872666546276143355,3723878398533872686337485443324,30506576413988409151515739703447807,2416739461273719718727813075200,101210689793,2828570663971066114,112486027523,101211738372,28558900489821458297997672529563909,110875087110,5709633288407771148861822819547954363815989514,27747505066844585657975377033466123,3763492480381300689674971222284,32470107067667943395598,3909597323735077136,3050483746679072898637832458513,111412285714,696982703574168056091517517974264265314581,162183665868291610893845926274540933399,309521907741522755330183448,696980042846328713859728990309549167382810,2466237714718169757560147808539,2972668251002507549,2468265072334999839,2828570663970148640,3109858921857390249244942471460,295012731510465797989470501,2179001770368223919152820293927,2505885652982989905125017030954,295005647204097169408266539,2505882022072919871016880181588,33207976830610420044119,3783299521305122734864689205600,567352831906148,39195906408,24795162540335207420265,29517817253581004345706,29517817271173190390123,324003336069786156507730284,30107896891158669955437,30108185121534821667182,30108185147923100733807,3134852824983638385,3711348765417247091,26861305980577678692724,31584104822205959606645,31584104822205691007350,32173968282603196322167,32174472690159777059192,32174472690159508328825,26566410312165588341114,33649960036470056161659,4143711926126645629,43978947499132458471807,3351060798986621313,4215751927441756547,4215778316257694085,129756600832390,402469848453511,411265941475720,398071264022921,402469310534026,411265403556235,391706724319651455163306380,31289353326164871090573,33650536567599693697422,3855534333513404816,4143764709665116562,4143782301851160980,4143782303461773718,4215848693592887704,191337842971033,472847183614362,481643276636571,468448598135196,481643813507485,472846644646302,481642737668511,32174977212080062009760,52243088967314674127266,508035851194787,516831944216996,516832481087909,4215875087778288039,4486062474086584744,1328622549715390134855266910639450203394508,2436561010782828160068721873362,10884075929263697330817573369148548057574838774,90989360847318173151216955324000250921111717712381,128627398491811972173559147576616383868773358834175]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 454756771641502664545918203871395400981826398114390108234550881521123865763658045093744073067992622660065211556329972301931750448751834400961251635220219850544357055831567301635933213031862420452142783154703630793845571862988031607815797872240450804505179106741958032851397098700745563203483986881580476344289444305224075383380838683711846263059915175590394864343235983084782647056495692433118902677652200253412079048647680457135152645808861246415168931396168209908554146471579426139186353871933158116509353716845348361295666744876807856998906189302952627599819774538434854832689812441390574608692429217041305316279815038042586952536960542516017405522962383910012852943373233919021344900386519443833611354228111121393162507988867806807982783069285685206606763559948492757796899252024198872380160668055091286987473385793187155343830166747912591265259120470499137517580334977365223877217666666638363055344220269232689117880881269512622092994992273092809793726905794707215713186941383942449225969614162084895093973598320938834947859671475807721643599095224186209023038980246973999614788110439739973384245863791711526342433783841904272521830477030792495397659315343550853905467751630275317211746228746160293398844547455945843712552627183535506871824969858414189285110742730357017963377010737028951753542790434571190253086773677068618955862304968516480846390038984739103634577128081067159197038737553731817783250273907313004355405858217517769459463174391418281989912980150312617423779047855158754844896139365698482691665902121187930238816817699424289385421720895672116315850400523731736110128710478208591579129189550412238890967589149534680638629658305386354136051982201399501202253791518649964438029389868854848704889221860507251422641572032248117613779064920839645141976685210138301406092112128016942144395995132109049527680785110802984888417589633112663618520394002724161925059086103667533073131225166169854515126280299596662892760355154601960933604294392858343173824599600677650897935460897009033263925725398774687324784750925061733732367566304267970897179443977237030062434270428523747229115187523406989527689180002636886889646058245531692567467711300561129251799342648791731660148980805745058604056595235454248586676495889653566933226718575082374276532654766883083184370820931210739980758694928098058581386070572968719788801210212996261683113514433708947618683567671205126525056811004136183265149802482519685385948959738720969789905859741420308159234015413283860368641895534270456504999077758502175613781354283380330674676632730826126910975699011734210327969919938748026048626159502950774409568122267925166079282487680455416247623853988160169079229309347908880432769949285226493910584554455255245724763176350741224076147482425452847768243436309301001472844588782607395769075693349872552714764415735098718878458785580283969291306409855778540761763012729401965040671598181945341981610731765318787527765845564753455754732853611337989920180733705896872169411491617220999520532247727156974047137292719071898933418548368542306917273805163702180847623314368984595063407766323525372173286918240696782676585959851853246278092630743675862253836442230759684433093954980594327467757493923083985581080109582209993540311163312487066766765257907480297225660766235931937066056154361789403359730294282111471428353296481479876448765395929311264797474925899106989033128360853249955741166737378825106615888379352913853180913385465158479989027644828747749028848275506147970737311525492905189671379055259737874689260783397282121543321104682809416800668402217671165153802834773534923776977196294289552406867297021633974479872094417000084736147641398442112353781323880025015970183345607208524257132664930236418544752704794312626072007550109538164476053645366763799572821749404674292201064305154827551064709920598388909758879771473407895907233863407415947406305414682540185868620580609722254461378963873371020222831882711936794626)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [295012731618618168333963776,2535609505025602480425011155462,2386981745581888718978416480779,89161101061869510963810200876097772724213511393932,899405343494798,27747505066844585657975389919941264,2416732202847186065095292228244,101211411110,111411237566,102284432063,5709469936918560072515004448829761915332367041,5709469946223156062821293514314445933764678340,609134273761991,101557443197612856434627272,25962752021863400093065536457970425,4060585995976298829747195679482,19798018802064361204413032713818877,37635699906033354150655,92082574081,3289464025236919622027726335987194486756616597889109286810120859292507,2466271571725857736330663039838,1137511580746470614783996993217667969980851711389373283,2416692306082340262381890442084,3289475547184520524669162427793512002598470000800253359758579201086361,3050424501049752422387882791835,2466271564641623431916009690012,301058541002038669656855488,459410703171527897864082375,3763492480381300654490598872008,2069121502376488532259658396730630276781001,3356914911586669153858623850942458286861808796724214502986400923784167,30912660341609506204669650474177516,1125515574950397639794460240620939908481007801532683254,33798524890939384108024,9318494869475087276313826681906664571736652951902731277305,10385851615283155049269660640613374,398071261107199]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16930991932716435498586238562626870865197519606097275808853277294412021786815853140336978009569043518887536109354772862602225368901986979944942953716373583792801016353860801272441845556932558586995370010631688928451214924327073487665038132835243793867582337499560827513764708920580646271663783375054817161211362756609244888301828988312689219209175406887610490407182440830655070504940075881327892213742366435537030176681387832209828734923352441083135378324911054175832743651468972124484584159082165754363359006800087631789318777036521625501733965199197507581640669097691084025008023071659920252892627327745163524928069227706937809768465924364420683053596717748064039910652444295619685752657631450819662883417798888046658774963097870570828604121181876159490646568057723662035436711525972305640922307628832525515209616037177297355246220437710438224494675925330821902123776611546554240103200058209207101145858957238515345056542055776306774865197266410122157133336481339942328021149861357855769011702877367203636113297303647986190352247031520251011662526529094876700720745952730103136008222662714946605530057772470754464924336370870867708169993598934826588739583014712084288284475620286442589151030967483411783871000545721459805722791569303265688428930290331841216073629952231953933038728086965225304333641905011773537029514990280547928739409744717346066958221821852515956084776201375145617671556684716374624871169473134398622596773579336778430609816489898023466469194895700497251511741320042369933690052538466699522867269837044600388351119873975589266445894759946863764936063489120752081876841270457728383316827256618409340532641731817048615391787624459774864290969673149442030847425025762332086545177373109769331089774350956816889138793963948030303421569006534522331951790379567575177225373463264221640056054034319106311000032329906186268118526268723383559245683112802357323699679237246104911198826692996893002221659402678634314425830987953917037839676326015151806542619384403226675408886200341500038682803843604214513384449426877071708441884123960427833018322776903574838876170371222919171106382522721019553540682130363705875346290281981443200496298639610322966715605102719570290510101903903216306930834121894505358459841392243731229639785903319972477024990211583051281306924349573919238121721575924707900189211078465656764846808582586310988030051869601019935489307709508345176874185718322233237418037099478565084286805091273668564602335378147284494652453165472410210472421229613020144427527381662887858502611869879093970296929219062472335088450078599312158262447337849427949840466116689356103861427667294998295775715192842045981322028460409815267545494179546586768790940184425116869410468616345917466894428180731237197266905301546952761915463835125385092102736503035590310812650764250904670615906095732441667259507927731982555088536650203647836942063866766217528393323608050385328644567992318)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [393640733709312,3224852227480261634,547623098324047,4060598090105047969224826229840,3981650504696468561,275160580959274943604685319674409391187,295005647258146966304592987,251482546378110312668206172,2535609513437948295185249834077,272039746142385536235869280,113023685729,3496097431305398786334775841890,696978715322273219143025261026268733772899,2416716486811801317281138250855,2416686261453242209024809800808,94766929001,102821303403,3793203032468739777818262508652,696982703330798930958641621352487905662061,1709724840527343379986451813412339563959412,23762234893601007637624,27894593875670116111484,696982703574227489305465317472948042208384,101553901350693110162789513,3723878398533872666537954481290,4248716608564269051576838263948,3405101791461774477,4233764126655845518,4630230433353634959,297428516934245611226207378,295010370129103360006689940,3733781915305984529824146789525,309521907705489559727772823,110339331224,110874170521,20690533973234595540424794495194266,4110115682525797128192438310043,2535609509748563508814213518493,696979375635865440794415236090391373354142,102284235935,2337513710559841927693408277666,309522350427347328759076004,112487011493,115168023718,114632463528,309517775202462680950510762,2535609512109710710468713059500,37783526058004213339310,85080409446555293239122726224929232050,112486945971,3733781919438559667069225145525,169494257635361510844028435956245075126,26612432974071876165585884099515581,20771693319789193640304440762832064,2535592584787088904005767173313,261155133526665655663465666,2535592583753909079911220319427,113021457604,102284039365,309522350427347328489657542,3783299521305122734864689206471,2416724951801295813707712206026,2900663432448316620,3486301506421700763510507574477,637599460694815603233301405221284969131134642768975056,302259202013680962824377553,308312096280054001072411860,1911588588438081488895001269462,2139403405146746744934171710680,301051014243997462827767001,461828554846755158853522651,31732021037371931006173,28640030164507824100883262134850792,36750112053307322602730,295011697808224134318658795,2179001774795568617424694121708,309392422876743044001639027328097657727266244553354124640420762867,308312834257920928134239477,301051014243997454774670582,110876398839,82955900152,92084540666,113022506235,91545834748,110338544893,3909566521305732350,3909566521306518783,94768895232,309522350517476503427224833,3333000191993844995,4558164037853517060,86177912069,91546621191,111948764424,101211346185,309521021829358088429114634,111946929419,2505885650621626557101383456019,111947715860,116243076373,543216461878550,268413411711560621195203864,305890702523649436389348633,413470488450011326327756060,4169536812676609585301170165022,3783299521305050677269577536799,538817878431008,2139414284149948771611616122148,309522645665377284733539621,538809288496422,102283253032,2822658050524519784743469716777,3367343204000553657863777162539,4053725690921358636,101210297645,2139419128709628192471013135664,3733769825604958437173826884913,2466237717226872897385677886775,2828601454055200056,2079929089491877701312470160699,3060342529211794655077980968252,393664624465213,3367337155829644656380692010302,372358007887384040822150464,411048357058066173695497538,2047372673909416101696358834950747172672837,3477168178373072198,3477168178370843975,4630195248981480776,308313424607778891958719819,94767060300,115170383181,3981650504697386318,3723878398533530390767251133775,84567299411,3060335275214119078536250463572,116241896789,4053699299419362646,110873253207,305885389230775280165590361,18554916981897254793004451798469615983517799771,309521760131528172884661596,547622561387870,305894982708713084797326687,85078462236202976420017857306657690976,4053730104537191777,2525703575124884535462131930466,36601799413621196592484,295009779743183624014009701,102285088102,3377255188124370147898277369191,85080734143383198393100473984323556715,309521021829358072054551918,116241765743,4269795122701571441,308309292032646041167402355,393664624661876,20771713123204816301605542233118070,516230216621349077870450039,4110115690790947402684741457273,327668424643963,2047309543449904335352114860845068901455230,111409927551,309522350427347328490182016,305885979526554850129712513,2535602258555117275268959966594,3723878398533872664341346293125,3783299521305176830838654834054,2535602259293131199588933604743,309522350427347330101253512,116242683273,113020540298,301058836167914263832040843,301051014117890070554482060,301051013685478532941747598,25962752021863695295038100595447185,115168155026,3763492480381408725489834431893,2466273990020489103136084235671,696978715159736631650144885105955707688345,295010370147111160102131098,2505891698350282099383929148827,35569466286038946715037,2188929472002876404135522211231,3050430546416612128104173409697,15254194488525728526929091183089060,37783417958417406104998,696978715159825771800767841024046118475175,146890079326416481350818090228814714281,301054408534926234663261611,20771544739177414800245473228101038,2505862676308218940559023150512,4630248034129548721,1176158104351267937225403544191090550904248,4125695326173926841,3242734684593886650,18256308055159443653868521228506557,3723878398533872664338930374078,22717170371062338806881139238245823,3260977809439724992,309521760131561166825887170,115708171720,2060181287704392399250813883851,25962752021863695295038106232690124,25962752021863695295038106232690125,3763492480381354750471275681230,2535573240645719407059767662031,305894982168248144163706320,696959437215928667055878524734971201328593,696981374102783336584288512231770889917907,3724005336778040008708385936852,76513318357,2505848169197843091267099694551,538817876071896,4305911890047112665,4630261234711533018,3405119383649785307,14686049306118177408229581032953309,3050435380791725033106872866270,3050432971794649077610860647903,85080409288097755299539031581388314081,3387150241382492785279350117858,4486062470865819107,551988664079845,305886717450398385488664039,20771713137713254212412011548120559,20771713123205406849617474164921842,3405132584231769587,4630248025539614196,2047364698541441415170712255066095569475062,205376111140952779020607747143664014844,309522350157060982103774719]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7803443546827764326931412915210137448231272760774847116426263451501914886287419776516023189191312030537217351845142916815834452971065882203187222064335263330978143673762614270011275667766078547092229277105280156678993053331973320696602152638447912413385259520060384347836164424184619200087515794018653795790305553057753692220844291007778957049995571148458368263557092237488804786519316095737112463834212337717435249599702660956215206432033492765326889817266060382309588208587301898263080043652181997699992503203709042944755707107674202768568811938431413080967391865044506995727339025415985993855788750844767481639566860786889699697371982579147500779254834665198351198718966471288271027661545477185660405966767618276632472475901818998352082749183985514736542846543285957273982251120610952513899992147405016417896175927804946569180573735261453456885409580093448938131909792291442786254288255991539476914018286607789237077775419980989121297893216816800164651828151698759724202938472300504178424288844268346256552343729819824187827607012129844112220319355768339457723170610610636444540776644408679171577881186307320744994571156968528005118690931362066075255635283990145592936253317119730114981063229017448335112607843102059838780856749547024900426124809449636821790223549492826209043381115470449535605125407645881929896880122350837832076131343127872010456231065215200048585206923977775991408853202162695499386609962521035705263272354835979517607586947648449066663168848037439998342157423778816661614773870309650492327924689507151816418083115573731283505417325644356745211997459832445824459406719916143437227705623887391277311941169140153052638751097854023372257037881275477235388597236895025703143819533298183749159375640993258716548719324053909861279447326596051605361855828786641272734544574212567417628043100300186088713033144536664510010026811035611057631392154647461524517103799013356456916636013959927242946060218325367797669736357788224377919338975554835044669476523177538175364086134208590537388877580850142333459794488847024950830014930193127925936500552014568091193741202468208428348222497323538827588039056940878665776786745179626763420354421455272583062560676104788281216080610586340876773380764940164280785861792683372589793949933120578624585904361693575045093156177874104093690805148179236164701336029398942123512577023910368719183753051978186430635264443343500984818745335183850044454080986175430539639260154610816281947222422855632491509257563279120004744433605747877078061218990350739215111234611472432304603544991912253402789545711503716123556545129362396597572654837959566320110304379244574195391625140227451334531481415881025874959297889869148827478714330823172541146806251541716164649755284742031371986663809136103268196998267967982791198830424838481468864139254450835895108526396055246564253555821786020748522474948894550146936406983667758631624382186019918729404571753388375163180432404504444393483210564635303977524904175315331320540902329567783417262571913251958647790224218794333373775544716467611887145175483193978900370581314541795503681483248523179070257391889965127686951028429356898584615468756156559455267740763637463550008694020751957151251983954319414670729691607081338077665249981664964935528287051396769487342057895280683457163622755825586652772937913176164941680969057955914194833819513918184593235484595688786302097447073520094511500330532790511624776925684458420637052981362503063343466135525927468463812266806415301921506553998895612880501983828572313580519614300692323814596875415142277006943534664767051979458064705431773521732012642810332230603671366647903026525389621856922553475452743003060726079044122224857351706373787275050689239549)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [35274390528624593081856,85080409565408419409273415886410094081,3723878398533872664343494792706,3723869935315049426208776001028,2525669720331436369244125238789,3763604910925408868345191470598,3773395996563116707419159270919,11062394778565036960462012813493161023825810960,19960169131705718057456368527971860,272040188053505202720511513,261158970233148043407824410,464033369691675,3405119387944752668,32470161110855148246557,3367343204000643734258934486559,461828554846755164491028001,305894982708768070848747042,3763492480380868238557358757413,464033369757222,227301668694507496554763815,301058098532389076026005033,252578308395567444243251493329087108651,459410703171492704633394732,305890112173789270858405421,253902021276796855387788846,276877220307995825177269814,2228553227175755047148752344632,261159413819881673613481530,213351479115662274995972410047766074947,92083492421,631625224633317973171051116414000811087431,4630248007016650312,4485992089236018761,301058098586432271553435211,165507141783267514213567019254441711184,165506411458017094789034281427580098131,29517763210385475901012,36749247195020614604375,301050276302176912354678361,3179184782133857213492353767002,696981373615767782922593417160451519026792,4630230441943570036,4119922483903759815498524792437,3763492480381300654496773183094,15745023091536398202709564798879574753651922557,2525669720921750189614031705726,3981527350535788161,17930917886525449203481005000496776,268414002115584923433703049,94768240266,696962762638974782829834699979537490384524,5709649634588562268607797672161985380414723729,102823138962,168167706273830821572112055185643935384,508976661703661302822213274,80757600544266084901756893431337685036722810918562,90989360890887612697430911022711485025384006817452,85080734143377154207030551772196116143,277818063068330149456789276096889231026,4228943418449380394298445010612,276875892503018377040205494,2069121502376488532259658396730630276257463,189425375231147869802389764286326642365,2900654636356605631,3723878398533908695342758237888,308313424697861878548534977,309522645521213707139389123,2535607095586705494855033198277,309521317409670403855226566,2069142770024421090913625362110526580725447,275160580959274943605189786606227822281,3367456857047807555323187467984,85080734133502650473727616095751116499,27666474501114692461457323891496667,3369037809536079580,2179001774795568617424693630685,20528274693987530789730627412203233,295011108088938316237149923,20528235079903912113953252200716007,309518217924320462598313705,170161711527160271948743985524848072428,3909592909584799469,4125765703511381742,85080409446555291025315261403993478896,3050430545678742395942117086963,32470161148255189767925,37783490024808610928375,4053593749522487032,4486128434318415610,30830530399284500837729454481381115,295011108088938300935804673,208709485307637860243042913880676046596,33798488866542829999882,33798524890939925075723,10385831803406527768505412305590033,2387020436816935488611519829779,291385068013400438760281876,2047223800130499298846135365848633000630038,85080896432399607344244718279998707480,763324407492544707267443334475450266181569129094977326,69792412853967264750987281008353694860465140471611,2535609509748473419240485951293,3367337155829698741366789117758,2535609509748473419229479868224,37635573774458804377410,162184477164676966329528653120705009476,7700179592930818284975712998420560121403154125110058293063,6253339164198835988907020181909733256344036225579748202333,251480184870609704674924382,37635663831053085710175,20771713134087215055784415351215970,27747505066844585657975377033467747,302259497341747723753035620,4558172851126015845,3050424500902124420003460683622,301058541002001273374512999,3179184777706134175467579643752,35274444571820121528169,37340191303813672114029,82955769710,170161143768255052534732516515558233971,3367345621852282965716307154804,696975387951878086046353748768245974439797,8609127665863885164719243376446236039901222779,102822352764,696982703330798934589699265315005591983998,3367308141019678125708655859583,2436534410725430145578361460608,28558900518836120726646333886994305,4558164021478561666,472846642583427,225993748123297664182642430146966591366,4269801720039970696,4558164054496515977,23041728506159402222755218484402058,4486062439458412427,15165900697084577683212991300057834766845220752,23041728497696921485452814261458833,20771653708129330787032541903132564,22717170354137377332263135310550933,22717170371062338806881139238246295,1393964741804221002479084519859043618002843,115706861472,1524523496896422342922441930696009271875489,27747594198527414205355169770411938,3152895787706750884,696982703249411790135531167983658806679463,302259497341747719458068392,512428528080811,5709682301696273456530777796160423771595478964,472846644156341,163513948826715592325604758328233826233,2535609513438380744113234319293,35274372424054317782974,35274372443847674566591,4558172851126015936,18466410986466946747482953167751821452758357960,85080409446566175637804836508893452233,4594223630059444171,4269832506096916428,4288379048182891878979671693261,2535607095586705378276464007118,3486306342124979222029353883599,27747218134252147840977,3387150244924393752633693902803,265991427100954327112652757,308311653612226236653705174,3723995678507222218809292888028,3723878399419406515649801623517,261155133526670056931203038,2139353838155034741221621405664,2535609513438380717723344639969,3109852876785534289533020739554,3477168185889265635,538817877645284,3773392363734387113647961413605,538817877645286,2179007819424666690570567653351,69794999756745841757470422771724658937715128866793,3050428136091370625695794993130,10385792148212051807656014795905004,2535609509748563508813944887277,1388501613280131897311634493564652417062895,538817877645296,120903798879048162997311476,151279871043618473493724145106590477321612292134907,85080409327713050205361769213288126462,309522645737445873887746047]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1634645078333700374004527135505257075939467602439923366717972333697353819629462146198198684804330868985418782383539547625369104442423436939280395953131197599765924721925186605470160785960516365731993733769808330228543229625704493354547541071230075803932043457009343240183313488273483266487085804413471001664957467789766286940964188085932232235308432780969684720391142735080975956347685534551879435592121355132454309194734066397722422686590321054343982519079938264919509653890922899179740123205257778861836438701133516581831558921945079501325370862046037544023126337377859612786101778343434241512235756118035072484805085986793524722757157622877391555568631205570700046051834054368516952642422509925929082039020127060517084443429902728590621091896608465378961906583074942137063292608398927967512139570883866591366228019872481748799052675008241987074521160536028191041094686480475959314572496165544390062165855377915703249533438502319335074206527039252030968495350350913726791023235146376345921954028245788347293464528446888116230287791819431876911068106980469659804198249716194066692302704645010613800562509837288061258342830552187067705052323945114299960480049536379297740175049204687042089080772433337028990339273156562274924482594022715601083895421088129943252323413932613948777261542089306515270771513740878023485543143081236054590658442756706325850517870072594201391425796695557105331181223094125996980560418904387646141097985222270598895747030668415885387906051275974674347933000512932800285121391188478010173089544274607371605286802519920312656711218758432799216287525423150039488879639836954383429335149546717880863166823798731558442032873580515199139054217070804671445305482515453716813258879119388148780650291731035418350875136184066055860603607094801560170927175175647853035871676229755547842132019141050275955937476734921066555719163940534930203639517085294665438867196559068106319470782639870696609312157008183059328231979249856117468244184600603295213873142598892355822456288147804796472328204925846247366479790496650502605648886906504748182887122302883595918125920339669983673391485571463904477850180041086271305564740798393458748438548657331469473137910661755731318430011855549474038401616254447485267543968210105186521770921838936277387294443634408156281903240090171571019875290705041098794824402055548381955337375073256679208389659008548824773349937315945786782303336755518130713127667822838138427628888512527854527568520818755711994726685996950938709610366302371471935016962949904946796899333270622643843223493847448211036954266813175983555937962338990616275311381872050103884614656806226631353237930056481845861051850652758251791401146207918591422854845842686295468351546909912643686394112318597688741997028706889302606467135778895943080879673472355351630881244867499570306695148253702238478590132830003558887815938587458026466935156807364780350035185447469394552392918482313332246799822491317645729172814864404746204807898049870826767152462607988034274660641957538073525293958524140185995164202803067240103063073140228271870640165426875161679108753156095977622751364367899573801739461566573523358555090710312575371332423521931890017453426602246609925052832547346314038208183507751104972196198155708822492496678538215865839591418315170833049039458587653763957977291365588401190504187569602122604871787882630600109474006467189885506538658411984295809548837158843143918165075117382842419773119252503407704444250881129990814077891651678454839379156551901456909922)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535609513438380735317409568774,631625222767078766673821750665190008559626,11374757678449827597996462686392367093831604328,265995560126508718927517840,20690563683795981453724519863490714,10036386238300503480278954014842997435781781670,15209739850620408682285936955627833637412149513,308313424697795897379821835,5397281291516832871669747691206351211077638414,295012731618618159744030991,309513495017317664118577471,93182014782075605455420796788118659635141315205441,5709649635920062280537047598425715604206917957,20771713134086034446171294494169415,19473341764272217500552294321592648,278086736225526344729139529,2535609513881156660471224080718,2505862679702257599573681903957,763347065094763380495139295057282077859060677211920875,631625224633337783838457141342288332069357,20690563677750319049711083023440369,3723878398533872664346716019186,309520579431803472500267508,93182014782075610323357572502265897761213097253372,308313424715858682992892415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 143298112687940543243810918260755963999950045885363073953923248067239320150051818177284585378797977625453217726347604424955785734049775317024906436586316617203124570091547156627144480868336053830919748537272474091717624914991108109001834986672702859673959958499482747141271687929752405484239080139431908913442574857127254979466396092131812839480872718485676335017087950047666317806571993752540626155446831647115833485903789008317326293807135385690920873729493957512289107804980607400347711482691676044425982687993092235777580905410845527418352326051484679489330111780910379137485672342604002859413221632530494970026523811769215832022789466619641162730032795938637949681127366373744961519430718354962353302955094105621874614064540541937683545689775600144806476762569138011085301043703036635117944483796419726324619904237585475233676938114431413397668287215489245922801947818736397760603957651835503136741524347150293257272593614889780421685637442275589951178432143853480720635732397814484092553085623876610849617729060467670793904379057705750576365212207192618995801913979094442537628494624575467235677920090464412029153690097712195868781475315664720019102682522772725000747705900575762780739146353230059101454739761786104708459438087032264551862897819443211337738387991085258837207502518278955874717163367403836198864029008249534022379972180365665944561688871681721001654575246288618088013519446750498610498243324087391198495348196539576762392183623329085318057972720182747171448803679144861176472588008441807345125881665849531208643939129634721106115985015543003321867685308397203603660160240075293257861112264508213286188928857892668877019438255528910448839321059456661245963851117101381828059190680918311793498725469581636545176180082563312414463653830962001369795545547688302913588191658353161614569771208484894751250976769418207327005845859725741076411596825857131632273179999055230624917156021320418876367218095485876352795922681648448493032188371191976382599955453332899529155662326243889684960471504461219204038265740294700842029451117107314808130760440228059735812192317499308063879514724334349351632194110207807333613581206185429214453459929574352440203871073765248289098721367687801206668710151715548828796010518394250456068448931924314322382050842997155505643690104838814324024423720854598071203411762518080287545790965452067946927012429354823826521725475288197694207508737651711433488863483135969446751572227006731254220594720880511446890694087793869494190151022139954199905876599775307213182863905083295420440911581766919595130712203897938374454574299778963121908476630753955407914668358032738554477293134940608488434679143596950051411626504076652470492192184723344512735997048157716210077776360300336583751160101679546061534678623687393304549046402336328641533051892779791827420996686190968479507291915946907564956726569126511109756609249180409863868413)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37635916076618324089344,37635916048028336593443,143573987109859426783292477270082624145,3260969004756769567,295005056854177621121866535,37635663806857926155076,37635807867068273138501,6277865081356184566142751337950961747344009166211897367397,1393966071762452872272037522319671197080474,1393966071762383533127007692584784856619936,93182014782075605455420796792841188247597545757650,36011359356102146694107,2228553225847157128276899797980,6423311598550435232545209456174082343740185566,295005647204103766479608799,261158970827684766871886818,11419370053895838832323618131836808169746078695,8544987143942413547728264560419454597942807858608373175854806184368010220712146902078189822483455]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 38793386090086577299421425858097351158966491417806395640375400705240259371756833385086894782449488494964921385369387860033909822861272109984194998158822540907715437173050125781477170391610266991753949396359482880924117802191560043306827764298361494243063479388286589684037331969142346022219322922067750419044518658112633903648578717515023123603284967218771649994322016462122156159648246072530963300117874224188307622844600065206815224068165335958452810082598960344385828732326933047143370553248375136826392221436552415928356922021366920149612850179106432469879568089233854486817078175873643440342094251805809636163241635470295528510850826459132643106868838777600734278868494306633776424806699438585916729384172319189184448292079161582800189372121902122267554988804371856852883629413115874750225293900748714134794613531936059795794551006772561643615913189388266249846495897860483676733969898500238668314039991917748662593975321073187040105876108419175000696226137775075361021587825176780455893183802094311763472475137849391985743713752800706113588555543247902536481858350809327754605492902804666552256546314751046174573414598951186826896098044862700246053156939978025472326598392652025969036344647799650087421414325001866431986495354731481706982557671474421059670188691381880021221734508345853448582053911013038910259250864985679182119509791918495052958016032424115116443132141322170545270876105706448001984696991438274709140966691156860437495237331875360327863955084491432634486027557588665197847933424197622501912172276844449974950421830803879518328556080863678779205013549263716468063084362214449885420865694921392334386909274341158603043113134386993330793837562306230320322938440873273015051689368552961848184415426950819055886782134042086341419291868253839049057721340983643414936407487311027995214365952240771360935972281810471450468437319922007890602541096367896042570849239929869144054681758585917831979748205157715637424016014566871563626207975746693430514430159034047816538962773685545615456060952762257842085456923598637802563153974139275904218330021422966573881190589579927904371110869987665407827697337387790625570507384601648166245828190162836713503311553043182299512899618058911673320315296854313896706802970565216244072507632389915694754108196314288870146523481586008660909465133471705963350267524464993264839330900610912888532521616976354515890044656657210649457040317782209306823426091879130089267106706760136040960635236762911370493795980114610254806163838514783345590400575886882169162529538569019368995714516055674888697874406093988735032134495218175578513730887001534395441907239671665171943712290042470596944265546217318571292047495861917760190678425804578507675991607364682999110068808677482147578981358542243490051130297910979607186965969537026720872494797170663690710147906945680)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [261154690570570116933524595,33751197377366225412162839523400821,252570844993723508733944868938359676024,11374605215990840502853081248421217295131253886,3451243456518506763625577174555974064504962091684715486239399000972435,16772022499487229543104469770582475816322145430,25962752021863695313028309848726679,2535592584787088904004961868952,93180765929396965399372434329674339281044310203547,28162158444377729219403135605186260191243337113136589301103077670683188385,85080734133473633745173519588387331236,20771713135295107641551540827724968,1529994602086104729265390968916284338379951,401548312415811247080608011298315368143239454602377762060875472050,1267796894125921754658760236277,3733781910583041524623104548088,1043089252123059276492290800762883778755550247000600336677850444760167062482183597775596428544,275160580959274943604685319674408869197,137392573279148135108542838493700581355850187939162,5709671415982871809216505190243152128845159782,1388501613280131897320932769589265196326251,127330230972053134337019908415009234757254149912983642117862375436796198068840328041995666,15543241068266822413527160134393886119417051559069099585764318278185837265328785923539,70000534760588096249889068213197961374889788514441983846547145132542552684335028183123885518701927935]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11180858285727690562393823264312288808295541211536637236769486107997790432401745973154620229676048796874452463014186035178158627363798675677284105277162457034729569541479770702488233930156997915098698634255764788465314438967594224584628776220729787644822039938887923588610870981042892130822466290862428710621470829947596474126209685316622018403066907069630201664716750315044163356989219099728104096603825389343735739181819536763349708024855099932138961229093627898317903204673439107758685032879553353175367757298946599008863211285259660249319409169946448733296996563122006246969136771763058354644644980165178966189754149509924712591346568880050364499243228790698510171157818296657628986047209233284823562398277888056676260393767299037521592138035885448674123536881935177359056867189751768488299570669551819272815044223711430705924325831350467768462911876544776433993936776005823414810470512824161435090819934321691866456821943511880272107429457354632309797521959598380614037031516324115120441597137184471424267930678757185009122443231865833890246722555770841686547379531185775770493776669962724908157754386606400137675799435922807233382788025614953443624968418981525363463375271913731063039430342345145182129421364038630618624690529897413431478463373082411724886909270102511192313204693619343040380888348931636200406024067490251583573686104365523897253932284172946982758569542893620582223879357547416525502851311725963471783523092860819988929034206954709064559346023702523192164822748477221431370939820791852078241404114767849502920049583305516169010293747049771459093373153725828005795735012876043763495811322860523222313818831662690579626879621817113248197984349831472016205206455523297793391703082872531491040557044576919305125588657095278015004133701244580854061110281143897580664935300890515718297180059783770637099866903557424449338204989343020761862718068679369945177711848106341496278702142349315727704695029852479734563164540795766540448546878868201970839710397038755635375025081732167953659018439742493100556356528278175649456690735861043804179627088249910219049209259135986106745592405194023009944034885708512743802856901418441072638666092311244692662702153803893215819068308205743978396527782958763888890242618816441963092706621918475540939398262387750956480906967718183604472478763299118617143438204758516885991681097107161886061772214950234193611185458274249450528874512768997534637745811473338795261458584685669153996543516242681440916507330494329278968296146250585853712520267303259168553468713565693303999314160919828243074721965175449436392002396833236775119003940173787282830182711855551369443895215542383137783649162091433362087950291695639589901658935230128007290714117252338957060095109082495313495136416052791401885697568286669971917159700091792067531494733501236296661248500872627627342793958207744198709264942471980008865)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1897368296564417099015828293318984596222326826223696054264078364149266580727012913,696981374021346656398499168730853531360819,10036212008412296260522420662589495425253776950,20771713103860527412232169717472827,20771713129248412454085742837112381,2525686645587860659281306328756,2525686645587860679074663112373,1889930460990196558611244635931464944673751909622300122338739448541342930316336834,3693384937730350787,1393966071437825365387176421834016080830280,308311358410295443220340554,170161873994446093104884662605880500047,696981374102783336584288512229571866664786,15543241085455704942577025763059474502922833912995470880092183075076763897976240349017,35569538438201992585050,28272990842724871995521716064867676195683412577461899035911818973190889399,3333000207026233274,2535609513290770745133011083234,295011697790203145453445093,28272990799936932470301342833547098857756586306632281953855211436210200554,3763492480381300689676313403371,4100212171066924124448875192300,20771713134085296324112199046668282,421294367250794282669137838690914802796015880332606809304571092987,28272990831202523493806537296563347020616713981151565947122947313495777279]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 67118071035108277671171570191189557416534722169055134075146049108920718345110953777331829128367744720864673168374097870753959231203805048031210557370944027820303663092899944154768286504410956004071801343477881144978976704761538472444247523704219100956336470940938778643832824028644329181567651871721678730959564617948631095551418471646762121410305513388634903859602897658581957258703014056806638657692433199025285692006905112839283565517650039260609385895108272647789151027312810299726577424801690658483919912617882558229464853140742617647166359793527405561438427845629476114435158726062658622441301365225775050497220483429850919049815978382781618655981422587363143087762764841222231419428481362682964955499602587688866290116181055507457353679458104565184669792841336851523555610006709516879198155447210641573704588748920358978202753159504465968817181129494558589572565607903055204457922490668619624273772047742819839065789492659052215390440020133200755423443913429747851719466887993462616333276807834924709228513763115976097112956589156997927839152292909110018434544286245561711842575930736891186319139838366153228778569419944361565560651183883107305249094003731671480795429889764898244804576515618934724648228240468754631462581684193936873773005984138392233191737751393203710624696896146566072399064012485925989744615189485389557394232052313825440207472363441105170899269838554276225701130563697509842610888079013693234866168575456356568572746905350578222227085045744179338246608561278682166669536719941170681045033874008958885229268970133789786178630147930114181833374183785260394105342050212163431530863491612408948759399066601696179415242117201080067582053681227968765298961743031548583541361744679185619658359586780927813240298866700526493021958861579728904378613679452180440824058654877840690144236320645034385980867708244803727353406577809540592030853234550226951022647259560517017213595923234562330269523249731589089146640177294297779408650365419196346544907457471437587928622795840077759293252966504399807951385309565660701531977949307958672239567862658289553823818697678242355805841518889731562122112351444375640760784912984153422095212043418852401565489049395129352471897881603550274460514558310312418638303776833787089163922525698057128565143203802958199303127381119815552145223746502593493480402281203972118223501961133841250494763315958821365707241333330004126916105502749871425702526708930725393231477138348619044805652755840216138123645257141377923505316921060739548987882204026764161044314970500932049176793703882740612721306452278230369847818867735083940797980246339436672522314186155467477360621003975238941593098794223998589571923665110800916240997644877945647341040406057294736759142638251894798931203065576692638903929290133560747661326097177304017903590400825586554986159841677366937845043397398525)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4594197233455865867,20771713134087657903736380098125857,309522645683371894986711168,58441194852920746942593,1897368296564417099015826920155085109961280774569102679096937185706618026159382666,11419370059213399892184681947863272733923811476,295011108016880720856883354,2476175089826243235139169099944,295010370147117771401076938,2535609512847940792173610344653,250569863037253999955964889059222495455,3773381483992360453135567298817,1897368296564417099015828195239269980805439891289486316644290612549962760976474412,1361274370817997264504687130654354963308856,309520136169443359844507966,1897368296564417110539181204859633092967510860270592552190371535764281642174259620,170161873717110042143558576968635261353,170161873717110042143486514976281895347,3405132584229151156,1897368296564417099015828366878770557784992027424353357478919177848744445539918316,126832422068420291262987723766228805549669001579850306903210325114440921124774652047139327]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15684882915213158668396351358440416067300399589690795355793208315902982660689734709524393475244036584668684150740957390332692938076366026024741301775454161869012990701514257786932613816845993831532950419759947980428522180722614272332561617194367623499071594132645633944965468250517718522732424874743595986857917536914706380949069814705599191642654743020256190009441111941239249287302647582135490221976500195338541480930968633677571585206884657753541221114380775602390671459258347891019447311592317807684129710309744386019796388091986908411912620982777789029662672491011034472461837218331352823552317241119795276255418105236679566036391528385692998706639801624882566744953056888554711804319587942733057898693429013195713546150525437179848232193260951295922658052663400221103613937673517932835879665616976293043878525014928934042227532180543081238351328257039136380459074303288005554179206713288586308998340288400487028297298319186941174099341443848059472694458604849301473644464125859288638037599475368436021589344224756386935253590864831935830001163013696492719739500645022209453524188602022791175947037006334896007415155780972391841493466824246735899705301945961097384004200897416949746664479485886938953085891117820895803063284824701319036457053698602307892054232079118330320141912797802765994433965690529182121922069886750252485608338991254028885556424093926193781823778904586286446913814056303240122600631842039472455868882385060996691955165728259975829739112555828119292640017224300454241810488891102604354325016168988428414730910020150916568802937181072553947865835961963276655446436100069573945211507911305349698137501163430520478092768245777063273566481286378879250853703795793939743114291267579921135380409828356893375035881039166207809122389938662206023889927004667243679270265932075134578236611331593952801086121006137782191977727163101169461835093435197177638289962128334452947980507742453792800931634796369490059645571920152955000181530874090243788859614302095404708316811832369008467692542597203280439041439044790382516667050148270305855797281539002248159016061235626656842500863496579318325864750860911878375150494838207054676176539688074164831896760423967989521089336115798025799958129006801120247329338196000564961558965497421077672161546393300588319975369585031821654227509394933392809913722706987450784843247014935395315471625899026463716003637889275206212748668714099204782885810523810361244677132347535632966187318404741065393917835140723413247686638639084822197241639682513574099630161489344468129996974902099145331794410367662874786109105053414827273760490995357981401561196343726881138127008649645477200906720802698841811240436991140186322343535246540420148699766196799751477304180189431186545497329178431873873996436030834210742258345361375496419416204813820061322852133537254938566995181469608)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3333061792829809155,37635699906023689298490,4090336455013078189851198169660,22717160465124173262914251028996738,4053699314453062275,2525669720331399946787579732629,5517630546505468005787820571146647998669425279689468027543,295012141214655439283823256,295012731618552189046366873,130939343416618824950044408346765566623,308309292032646025866486433,21842746550680366228134,3621195402294600359,327668424516265,261151591571659518334739114,538787542868654,3050424501049752422387882271410,265987294813891301225669299,85080734133488141592878647091749593781,2047343430893508856515712272018072604025529,34831632655246777524923,3405101791461581500,332092512805565,433248119988926,2525669720921750205012561240771,37192617700917553013445,272040188702045547884978886,10385792154261403776670171677893320,3437763481979139249638618464845288416837609935346850972873872854098634,295011698258590702987813579,3723878398533872701730648793805,208709485307637860243042913879870743274,28162158444377326945405742313485900361227718824094208578656243389145686790,33208084960996975354645,35569466310229545755445,28162158455896463532662615466871456439621272386635864798025069225073320891,696981371668339547112164735780973986849726,230704401976339066354501333400853964662819084440296650977493291459658341557243,571202175259370110057026439482232005025937368205719814751392598118298825913732234792223043592013352150015]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 27587884242260753392815653313929790276121441094072222203243243058127013315407200133062058105177678485835157606460680773732494520676752676570014844167314922278958991041841599321515830105227954358055304573138774876478467981776972478076405582496617499323590610521959283284622438051408365488369290094554645089985749114667963566945599757502329768401133909867660958946408514940843554347469878077998221110204976175596408976141299126236836511007548089573242434963590376820528640450281659625016218699961232930154743288574445160138565396328872489716846267255624769178228793422362630080522054779570743564574486818058261858505709675758364623775677837676559792787264882186970241945990232021863840279731127588567975338949422817289815788492210946342232261732959030747108607492074089742743211196187932229184641444497959179581664223013556666015876272026193601426176313070569313894074519157791319682660303415543426972500290559098583392606669379552540139645201306275015340688298781469831964333738263390060432060323665170240996244466398574426064030858759587086603618983935782421989719199145086822786098525935530855664236818756954340647829718432571295203753991959786189564759913756700624795436653201620459314121315489335254831876533319111093992616430278628190012086374946248652754577942112029661885948284473138042112665478349556084857677379935791499756502455583583810074163519116227727235386350686046064184776047838490560421850275152929670654843030915650021261420284853526290609965446157988847430097220806706092513587023969626710050972783398527041595439318607832625761528976119064600461125915167344580626934642822617430334382873373211132976634847919407941836959013123303876282816342839983162845786835643358860181154037055150393309523868292070539946659761129762880184109404594587561214884058156308297167029775659654803082098460080241960460290645190053591501948768098540114355329622558478083998734484048055223787789330833884360046611071550301318937079565762556617762232682357948108137961209819081167179006096428555814410087634687290300235986511921986692755744036690242687833070585803085662271397540202095019323867996299107276057395602017975709295972504775541061850876412066146361154601415568917032639635961617920716488550723486467867164807904432546879311992196094489401397456194125164899712673709011613069945438131914844864698353597809328222646125360341880304411746128814035568821784350445123854495983326520614789956970450356143632606147141770729058396458566232877669587932221247178472657456893385046216454364997966336131943117578488853574856728485711314988814072868269817462665453688978003504475449908972729079712783480964489457183823016031182920590225498877676828989053430791907391485855588270579862917622968633197599244259112718050218550676107985330186351367087689415910309618826403719662281501887560221028343454765927993348551970484632760391967472911811455543387304546201929276897967516388797587117764543096476268230858083267017558344484)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28162158444377326945432685096437786177973751350725192611665220269406037030,1388480343036021127503721462058791622812717,30506893262560675186564740404749359,2416732202847023942105776170033,464029343228978,464016995132467,3801475731665134644,36011575443127452574775,295006827147071980487451705,3909313615108514876,3909335605877941311,3909313611885716546,295010368921859365391836229,3909388382436467784,3909388382434501707,3909388385120887886,481642735674447,3909335605878334546,4017487970317313108,2720464469087757399,543190959203417,3909313615106942043,3909335605876368478,4017688096197518431,3549128999011886177,3693384937729827938,3549129003306853476,30108635455094245336166,3549129003307246696,3693384928871457898,327677014582380,398136435031046688103839566580329745158616769045341295,538792912626801,538787543917683,464029343163508,309521022117658833593443445,538793987548278,4197618765568025721,4197618765567108220,3332927621004272765,3333035391398323327,3909388381899203712,3909388382436074626,3909388378676405380,32469800785501563266181,295010370038993982719665286,295010370147111172987036807,261158675986180504375534728,2436561007091605847881825428617,309521317409705596817253514,538793986892940,3549056431244453007,4269685152475915410,538792913151124,4269929250501567638,4269685155698975897,4197601170159838364,4197618762345882783,253900693057180352771138720,3404994012745966755,3404994012746491046,551988125050024,309521021829217316309443755,309521021829358071515522220,393660598133933,2792522055609623727,3404848873453003953,3404862071351157940,3404848875600487607,3404994012746753209,26861179837989486830780,340889142699197,393665700832446,3296967015183099072,280499716879306876570182852,297428516934245598341309637,3188794843964253383,1822441184408178196353467163850,3404994014356579533,4629973125887435984,3404994014357365971,4629964329794413782,4629973128034919640,227298716170479831587103964,2900529283439928543,2900529283439535330,4630107279459362019,1584749446703605406305039688935,2900458905031943402,3332927624225498348,3332804475701961965,3404862067592537327,3188689285478360305,3404862069740020980,3333066162691515638,2416674169685748197033971164409,3333066177724294395,3333066162690598141,3332927624226415872,26612115992504192394536138495108354,4629977526081430789,3404862071350633736,3404994014357562635,3404862071351420174,4629977527156745489,4629977527157007635,4629977526083003670,4629977526082479385,4629977527155172636,4629977527156221215,4629977523933947169,4629977523934995747,543192569816356,543192570930469,551988661921063,543220756849960,3441027209423037739,222465965343991384744142124,261155133346521670568650029,261155133526670053709980974,295005647204031185825703215,295005647204097173703238960,27747218096864454386993,295005056800169633320150322,37783111678449780794675,309521317409705588227319092,229723652944902799149245749,20771604159083880686265386021037368,309517479982482315373716793,309521907705524752689800506,309521907705524744099865915,309517775202462693835416892,309517775202445088764470589,309517775130387494726542654,37783219778036588029247,309521317301597208548681024,309521907741557939702277441,309521907741557948292212034,309513052187373504032679235,309513052259448690256651588,309513052259448694551618885,309513052259431098070607174,309512757039468324679853383,3404994008987870538,4269898481625081163,3981597723841144140,3981597729209853261,4630186451814720846,3404994011135354192,3404994011135878482,4630116075552384339,3405128185109554516,3405128180814587221,3441165773926573398,3404835679313470809,3404848875601012059,3441165776610731356,3405075402644661597,27893656907024627017055,3441165772315764064,265987294922175630145365345,265991427100947726281352546,212794558642941571084330339,265991427100947728428836196,251482546378114711788463461,262354761052225871796807018,34831632582670418060651,19797929663126354065530604550759789,267204780931709796950386032,267204780931648221076170099,552017923548532,552013628581237,552013628646774,552017923614071,552017921385848,4522104459341276537,4522139643713365370,285334240503034159461442939,4269929250501961084,4269929247278507390,4269929250499732864,4269929247280342402,516831403189635,4305958048057795973,4233759698275673478,295012584026615990944998791,4269658764196849034,4630221644776744331,4269863279804294541,4269685155697141135,4269845698623710608,4269924872050845073,4269863276582675859,4269863279802066325,4269863276580840855,4269911669321377176,4269924866682529177,4305962459794515354,3188794838594626973,2540322667446674846,3693261792425289119,3188794843963336097,2179001769039697793960267752868,2468265085219906982,3765255598414243241,3765220414042154411,2900529273775859117,3765255604856694192,2139341748600321390945778542004,3693261764239566262,2900458905031681465,24794892297952102753723,24794892297939217589693,24794892297952102491583,24795396701105000195521,223678138114639618760287684,223678138114762767283824071,223678138114762767284741578,280502669871779273676957131,309520136601859309996352972,251482546053851139497534925,251482546378114710714721742,280502669871783671723468239,2540322671742035408,3693261792425682385,3693261792426206674,3693261768534926804,20810305314711457539544,30107626648766975485402,3981522957050455515,3981509762910922204,2540126954376930783,30107626648766975092193,223678138114762764062598628,26861179736819384493543,27303361114260523230699,280502669871783687829595628,280501489100014571170833901,297427631382417280946873838,481642737182191,3981663682461050353,3981663689977636339,3981663682459215349,3981663689977243127,3981663679237989881,3981663689975408123,3945494157615572477,481642735609342,3945564532533765631]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 140126231975636795157609441580406311982235370005429677449691151399888005225723542773210863468053867816094867689097245777830497776430743798103592265930718154485671021382802837356366609820258206615804442178597875876040707979086240550578095442616490138392566227084836454153878663702848782453205667433039207965497158491961275495751523709659889310075328995289263178270226432201246744855079350872322303516258622504444899693886209007980242056380288806723769571544038275083494691109010633784027135794238579504145891677211012965474707508714112132511192178173716671192487606565835669601722159478511759811918954587613140695055764514820365847131865805516313171641470255559416494021634030798712908644097570607977869829558178904253985731275354475739373461032670529066516352617327859327549656429970144496327150960217625307163372753660171246577226697287562905832221882671635938403495491898649518362934560565532560604486592442067958580695719864330479050038392132241388214138621275845375026018419019454014790017536806344649848373366109552242298104275181929642877605756888188109918940880291827737561904901807952772487157505386763279740978306120689036039248112838778776724067053018438266952229749206665584359044432180983266627831932569887637657163321808279393827180098303361599290165600630839281328085042034634206164919322615473297175955835151534633854602303633243499099702299364327369572685562282592753038040176945533968630999273937069668743003129409704722972110874219644948494247891271234963200896737286845240949389912764943030887591591565430416285880274575057152633908865782731004133948508534950386753094499731584672666514360231645621831003682280579145150619407923438291401818230032143536914497385736215646258702646010072252475110380419762276638907390989525510649547045531071326685521084857200088555617631455793566413410727677065619552547728521289132173548627678604484407346542497622764591681604816970330962353360800782196843400197550302433011008488769102990687389251228835584641300571402908980163329792191270873852537232328384833740937697528536343358932891091749542949817250105803478465187621363163134423163895151115672790104952281534886841786258812122318578624311335740386871588278439484080226505650674636810517545740052095979835441871127161908299772894122266997344686192972503138709668928976698231064445875090770368812462899940303996503423589463579049899490752204446289963492174177369456818439239412507394956535781147826548151333356072677255404571070240829121737827331956124676500047415188036955267409665765507053631953887345230604576400725587844632559704377409642068647763127323480453313470111766599445329094968390029590996968801377156052512182523368051686176274430986430737281195484841616465316918730886876701951493636621121167747277988348494562294946368698868016678260379219981383979081834713660831686890970094612353652367464589543677433431488287482374724950302944116187196851878429293219771765230586478645104962769351331942671332700906209424045764903709592282299791160791147555159372763037165107831792599229487558151493304505863603895391869251233086853804602602431560334578951980843830948839242081896706954291676892079727222187773262514513449485659965550600374671052578270693248002291790788214492862316868581532184126591176802282886647290692349984224469577404412309534099391917175916933648699382425647439660056275549891342669135706955892406229449973465606352774373591577492862608441726692409598337268068072099799126520960583402658367421158229228376059125727497604955204891464138193128522811452983850980348586727514906368806290846967520028528919702015744173344665131405361028447664968359817747599756468609816479773555580972572104876479054813450330661701490602025164560460601720567212260951865742397671863931443155157170567259102325109642532464841942632868)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3945494137751348736,3945494157616555522,4017692479480079876,4017692487533471238,4017692487533143560,2535564777426914143719394911753,302259497161586142177207818,285334240503047360043427339,227304030166014491901699596,4143749286164997646,4143764709392557583,4143764709393016336,214005550966101865803589139,33945342142012089968149,3134881389465740823,230931693140413786476226074,3711348761387050523,288967807336567059718841884,4215751927169656349,3711403721937430047,269622632606906276981483042,269622632606972250363504165,269622632606972247679149608,309520136673969689182348841,309520136673916904034281002,302267762383909433500444203,3134819809297475117,1709724839472539217797954163102001209878063,2416686261009979831313793164849,2416695927988831702742238635570,23761586234516103374387,32173914188796843173430,267204780931709796948551225,228505427822304281140045374,228496573277049315358844483,228505427714204695943620168,2416732202846951884514156226122,262354761052225875018032719,262351219097215336421566036,538793986369109,3981454772028712535,3981632903649830489,4629973128036492892,3981454775249938013,3981454775251773024,538793985320545,262354761052225875019605606,262354761052221473750296171,262354760872077488655476336,538792911578738,538783247902323,4414004872534042228,327677015369334,327677014451832,327661982066298,340888605828731,3981659298641618556,464033908139645,3981632903651665535,3981393199377557121,3981632892912412291,3981659301863237252,4630186457182512773,3981641709677192838,3981632903652058760,3981632896133637770,4017696910007608971,3981632896135472781,3981659311526520462,4630186444297610895,3909584125302154896,3909309213839206035,3909335605341070998,3909388385120822937,3909388385120429724,3909388381897631391,3981659314748139168,4629946733313402531,4629973121592469157,4629977519638980264,4629964329795462827,4629964325499446958,4629973125888485041,4629973128035968690,3909335605339498164,3909335602118272694,3909388385118856889,3765255604858529468,3765464512067806910,3765460114021295808,4017688098882201281,3765460118317049539,32173914188804359431878,4197726519855425224,4197862859297269450,4197862857149392588,4197726517707548366,4197832090420258511,4197832096861136592,4197832094176782033,4197792495115183826,4197814485347739347,4197862857148475093,4630212839019914966,4269924875272464087,4197788104585783000,4197814501453866713,4305953663701493466,4450068853925095131,543207871751900,543207871948509,4450033669553006302,543220756653791,194651372802360576362456804,194651372802360576362194665,393666774574826,3981536154948085483,3909531332636321516,4630177654647826157,3909531339078772462,3332995813542209263,30506576349909879917184437866735345,3333017807532861170,3441165780369024755,3333035391397406453,3333066177723901687,3333035376365020921,3333035391398717179,3333035376365938429,3405128181887936254,4630107283754329855,265991427100934532141819648,265991426992848141084927745,285334240503047353600976642,285334240394947768404551427,3333017803774764804,3405110588628543237,2900529273776121606,2900529283439798023,3333052994590615304,2900379739120740107,2900529272702117646,2900458903957939985,194651372802360575288452886,3441156977833551639,3909478559836284696,3044734649991178009,3296967015181068059,3296967002833037085,2468265085220169502,2468130931916416801,3333066177722984227,3909456565845632804,3693384924576098086,393660597937959,402469310048040,402469307426601,309520136673969680592414506,287759176700890805498816299,309519841453954130643527468,4089701713528891181,508035310167854,3765460118314428208,302267467199971058545207089,37783183744840985618226,2972668238117611315,3044796222642988852,3044796200899716917,2972668251002775351,3044796222643251000,3044796222644823865,3044796213784880955,2972595670350178109,2337513710559445538330243376959,4215751927169197888,3333066159469373250,3333035373143795523,252695900208841591641122630,3044734633616615240,3188920201175377738,3044734620731451212,3188920201173804878,3188920201174722384,3188920188288902994,3188920188289820500,3765464516362774358,3765464516363560792,3765319387536959321,4197814496086468442,4305900887143360347,3765464516360939357,4269872090124396382,4017688111767103327,4305962468384450400,4017666091201013602,4017648513778919267,4017666099254077285,4017666099254404967,4522139652303300456,4450082058265372521,3585298547746285418,144901349133823219849134191889670350702,3188933395314911088,3188933395314255730,3441156982128519027,3188933382428436341,3188924613448312694,3188933382429353848,3441165778221541241,3441152570391603067,3441152570391799677,3441152553748604799,3729418120178444161,4161763684406011779,35274102256442300442500,3441134978205755270,4305931677227493255,4450082049675437960,3441126189897164681,3441134978205558667,3441134961562560397,4233768524702361486,4305949251964774288,4305958076243519377,4305958061211133842,4305826106662463379,3729365358919296916,4305896475406641046,4305949273708046231,2139414284150363155545570813849,2079920626715704056644019038107,2436561007091750084027724605343,33945288105411482232737,297427630913880183925647267,288960574339203587943442343,261158970269240612908378026,309521021829217316309968813,309521021829217317921040304,2535586537648440792181857593267,2188929472002606168336065111989,227302258882196275537258424,34388009956585591941050,222468621639056402794031037,227299897410698060177745857,227304324917506126621845444,253896560878381844193486791,261153657138559822728275915,309521022027578026697697229,297429992673582371053250512,19960169120815644304629995424491476,20770930606057578788956996522092504,178940503226575527728785372,215210638998255837792577504,222468621639056406016042979,2139341748600753815682359764967,261155132806010540784625643,261148049256180663871875055,1584749446704686358186202900467,27303343091059478243317,280502668286327467560151033,89161457982718273548535276255307956977545301993468,166828499292906827820227497280958900221,143572851384023080201666071445124425727]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5099358356503291189749844590734343724710271407859401274120241643402006555749005450457916720373889082001636433215866027546954286653184340427463181875584174150092659706599301719483926695845694351329593149782938439376724707900404472211201349761558868158975092646959608264496264189565006955165614862541992967498942395842454973444915965578438473660490748627088165093850190800906253067344639241481827143829894433967322836000198907682571696033075893114676327146139596144957634239343113100014438603628638703427584563495862847904466007028892723860697804464856166470798565719835478503773398358771798201472287076003290647877103858499171665653349209774528896672513509388744372033174724033987024172047087064928616298415361498606857573026149681634393998471385844655693027163656912960830410377299378604722053023262028296507682821347422571977198785727472508282224276857294823373286018935941185014994209595946319187130347397991782410930282255599426434441950145485822757110724197519099912789961710811001909199568857907761523040397635212281687488255060630366385299751061879606141634503216360594788610577086965368226801052688545231214396311926804621445327619790240079447522933250536946526560078778509611210866856210766059217714505833692016675750259093327128674074024185228726047225603081535967399774294688190739468424156167469749877472271855164393690592576136802547265072275134119792900343669463336879398114623265569020375154221493472765248727279378077848437688382544605322275504725687739036770077336388971000341346742436077775754664409041689469755541705562210373772827209013450213683368492727688218220549545309662223197065600977848603937633910240731084972323987642160823317637357095033580959581788995886841983026334213006678697555803566345273921470504804728215889832995824138104059682157900867069681579875475909403815924510809161036779368384657040414277670085402749312013496972425014958936685839993059040127582071018847702968890975158842526057090735666108755063990458507497761144770950983346531034754765563285836919069381348486004242259058862473265815140863595614836954332329623024511168005375264299270157764452392653652436914021448617440802988011943329172865405360884612589446821647020151338147503432006951776142366701591760762780940289995010748947365367802893768659976981985285458490558017689410344812708056847055760027566860470885671848543963574447050618794527579031427673511223457326742318711236113302217379922048324986593953817690583686129631874072725643926595398260648358886894416347497938780124473111080877680858185356719350545038696791746939237531534524489222936171840445387904997438634223697249275387047171447139950027922903768744188125310416621260112866028212730432536482034343338310753298367276992869366372447967000092259608113068479009096169951170592611287058222667090218636081575785141500220984791541338636887450504656805917302077493036220055279862447025759285875789010138997884437854780198048379547360584711476274668139169900955766131600801222384965852972396865764404846459943954528891631292213404756594107561017861002055582983000342557854123779766616189008069347411516783260468959201386478772346548755281305465483568866257771899032416512396851369203233323230604030053921772054241999248929480329243323386370512128975018916638226533429837973094891743258736824935798212162307721727347315505866158466761608735433821358287635490720717495652794715843993754632108668946056759630346905310427667321412768836373572247811114569490552481908798650535670154524936857485305918623898175431752283996732566118969285221388049238000928610848035007019585503756355553723124417001787056476092669181661462288744229573495853377984825811343926847149632798817215097988262541138283170936364376612917034986360317060627111131229874038075945506926705496955995212878909904495527336149335722640144292321051233973989226514575809722887964157)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [143567333845580147722294597092966443012,24352170440183073253382,17931472532025100451799034669967372,2060181287704068120257170515982,17526062023222714032383129681831952,261158970233207414619777043,227305210361248067991775254,261149820359863701973772314,261156904197888751336826909,2179035627817570763241108285472,1393962747637560196879402538445858148460579,538787543918628,538787543918629,538787543918630,2535562341126368820440664418349,295009779653006064391694383,78926798092731254358383791774968731321350868510770,19960307770096206695849335431407668,4269685155698976821,267204928253599367701538872,11017771451604375563183123152392434434984028219,6277724370165843471061116714369653680199899152738939447382,2139310312545325496947902654553,1214212565989171554516357263764506278504539,571739446144317657457565755479403463681073711860557916,32470161141624292911198,295010370038774063212275809,261158969818808070590867554,1393942805972002060325963785051956774316138,170159033932141251440337205470414121069,28041321078955369506929,287757109908769475543443572,20771623968550035493797628031805558,2535598631334360073257549310072,2535603468218824695829374118009,20771663611648611601989458031814779,37767556090123392375013476234921010822441879751604985699379330,261146573588835516111661191,20771623995127216659456479262943373,295010368723722972020091024,32468071220708540950676,170161468177813165923924059079623649432,1393954106114065040293544507804626042169500,15165900695090572202071140444275536405828610207,2367204931050850553443844565152,295005056259511152869812385,7181498804399222298555642543334888899311741091,208704292347160039917607896424129570981,295010370146974803480029351,2535588950776776772254004553900,3723985993964836054261940627630,75534719933221490721030298039034859814420884270266329258928322,18466410983133816078737676939245760165234485444,2535603467922793871796862068933,2535603468218752640433017268422,6277850110828690433699075037393116337434977442547296250059,34536322565486465263821,34536232504485276035279,297429992673586770173765842,4269685155698976980,4269685155698976982,4269685155698976984,2178967919116730649118830897372,261147459050506075830659294,1214212565989171578701220453029909023631584,4522067079435593953,34684058707055683250405,8519837540881466072062855913547922577394641126,2535552680641041085551484872938,2535552680641041085551486445806,309520136169463166354860271,2139382852079341359376980781298,9946829340583293572720397951166971528392517876,265991427100947724402305269,1465838286044301806773513758976,2535567196014765604528758204676,2157006383066541770853692704314955684774233318757899692133491578906888,1393962748205616195613820747478534190672140,4449939106989615373,265990098719082874792454418,20771623995146403237001125813037333,309521021757291681923475734,2535603467923100116571523131673,35124870803259837327645,2198842661361722366229431200033,163513948826649093879038051512513997092,81484425958058340947725492758567557959920558680358,15542766720535788989120450418814003849437600961789792673061372013239784449697833429311,2535523666421370264075031685443,295012729672812405223926090,309521907543375366842165579,309517479982480116350462284,4269801719767411021,35273453658931121891663,2535588959633141468272687065428,3765255604858530134,5296687754044234883742220868955164003833749231353295153497,32617572777710674946396,261155133094205713235585375,2911884889947626940636377535708685324500479408914189570670989351725410,208704292347160039917607896423324264804,32322586938345965365607,33945288105411483806057,1039986664815961096132271329015916470610283,2911884889947626940636377535735917218450124980402369865914952771054023,631602552584834443869368996497759659850534057190500808,332092513102281,340888605993418,2337443590205144230533671561675,1203374710312257269111250470981114002188765,13738544073474069125600190647202798552849459679,46807490056940041670801273454992133011381842528691105613785599]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 123811149696752236982748690385455255521732550487496709033250792317003331453743208894780539147681225071271158765383794461313208894330443530820729228908329026595968895167734068743315466895313923256800429922743220254320189493224846478959172437438109616263744179112443713940189994310221986858900178886712702263305324242325329653064792506949079887357202338372880126318314593080569501764237524318950597042635322191422881596534561416708277008016883403885272961178496366406385463204833523192702838982076670767241783868758756857483402750074522211159883347258702815285803955689840835302430453035183508042691236104280094568206338317861406035223735904410990395136738577797192365260590003265130909255151110586990920221477440091271099776290309527969090640129807164527992470245302390315990497956369790582022232187459668192678703248246548506791250715599256850551764838378469822709223583063984340990346021068747472481329623101106663643024013367495719808284559633603846574230425642138686657884023582377684129082800834196945137114310255735989621548265535759790130653903519989229931899184185177738056544784803812861655280213851761411320237391280882310681751279836749817711941434599539423269133059282046912856242805557585582477160964722792779219183437255392849945354601158196493100174767495535294466120999269489775159572305999871680739700703982565086956491316359989425825806395577553668417984578931888651855638568777149954747065575424189702530902979716929004521640282366644721512525504702857244444003609463744932730085278602509608526551714057384140805275814953455893568171693579517880324064478151218751948308060433191033322940094641282691529317233443076414454519781038202166052612559169806160895750321162150180337975243238736113824871586710826211550124634640384085786767066522474985178906022700066681063519116745542159540358660684453570526869394005563179210485108903847719869014754280825196197079884940118127550657626355629434795465988286966795923900345246261351045132259595079088575355567529406037751652286987228158968205776222060086768810883944109373664234315709262844135961113365567119380227607166327514207073699410430805496439250822371491050727276516061173100273323032247184939526526713689188159943035939797111777424666174314874104974729946717490987292329542474795843060848704715128196498661139615709010199462725371659437592858180644717239075270859883748751267440593988784047042023656140738751179430725702161462787415654590407305230798159465546486365692820019621574400208868650777379192628959300056656413345263727854193370075545421532910534277855883357270049043344635444996743067608909857383482714046352689031048847588164858762783961963863900200891314168273333597181658785724438039045204545748476388075625664683118155545649665138931157187552266941432008108486585677332771890120269523356049281776831458453253375044296731145994539779519487956245067122926885763380582565412728913040783403637906936057438192850040879798046931057434754777306583386070144003681910748117820654047314710263106286879928414305114730050672426855391322147794315409114935779736470765337081088955150343241021080344149947848725357454163810320682664757480661455846135462676291378924009191228537086547453)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [281706577618392367849548290,10385831768338971542009828029901317,2535598631332954807236491749951,16877005108871725987103547402496576,295012731510465780807543416,3723878399419406515654096595599,2297877871589615669211180837531,27747554584446157073186385884916384,199944919295826933116156833089224582046284632912910372857840516961070171171497,3367337155829680722555200907947,17850550866327872476104103329409712,1393940811561922637386066330777558029445812,2535588955499953958034035714742,2060125674460034647933258836663,2535530923371389792445954534073,2060145021258005555851467172557,36454964027177931057889,11419114137624941900703133083550569778146454387,3733773452382399262263991380889,1897336630689340682989493776160956852726789354472406501556778955621686535795452923,1328587987434264795678446205322628918979583]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 511275399743113353986347014053601498321904742009861757348497575978481023576683655432108721907405493338972419006044975038918633057288497425518976501485344966548623900708884441180868203306367737830092312556679125022606289811215326444211914118147890493832885263454790989747466045722871198060355858529708522026033239480764250025775805467300678264723371154681871529798006064141267849019842258138647057054766837981248414893039535198372733225025133202263143000404982372506647797089189883236196715898393771266532770214129092716262195975174509750611747041436803928795980581813996274266239311246221285683828669314709007884408343205803496114352723191552987195838062532892002890967720264816659876629801085472477625235124131092333537758097412048029706564429795000154347364025158302717792143088352157788015318280815963086572845739399560406544038524174443148391509498657745031522006845561227844404258165441793881650325208947069047168490752504232134227565219585684102226486104144714285533028713666175761545161824140248087013249402308532469824514831189643807649054459358720407969472272745246112999321734544786266154729884674044287806552643936898682174989998589634576146774868478270506133038615342252516398585681735427448577616409275037554045873510547313002773879991336529289972976577946186470359097878385413225858498006437469140233894745995491263033113793315375241699781773387617937924199043788225733983908645893345903203037978620599920666650441260904107559172608322809434456683039911777119374445265007365441192673943268215373152293468690033621896654194191420474570141276743191276539730015752117741412894077339731507961438910062411738363156391035004473161113795157568300199153584238330237193562403251770780638261345352842737023886425289048703709775551583651764993406573807623580038800631041161010904197938172242533062586620978139470520567263558097976905467465020378057619497599363027291737612516657686417471041512848549156944917376041563607536277850258181873145041808267467205897801501677203371905811001054467602815776535778233226708847862719588013503565587313169336653200962930843830340680395075739635273446515288026575342741943544953105434505404714114194551936821894912260480134464441528512888204720259802670507282918181594323380671562975140458544853558017639578654013806723163739307142165815206046650939049136358815255926986695603584022551028864110174882992546716221608267628974109159007197365932364193888811770570463317385503570539405997081297426363980990286318434626432194003329574951797154288576774065433856621832258584701224654495555613332344218380890984137909210006634142178659177796085340409026420636271960285962756321917495111793965450397777269055405912106935604213686970880460888017304711291158928861781497880404177156246235851128336586273945518268256821180232986148238685896545950733873829244299011963534112404411470945897254812190558077861332600386257963668917433655640360)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [127328105911149186610687960103488038674507719634310440291538073877164101368305359905762344,261158232363391692902640681,30254461931863394757675,3783433712218764044866278075436,1916587937562055419904715625452750540647472,28558900489821163078004112812977201,4090301387899555467252321823795,314317084546943696916216875559965548675720200780985166311713484003,28558900489821163078004112812977380,1203363411144443282389293368076417704144106,227302996751809671010331884,397755486299115418749250809,3723878398829110705291095977212,5709671415985387253901048933450120917836377348,2535530924107241687664913034523,3397021115976288838954561252707,1393962748367885433997987246779476648930665,3138886137634638698635008615367089020823284552850267581802,3783299521305050677263940300139,295012730825764712262675821,1862077027363117149589393517938,227304325025605711818468724,1307410975825811763841018506619,114634501500,5709682307679990254751434010861310572780891521,267203747914057069894872451,85080734153315734698410127704976272779,11419184925000570179506708031067646754269441453,285334240286808576361901486,18743006656268116523824427928137137,122302606976210525231227183333777124793,215211524946524076824604091,62868275123024976572198335,3763492480381300654491941318081,227304324917462142935248323,4305947072536489412,309521022045592425207639493,345590870478627390864385851077348670922330419935381434546198455197790770441670,25714074034495517484704825956188669729619384581792610539154890,295000774993570393043643854,30936696238123197442881403956954751402657358011064552066788853,696982703330590957036026642619962600992247,113022578168,102822030841,297427631382437072156175867,2079918205322091903617055206909,227297535650846334100844031]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1201066559627260215640457497446078469330333995095842225506617353667347746309974210754415969588961876440716876126084413938609744296785309018583630442269238822496725271564708871928654407773680052945027857602523712224809354947885731379393518359803788865556438680836648687650491530448754694096717627634973371130130349630676834126308344703645962270196366116186625167428226345439565784887232184577535456344638960836534785398679053847837771712078171977318910431831305760865243651653991084838046596165089870415315314437539204190378461074472610526309133629995634615261289805690882817139258031963640107757112013570372381825314858291917492808757777196836374946036850188995015939827789639663878185516777738011727458382716109881308222740405209996903196031321092957031486928043788912542895205272132723956761891043095158412056896057043118521068132386736427916836754156490387763774812926059524135807024077907880315189098882622425550686723594319261844718192538269936003659338313208977635742454014151398976826526668631826123703722678721528679031755092738198915623025911301238715591005637418280955209486074736832756774899718290083472269149033129199400194093925800839784444463726776935787119557963482821976990849774704840938157330682859334239722448344959845486982910190641350310000225059412273995354551698634912221335050071093889380047728687406729934183959981741331440945607366223715537521676358531582233144905825602373887219847776014915471328213095667556915234447020516670123118704682706883277407156694588000278254685569957029707536849550287826585437519815007455932717357493241190497914922797956907258188822155779463668162403018356049319346861758839413593172076780605592315531565244858382738591223938498598728991753397165090235909262195102894715671107967019460732292547931704699772020251067246690869340759482685352526203597562604803452311907017402457478311092070873735409874276138765778625695240778090276686119631954656945274723861496156140806167892447964904246834148789213518228374846970684377924655992122188330360529797223062917876219670479914563767978896572035322475118608435055236941159048328056522901944680736113837202516459639625321917674435690809064220124447224311450068547495857299036165588356740972950018073817147202300905238244814820613871842739284503581042340810852368714636220618587048864919666114189533222713968884739327060892261083757903515920770177829655813384084025484346017175340235835893771461953573132883439122770632263165146313113550645619078002178649164699137177066461772592283095128655023255428648187909046540133820793776052309774988121812625478497499548400936324181910914999489887799454552168377541179874704542354555399527890813247499891930033152109080918996331903023314214671368147062152708666041737245648743667988591448229932246926008910615084018822143442749384353147126301661696799202389471445484272603051760252319529304207609817534062166679153409870889669066136003402567782724731347866102725566165113442340278827752774678633872254002279146918013463867911330208)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3138886137634638698633679387371304104950380745789987237387,3723878398829110705291095977484,2476175091301586310109243387405,309521907561303985727090190,2535598632218290407782499495443,4149729768505872302190252535351,261155131941134673973358169,696982703249649489134464017534816590245470,5709682305021128614989529231645237304041156191,250273620558495683493506659,18986494603093320319665847245745764,309521906696472113339313783,696962762638974782829834699970739249884793,302263924560206647998688911,243560388533080003885517824270982286686439816722667998364372709009,1725640651762333670284636090224794700337388615351383320898419462123171,19482031767178800017065,227297536119247087384538795,282921259344760264836656812,843988009397500809115655253593214241550002,1624356273226471383263620116157,1465890275757773586184419421886,3773388737842498116878146023104,85080734133473633745173506402570383252,14136286439809774263901476962441797381801221906207930838220384541639585714,280499716663134092308688819,76734724053586189474165317796604243563971236081597,7771602015088893448002117055048807059087158968733527060827689997609909218493713231814,278641280644151880316932626729351228963473660331071068129447122036852013543371,115805452528165165257660304217253240083380546494992000081110610077860801687551]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 44467667429919569965104628032097278099976629065247463365208320119402801388338913077444603264456226661813555169469737978515687777522922291987086668088527071098700349773392092081159633619188375662939593953530519717908722209164296214582228339656024300859588261552267065611626228394907181915889128931397659201911676968748912936552850424727657743730204305027758227930094314030166312871191658630048366390534683528703309397531758373056193938794652390940543841751438595382882023857014569205194713804167292558151797402004616377527098261524594965366678657379585562765924134271812534539367390019288060106565400702842072481476213185044599663341718206009189954711040726645099636873470330343335306331377613543683429888381030017726138305541760877046649814336908419747062893915318727341283815532928510708622306664940289581053653742505112491891227805976233208620690692981974253838746374871967230585216240837439969812081815868837933047436040075826896986930174035405595819887994252179958450752458653121790026395935616992881658713286550303359728202181199973873116034879771480642104240828743434108757256098831835199895670319468734651148691553474345657804262928087806762820783731858735781981035187117406480301159910582302897850137636659407015765313271464304599296864375617487762462989149555114183336716232632749369396539189691488007557606203441252382385592646934368641714062845810003136671983763819191020606972855023644693121707541795010170077608745958171507200567265676290271091193932575749836031243547164440297681398888515246790848687906867303570646257096419612741823673142494692731781290989942742791405995503028685698577254314730768288090897064738158564060103345155446070351025655101096218279346916110722631046475429473381651601388512531979225185642443884460224512782597828072600707568410386001192677240817616727284942123536126453911056576572365756830933089756859229311151489421244415413335490031011813216459572062115323202837741690183146103147048069882194207347703362671227832357092343738953432918152686123678566818275758303671620234519973472813319252889746466757339370462974355531579005855715734378750823194209031729915659387359318938520952715397085254723446055397046143804429750727377561662068752562480671653838798464854339379431495269216010598538899573919313460598131123000246896461921936400014101213014591842903099066640828012948113133570972000060198735941375423369582027287637486202076909696546546202918960562514617112407208637569018563934651300639973910337684209154124017837681746868156228054013738851658567876452657987709781436168583583326860928187762600309620264799034727285063344687018126280699320610436831526790071018743238989216138057598797452553521298017094765911528326062903716786612810240449607258156662356924967604512498361733888759862988030893402410873259282643240158991024464513118756874275102874148036928105132205544960255433574548687195758998793285104920795993898578331568818867312390870372)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3138886137634727983296865269313251306592871123985155371008,14136475192350151590418037598494596226281989217968298959002045568270872679,28558900489821163023960917284532336,295009779274655323624321163,14318407023388672066668227715196306844274274448,309516889110017677432467601,1862074615857860480610784915737,170158709047117440191325819968521384220,3783299521305122734864689213736,28558900489821458297997686756880792,27155877354625513435549,696981373615767788967665741560503438684623,1725620903297091584948179297563418134705474238329820536898786775151096,33913100087572523981766689873867258,16949263332256889355383922241006354683684073983]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 911047532321579342786726686291548897591309797033861311388585826029896368124021377997931232680146556629188623512906043945112357108270150001177039826565563870894402535035635994047391321013679219560114235166804242669240594002545749361992179855848734162471418893096041426777990551099116376493297358988608633794748101322299810869837776469805226173638504832755538806811038673879455793735271585812960942718611290776505006014934316649677421380405544639516000048381730963057820235397845574328107733039973633803386587899782186186009118586620437150221732202750170965020311886509598827355544483620244709358865468110745204449173116801027363205267730227538848090624061167835209616141859916955330960595774106114891504556631147924123703164254917185039265514657925129562919715903398890480869500994253649338646973298693569546840523921887292865745376985818184171807260327691047003168303824147422108739475321062438813514319114568171637111609662903272338175535393740173906765081801475182892647193788364508217017223098504153301876007729659359698307823139486068596589215236427495607711968792406688451834707143986097854302572872130574291616838469925848096836341639653225653722860135409546832596737847257908157042546295154313214416100741327374362100179101068411151185945492599775029601522167765413318411596008924952303266949509740944810091062121319038762636029155503178142669635201722856586119314846088326602295524014558380422790704429370176403688484729656846378914297837495067484087410465424748039068707078226686892087657217405857146115696984810002503679129706336214750420771363977101701280010759846205263737740614297876739788715678593306155991718851782826231208289185230828794421574137251105724146511240919566012660435646769853846494122589732392819293698062033867014123265613541106716672420563690687650323564779915090308044039216606974089957423913953711199795520827724207273503639946406754693321855118367792811339550708319545945191705023764082085228383092219102133444258888188814028145296214711637396253037186585114528332891763860327332596292756541539670933493084513830453175410259486977878799733832152356010792873565112010339243953933569857659249332940536069138767098704876964905136722965920602136251444961644657625844176735699999611264783563570731423384410813435016147767035058469379578492817833944133475937418284462200983109360847677808712540154866380299590635648683305511444075816962705852875889439305503517674486502242633165288172198923014118806012174111532213115527523427924136585884330703653412074623458868543401734270716109931449861067529890413228224112705176385882269698026876037565835722436414613782453123992473019415721636367572973005393002631446264588916445845738970353459501936743238851820654681712444139475173627176377353563347991988351975483090369500980618178290783786737539055000613675030328270596814345644505419096284212123676945343147984594278)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [85080733846266708632088552369308709379,1862084287411306759111644623365,115804458514926610297248322736995670105875465291983182146103486071479810011676,17850540996659252407963183596745246,146231631844632595875175642670782001696,19229903306032594525466783772095010,82421223248635317820916872275483472435,227316080436576925349198844478668714553,227316080436576925349198844478668714564,27747218061667197399693,2535494646298489207807038861999,27155408857102856106673,93546631851719430762876011671654853833792820359867,93547078051767582522187787124387058048439151375042,51427412423214623895754581127880338337897336591490148226446026,25713755239503691639211480418730300996215064174351985651790592,210650096445813621924208715181604581855309297002090067326545736455,18012364437589522808855196717822729,46773672841240030015606917853222525759130304394007,658863765047480833564429114803056401855260,2070073923553399467178153259825,2476148492572930182307738694451,421299389349075267984132935474863579123764506285719335492242912064,309521907597321788165469065,5762560416907575629044852762632247125750012097527511135163,20771505051339579931934955896976321,469077976774987722344510402,200841041178749593474506023936894787385807863833940394490234458247653102859262,3397053764943492860856513475583]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 20258938480388885772468245750211495268391005006711250439211883780740387175333471474114596364531549848442959679379120466583194622685320524018330690625740410774405683059052218477671174630637460170158071437576563150489120898488632612371377877849106075339334426853207981497448563874404380507875876591363093267465032204092733022028500508246411123142337743701396452307455851272304488737192011404026662551390183363747602112010797912625940783760270389276035746984597824549590308993965927142976690787845530703161798250506049272760047645707273021799525243413910088780287733733719655416956312569970106893060582859180693632968992080625523179894516718856347527472044508396065655780827794547656285649152639809828063114367935957460052717969271169841287124850403452930016674558849889119057072777315966692989499050656804955174677408946454267665258116180716644730423082848204057675893257499475139295769463243851000103231804617561177257015683929809116176413663913329105011543495311274654564467454550019328234082453799782428606090448487272065579745194023355499635999601790042478558295216970150763337875149866635666231017701657242332364563352965924365348299282601891963293782423175820572622643914479528732345375744718504469262786139226424224502086035107249699404128909370394688862522514983090049667345801570170412886013785114408507813417877410302183157717560421501966649037346914544899320366294063384349229377935476113410436692278528065382790477716377988677706715003286058743761652956327540620508352319866170764708829526125387685515842703510775858831103080532700189274292640619984584856464828489353877418234226243925817946992677450962135575832669654667677112862927569562297360215188639667833849171295375163580206884376189404823164846043100893678587138132713521744873747704272972871845721573976447566563322541783784214066497936235364114158509733122558707167867700091240096909955519791680487458274328812767008237506340181996057253933431710166478336055193455519622135678259174079060247040203041173026409869507438071159539303846904288205892145905838501777030633561592288712815354168216439220664251210294983752893780522476885643637834076078145241306524399260353854278911755107533875442070118978510392213728116663892790751717712543776370715434323390434924074840647041971786196350738807202761105649633808079530178439242623925518505267625828947826007888960343027672174149371403219739563447380667272708732899968353043123962388957951710955791251223872740971232862213579514516944619148440582437946913012208559213007306813983090890020513013743118599493849933356341006791230850591701355680575344310549817672285797804348860086494042442042412699533256841502188684803342163910571091529438237135367350226679486858153019102900996962835609679011164960016774645822010297032389588718989520709968161247577550267362132284711825187793674943784829616377664516419017772123544422293580516706834553471770520919810325208583846564021132607356)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [204716121522546432317279392719275897877,27586226269962689858565979925820492,8251945478917522665645625362517447894324884562,29075095441968912053361,162184964378315542895138662998074635378,1393950782881340830642710631274303458817143,46605739850488088163911457632454597060362032727090378486822033,948670124154265311581724684541571927464236258178899186955643244471304955908732091,227305210901653616742773949,309521317193286483294434517,5689006617256674869731608087574795541781505175795784234211,1007320886820101421965167302425823148815603,5689174235052806355339772103938530130765704239896356238583,2535596206102581891103826195712,948677362485031862321061206195197430045840013684900986436455010306472308669297951,85080896432399607344208680686349727023,309521906696472116562376044,20771663597138697861373962836718970,170161468227340440968850270882579363196,20771663597139435731136911218783613,948670124154238348342642201306168575071743837529183899687756916200137869450425727,30830530401702795198805484865238401,63665085154056754078812778198552345558019620761285289254905217855258501816219305666295190,9714293144823510266625360032550327973304699996000084793647716849612664523767461066153,27155408857102856107435,70910604332839820396127423229596484400710901300789267429504441,38873129430841062361678300125980405078303214032462091749269187444905391555,26174361116924779310246690432892357853034512907635371999939224072735995357,401540878169342411137086210853806458864176129919683607672841352682,20762178655091198242955215945024868525380247072644680574576802712781370866,79579489427572808681858919584851259231500736418883774286992260784823133767172347742270975]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 51664680586251313758383542820008772738295631443332499778059507816676267964949423552839998845596778798273029383999812668303656797319812847182043478660031825016875995706714033975540017067496364981748726552522676603232166962108303779127176599601364536296136668163318683126636910674247648289150387628267179541882761060053172361185887732333160242035219387326075284609531078056149411579697214198941744687936284584838223642078091046421998272902431537364753751805901729270773744905791935475452613861605089449271251941654269827652041982283147250141248616061036725064936285729425994429881198934328941596678450815390347989374784564805898810017229333389666926258287907329203771340172206143873269257847359766880827288554649273744310702475034369489565743194860754620677746330919269696507118445575382587136417178674221882810878077957028580753467720846994423438833884940311201615475571468008592201435948089629499103665562039878912618885557152209642472341599060380164500792362803832139832714464090857165707846177585493984790775145390558909994560781123349649737967605502296891402593540005454248519625510661589139073703947584220554733330318491292819009651022577196623480753965923303933277279332152323894514602836002754899848269992993516310370582981445235110856877653290891549290479009228147508585861796897687453187021442252223715642824283490114108183274410633059738608218244159998335607118563534331806203909767977951458272441346133231928449625527870786834543436500597139807471737229509969103163566340871632583450752241825258817519606416731740455388091698370659636789389763792717385963697525416108328864700461019806279702249658745830913526850331711663494906626760017391676004717611025297789800194538034437129324136393127727749561019222916306496152748658449044534604629506712889332514987926267721505172193496821076823322932706326256850015967909094625649373054820519878044828674683896198215751163703833856905250320960189412013892766669603712233461594904589464062079116162376075170614890584726203698664180885440221519962166031380164369547154722134104911156019958990299129939529990609781278401185394363759420923638997685904985763827270090389133130173101631330437515940305156046422210089493213817011110164586952805688123593618704363317216589742506832481623311460257511676214789408281379725863543672054586672269774289352495764014382813955096113310243984629380131345785409659754206424616314392200635296538852369905518528276721435768191183483429618668830549681376763021572809573458505647010624386058732984002255670354481512249875925347101419610892876614583063815418393904952343869506618313570150296710124713066000125804483532344134454325217605015526773680439144674230815947294879855024450384231335362684041825276873810833520712233727722642043631341904127304237126919114494253120292168877197016410628049992164526347725264643149506666890272318842264230260590652899736742219550446887398435409324984490398505061091110837645)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [27746569437756197058110,115804458514921673381670190589131906093128678015088360470948212648445229545046,3050424500902124420003460167256,2535598632220308038011507193439,27747594198527414205361766840186475,9679214949693342913800686883401104016296949428,1181544793663738148657310788875993163019968,93545918293216596827508197420268712624887538693860,766326696874148998053924830660098722570906605198292717,265987294922151439010510601,36454765969963087640331,170160332115212391907878313500628924181,2179035620733156281831045216023,4060590835221856577763650647832,309519841453954113461597977,3050430553942991833956418369307,29074789135630457386780,30507051718885703751330304679917344,29074608980639240206113,3549146580727150370,17850105160760309445463618707535652,115806115095814456548961451999541441801940917511385094944709436465758903351109,1393962748367875472442148667154574142256970,115805783811989810601899655131260052504719199858154430766154788664596160984913,309521317301526822622410610,1756504493318965800156527481561956644013439695870477223014557024293596206142207941,118374466255403033261242944372396668449342191532553629085205805277344510323992929268545496,35777037603978076999377337465872090855800004508073274100360844607941146192430493175169079201940916418945134770175]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1103593430036357933552894276761135087773225684133232488688484737493709774182902262341200330008614462993811543002229532448356233991926719795021007382249749944453292737631654780999148190088557118283833085106796953143019595007243193114417551294771288024568540490091721844920569628016793845661567345498658009326188913618817106557761415106439045882963020019402369655042650848302135944859841861450648419351535227910864765126738749256190576742942054262596308125507808248753594104695831588041348535603905034193950164419926387321374426101528481735457725397538753915214221564681039161729547810065301548395117205344414435597715692330769556247880738882271545526897075736650125698737266447803248209862438281468354814473147474723515064470455241249340953019586128045749018060191607235640849401849125408369601703866059034228931373898279894860068611497534624134064381588011712252696870354287157530646498245727039663613960067552027374053159254166126084260820877152059116767888959121845126600859917088305620962948898171628187634172869705231094214614926746710143554071959047742863916051273367425657115916964315218852686139473649264824049821515376936065221544829137082038387779017738471501109174614130848330567642055203390438855899919959040044422285092405750215004288533362243935951021208497026473489145860535327833111466694917874292231142830492949498026312706522612458417700536033843324206451505625183411657989539777529357754693588013514496204480557902529474456458783405045699432851531482689717688270395063273614885181336456991970264824258968515968272257355003656136179944115027089476397258838559542751096334254026085474372127617396029948070390967338129209618366262475393844336476369352445288656178284502064827766153306241179750014648483882990048556343349564877509785741217146635773698959154504481328140395216357375359326969603177811670057459339797013030092043497949687115275496243656384418853712045368823577514164242672870429774549914796053577447063944336443921034742557400858146697653724625675062129747914856394295814438138387965024245160684085579521817404458810454496302556274525001465600439245983323007693917528316836138400167862756782585534285579294282693201646603753955676280953599692689659645188451993343734634532741667977719676342749450991523818336024532870182780823564637398287861419942316271116784778837890133818674617977280195927039507161634372908722929428426190499912359327628462324197160970623729278747081633653343846871861394482481172133386406731348627344574949105320314788166858123103416552143245796695502420334743823982325727872365433657296449021375813629311720562835231198022482354403687763985747025782151630576372556899401934868620607152939174943060439824377249206143475418968501611343461138365933377112057982616183230875457919097632256904134641717172853665305251867786205295631581453838514805767048848339201571506872673649399314175181665309444437094663755944985295443973932861018861)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [79291638120817755065834043360287882895715547527210,79291861237167410569023158509475629259849877469395,284130922385447976535472370,34388009956583444461836,5395033893104598703617467942593711546035294537277879630124,81484336727851632778955808289993254564726821402958,14136286439809774411065946947330381078172063488085631436735058233354500498,2911978684109128760444796874835715279788633099890061169259543043127707,85080734133479679407415410038395648412,5709671416650001142851156340091677618335431070,2535598628086219735279078095264,1307417024586530142936145738147,28558900518836120690575755425921444,265995560072326957819902373,28558900489821162807697973338225062,23854160995411485540974436428099693027323378443434586230187496110781774260,261155132914114519732599222,19482031696802539780535,36962713904094410976190995691999385300115403333391640644696504,880091058237819343929451456113124682162279501525280837005267758893540298870033364219305540050,13114378724065711258798891243649541247863684348103540726312591962248801039014707739094,1637958729754083069593605547128642950022866189197878584279404856694052631267654128,1600877213715695864202495640534514496516734202324444296362808106302051332835654143]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 28271812029979917369052716984108096862117231313117590653529553183956460628816215108545063247039889483125916178392093878046672821628815661936745919431211823220029116114860699866363154549138486612147766613470514470099191359931629456213531536088860813775734007942987717123191335798381070853417055432299253080460058201564657685832089743859766495535910285225484721307997199546705559691846048920425928589134977979158360543904149601043899120554913108214065461499995308441809271001107874810521612743512538417569350144981266606923606112379022034193324697342028534055304054910577672577566760013646212150108882900555275622933025752394833385958555264026382672921603981904441653710699090931016586974078725683676987314214108584663086603795863175291200866534753113625779311282100438286503504203614252387510187233689704838645037260861963899183583252855690636140924850485409750494513204353491479478290239099002496774466928081719332159084523412000094036266453161661954062806011619847467978391926403431718193544384819729194251110280693525152707874716857118416620963343565263818085875058947792499451493215712912138284720818540989256055149123146398268379661652339010411370253774137070789131677028399699260338022045712351244161689021311571252332468690880319589875976633442157028332845922114446826645685982170987973364344748836573195547136891833804130271620639570524673425523071567409400800506389075416817013606150498561389528644262406074671977375993098012383729766988778728443421872615535316712486051466280044357412172920666663199567975602112818424603392363203110198424991340980410485644640387047107668061989662768418519364879675020935884605303043975655729583686937481383630407063036495741122249347513917574807275788870598813629454057809493368165252196955843854855267303518368501482350526474978559348543537815062883668251316656775093493827610707703007578371398248783307823202461993080295606367925071224438385510565529639450413317460532466339193111690861098070531398631838918878149374501205905522500611707718453959997442324961067013446488165781337541194220434200740207056361761461225459300556033484355128853105246895975042552462640839481169117142280384619732696642596340366079069236631277374683925134534262880903935571219384761353495738537445102497476405408321744012099840255547698927571626239473421720201637217794076657874675601459957994157512701769620350533796234715294798563684165925950148403762171472411133220298031147979522876011349794350356295054469510767210312682581633735505068101156239723721031831567024672320179417915710887104886325025423574480552986140175991845997851412014188207130521638104342883729460470196113221530129605596436154995888629453943379500272091519408729403096147046920547781395228100991591107506082008267982625400114369114998556935770401469519175922374017354713208084902410743090267785742967018562123581711333629312211882981192653352124735329)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [17525824290380499710075414828857874,2535596210234580506016970193446,128621778704017954123473305531164143236642937551402,46773628212517074228457896424602584938600830122703,20771604173594680392864454817102547,2535586541190810320817108826853,2816208364499538223740325801127269824285710039294597159606296779197946173090577214,2254111490804156874202529509173364601469787,1725620903297091584948910762011374457015251625304577288786501144034273,4037014509530871277794096514310184427667432266098323626098418805941230933265095318311166114539782983355874296,9367750238351931961673881515684724932446988650798666103804,10385851615283154761030480879696893,2307751165362946516204117834751]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 8856788885776454734846108541073175289740469059046060109705043805030763561173665825672520473387574832723265289606838651366244962529941491711778967447047836037977489720457228117719977275920149295649374789759799441701077984077224285571139746153685289865471921277207994975726265929612891316827197795252286199603433737812783247357121661155804467041990737286065319696498521728006892686049253719250678977108513174707903755278476642283732758396509982792013931171058289030097917352997358505842519488636445498083332501582009832289870028779099951634156797680457230670472531782480941812541298345863460097572262235561048068693010675616249648800122171933921593640151618792167701041836739782795395477175177484710927862438622310368590244220242214728731049172924099200264431387353212693996028134268750107150820520767267814688660385588459123151359599099633173648572688836016063659017687354584582889245088321448571250335779795048387357361208095404557764186102837462753681900780972307682875333418129185400473987696280646536686526488284243150842090916659816918369865470730710556181657665713317561388262551931837985652168725151552737396198483470756472428445673366630238042829749686893119713471217240453469318643847205512092898328572954329688489390705932454319690991677980761514709806489510481244005080222327175940098171945700951579890425508767526184103059941526685111890218300840920593242230783526539787724320284055723247754692531519073833447967257513321753468211437161409143364699510017298918238889448738021746548512996215580739982921293871964804439004600535176906360797684435895348045157329449381574957230001546201191107419506808957077442187857495366207893944421378011256073775015557901609869858150057340516939690537065412758548172095581233223851838887523375051031020045006968609228812900277430322072805111428309169981403864149753282332946064297228953615898846634667475312873052027371009958421839525523563270184270585758101437254146584065408625154511330222426518986744064520554616964013495477866623909921335028924911453148530950412687799965257081561493609791538552998172073179963606354805656335098795717438821218614841198875449141355881408408753629344756784332561191996899074667635071145925367897144001792528439521577460901042114013403715671204876172463620986123276621900659925441582487720139485238503550488617476877152017524307450403962188441227611434668114659910978865328241194546012725447550218876842113309765822959548781644971074037991711762727850124581687692207473311114602524196357147808105321089313693096875344466760856924824535763740741318212128839693515122047862803929088816319461709652044040346806320963944550205306973674477636341516578619749190199496128088286993189090224833626510476029157099277713787615991018851317794522915394449986627515205066303684903207241852351534239053591779936186351801373395630618975443208111653556656)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2535569614457565370476894108706,5395006938627091488660001431296624598710370755571721681971,210648891021565150470984151293387500021110097894534856434365119690,1584742191379025358923307433195,343775435119572537077676489395418679722367407968124047152366584277123305979116,3138913080417590600793951163084974341112596957723164294416,948681886607530938476217959940003194231835111767660487741567539297022603688033675,210648891021565149740010270720800951298494873016129222422734978444,20771524916418241695876078283931023,156864157677276160919544403385244990867,231610242003372375914352724517147116330170284409490463864192902539772274163104,10385851615283154797059278435532220,2060145019929353439854069300670,422920385305584448351311784744525307821689961306396920035007413704,1393934830117289168279579051821067371822540,115805894239931359250773113563343250869014086674579124608569835339037995580891,303471227354577568151387612,1541540097821393124837827725525270798570697852837479717314895132627339331053436415]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 20568104812816549135568309209871003234579209063079564319208755258285803216488447262829569751978982870101992435241478854348893864807306121618279139817149322958756863454641641833108499524503888090380062436615426136169879778148056189032760088430860276984273031277731988539232332391927103793046206488279148595662623948940951061718423639480958455915876727757734898916679211779584492118613000635043960033994496926262903321082483136187454088001640475083980449280684103494810455192423883458423164117599340173895556596347434096059496922259747239746248234231821424352633993653858679627670656813150169950056058125393227017710850168271604881851470857694719445625624504132912002977235572015437272553416498149913984377790541715414885071374365212781605030070817861133607295712752999522316161534886956486708783912979647760575048730172882771799512328897779479411691733597019311981304081382764923902794562988379931662987463796674747879118777353528819928416526164764244072785396660971924593198522424925818772904331802173147534852212002466441303555894354247855711787823409382010213406702359569258374874226767564535283718667179916685835471050791342683831517309712950511572464798014271005335807248961683523718166879735601709862649836219876783244169122943227405361826400654673279566812917302320319726596050938337272646798986454160469213637933370863987092387089263334272791997951314164014478837627114803721668534106599912655488664617045820716739831169171391481194490942214284088263619165536671917479236281956590342522853067423310036246257977885785957484281655606702075520609351271876383943512878636693716489598644138770060463938493527155144271165694305643853443944930072793411236584437853960612964814644999762329102899524617895468959103740389459068097891821491520500265940610203444277802999709269349309505423445295914722334423267819942465373641882631854977237213163328016929656250752009001297644433118141588624439730270150094049930736952665628915822172462976717695462825337118561138589350626438459806462575857163949879810626968877760874981976243444657879018960103107157823188714512419975264724823511173832353892597590041857986999599590060920451644568890965252638896153543360509125464514597072983515316492965382856732067758410038152801988872894436292019138301382315961216870223465218258233252335690380863481531140894472684168679244756749108575337899632781797903828211710082336646908515108378134624130924147696483789675170562972555099738471082830080358373038261725644972148754094851924846172085276593390988382034656578908378977660111034923232369572165394530347091376802577315456683040879683226944050279993712813470355531168489711461037222403263811323655224816426872601846139438454437792434736247214632361957485135690088736171725499425236535903378424632699902816502617566712211235164008873177098313946834614010037712326337616598211613142098810141)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [14136461699210371002291636916182767085915157284244240922335731688885337634,222456519205638648858426915,210648891021565149740010303397879251747790662697691987358173511204,34830984026923499437606,114737691729584465452782662911929695439584364412461,3138910087262237341660256405555229449717570504519999176238,3783443383625230885502639357488,19960030355466986186761991059455707,2535528504486714880661361868508,1247988647228101380632052514697,1871978128940227150820040261525,189487924674144705063931102200082074053714492056427850852542271248536657090536111433990045,948681886497102996927569258162982074697432295945457419800462709730199473536253910,7771602014184267750833938773916480026396917923776895330080339651770775762443608145919]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 692793288485384073323503194328618165221877531637420200664708785806682192992355597101880144916406151996983382357803178516745785230823370511386036652440784887126281582117166580812055962001813835336760213088052783781945708587709758028718657644531506715045858865738698707347143282569740063507011829740987982774546585503347768258525926367109090609600717594250206611067400864962396630096848721235521401181253591665125260005418933181357195841547434122504699281494405220940066011555046406894893043444576696235444645245675860699278966400583561412587674781846370134040577054460767750056533509661663970963719253429961552647496261641476819397907491578727404435495519618385508236905201775307116639919358647477072820481043267145224095728887987423318793082526993361157522901344342854873182377622536862901757172942144278772381158734335140240819474939109625253335387521461421870845012460943251037544837344804630351804747646222082418878583688962120695222164722253258882037206125097875936631125630568145130141955365718314492346071822167994861661120721664927778991605308161758435785621007037099769955939536450882415099962774357104455046991082298290484418446329649251366026315273536171381438071507407361465376779567046609977975294839580105102258594001406754687997887140178177192439412448979188226099418705833091511576946978779697370753235824589783574415205193084565507863898904199359192637652223523251385794116773572122848660136185460444825088923373058753586858942696351197770977618115232205429217579966978181118472022261892547678465164878717947674672955740881638162795722692077577641631113079599885347605222759212296634975672633741711436743661046337510950892962564953536192772248851697748085467823069939383589754435003046407154108171989687026844557936175884485215398321303639200703366906381228529653902748833512686993207797840231878951411759815289677590616181349219406164911665323399707521713691962533987796967538250748929711999672574047163414834387461757418385767561627371755300425885771795967105474023856499067299758620504379467626596917182731157735941640847169371371131041860973960093795999457063814059295067015768191165739445864513587665434111140749558677062088622965504348682720811159171226050304598770735245931114533054236581279463535628499170388945209516728452246464879059308370333569212500921452863441255214406815656711515555592090325167866389119217351982757679384777135838058214059327590684069814336911778061753711068064305735814170575035898619895071280430723099725511321836722336939280810778358582534900875557301872959639747976104924651740387980114809428933961429079914973288635562244202991519247060131616539171728082446956028304138704081583821608379430856394092770433492162825595053308578085194210359986850235686604250370940026934440179780883426711974679934016520626037872825773909397580263586219214975749881725553780463822764021440)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [34388009956585592340483,1725642297266890991490678334494962032669784664418166800708362775445609,127325920171462525751087113504607786186627439650251334560717253402665784811932315350614125,170159196122078928687156436324649287794,2416681425307079708164027465883,208704292347160042721549028824925946023,571738715348848478348411919590113496237515107640066227,20771326824241697713866615808114874,655989249343375074525009590348226253154518165285510598787671623482998653938101921972530331839,2535523666421370264075032477889,63664963707608215126019862942028060196959429360377012923952079802604559952524734927880407,651915177390743155821028640153943039596666845402459977216488895873204620484130198721067630907,1608236341222208592909067099085608695337316782026592890149504812312385505743487382,19797929626853561205993386574234008,696981374021416008849682349984063517507996,1608236341222208592909067050024796376483789572227860852072886655656031243550736871,1371094142464185024681593746307744513908041587164913449401642618164005371178533354,188994001278747697111423315120333808279055155581507032462663552325816493545706417813602800,138848365217851761075002170113687793757492396081658,3773396000105323967912179188223]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2440164688339663328389778561736076279360169833565747129277387399464114817044509894467080053492551801104835084202788498274766475281806705696962939637766286469589931250021645116953766001259112476508768486003544738877786047346235631238968942694123727641680832246381724770177470602389794513388841884289746434652985179887774830182392430911446072662177384433481089586476029420135860770110825832139007660277024444639373462834336288570078786456768649169891018795640243649721254406204746123888540074826823235495449250039564025836525049530587168977101337785278065871752224863312451929658650978939891517509169576339537974307948449589827892959071247566765651059013306092046686548731350673049887015605927811527017320685588720066574587417912517947595593482397361803167363822885664936799093536901109375856296771424844834143653177714104114544768721583222767457704727122429483420286557189001222162037242266602354580986219029059439801636654789935332778115587010396114963807363584129071787769490781552794070155551029280535460535374393060700977535804527891195020210994177173067216759118381338687132400108685776875912642268645631854533050663352141097709854800857604349279061878581694041883498295158175962687255259072367420762014931651744066272474374992786336809404225528860187145994745213259034005911107649131237725609114216048568397964367436940190199471825795685826450538312930674599711917118119869424355305783896686433340019729096580486387017259850587193777172589266847201611315813620306802021240214790364610707091914281996683438671253760787628513453444489480832154197788757404576994543819373515972328371701594881071577581489503940904294559894430981952460296723998763532931339230042947094635864279675356091565599022752272023451459805483862031297343672319379572708536286769447950570179351111566150478656735292378582192790654460442952288932168781575634175961435347915902890643126679850178031827045719782317635065928847206690674492483371357147134862677861832990043771715852230021765267684625273681263209282079720188177113942107980395102603940622296539786828052570663144949676719518074417463340417521302038320070547059122045995253860032029371763321915405232237986691485072146426693364072111822651598867740778648004570287574585567268713517426141515169180996468133404721768457053375639577080221013298496575738518199295326050344372305905976858787645910203525842953697324825705618612642226538006917174781089305064685502949195768855022455910382600233748397198158001406938536664729688404007702169989122152434116026822234036593730693998522555265142354429299970991096908484978089997232221420671404768856794672497739042247225877021994434871875875475871998801603986524787972759963985392151109983228408567428189115562166705947260083924649856245200762554343882552941902751001809723612581517361431601906838951249337706497646436111659204361517027064357187499029214847442084)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [69998164677328037010579914662426762987627389450206606665514085427128080665381553409321009331482804760,1267796893830737765706001859137,4120019207563023184390914064976,1137488924705483753940550819694270669034642571980096083,5709671416650406979207696902906889940396294771,46773628239739663582093355789062899774199843046008,6141484271655430659843394662852333088291396341601948564400637264210043891629594328946836437615235,696981374021416008849387202072283873690288,23964588958355912460521862655890668227334686036004979310962649398939632314,2139311518371659726433461125822,18824235340775347997534425465766597,143565711104263889972254783546767983306,265995558306801545015476955,2416724952245134518003498762972,115805894361270866513259284948107398795316893917593264614238213645050470089483,115805894361270866513259284953223323559231344554042296766960035017445202871055,19797771170528532677318195191366417,19797771156016109621097509833818899,696981374021534855929305049270319038743373,948681886607530938476620062294898734023806201688494180076594560899041030173770657,115805894361270866513259284951396446512567715906287690726064681242875287192529,2139398573428091102713608946643,115805894361270866513259284948107800219630801972851701423833772668311367205874,571739446144317656790598720774353133534810723167388660,2139382853850444941256790131703,143573500332002340412438032673443169279]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 808015998133169485793227731212108743675785072833217501147642894193960296025969528764102559230521679436567184947727792446738417068135734677146213430590139118424601783738792343482783548367260425907685958005026676645856966062634831811489411204295870651347098478491457343351055783249472668276277395296031669743355776741816588863366706409701841484784511528845539498607950416199737158223529612160284286641999888193166910526555266402432379750715551203373932369657919261767979201399378405407153653269772485044943302372553480619331343774942481969350112037644608873677374782159051987154839736090991969547941139508977922887305041726157121834162059117631672290384519851596599170056557029671959515511591227914301193767988556373762617946630505851799471556537955202541943453112758860055964098458147619457012125276984454623720762903723348526283169154808967848668495447414972039354115819906705330818499482744745102421712154891752687504820456671799725299230653062080576193403228115991486170523683939156473350919226762772862158894591005348534602610001286431517541341691143349151177074004675049216639671003629516430790118695558728478419223235732032431042118253255428253091796033506382418687206806197978684881864055361834360857635201932832169935704793694370205258507226292981711393331200133230969699056973881909189082499073693216495450710111501975038005867159022399909830332669532012493988229344586180993476342975027382322794957866294818674835352237790420620740456333647820775702534060696960956253207602245481379642754960556596731812631959796162027275270258250827265559680186517680584544595051855506823030951902459338053896013398784023364172816104552364121562461784757967592172748236178382492781084356282994942836610089011209058034302739114175808665053642087145088245961625577653361376699815525954089253186219294055427639012490042985690484951891449477886975897546090878513404960778576590508960028348230393589303338489774080674489290274847406627320260722905206877342267862395223795099823227232559258839188341644797573242632032880481023424488397428990297778657740688061415691557663514828981552925646143662014894015961471249224253218163222628987133224110116927948879616328739842534814211195587659252086660255611980585042753504678019801170169340593187595108438806625875204598117666524558490576722296495478455883002340592394506633430626476876440105694879446240587043703476720749927438809758014353802482227534855227058268505279765376986287445149206748870602265569597258648137633606854501339220319625942730217778667513721372602605003983330487879131356643661031260532433224712912364528130920295312001799601072864403774422822686268106203250743439316319147847261468976746044408274712865610326834101436463781031244460955005765353916828302497088253134635752466236592144359737958897664512396982702257386067034127530573709205553118560268235006280372055510728284146359684106177)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [143571552982918521759669971539892651009,85080734133473633892297085828121543776,11151712112845340789462122867077162191831745635,646568329931036603777595108219196333709425089753039988,19797771156017880778713777266508939,1053669613641259913170790741251963410240296709643846907,261155132445660990427251995,295005647204031174551422244,295005056259517751550952741,261158970233154638063093039,3486291835015143842081210910100,1725642299074990548390302064835856424435684629397191438365293908477351,20771366353693719840076122569885121,1725642297266890991495794259258876483306233696570593456161179645920752,162184720830924629315169826704799188467,23854915900251260798822904860119350898472552228743552960507150898909300212,1711173885084683338613104226449815361847952215422052243855916815064388992702680473184004883967]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 798744811997111827820059767844362904616201266796070870628628361064114753101738734286012858309274159351141599039575876206415539935294254596341363702762761639106454862612042946304815694093474640976113527884953332511638108851847750858656070958853630768059544862682638578681065855597862683299578698187967729190116941941038960115316991913777472137647142632437550259574662948287304134200547933260593578555639389175360858129344887011408691454603037181657290355966101283465442668827705670507850828000680236700729912950032828743552888904565569937265062110000672923674761357858537709398370908504861089808844492579416636199777674047616989405598289735367841099055930304897421969248615355121976993841964792949882917308575101815934163721620010125343852172111566784091138687249245412733173951433195426537083518020648258141863898975164101311441203122920859145060177605093172085546645219892230592068376890061523897075653693075678392492288849154135743149359489418262957283814992808429829461336881218198407100371131154831307446113713035649469854855611679947528682991056037759858060615764995608198932997111101860895774982306163107909265855834428298048379289501110209149630232941275791728581753054929241291173822207165581550806989640082995916262135652485414261189653198100810151214931219863883895335133752365836312403252246856197945666771119779244986900325505665914820217435634831210070418086545210704863536522115975178885914747522961585416513796137998224406418500744553558451854381314183105822505348566037932785136202953878277386212429602787042309922488130892575155567817999246984371875962447687974658012396994898679532150582837682936704006831855706395442174038205692811563195179558576425688619932255941279928839778488097004784317331561447056542027349554688872086816422663222677500293652442490488761392460512674190387812332977304720522445368911501373584511133289294965748202163452637669045165345252019062749664771600229584742428374270420744915452992528811915722041056170609960580791210119252532676951539093444107410440715364358839435265666027158026756314576932882704648644164554890670126747358574268594346712860270430758539934252949375565278725445222663590609009923410867051378564003685328845388689082872113734392074726517407097701343284179783838218329616149160815041381863044979900292462756411685255247282021031853990112408015929803427684839249563506392206570013174652641273428892312662731044710645797628849303057161021471360240255096370122985815708484751597740905216803555988886076892087026803939287111401372736818360607653723497774493535574744013647548311876007990581710896104062493557936354956975013660862302913000215864599241250863146707177082325765061325152216793604727908162947099589336955420379653747362108531819766652731275447025788902116804506359208064297692873680889163679308822469863976050891513387067795880087023653488023767194538482249920616765100)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [309521021180690184077526533,2535523660517943841100699321900,2535598632220019807642335725242,295012141034357510748784316,261145687928841642823141062,3763492480676610742041685411538,252563461552855428174528744739916138196,210649694490587279234701945128779545003635823293197205649316005650,80392269273597861670736139957817515166623918245672,309521021829358086281643817,2535567191292615268062612571949,79292173474833414392570765583151447259096890001210,3549230175824267067,5983569022246630793257125902166912463904168416462330546001,2178926812096728680776285046670,24295872784645555980083039183250673657136994362428193521625032084919830415,2822620569248778707427927279548,70711110351969757193464474875387740658866302364107623065470921,170161468227340441263691931287271000011,7596833473937792332433104268498619921964895869306677674296902679907137711934965649649011336935351724433098706,18596551996449538066391,2535528505667036179848013301720,1608287000592533743390511924118626493174435845942417119308433225773165072187803620,216219678097980517347075644865277870901599905704744900233585561160470210168813,21093435511561347620223530816273491982134687430209192188150217064380516351]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 595445250542668403088760555183004886362468378326819611656324671786665130222621800125841636843566914472807270580596278206598374375353291842177179123653799969325448871371707016899697222042596340318363984830272119117864709255548393930867380707630525994724916995149131026894944993543115081076271528962811233835904271742554333921127251476950590569566067223163638298397269608461943019768893714612533681188917793572327162956673951060929828803473232069774628118675833600000219512107998975956832753794363470334509266035967915915805624169643242586823963390237118184883692222893391640916249950037977012706130310339011530166813739668024016119889920288133957315924213134592896148241666730281864170570001277610843964649319342216102988159301838537886317334272754715438058624806043411202713325944337700191184090515475051785228851357268163306464115233609839481413022825747688342047714794598838165488916743974238820128111873547919320704967313415762166427561707606037470850718011841863429052503048719440470984458742121982820860812394867505256175395389922790574165179915205868824348299760900753743327079802915355098794883721429174836706546925340978927669084542062909080560415420516634699486506881709783317155077566828521736032751008664954877984058993951159595627302559152735257874202776298560467463720191420453468886716438885936219288081159222991310999684243830977336443174299403623930242419069599922633311013597561340448732270425695429451881720056731428346203193773943134943195104632335078018812670403884930367474475624127395952839641013042224679866965177563225730143808235925305911923713993509754961155684854950269969109449625957243760756497993517937032449423963171565153483211137562964647570357114105559179603186366298688130800877943667838020479241531700469254810733777447876338904758091515369887013777818022406397498059926034548431036683160536572291591224187000800431766265733751897916204808349258633930621923964729015670648466635152541889870578511748881258527180035386842234852589268263864204845480180419741323388296596227378069412886625115886893057095560655458043957795828392919752656466556540208526382379720140132318847985165755315700873405295981465796735580855937953457274782000248442192769235271836332340923604994506459066588969544928705869080078529692216820070247892412284604336802243010961594760863023149141879882058607950106425070075678206085092873661853615341323335963321163179967345150724402982666144003982546694316155111278023566234483655284159476310516259286130938751112591561364396346209389314828416462583222803578035071527858082338826645108496751397115654351833616415844652283859376768041615636823147900143921520259596168859640755825885903353402672558169722423683037163692929888406823460527359096251647979933408597673381034757161259263057428492986810932477278891790920467429427076890059357513421182767084571118991837786614153229609372941933054244265958223185237386742826605468021616968445477946414441502364)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2535603466890064579184571402279,571738714947331618935316737749576668665710993759619124,84415795032681129080420462588437776546,28272518841234618765718423499380101674595757538554469757671659178358360228,691494980519578966802372150090267045021865,64531239586227734273545635213756089365586054644545244501117120930093031427088272189729774161277110466,69998164807699831344249794148409945736625451275552790371011150831314775673733863820536948305453795539,5709518950208928758036117229259115807277369558,51427804646292114303763977550032507428362800890279576252270816,139583219716643022757180117654748524502697732753671,196324096752018279222474600110309878387974498266306008625165993352322508540175,1043053935130373105244960157032155407083859540363259975471345692490868976892701800387389311307,196324096752018279222474600112137023043580509281538313094680618907230495983980,421299389299984520455093349013431085164690722764578969143670000043,9479216637087235387885351871648775558521391969614111218475296216623550966753701404809403486587325,1546350085606965687228981647318056264419774,196324096752026508553360763040143982150467768729472450474218405804887349807578,24295872761606081672440049664704825307994917913338797710625237455956232671,2535596196657632726184479246839,884165128976238726353754250437207724624830887217616090431040663067577970648058249717764737535]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1225093544812306662694427113549907138654055967439784597822432118749390877857681008127753570480476017861482954902479163361545279634420844670465074828257141542341292056179459534589690916632637410767870734806884467585658551096163376309782343129150879561883834350303668667880517818669824534301749675296812017975376393680780776243477783107734102332581887065700670650160316875079361210872211232409767336149404024558431590328891688173736345873964601138490730770822271973141756515882559644785650736662553415789591308181315637557967402932113360870546552448830458853774856123561722975531950126154964203306068096170745697728948547152471990873733345007630147279712513124785114501649213350422736027434114930055556599583890515921132332918742404532226376396905984417158459149902267461546214402048374227027168373919919587022811357113417763341604797542798046160775302998722928211009552745516503311801309287267645438569365012265932708432167964133523807456223575083555967754714383674970151197760562739923264124632071206941859418946046777058283296287280586545423865574757720395574786396008272110297987497592845253667975206633137997378363894865541095379928811545414208501814997761893213308602132664092215893375581944871304941685207237286064569005668539606762664286346644447215500311639074633806979463113351820042896629027308238186706933978485673216593904854599968979372788870715607937457057386315216821020643128154284658396575855448087445907232192362675238211843169060671676383853161551404347711234795587363739665707791112197948596475827746462826043293009953997078790311650700018502167759521255389095444169917764874196132335225978317451456644971643845961103484933473858595680121520186851986538166545306670927299695619379595769619616435294261234442735683910746227784196727153169776987811979284993724756786758474079672470646111212563238414305523657089010530044549921878511690766488339375604411348723887420349012458997075379202467260776996792659666138427605741778755731179133329189749719494899547533173962073262634079675201122674624370120278214921670161543281453492992722469399443804897092750055626286343450959939046504871867709028272054054285116799856777431864661366484640052887686763748182327751004283621727116055242195066714517952743009047420407260470913818402757423048001903913827237522483027286580621243790606082128216300422744614296951956519890862208694677197726976207051807325199553019612144082815533901299518878275046317542979061313860542605610018265103908609492730236889844693608725451181009966931406604260120969132698733756875441559028229137300248861549199075816129492127077363921780856220859820487721586673269672551841566910549511927694013703253953630857180655063848663796890726442858004873044083208942246861325900077641111595872203051616453943724054861290344206919627465193165047491150177630446241360834133692054144552596922415920673035350962971278723025005117150170700261470508448305834993993582413542463656)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [696982703006072403377599915781830193728019,5709682305019587122141836173440147251558009365,170156112542091316681658199807118723631,1862084285050087471287615638085,23965343841799106350399731458778012324665599390997018043892859890072439370,278081128415299336834927186,4103816282623949518504978340127244362323642979,32468539656637070854856,5709649621961383353908069061060736727443622609,658540951299449866098044284057557154825653210554321697,390010293840365334950946914263315377982729978473380079301627628342,23964588951772086131680138863540450607366140709042813002769633072354839373,1125519956778724709700121685324317683093903344702081881,37045277922313553988555,20771604178434959040322799882226639,85080409377230651776776980209253403640,23964588951772086131680138863540450602713518116109056971364625604088581119]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 376566963892340413454768722105007739831812820008337247976410244209080345590157267582842764885165030986954095161436647234787027115021821017223827458994393177907796016418749180000886455980829285021033173205564408724903735600949515585191256942262467347252376352892876234451042657899430606605810690150893481014223329901718333789454901130710680831750598823844071676526198702970525574789948328392234543838313859304484037715668889594138004855218473532018298406336470708231013295169623460048439004583329892721253801677167412285274118563409384232950756058766034335823762311988132145696122216620449125720212374814469401086603489715229306235984363901060653985538565241690343412552608976580610825785259646796145460302887082488702940962435259401174755804171580431799153704154104167716521876081412110588585271770830273977684331422006267788840081845730392824850513742905045151430555959562171699505990934327493794037133743262568440225145519193077705407385189326387286407688476514930519536583296543136779319007091857646549513128447645851050796952435955567420032680285992718648536860483063357144644245720849838627622324756297054716006247087786453370790647344941096288176562445950596833776827865045310144691852418978602151524819121004231817715134347926190916799916611453980663177511254589163707260977028403909803425807405196770910870198116355099693969770473757638540299307636242448757414686038388498264119159502296504714220545550330378604457494893645859438662548570044840570900721079162191432497411253752577826670666625687949602088635167721178736880847567302626156263014820362268356329149411800202755322787985259429913833521908214492604238547353592207426649692798174561496921641607709800993649188372647413979581579039160284238652816132523271300856365575977519375763818213015358021403643498823271369260228022784219560432194908038889350519735664955980502156766832573838650826579355168942721737588936881301374811511333105096790108173751109903725292365369354934974058663335696077928474112505721486761161934742228330931127292206770650922589804807249227224762243127953610162710577209246225474888976483767995669355958987322876235967890157696802924566206185576300030535589201389143032977668347585349546929758763152001741908778634619636688480689277936844876258818923203255301704892777397077273579971464856457804752737808380528353905643913944956335061358719074228838645439051001086734644661973560767582609199922761376463695880738806748267231657517395869152621584713847535066072778000063071059119702852831998296695392999579078358478330843670696517111866133353241689348614025581401552992053200478763251725776240369062574310287830709044624919474494580039327472712025603952178446020769719615287668202445415711989837347982804287344829247735477357093666491004027317837851310757625432549418640132252779259738624096581828968636116783501214716141304380394342953844529192788334024326410996050071805)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2925364862276865982871110701115777661464052504407843814513994610396172,261155132878006552507337748,265995558522983128591256650,19797969265108021131307258585828430,1862084279737208899713297304655,20771534832029731627527569276619859,1725643944579547869596344219805038981786189612133057071945157257088364,2139382853850444941243904970095,309521021829408666232442253,115805452528165164654886898120286371650964949309792577690401886232961058229703,948678267110729032145248777477065988444722239260890052965725838630344458223373784,1393954107412178885941734163055877221469660,1630468421913940196728936261991968921687341335730526304301918377189830569775746533,170160169955086836293912956040779615720,11419310148911515955226479741719239709822766571,4000318529214239552736925459852080403358358900267055938350465033448807981645197699883048588993220797681257983]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 640199404488272267485203396768863666716755246863976172128013787480788310327667136374403780389010586899211591704805149657888551308358612830223977022234266993565453079264312932506110959955234132323502872860814081414125584268693997250993787362872451814201191897715642020941517210350073530445531345727361262972777093838882427255856389897181065011670016704204616158938734539167156651004940528022209058566674459713903100150352119629488645574308699718535924803599538875326918899110788157047645428882272169898147674223165610932204434958564834047552435619871234879103687730101863270700028404666885545143545973166256717584187939116666915072249338229272626763186133430920043236120685713334272868298328853972440894530561146252047250203966269726502680147929836640976350127648790797755002334908274126854438942025463414601488476482820911246985879025905615546778947708508294623922668459664641562311401013576317385695168617775507375916503765301544649003560449778052518922327111946755101523533908252973525406887628907138668685697153877530828094194003443308065012022187128069242232874715051472653186503674804642913244413183219102351952046355638306266577322044230785853086261530566351241087712413407385079101455689343796291704664298121676339280432469328547294893662531281514210215510454627759482667725798884954729263410796614858103836805478281712808112469321998808735495576834325048932139777897888045883415235708914606699253292772395793583607772594142483034441355829784188814781314036072407783011314789525709062947186209146476593162304946912437086784603234821328536299575613442471513393829613104976347263065540415997676425531006185359779152819138891829361653905179058743975589162381354789503925254166837177230636846727559651081476331500564619619003082523980859342534377932315783596613450813659709596597991075720054540135877808275327807230993970374480144368319237095052934032997686415957950045644929253942582719319676011733350930228679603825731835922499267316977727700348989794468988233166776440999407229864909425708733417820698961416447585384826459691845189831413656420262052788160783683618601365110648659056096608375377593018880192077806974383982359762758175277458103857648600948558742992537494787386285036130521910909102489304940280564953700812990032715319435282007166540415962727230864913667205370954977888102941689693750717274034062166058068328917775216505945368345665025727124303766522535748861127182875125429931248502417510043518312138311064415572269304145044632216714073966715367510042639464101517507090284090767912744988858853202274507431891954655814800160799478505565055662733837862495096268853194538836491848663698312834768647975809993797931366967171648344472839099282024817281426001299344107332879437852695418387034078646534306993452528217053207839179658085081603819341708449184080126196027639736097589229979513220562064622)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [170160413363811540364402269794306051592,9244539956310989255098935606337935201023947088269918359080,15254885853956009137859212679921256947897880178,309521022099644417903316690,3109858921414632362678894284499,5296687758429275035397765841461677020877116726630401855400,210648891021565149739564174147733374422334562191700314252898357207,261146278368793577884635096,309521022099644417903710170,109424225973859279810324832302080778297167129389836875730102091041587824149064956896235490,14136286439810176366271340837073966149322580840936837504299090336419041267,2060182498991701489093278453748,766336930418903719170827539632633056402979538039623679]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 340568785704411362707092923043837415955111667188092108980907403481229591456265488821710956975823421325851980043996506764057775816139905332205858417651579395490974977732719568405725218511619241380718251605572672533453074774656265812109654430645910504262316914132001364272189192363731273770401436822743466813546056872820929922438848051697177595853881408452703241634026849945137274149719285862128781130780232635290737946877414679619117002983456118991439082625089702716956290483315428101772883183164027466465694276200943269996150633917473754755219706288659631623837738613444310696293990867828000195108868786427430734632642849804215748914738328514750369919992850994446172049496246909091386190136944115614352110999571296230014710921156477370458531658649326321542504338479068791056145613239306697018835056707744375838393466423086917398863575691206603599308088652687686959117003857245261283376251868532924141457694972242914864020836727075980082398712306493068091253752986564111232714766704818844107933706648670736666418397905754016580914860516504394871900255918623916043234009775624007849906851937139136285289214790057363996926844280263753913994337070771636544644788842628223404592963728903450190147021651759686058701698439628693660716276734963563957836044621018991354707872342101671943486898442240696773381738234628212400522707193188375823135132152569937462029805790636316654726954044321834843508668422437506091511457067768157379881242805771797697400358570868128442033898481996030646938111536080157024357554712467908678485583807180570483957762666836900672857969041844095581921084936411933155839513266786307672766003271090778652534646928156665946668898361058851461344545498574038550665151131164972409776341242048333647943902358354426236847341101539901867418806074181633128549108652990265231595975101225848961559094407700878643711630119743173750549152905695431437260891998392883432683112617595614320049289766278703789072909352946078087867467113057872751794362399289346761126811621896014284662658601239714112233524536943694058849341821090423491021547970425431325409102644956851229934877085970992588393904721303880204780811313602052754772331495279717816511154135125583196051084852462311939508430609336138549501548405788163741467501343381501948511671528578045051878935349639569616419189883735054131758300714308174937723467354296815759120236179681922416101177703681373747475621607710846515730726724854734240562887228219220140694763812273752707052264818712135295029823844088604921045297877624041437380196147093545828025330492229003500261659529278046281394899541324669399506147331339544438614322878740759774298613033132248526122771052205466008950501371222534081766689635855101871493012695681638777778444155390025209823309001194426628719479030810841214387327162916236898611309266570062382237814698619842207111243824954135163806932999132944699320532738260772)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [33503214829785167581221,94768058494,261145687928903215474299007,46773717312050034802692597759863117974975927865648,25713755239502960219217997223308301821578318221651688007291247,9679220397536311899045802645725688110479364480,5709649618637826517262840260381927740719911324,2416721324433108794108999127459,454574999820965605759799716,1608236340780375487207610632849342543989468569221606712769805721040880830184051133,213351479155282400882130539420792574408,1608236341222208592909067050000844921740490958250885695232703382247297103354286542,309521022117447692461953488,51426333306900695209659732434490906785399219809062587770884561,948670124154278791552446691249517990756528776182405247580006398143343019776168418,696982703249431600802937228956143220445674,696982701302320283691474797989647942177259,3289501876059729642709306699148707933397591760825976662147276171170290,1043079800917118617895757015089677403741929911440244792453594663139203854570592452297697546751]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 112543811849588691322821846029058818133080890727415373151738068295527167533715461921420560096926290044540022942120824663597856648270104333688815456280398091770958732467469066462417731348022331878865741251665298740387991047880344203204236569937945323588980718221789870543468056080506195606211602947986616520231819028437342405258430108790269896913766436540602179220220305738767209574035581008148644890314535755209434723928759490538711829566805986059230632640285684292463622331465874412301693059218483429061954554691494932812408751694234663684118644502878769426249538781505807117664670529787382282826467698958903811704869216472912490638482420237525259454924350830669422413815719457823979297783661612950798442779643300549737996253914623549233245423370559782146508729022965480928621502245197624362112349998356493523247064543056617973849681639677703579156631357686630998283457552421160205091603677858147598211977428589310151140129082223534065098014750836413671396459183245904614075984675466438149106443665581690928944634879099751321353886080750522276631644300496397208455711829758315081903481465592797578479904140774241477256602211387170351656170334915857243642412483567908281956724551574056874795348210933683907480071862379662915692800559573340884800383604487335244119500696378648240999537698219778434922426214265165363069177118658924269112270815636277807566731728066568102488493758070982042937347226385095290647370496201438894951658872516181904356143109665096005950683595106031537290952543376859125865880357869942634855910878653473743503081305538004370160817061848291118097075736089095514558750103815197638852871300922537035236748431012955573044442075128883611074546322085428655347000138386946435642285660307038561730845519668994686989708931888897530822084146268542369177794775306794997018879102902896888292868078068162374001493687656291363969049575196469074662633192472517522488996500959302421172378203363711613255862745876028192128434416355562790081493304669866529817855762412079236472356757182669460826472403678324363055614740556983252467170500731922540624158561687320267925616757538192174690229997284594091452654805888502953811124725412468732766879154881215959976760545737564625315526712346565702611530730889694280846483943945101137363114318497972687466245346238573994214914479788598473837293571382437859212244915509387048302779765033866477705403725109727394600983816167863109671615465919387410184041738960426499116405467703856217111242319231797673890081693653985889507809568799135154625554566157444784210465562581755542774702547491460334920106298709035735689657565498118256122947609474184491238338710263431565193500476559121179825997046737984893586884175961543397123909596919495685085249841170803631284804868171045009129086184789439384059811871078730139290054287764785210857961088632537879254980160399553953761942963789200879201283087291620465365011905683217)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [280501931785632422989288002,10385792148212051807656015869825606,15543159560587322901146519598164491158547926884354837304091345956816901470400188404298,3451236855616548470602403443835860235808262874818270084789811975049827,696978713618273499355357021874203723977316,85080896432359708217188662077546975896,6277814192599699987127914411590542843603758337094482678485,696982703006042657753380574843540115313407,14317775380219136732754224898269296107404808976,2925364860468766425971486881479343012586996489722241161974919488230314,187498631728505558053597807012295738666105002839635181729221712342778621312229964767187894,261146278386880553826669495,14136407779317036750096807700790943728369794027315047052428475733955990520,115806115271083732583450835788982692613496149177963424263024702230493713814527]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 9757705094837148695936959856457112229145100181874722538478153859877516052650656970419628461167244411585441581255574910719426329520057540723456594044640168444815450652574767187690961830449774145792211267590686018820682731637163768124399807482048445640176832873826515672519589047002264044577782091003796921290427023679808816826047389090512834890957931527365229966191824799046076388143807190133532045444711245833522282741351869790007949309046792853167795369534252999320582869168962654293446878820084629302632043367875715545139278322084881334938610582301053231895809544131070066448133294406720666595096964183216062824520097805055816513889021983445582904275461422332852279106927133826474239118492920532128953444847123799790517236648533301079626709949406822999949028748438003075927209486981796063860014934874049412718035268660959792303135426329665541205640812117037400128710940702745201143073810724116301961894561212292537379789961564530222662827101523362662474991522929719128442212361359702931585514608409510613480665801761417311672380214525452071281305542912056533625226256577510828440092116401405634947519193432600874894873024767238444787716369032768393343024259751099913199622248336307876259052413521364639390651186496511731615479588764699508327463043702568001797821444611846708938766327276260272428243230607648203869502601618524682675920351764552150643895876857794226309894118805239292452393284526328238332757183849137508094343945684924193825781772967581571338900623948900155678815096158476293901585483545286067147485304908154320405230291350126366348595634941046107414381844435170201002030434731345950786240910174216511116932517081987019426109759609196733478897918209064944009199421261784719466552665563666878259393102157207331074150551493793352955095441796815384745806365928662701086120578836421678002529770317581655751982398427661710627117006814986966244056379745358219837136242993935207688195874290293122743056021098407456517934456146451570085835429058653271134230540909135015782761921782355111346964271468618855987453120776329328828819967886301388961200883602743951214085875635944937286305128213700832989977692624325371920160619700187701301971955686353183781549503822436586625626393585737592205575851320484650134670406776000001435325058625777169491598557019353986745068635268158524248193003281277815018190292836623511079216124670223888739588462217571740235347604001114599334133618599292652552198420004517925985054018368941062187749791670875825014455999449569739771386613500319369695482235795649897681483085828319694762862119403699775141056860465355165922111355453749275444996234466597311640640559983743122913624083032427597266935431342480782090448545346944258375949612326223742924897664466131102166529543597398554953258912228718202889039789052651862391207437050998544196551007414471369266560898280896435716798971030746992844)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [265995560090341356329391116,261146278008532001342772239,1339494962966751908276563427338598570972233,2297877862733449157974850950219,261146278368855160199468197,210647082922008250115744537713084497366319876589047775177776190675,22717170371062338806881139238261972,20771604154251128382402736617575642,27747594198527414205355182656902363,288960574339203587943060701,16714448743360997212434284463805662,210647082922008250115744624828029615294788025027552297557126436063,210647082922008250115744624837334535872968986614120629736373900512,210647082922008250115744624833346851885614238995409208555532866786,210647082922008250115744559493815166474603039616761695501501486307,291288256350924578265639067896861173075674255222599103217987114212,291289461554457772508345724368430428947626146874844440312613590245,311026075088947444927508393500562229135872106299152610513932932326,210647082922008250115833833257993906507616788722225982032746534119,1725620903297091584948910762016818974885986640719991390593999515571432,311026075088947444927508393500563121651027559169740116383930406124,35556643115367794485064546302474856332529208449250198118618349,311026075383222508830919658596891920939509371568259620945138963697,291280020401092972421648763309874023076079275616257627388274431218,311026075088947444927508393500563608428858046809830291117961270515,2972677039846905076,37783165745836175873269,265994672646913230212191478,28927161102461859157239,26947599222226980453758933106007428653159073455306902112770068378386846968,27156814112127991043321,32469494366986883978490,34241048387993196057851,14759124775379198203135,14758908595999746708741,20872606594991931784194192405771000615897088618895278142114384034322863366,36012007788691680154887,34682941583427567244552,37783183533699854128393,37782895303323702416650,17710892081741086610699,295006827147074182463673612,295010368921936332549575950,261158970233192013135500559,3723878398533530390769667069200,3723878399124258546692599371025,3723878399419478584238955844882,171898319936360172675163112465732829710016213750276666049175529780820186387736,411052636774753270959330585,297431761831604795537118490,309521317301383885305697563,261150114426746624975328540,166470565321998537527689321286467475005043426577953528822928174447154562225437,261149819783396355015103774,3387157494937410473054398371103,20320466885603182123878205894723088708832197925526171579801678302790440224,222465965307826231103477025,3723985993964836027870440346914,28558900489821458207910286819382563,27747505070472248560534815502554404,25962752021863695295031503525565733,10385851615283154797068074528691494,4313802113827024375396838158542524419526502880215662289580070346577191,25475914770254169506596976461698344,30830530399284500927801447028806953,23041728512206097356164621438440746,2535598632217677814875058525483,2535598628087192530390775518508,1267801729533547841065360971053,2139310312397661472357356459310,28559781940609966855596449542985007,23123214749892437849155330336511280,26043881727983313558032690988078385,148219307371725043276661224443210323250,1040019230171691080839106987120461500536115,1524572014448781904819577396587118719554868,17525824365341722594201208133276984,20771386279225018552927245278467387,35556643115367794485064546302474856332529208449250198118618428,10385831803402543199727897004528957,80425758533430589018134332803845346622,85080733846231645060448782714455872831,249922448552422044208484159472370603328,69792323650963870831602246492302092579593207469377,5709682289068607763996931078269480923042731330,5709671412660775662653551661583467309410604355,186099059679739055532524649743165216068,1176138825676867330785133067982715604194637,9679046146374939158731400520604048405415122254,128621779008942860494481291656733814726587713344847,210649694490587279234701950573298713812865872414098057181689697618,3138886137634727983296865269620271316815649968404008424787,166468798474932112031570115415674631219196575079609623872404745685280965678435,1897282344312210370247771108809900468867636519646915876740318803182924041233257859,355465947904490139964063486051704753514478348183411967109015688583,855424878400905,667519686474473463439274221264978117152452820452136351,4090301396164705704361229637024,111947928993,31878153758902320125346,2278359053762467840646561929510174503673285439093357137995241703495076,17007898245192401241592293919600863418191804010261973048369931602565944742,19327100717036636737488827971527710431831777052623720075183396136557893033,21842746636452204697003,193450859274640665521837487,3109858921414614335079802820016,309517478252838351339836850,261155133040171328833476020,1822363807399419796633300784566,286547592640418585009411512,2535582907033158461037272192442,1267796893830773849479407359420,144231542195280535723814571904978179518,22798696191397717548096695399404992,20771366446786321243175550312142274,30507794482909274384905731513832900,85080734083956028926717007268005565893,1630538078865806371362595008402980091714482289390782642764501739684213313524356551,19229903342308632714966078421947848,10385792160306032874743317551568330,115805894374757424275569035777460905775461255047972440260657367173132770760139,1203382021391119100291639982768276772771281,1393932835057796240167780424645532648494547,2535598632218290407786259174868,295005056259649692946290134,3377255183991795019451439535575,10973219020360998240373470658198802275475707355,1339513579948089040129841248959328083924449,295010369642650810051089893,15542959424811725736653234254577328844157596344344491896028397342016815580019748394473,27277696809216760157295210642669077298750781792369560407725818990316115435,309521317301386068491064812,26946143381815543175781480351902640641135462423302853387867412485277636077,315253029392886464968501452524682110336485085060258089620800631055844310233098176728863492468834410854180972245702143]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 2524473728789347056533557971918384153635438127061435430169818667893625484363246586074829569857128531101025449117133991609035290843865921330542022089132996766738693417732993081636032112000302779924885681401674607473123696642844256825068147690412402200787422111417981800622986211045236600325067269034545980360276672557390156563224195137956605852518331175291477718121884007040778001262721820370427463352250931797557965951846008265031753256677275068563033066153580569732649789539839009646313113267649771380342673560945818995116515763763258503158542069715524800888009434651667881181489842840634463325598010673857894883709691700645106724338115444966126264354145751732774702377391518433736877189199811353279503704192147622688756749349115811690043579451443745334887840652988166917548628839339420381709249712731906290573136529671139955918228478102800780013731937267493053344861415308132029057548909784972196351617745686102138272784046420032051529134714432021343674319811377987188435984289490275678191268089082813125148416884690736954925199116804155343973371203894146008017365760913037064939930113470217048690373827401022952954307772568408080426688854270542288026339541978175866458386398280558963473517569389509138209234163866029568514679553131362429565949826478806094177383906701688246310343663101193728313171169699579701022009861376906720434507746126884860632897898300798095154513083270974582355469123648754571477921788285126676577041927019865015599738529133779904109144146464719607214726056155330742640455856142421166006130846617215682201749062538584748233629610708559651335693606640646088531067107513555142739324478435670908709770021620052699616970571210030112466017059285145367185753483479465358460123235644626082206428238389925646882477673924866803713115919107573820520628780872476132067394978618686686284595923927297392769211262461197160913991486644830071060889297114457569915692979090653820667869661086091266619619493686142252485837471259598403014073565408296360930743811666273740241332168792191170854240599578385241993845029375124393894436256297425166192260788916156199151734838406662155596574459628861783725916386413628064623345352309148315917915431104337136442416376415239057165169227841210860319304050581576844231702306091845250687900956883995383232979539316302240637379263334794373320802611215627358843903975075893450211283269159769681706167180948974249391535253540642362263660816326735203153720211924207391390572534582185000078174671257628998534421296468621364328288708862946368055955346776196405507962502923793446633367011492696556153010252749188293967952584023826319596896031122718972186488359762013283754936073293798926098445590986284921714069604262541776019950856939273934828712244270873306188494866468825461375917749863178837855693836888503345173092899561001750914358123012261751117187871000079400753792300836218806609690974456906654704192757582731067223883617040371130855332683613877456015528346871266447660367465279295307451509413001356891746015863656711149603094749334575093424009083379702534986142457156307473752212814740534634713645163856519417692588718380349830042137173820267780233586953319850226662826119773802988878291164500023497842260168126364693885990367904172693902145125508393995526866330162221986865545920831103347836430231240325345579974522062731443118688717590847284607644598209092027275328005776777)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [155538499742175933069696183466681718304,295005647204031172940551733,691514919101784928146647378371900915472137,20771604154241683505321800661096322,2139311517338515957516159866755,1822392825456517861175964882822,11419310147574498602906571063192827898444437417,1725620903297140669710857035764727639772018995891633976350288323434435,3138931044099590444254444453075816201271685289810206840800,1897333907976935382642712043374473397066933445557053582519072878808302022109059070,573441370084615323716195877180248983313043008715570198351439514619761697803527470745893909052871411914751]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 84842179867281839061154175678747988350054946179802195215276348594745284981111625282714820760264884162917764215577617308595917392196544800362282070598828761677624717642173431626066361438997290234903460966016236833435746815041310305018756933793106157121128491461646559923206915839309633736807066800124555928238290599422499819597462701025545275629170712859286020068235455492921991063045487119362896672474212556101091642382190381611635846070789148492372573483457337814782325819898587481707724090913668133738745224534567228329453532428360195615139998283438925375113120791814711006935548161202192416377614335500774147000777491916518431549736052332844391309693633541472783971762534744904621184454891464333068315092150950265941776657060081592143362106579853445035691195018192953564076747005541013450883305138601035453789287844844135447302627925327843330910711643586709449408811372304720325077385482441940122906763833593229682547473277832634160027968790977863091122362924888195294975312329215475379203253861729258865781833184713428281512279764753690887044474209425728061805118191711860874813257536133793497486735957675454941807671968030138790275785549492443142442056173234299971203541712613391798385474905782330557550031722229022837043842065252459411020685886967421684198010417164401216460188601090785438419647045400789061673186424421269270624947115349931550258895310964712839495870598321269356363808535884442431180035540961111240521414681654722337352697637526454992780008982765443625866620036627936901179969278208015776743263701163773876538037619046962023052868988359733597917468690516939991906649622541916490010682977773820855406481416640148834850648272412975381786085667024743349354460099773781206406574156411809751542328064769705132200295634031668557749672625609384872581794381713019558959994067615063096941403017205206928684675797575441462736506309050200400866760391928700925051557185564345198439169104472725323403189629306377539493681254231591619408462343255797815566267887855085706253856736062161537060016129143981590155873491698604686601327808858166486419505873429292983001848458526669873344383526366991790226191889580771695479217628141241035006923953545906299773356534001577981711979769677727919951785049759668246560049739075149818790535539893981901390344098701338057755686631025851860595883993228903033031212792459102923618117599544889966654822249029418743625565847441205839153836793939089356248912588887957532877328018920544279870711928180482861750884039271346632514334217280386972962554955702846762381272169265655588574251997965844383995829600025486067137814468199746759865024056780614720283216312879314960257492145221045519941959362824096391939768989633027543404451509006247573783352205245265688103719284497001169271375934838278239927366158115319517387721100007256493510263328792591158726035174108371451516416860772056886296218054997400989051454918184802791222564979318748461261878024108)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [28271278680398527953946823982322058546961040579596110998505466785901467669,696982703574168042792890744317973684574248,33832327020620519832999479015528491,2535596196657632726182868179100,2416744296533159259623604246698,210647082922008251943379902270266988803000193943564815479848720640,295010370146974807775402241,261155132445660985058285830,696975387951878086046796524675807601907977,696982703330561238008618091037303050885387,159231792897591622294810328814212868813079279567684779551421773470893097507086,85080896432399603212011845812118018319,948683696300758377243629972743038218590856834796709897581187471769130630404790627,261155132878085723250514301,3763492480676610689263248234883,170160980954326675499230055118790875527,115805783919849344530614281334561367173175207081689506817621927068035654506892,28640030157249989430477396732697026,4129916686052077215054167693764,115806004667872907899793688573463202844297421030402617764529279539203742521815,115805342100223616005670094836900513452834779846433855550293074530324281711069,115805894239931359250773089617369406411890181812659063038344396938816161733106,948680980987820531743579238101385014255596265503222708668875852471935596165749235,7771616839191076501271735713046082689880285308525226530236110855196390850805551487483,696978713618332928943412806198364453100029,139588571568818932518448716076401722897158824942079]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 68565810281459726527348658918670783833571887805761974062060627876709398843546402931649643556789070518326695121725316979846276339995245606618863905760098785140568534714573183856398921968240596019001073016600366966995784058024541874532701287159149368187587887083654290608960274006042007748229956655431707226162948070701328935082505232386518719081292408769297956425711156375053943371736982175069556225744638820607185324584114745452363168156342059199756161052924117497815179293419527395157936525997546171281195532585786470443564258810871717033852283363279886637928460804766852070716693972540725956596129741973777332405089629954463307374146606807944677461513413781156380122794435124833417574769893191786753728547223231402479485479161975282172438937738979778201112942153555385393418850261142513645711362968797056595456833836341235572597617849920630526977106190838290243292373791835703500321635057343472775338782807767810067010693715172007399480345833053139889126284884405265193247073664839044346440635244893834658529031135387586165733200703745801195653939068082156719066726502526161543637344066062521540345462723722402549009993091632205428782024746904248049353488145629584430025096535480806197817680810156167413682235588563296469061167820048871528682977879727853943365923428413804412913371284270216403272140187997303966938032294304642852218082311865468304307128518734140501841033243869512660278376258051183766375192649736795091934440589212742026368199700940600556205598842784081252777334822659251245122150786178968845964527205082962210348298364482836045501245444467471587465739651985093061484246402680073140843301159110215143542026481555715779857555242003695957671875857727241059877754401597638082326799332231072200198222230666457579669657720853184819271959410898205463045509050219182105273716903490455189492022424740732393533935875638096634523298930873503880124782710721930847510596033690150026343041526749017551065889436678835760788361208841606606202422434257426365481105398556294288760550541678758753417722613690686996711166069957858935112301628800048751714399006014885217913059261655589994169460814612592905473333159612469692651515727074102962143523427203903373893048252792860038989900352464200026583289068909801528670195666286820210032398605458012789283607979175444985683786186718508417483640862469602900138216381067950003397613773291945710087279864343940560751348251805477057486452396300201509509405745778037211992512528556805301748745639846726375229974020210155362829694652236565443285462727301714945889759859424505259742246148648165523498586870901746276388263746219849409578603829449434854882766475005612412353128936978079537374886994910647301519462911763275479627334271688300115345085205653200206581369085621248331535565258999690110489507045638305529938135954047650213977731246171356097234663753006130279965696020326743112064859662592380403184548801407880200314547167104347984804110082617257306294764089450490872935909302031180)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [295010369642523277441129016,309517479477894423046937357,85080733895791564791943529023392471877,2535596206102617946292346837844,25713755239502960219207094229618091710910279705151255068433294,1725643942771448318688512719233889872391231635358007041704572770999190,227305209928726561501764544,14136286439810176366298279235253249352575525157665921969369292015191350235,115804458514924964792690983566540764474566963111335156870013619588397302701055]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 102150450453436451830799687737206644849077718595030797255880146290636399024995758707790321418014231471661005298916833773768405575863137179473872518114137065935052704832228302602005889014676275016748549015916592145124867753151041975172838315647072618114750297190472500239234008938595616406823813750023197590652839833848432987317245655534926785554404002867618474139596622459458132126548677412421216995418402914970885196784764474177083456786752599068935994742399722793527684324734540327002740175344714362326388170717852957138875534022817901228857007656576232973667234872227608136550802992796496938350976379041033355533934343653638194498900491511074124785444385676828008814183708976132059015337116899820116190143581172020062440434242728249536282323429538452950964346111366081814156446166933752724473867311935854035692447077674011379200757727700282669129392912720385511468040358689216006560316157438573196340162563063362093906569727676332545731368863420523895633749330075536371546341293585677228463749298277217361049887533163748666193640009492970981606054500692544377251955612567406465580744936604066647890505607181165451811763118255673227671972833545980897186783198803264693075021782966775915133915583455353601181733498574213164735519930599490730486240480149913528642921374431143165371555189053287089238565127799682867852986868054376004435394303452329855784342124944830157517878009701014539698805119765198469443407222141157445143746366867929750056267932685852984933841357520215569764753967790903887850462023320347343914506992821045245236639083335633408375924489102241134395416224636563592133061257426376262253441719543951389498169539728935326272276808718485808298575434701098648261803266171462063119895866171871309490140728764177084787296904710585766978342073459709874785232163818366997707758712780360106597588864871830318596196620527997890517269720874990630759767125172620669676626145379965355544647478085658121220343112567336712598047000623430833100945017904976132771817122124094615442592160650423604147180088183201332760818560384946755689015745594638424673233269366173396000066069464592474025105405200556837625592867580519206420953692333713779143068460476756662797186563391481438795959508122691499087072865614571229852750828625623623657445641354240059798530571577875093926969842352428451165354449176272710327680409567953138478773935801804504575446753485526231210911124175871241857705546552009597349601239316312714974436031008143312732407404679739935175081116366210285585520512257422504388752574285832106549934533825600438472807015505064777219189847913092335610323368241707432821992226584197439032492447209887145814191038387816397976079767088569192713613442379582464171478407154415864113954397044060951951763262570648744755021573847548716552049609315625622732221369242984988408823379673571592491683625186359823099569291775590771234113159908553921329253368707455253266997441355677533491906687740881510952028694476)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [28558900518836120726646348651191308,295005056475738919154769009,36012007784290412420331,3370394862219865863174526328841091380403356612661749666651380593614088,210647082922008250115833833254006222520262041251088513441581915480,166465264686421347958133387759517293847364479042488420130878279450787980664214,101557443125555262396718503,1363683448752996788174485129689442497997006074039689574103526008670647168920608232,3179184777706134166669339155950,295012731402225464567684592,66718490311010746015859635894062382240205725742540632390979192471141371258931530359229832475307040255]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 2386227367397058898451028261189839315138590845415094469736047114455007512944827206432175300250796998284459231847409792459475193049873557806935919623055773110479275409840637404855126327740923290465214548776007062694103939818639000206939499116036812587095396375920303431706614467845002013617611160534479124436813344950729008430086137012550090489130345868247214552669282628882434941685931510099728838225685050745244980704602178440428274929842489785566196333620762259127985455659042908635192507174990332983093879157437508100567690017095552000762187982916966123604421349561440135819352998679868745356482524924295763331966842679016338891355078130990728802374402206333770370224571375162106677440284683345424974569380133048005833184978376294507361009236150777011220165855845671940416925116690931960613934381067144727506307985116468825304550349587290014829925289781458566509935634324953552136035011520717266877777459391283247852013466745114877585188672772254769473696472966374413181687410293966199947174591976580574882491774510984868653747786805129038666820861761730849264913496047186798344455009993838353594388176203651863113509926260012951092879917414089215159524774624433744234944311727615816683310925876861581243734887753966478164026522577245704824963247118710077991504843442432014268315345472547529629086864241419390848103882136545134708346965798139481510616927081747065618021027579785109124251700452182720914410529587140275579210802679468873392269504135267100197944775183009650350010717846916145734097223299164705733670843974886539005328481775494800897367691676716609856287970099968499535858654555156120793659078907484282706345480341949702001323901088334708113393982274737581537940618117744268319768973667196904598529212199755488008370761962109747884601335843278183488223746284846625971867256126577873450402726649564592494216938160728297189018969669738811796573592927484797842111477809539515041222462623210923866731756680214179623251223490799769805894513483255550215757340511586755285763527906800501463845935426122018890775883205683947467118366151406177120465059650050197595287700883837097832121983011863004481450869683784849640875495942519811837640386114434404104189593155095829195423640172260658843239703583731586534661789254228491191443396798421060608253294558247069254327920941568932952797457376758753958524678109287557119644882780852523154579043068472465366325732275790863192940618303954763136027044310320270621183018648503306875175406135805973628294456804646431784813806286437429403314150549999382582752914623805084251806065515607175601989183391137053664641408454886287931847768796994701916246742820312837082061338881564478339080119242319713755106937854283496520113830676151493182030048731677331458080737206164816579564749460909710984266612936399252597203877802825257884387141176962796078545226253529275908231566945655720937264412113891765867090430783341867224876476)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [14814451179528065389928273783442936528211967052237593939799859989927735738629213019668,2416724952244666249195367849493,295010368525626168585641525,2198847497065253061516075753059,27156273680172707110620,2139382852078620761445294956316,10225780077765292870779139164777660688560818872898835079014,22728766788543378644840,20320466865854716881792869438510192265573455028792511375959124617663242093,2480525742268880426259104952169054085458995624727636908998728930713460,2416686261009979848927722758009,26946143358773658191334929685598232281410351321592342169092033980806619009,16771167710181523987238805077452490283491811207,1921999889103593944290580420603420936691646,115805452528165164654690720731392578371428725317154927005630722945683346841559,115806115271080441574336193381649021270805179493915266346837991095563347714008,7771572364171092231333876980584210408049285154106903118850313072506877261422887329791]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 94940670883780432589110473709709072680212487209055533624143982921684392110022694754842707801439755877245652705026307832001771356265910790855590347372132415058863298789938076339664746077604821167772785563261228504030152515341673344612150041813401970489402988479820507681844413838247258781635579696182276950349362586131916292612926756141529363631537936657718341952584581997912405666348383197076927804774897600831400871947182844485938594038798328000161733274623281889038160813522040415618783884581937251657078814074335222919405019452493386615418806511457099314325394306806134906016492867117641983035520449730578057537249019332885547952877596100200942367737928346886125374534405391686603022518430619552962737201160615182148384121125424778087098857082728088278667116205402615233605316499639804190742741235751217486753897454779891548240746796233864058434620272580234075966319995917007063656966582641202307648108847127798953108612743768067856518498296482454531077741162987973775111458259131397859340894278900988735911129164736120366116201537486920128271034295874662360068026155642212234795539607716070726754393840736106280539190895360477855433449993197440616324338961291141680174394643038887876619808271017514340459341257863146079157742109527524962607998407364080335307721262613769606156006438676585330286990484060494687717683952648707340580489322136170206764895108978835560124344096442011518357545101744270385382618430579201895804223675546454529597697855791509869622898304585219921633105289928587879640267614870223856310027001902272344565775736658255273978595741017463623902236112740168718034818980733612458207125911388046575230864555074593222204909541400655066722815090724159224839345806524011294672883326911001850073178895617703492262485564397697944521037824209951798244799184772395869535879399105711407243683545568522884815431398310131840252161757899950061525502407326155511531425367189297066827758579930245161271830086117978377660584609576033435283443867799120735135923119610035464201147467864278804634578223859000786606652684658849079001532832598932153449692875106297181665808662865662363844178861541342152237034523652447071538287207893392009078891740300404962341452971451591488005079509799780484658202692673603022971099132942437873431044334180692779144372133209978199677912484421121977705330204826425595726652872230702722937805563353546423655460444230140344859078213344242722606244659071314491429111719116887229350944637669115718567021185701945102895198120053860075443714185493026434326257824107250536197625800801244337208163209718893678746371271320086059980778323598778034293749849584959506263317526737864419956592128364781628644387343963123397771116776577988322316834667824319683820792201303255450419952474878965414737073539421297380523145136952312298469599502451693508802369270944352246759632122581147710859397354826191521264326056091513754107110317441536870644632900943055434534124104639486925389)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2535588959042431353140838293558,210648891021565149739564163248063484378337853904240737196787785790,210647082922014241907840502979201046771401041380577798696204394627,210647082922008250115744624828694229292680482964004201087266611336,2519751666262515334089482834966493458346421631838335930226630392614428769991680139,170095718146952882792936045027885616285896753148939286774560451274446828108397048521449622,1897304055328753627660482861794068184062456441267605583424959030274097082039165095,3138886137634727983298194903333572947921943549803665449128,261146573516760339553345717,18554916981897254793003240806308420325017870521,649561485061152168551458209050451762139815455824076989,5709671416650001142848735684060898821847703745,295005055755220153918578884,948681885613517694984945013014549706364464895160248819752019124079886439448469703,294996496465969952686629065,3367308141019678125708656042186,85077488393303639970873769544018354382,294995610878112840958042321,250566617455508897958688523288610398424,115805894239931359853742718006772640928538282948791994169049217823187256107225,3050435389646270299072333766874,11535989916335136947474376500477263749179223972865527573471246911653374799586051383518,651925124037641036124643815301995431680809260530746160092855235918712185990502960337850097896,1941312448155079949420594880746,7771505657071851860419037867386925776158195545366107239394781062733176544998709158124,3783299521304618316306549956845,1303859203049440539585391123771539504343345648252200701249402681176103755013632109158691135728,1185826799794947493472529892332562936432230582255944716887006632304621915671257330,1862084283279506311371218116853,85080409278191818905044700130189009150,152342364163586595119456526,14136488680551007952337976274442612941452226445640038001210613341630914893,295005056259504555800027470,115805894239931359250969293943930538958430590224922269956652159434225950548392,115804458514926610297150225061255881317033032622348918965028788651756840182242,144754248008344454650466046848499524720507927371192751433434540098354384364005,115805894347790893179634904241378620742419636867459085188664065092454333964797,521543382692726498312133834376402791955839014157006404715052560187601295078875468266085704191]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 4747703817936243097333937156815430181875877312500387952559999493039953523753183188625463923578193299909777841487074390856740276803936028315087400426842910160155300587396744516631211093428594230755142489932465828595330148209752719199472368616647107980011130927128187282018428782925371688317525229618799442279259828125090975916099124188984516852632038752457011465529231983741929320213421108966087891652949464372238427612206774805629076252918713799923583467334054124339954671273958304641147788233226144014995489362019037110106563183534530274966775011863027248859579480121233297732991033923617303758248748036670515589809788620812541770237771123646420964369098337699829021448472472867176629038058561203305912851416507901846728390997140892370801488452542727345180660971029136344330773297835758742095895192212101588631622272448836414009990002439593325263567350924678216471209857461992460947436706777709259520240009953562527567861867580219752866401335230118487618229577004665884893270568846611580297552199294689614971542093496341885055099877351791417473399101630324542760866271105979302271813795435549564648569524219257754191710230297398761215830837493925558408593569951951096820536488474529111699308031579858106171899282253983148846859563024929582509423004096486371346569424734457929381795445243191010485369196044911427174272719180284148599535914010919479638192174272143694886936752117516520565918630215984593681297418941941575687126082440033514466466829671142541177307531627153871040969192820496666558604530955642211973118391025287561171205264178492731480859743026862354067079900996060537261891186890996045033511293846709362332764635686720470611602273476503853053629122507649146972022973543833038417739993574337781634296865393897285606901859069001883023878267186612321699284165424047667084040987821533994914563336263671882760048692370856374246299182622953328935862318716668634274344642349777308964674181616041516915394045369867566600519051988359124938350587633413760275382652577311172543440778979219641662932326849288018291113200025583115286225112851895497508025959220290828206611749508698003952970691523578852242851149668686921979106727198470269876405989137889007876256845059213142335817439504056279995101528357825973717269101818196379075110777960337845637387258434842556575258806251569749047416228938206772036694072446624089941933477152948506138310909846422605196102111171658036201245064913232533329857508650739279730584951692804228439347271840432511472549597554658135658477151013119135515548288212697221636687815763815224970128465278509870775995174307502522742945605143562693380170008654572554643466931609325658244862565576473562066694593431117074136735387965088211519969703239689984157249728665868144351891881277028188164519640801302524715972902049456450229631015031811111627292511588816817298887198778995812177626736767244673394837613774226191283978547486308726793408490305824295029485784874986508645954523996284034830300045918418937681481716526052705)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [222464194294377922935284279,19797493822388461071114506871923257,1822441187802396988364280455862,1725620903297091608899634219186323272678422758066258445960508046730066,1248264169649083602390031636325398033091413957668922338,213351479155282403686107757792408134631,14136461699210371002309601328933396542093576848971578217311577763276284926,1214272387739343064728608448361374658880511]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 19419389040334133061798526120889995812053821450157196830604320119644552614556657301775652455141556429766607548002314419300096933003163186269751353863467319426482533833035369774316371982090256388824459933153817979104303553048923205188349782353644057365948152033947750818010596509131642531706174503988462616904254959083530816991168433310698892395396343229126082792901886796394826987540371407928938281615684186306389744980171385505552938762904838689159505739344037022048629374066829207818350101583753255281990525181244304167394119908311346205069329471231376113025106096915920015365728150776265383347744115366567997282129353885588187630123146976817255985817502039249708893480477186630719444065594837702858375009855177247618066976895068829894596525532147599831931383850318521778059166529167351085609225619246239089587594548944767832235575978152323407006538326966110403518129296777631050525759532238791537189320059386745443516448639400389641047439505521903455443818235634225121270697057017774040051594785743103780104724649066257179245273005153399495150827220340351209775301655809059640100289320528708990598465764070566407771291806290451430033345653070856066768205716407079318684271039696039279873444487794972421109785915066012424452551737388194708086404414083522572946050265349628105451591140748207535614496552855648198035577408659957538439916616584485532029570090318871312313057010850122243898295696730160393768075790335172578492642197232857936588143763829092233812355276184918254951618508348469799836562394896224854034822855478686875958435436796785855391670039305713704017594268048958126062225286945926586412097165955223347262482186298365472652348874973325632788079625404431668832834469774658036597663862484398921057148044230461883595608424086866215889582966757755070627365824639454521132319125668299077110442356642661205097061954191900630204848878450477520344446430846498108919321285094884536720483917796476389402321324417123419687855597322584685916201691908240356224551742221520613897316789955347259580278342143894647497713021186123359897182314030932138041740193656006408828863848329829189619521642253829593726534200740946359314599341481800531267804386944981059572621738943707135760523529573704177197412317313475260800199576145206015188372937450879476389606482368275050905453805524074928627819735273507507782170153955259870691129139469330995593063538277128097902233279378176229316947046582215737686336248234154711591886441488044832633936673757919392616486484162811021451236300919750099418966357488087644951766273098994715587248599713797119241108892079683733681259804524980370545030228696894766651825873995447540499850406275008297294120518689280511732000317446804557398761908424627589665614121294062443688115808897067257165180970762456799039276884700228203141879174326179359212877520483099784691028269532589981864)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [696982703249649478249851455884525466313864,3783299521305104720459468760287,210647082922008250115744543157602368101334083077203865058383389939,948683694864912028049494096455777492725202964712413628725871405237133001105761644,461828554846790351815927150,14136394299343703125710114661529570579817808421321551328736367520784737773,13357264235782517375108624675305169922912337798816644498180641504478284844242311472628,1637933395265412880064328431221245675408278380647701428546118412956919874722096630,70000234102197781996276703989844219116394896638329127288552931548490173744800765732783235155345171962,52226485650093978431908012392948315199452518886207951566727041322068201521753346720784899759570839039]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1632759082756777281399803393258349029330435918605019590821340802273161715795142556599526927766068246353931463488743393978901833228874651516185328856533437134507406038248852376367297606238741182380935704768252310285544439251773070199045164390918295807127940582893112115860227142694528413625315139189043828978848772913023020267111498855210806078030067729323208270787412331297702275784630027954389146680338308168731488023183224377403567980584550656456295805878327786573356840063225444380681079634545122619090139514978973387896169151928170478338070642885658636837753123769383688043563685032570598554034541390615374738874771456496337863079297142307136213938908521168991262930904385029108011087791644804810353643787727431165857517123532708224998777541788093827227598050835116574358142410920943146158289926321195624489769930083135440235071587925287869159335046848478761790329185616369134645248556423588378265487068639534317174887425924428817131009660839580657664535393675684685982858010871735689753580225294962096884573548712163748026467282575824808448367779753624611013635485062518415011427992548110883280939503424874298812880957358037448428225260575037208339576580884872809744169619912809735848649948033544201432901244094135340564318805847145816728621628090854244482468066156432397361376220701388950087669050558466867257403354690047829174320472013379086299313456479788882634380584775112372825739250293092905323344825577355055565577121100513849007809729218342982365289949472665138662454358496262143219926445145976225877617772160903236979337794856462043579840586342586494540777460865400183226087477194700598568625604721914279376816512735998917247457965047067601603903412119708283142595688780189908444226850961263759013407676669806090674953776001648658541971940595919029538942965563298118464982458134791416205248230830708095189476879366779962411462268731582112059557789312248812014190325768044671974226194376876873079247877376532376402037784966497285362873322994019458226439964493244412415992964827860518051143053931931358197083041560911559192687006591081869761260614684728722438430888185695528547998110900807109721947483429429237842265919577943461728273270280494345943217613739145372132548346392074262533174629183852819945493596099530455898818707090967922486925984275136336832578128881037639977952407286910488409008345926935644675264008594560565897409710677189906646155245788421612362083388187050299510365002568061352081319460021907760103264253342092284337587369716732101198612281912573252270830288478100943058867139896130544756385877645593476106197472458842249230591555677861088871371171006353150830479366039993711697759993025976003389340170504008678466481394667120522995475251064452677838339762425011733879926353840505914669651542239219873012054244820343660961145706227946982493797854929701488715810354788368847059529584259585567842932708)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [210647082922008252308755311606316518520035361726118541180983732152,12749861503706718157999044420464823319598618927448021615165428306015241700528007309252,3138928049117895378113309665126890722628483100665493219291,8211194306542473804077074040157985659226415630731317213529527597100593122335877854804349846448127]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 49230388782647680104317470843598887310955781163747994537617452164483128609987066208105241637781447449382139443079828633649007536301141321268928448640838888422348886073234481838648162955073560496713590615485582994721362835174304304737891539879520424904375331165406478951816852751594993918169662755763495805154484044769342525508115184842284621136896108419297982010878775799721957405197049548250844949274850695058585978066915781980551253181964550236769913886824961763367881468986071644833079165871159500496923730577592113348515516263531060258028113586385935465215780224245670057898046728864444579654166228292652913834311970444437787099299006258054863145051644703802749070574759524870602600679671499208411003050154725742819343795233809042219129390856644223359460176321577106270779297697434991226107332603268969872061109460717851921517694882765080718923455742279089096800867013573785900860003136460026809492468199818708888539062368041098976548281031596179469996105040473601624279181883759304155034726882055919002698794254295898296188136619854466475844372206440370192011371305913364018522956391429316574997928206838272629098320804348222416990129365119186079961550428246572557760238075965137684211437994686375878658151077640980079918121504611827094893580526332495626465113218851238345528213254496529597505753078627181271077170424704331913766813162372392381484020240935997427609853845480342596151056234918567581081542581682599444446372648207991034368266729353396652674771384481065560704192070763589940855737415160345242521752072875371467809684941625984187936588596248219678174955904477332910808410463358549014838943852935009998402405820077051516541505393827142965907831985734028105520659027984860208985934833186078281586639423311850890394429935014698597046867489191457875144500418796245961605833370088771230020536231316778562226103098153978038069064463917279358977319485498897280925135582790315328530076548639103105677780567100554947990672653941715675911209714730280683092718014384096628888087687880658537361257946179656045122731683811529321413804349095941688217357098651758161559569898351740943427150427896080940854552480571330740602644792817418452679863729881587087145130062026865368197927809782371223616850799349993073529400686417844104773524588480724301083304779936559779076180989567333382172082561386685790140130925146508812936029298801197365155185885548099301300791599519937880891521275055966059992563595015826245113471971590973046709646067666826499284604237902629215152999754372213228645272685850729443541204028968438177665358780216883068414087794689247288510749014747470650955766058375672710802200359304945714643943801759888484845955711032082747718857769986653003278160111511166283308303869759780699040113481636299247194643872605727678934432143520289091028288170568351199110746451509217623704005555937824953245)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [25713755239502960219207097553418257824869883188122042220308941,25713755239502960219207097553418257824869588022202464358001102,25713755239502960219217997223389431459992924903347477012441551,25713975954780902067817891021492124557902570002609223076309456,25713755239503691639140686398828252779712041130091774528874961,25713755239502960219207107523033963536704160464006130289502674,38872361067421722141824038618618700838484084292001013033566227875632409045,14136461699210371002315589832650672373813393283319833547135420432520473051,14136488680551007952337975543691777936464817861335107906203857127477504483,26946143380167627917136779757585480686029412932255556622871742638654122481,573441919166986450225050729060025782616263925243091011806335355333282836125211823544227722154758803450367]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 2038060536862487660188815865436261099550129124771336183255444815617911934351806559640998027194509106479263359830241430452898016864223629386112123915109628269785608297973442393098980547015104294266909247269830411803174366200623139427142872385763584355419813902934390305500667066447780774401750304544804716418439494274568531220688619176737964096424997477815692604022616856922097654402498720415155198445489660536342951136837252895137026816433347250013594973282575316915304473786766492146122027492285517450275446853818309150852475740962178513463541519503502769021025805505813558608238695967648896857732981412763238716246601202903148928029960147268926612276869951335768763340869811697691770022055671944436463919952068362235850581143576291415683831798688709267210304708903683032798417052072763104180952568167029313831046550645019942488978438255942827777628061874949700990941634410372727628472071294303918615078784773127310518878153737760653561151799363875606451365458785987613037920977570859617323058872709031757773516508142151593657535155956597391984145490330068666959113909934029186027184472431815680248710466402950503356786625974382007718417108631641102684971230897694868053283161046320419895414337297411086412253977039195677835072413228805255677492731592596300594481475440854401731578929711575915780693570340023991484710195009658872872413651477712644965293750873353681125444658047824827315400373904767997289358417313833465004086126723120205580626275462766851291436999565382589497657199943774303724737023926538945777087210091745090737063614101824599341546740515761333479352373799981082061673648898595222347690682326954783510980530890510516859783667974157888027546359494407613151772204607945749864120541959948445796294506818047989225864136948387910267111049224825184644819694581842022782385582232445378204232874815873884219673259930338015607263968961700687241666170307828724507996841200147489542121625988415873257283125990505431956907811178416489469928540675171060342337025689413491990640530565225689180027791201256299484189559884329740125228896041851476241194415719934998427139485486924081983025436971670242745563434749270827726734595503116868557476683880001901447638570696173436216190774288406812127472368930943705684516276602184618525597452980742559959336873816639880386152775665958563980196506952115719397793402689433149757107812699669305408141359018543821984710030589423441819419651434595785390347935740822917995615256355973153169133995741041562191503460918211536244986680623574555189171278936755419349729738762524364787861094425154307234974978649094035860201654554873369380542551203879837621423812881240098105560236575152505454022205628030267802465533682923175331751258944665661686180964943234914328322027800255544723298409018916381753806914604217729216303103716112884677185298791534061875206425192422700358883667022317466646254020)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [3138886137634638698633678900563752175887400866222274931520]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 321 s45 27136 (Replay.Compact.unpack 321 27136 102050501021866928171502995034929463766191682769811624359713102784413570978856171364372219150138752991962279406802589137073671127039114590032533051043990920957627066535802558838080508092044867601518835271267609120417491307407258940731863051527877498445441442498891150794905407409649164826092330878577235955052747700449326556043314656059074787816798723250345721978403042014566162758890914968171635529707815927416996345937460904668866826270105389759879192611212094555015513005944539124942369143121058638607305080364426652120235272072176090271385673609533872319949488868212558732413585275111277131832832546538174648511126052870942164611735240298462629172083445911352931459019937359165682092927279536074448200071850487865794460645050746378886393185352044216208174847142516322597789413660781035347568553151613662806056899797687636159437850332390243884912071619412503030193602630788879803570044866385715625121468401675962604078016882819647768572136674722788823661668331304665390297499183050449282533875903903786419938803878029145186203252601952774980109687115652303292215965390494074811661947175031552394422817439782587541704894661247491456491801769045841171762110183102614109914209958933856342775970935016462120283763514240861500974777668194242751275802476676483604405195548034972209918230741176512223200477469915087702887108267405792698882521553844337441173041779194577972477616764349683156808121572584122480995377333527280869705565588711747447005935055130698185174029627019697271746389311373798870658154327526818713507333551828602453574484472817060014043438673455305199596572424149686365551326610720506671879082370504213224421956495058186203848143105758866044830825838028407102455036900304833071792123546502256985131222184828848474046832722740404982268392)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 340287560505255243615320189730478637072 := by
  have h := step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))) 27456
  rw [show get s46 27456 = 340287560505255243615320189730478637072 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have choices : ∀ i : Nat, (340287560505255243615320189730478637072 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=62 ∨ i=79 ∨ i=94 ∨ i=100 ∨ i=112 ∨ i=128 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (340287560505255243615320189730478637072 : Nat) < 2^k := lt_of_lt_of_le (show (340287560505255243615320189730478637072 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (340287560505255243615320189730478637072 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=62 ∨ i.val=79 ∨ i.val=94 ∨ i.val=100 ∨ i.val=112 ∨ i.val=128 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
