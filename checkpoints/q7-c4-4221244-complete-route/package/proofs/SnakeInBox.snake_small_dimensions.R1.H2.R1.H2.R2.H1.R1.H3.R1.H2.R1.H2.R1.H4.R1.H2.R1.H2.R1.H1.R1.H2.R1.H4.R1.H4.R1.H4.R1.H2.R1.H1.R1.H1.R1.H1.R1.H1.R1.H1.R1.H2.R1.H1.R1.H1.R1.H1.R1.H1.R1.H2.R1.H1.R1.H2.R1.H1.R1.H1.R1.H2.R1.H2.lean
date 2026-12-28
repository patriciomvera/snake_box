import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2060716 : Store4 := (node (node (node (node (node (lf 57349) (lf 128104984289445) (lf 62128917192721) (lf 9445872513899808129212)) (node (lf 92919001391241) (lf 1450033) (lf 12839492374438441861196) (lf 3326269)) (node (lf 1677910023) (lf 68723570860085) (lf 495453140528185382) (lf 9664364560)) (node (lf 303139) (lf 128106595147913) (lf 62129856716849) (lf 15436636262))) (node (node (lf 4630585349) (lf 483375) (lf 6107619411) (lf 3252619)) (node (lf 1216014783430647814) (lf 797232803100295312) (lf 53332690051105) (lf 3260747)) (node (lf 2214797321) (lf 516143) (lf 7584161893) (lf 123155503644696)) (node (lf 99517413531813) (lf 1695949) (lf 2007251) (lf 15301640276))) (node (node (lf 4765048839) (lf 4094009381) (lf 135804250415303) (lf 3277077)) (node (lf 114910844690577) (lf 32988906012708) (lf 9445746396616225063072) (lf 3277151)) (node (lf 10805797005) (lf 55531042086981) (lf 1941739) (lf 876579)) (node (lf 6912548903) (lf 3984911095072614285324) (lf 138554908639412) (lf 15772418144))) (node (node (lf 22541666164741) (lf 4228259887) (lf 6376104027) (lf 3309861)) (node (lf 14161240211) (lf 101716973658265) (lf 130307497681061) (lf 3260783)) (node (lf 1318945) (lf 118211393167559) (lf 139104127590573) (lf 13087703092)) (node (lf 26940786663433) (lf 5302181903) (lf 68727732019293) (lf 26940786663433)))) (node (node (node (lf 286727) (lf 101716705222793) (lf 114912858284177) (lf 140754267586798)) (node (lf 7379454317793297612932) (lf 7583703087) (lf 16980353243) (lf 3227973)) (node (lf 5838659591) (lf 68723570810925) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 1351717) (lf 8560262142083443769540) (lf 508967238012370992) (lf 16913031292))) (node (node (lf 11074084997) (lf 10994736881380318609442) (lf 14698569875) (lf 3350935)) (node (lf 11745239183) (lf 434227) (lf 53332622934048) (lf 3211601)) (node (lf 828750302635278472) (lf 4228259873) (lf 128108608659657) (lf 15771828248)) (node (lf 125906229469349) (lf 1794255) (lf 2023635) (lf 917588))) (node (node (lf 13355786375) (lf 3984766962290204639244) (lf 9076770979996205891734) (lf 3326231)) (node (lf 7674638256168252850316) (lf 1098981675520925874) (lf 15504023779) (lf 3195235)) (node (lf 120957017735308) (lf 125907840344261) (lf 1941613) (lf 98967321215016)) (node (lf 88859811084653856798556166) (lf 14832738501) (lf 2056315) (lf 15301697636))) (node (node (lf 9740061028098481635332) (lf 7449600047) (lf 16846135515) (lf 3309863)) (node (lf 5704687635) (lf 4228358203) (lf 8707908163813707907236) (lf 3252619)) (node (lf 6509830161) (lf 118210990497927) (lf 1957999) (lf 123157382692916)) (node (lf 468400752277372936) (lf 16040730831) (lf 68727664902236) (lf 468400752277372936)))) (node (node (node (lf 1597573) (lf 6789194545579406164104) (lf 123709085556881) (lf 140753999085758)) (node (lf 9731940485) (lf 7583703085) (lf 16980353229) (lf 3211591)) (node (lf 10268893319) (lf 16980091067) (lf 9076870067985174806694) (lf 138548129792016)) (node (lf 55528894308389) (lf 8560262142083443769480) (lf 1007667) (lf 15302459492))) (node (node (lf 13221798021) (lf 1532079) (lf 50583239802948) (lf 3293449)) (node (lf 13892968591) (lf 417811) (lf 141302345441489) (lf 3178845)) (node (lf 7969822190145161576584) (lf 34088887386144) (lf 128108541542568) (lf 12080021539)) (node (lf 125906229436549) (lf 1679437) (lf 2056371) (lf 126458199326806))) (node (node (lf 13355901063) (lf 11611185293) (lf 123709622509721) (lf 3211553)) (node (lf 188435) (lf 4228276263) (lf 55531981545509) (lf 3178861)) (node (lf 10403111055) (lf 918844288368394372) (lf 68727060930637) (lf 117659019165736)) (node (lf 127005338427527) (lf 15906480269) (lf 13946297033705294348346) (lf 15772467302))) (node (node (lf 110511187370119) (lf 11879702671) (lf 1810525) (lf 3244331)) (node (lf 5704687621) (lf 4501284810151336230938) (lf 1892455) (lf 3277179)) (node (lf 1843361) (lf 127008023044231) (lf 13503521126143666798638) (lf 15772057652)) (node (lf 128104447402149) (lf 16040714383) (lf 139105067180221) (lf 128104447402149)))) (node (node (node (lf 106662426886276) (lf 8560118009301034123400) (lf 1728595) (lf 3162371)) (node (lf 11610988677) (lf 7583703057) (lf 1576312652513886286) (lf 3342663)) (node (lf 14429642887) (lf 16980091053) (lf 57731273498665) (lf 13087473688)) (node (lf 88253503491431971867082756) (lf 745551) (lf 67076786634802) (lf 1638512))) (node (node (lf 2617319431) (lf 1417261) (lf 51682885648406) (lf 3211535)) (node (lf 44533509398537) (lf 102266662445202) (lf 1013430876934635680) (lf 3342685)) (node (lf 1532059) (lf 1630403) (lf 893035) (lf 14362001443)) (node (lf 3154452519) (lf 6241755205) (lf 9224480056518695862450) (lf 138552827412566))) (node (node (lf 13745036271623) (lf 15906218125) (lf 123159866687640) (lf 3178789)) (node (lf 10403111059) (lf 4161159206) (lf 486445941139456068) (lf 3309933)) (node (lf 87971266216078) (lf 56630151012359) (lf 110016382146554406048989228) (lf 11275165736)) (node (lf 126455515504774) (lf 6376005711) (lf 2056411) (lf 1925232))) (node (node (lf 110510650499205) (lf 12819226767) (lf 53332555767885) (lf 3178801)) (node (lf 1243039680132481028) (lf 9224227824150620029082) (lf 61029808136231) (lf 9663963152)) (node (lf 10805780625) (lf 114912455614661) (lf 16040714415) (lf 1597524)) (node (lf 128105521160359) (lf 53331750412305) (lf 141304224522429) (lf 128105521160359))))) (node (node (node (node (lf 155653) (lf 101716168319113) (lf 12396644407632502292496) (lf 9335178535360133824700)) (node (lf 110511187435657) (lf 3288719401) (lf 12839492372788973043788) (lf 3350935)) (node (lf 47830433718279) (lf 4094074925) (lf 131407277777095) (lf 117657408552976)) (node (lf 319523) (lf 114912455598217) (lf 508967238281003088) (lf 1597547))) (node (node (lf 303109) (lf 876591) (lf 5839151123) (lf 3260675)) (node (lf 9731956871) (lf 97318457409704) (lf 53332689952801) (lf 3293515)) (node (lf 17593863946248) (lf 1564859) (lf 62129454227497) (lf 125354526933016)) (node (lf 95119098552453) (lf 1679555) (lf 2007219) (lf 15435874388))) (node (node (lf 9597689991) (lf 3020201997) (lf 1108004270019068102) (lf 3293461)) (node (lf 6493974569610265067656) (lf 101716973740197) (lf 1859683) (lf 3293535)) (node (lf 14832328845) (lf 55531042021381) (lf 1958123) (lf 1925155)) (node (lf 56627600613383) (lf 14027432133) (lf 2023655) (lf 15033303136))) (node (node (lf 22541666230281) (lf 7449485359) (lf 8255152219) (lf 3326245)) (node (lf 945853788618670227) (lf 12416614568) (lf 130307766132933) (lf 3285391)) (node (lf 2214797329) (lf 127007486189767) (lf 139104127393965) (lf 13423247412)) (node (lf 26940786647049) (lf 7449862223) (lf 68727732019261) (lf 26940786647049)))) (node (node (node (lf 286739) (lf 128105521225897) (lf 123709085573265) (lf 1153058960071049406)) (node (lf 1206988890464952324) (lf 3288703017) (lf 139103322218701) (lf 3293509)) (node (lf 10256777027746147745798) (lf 11658900734477227950124) (lf 9076870068535266394278) (lf 9664552976)) (node (lf 29140078370853) (lf 7969930299079227113608) (lf 508966138500743216) (lf 1638484))) (node (node (lf 13221568645) (lf 1433773) (lf 981902380672499858) (lf 3178761)) (node (lf 13892722831) (lf 3959857203) (lf 53332622835744) (lf 3260753)) (node (lf 972865490711134344) (lf 4094042145) (lf 128108608659625) (lf 10201464856)) (node (lf 125905424130181) (lf 1925327) (lf 2023603) (lf 16912449620))) (node (node (lf 11208351879) (lf 11879686309) (lf 1108004270018969750) (lf 3162395)) (node (lf 7674638256168252850312) (lf 1098979476296319140) (lf 1876069) (lf 3228003)) (node (lf 120958896832666) (lf 112713432342661) (lf 68727060930661) (lf 13087604776)) (node (lf 96218610196615) (lf 15906480325) (lf 8389615707) (lf 15772450916))) (node (node (lf 92918464454791) (lf 4058562945784431820814) (lf 14832853147) (lf 3326247)) (node (lf 3556974597) (lf 4094124083) (lf 9003056068993060733092) (lf 3187075)) (node (lf 1297089471455625232) (lf 127007083520135) (lf 62129856897103) (lf 125356405981236)) (node (lf 468400752277356552) (lf 14027448463) (lf 68727664902204) (lf 468400752277356552)))) (node (node (node (lf 1204359) (lf 8560118009301034123428) (lf 123709085524113) (lf 137455464202430)) (node (lf 95117487743109) (lf 3288670225) (lf 1135030266232520908) (lf 3227975)) (node (lf 14429659287) (lf 12685058221) (lf 1908841) (lf 10200834072)) (node (lf 55528088969221) (lf 8560262142083443753096) (lf 811091) (lf 15436677222))) (node (node (lf 882795696314450053) (lf 1925295) (lf 1761367) (lf 3326217)) (node (lf 927837190414786694) (lf 12550840499) (lf 141302345441441) (lf 3244381)) (node (lf 972878685320454280) (lf 4161142816) (lf 128108541313192) (lf 1597475)) (node (lf 810742502202318980) (lf 5436448837) (lf 1859795) (lf 14362173526))) (node (node (lf 13356032135) (lf 15906218149) (lf 119311441666201) (lf 3244321)) (node (lf 417811) (lf 4228276247) (lf 59930430971973) (lf 3195245)) (node (lf 12819062935) (lf 1026932878448541828) (lf 68727060930605) (lf 123156577386536)) (node (lf 95668787273862) (lf 8707854109071898083468) (lf 2072827) (lf 15435956326))) (node (node (lf 110512261111943) (lf 16040468655) (lf 53332555817045) (lf 3260715)) (node (lf 1243022086067339268) (lf 12819341499) (lf 57731273252903) (lf 3309947)) (node (lf 10805780625) (lf 7896134315035445444742) (lf 13503516619794991923246) (lf 12080513076)) (node (lf 101716705222823) (lf 1071971074416623758) (lf 141304224719069) (lf 101716705222823)))) (node (node (node (lf 1089541) (lf 8560118009301034107016) (lf 5839167571) (lf 3187075)) (node (lf 13758472325) (lf 91882494582086001678942224) (lf 1576312102422495310) (lf 3162443)) (node (lf 1253401) (lf 1135011022429913260) (lf 7584161895) (lf 13423018008)) (node (lf 88255274378863047984037892) (lf 876623) (lf 2023669) (lf 16913072252))) (node (node (lf 4764803079) (lf 3288703013) (lf 47834259308566) (lf 3178773)) (node (lf 1771031555610981269512) (lf 1482805) (lf 1153045214430691488) (lf 3162463)) (node (lf 1794203) (lf 1728707) (lf 909419) (lf 15033172003)) (node (lf 25841275035655) (lf 7315497029) (lf 16980549861) (lf 125359358771296))) (node (node (lf 22541666164743) (lf 8707709976289488437388) (lf 119311374549144) (lf 3195173)) (node (lf 12013723795) (lf 4161159190) (lf 486445941139456036) (lf 3342701)) (node (lf 104464343318678) (lf 56630687883271) (lf 110016824881924623630434348) (lf 15771959336)) (node (lf 1384489) (lf 7449747535) (lf 2056379) (lf 16912449643))) (node (node (lf 92919001325701) (lf 16040583343) (lf 68725987057749) (lf 3178813)) (node (lf 1237015) (lf 1548349) (lf 495453140528414790) (lf 92368640737296)) (node (lf 15100813465) (lf 119310502125765) (lf 1076488969238724782) (lf 14362894422)) (node (lf 128104447402121) (lf 62128917192781) (lf 9445872513900345131228) (lf 128104447402121))))) (node (node (node (node (lf 286725) (lf 128105521160357) (lf 12396716465226540220432) (lf 9445872510601273245884)) (node (lf 110512261177481) (lf 26941189333009) (lf 139103322218715) (lf 3178821)) (node (lf 5838675991) (lf 8389107765) (lf 131407143526599) (lf 123154966773776)) (node (lf 417827) (lf 128107668906181) (lf 508967238281003056) (lf 1925315))) (node (node (lf 565253) (lf 483363) (lf 14698602707) (lf 3293443)) (node (lf 96216999387271) (lf 97318457409680) (lf 53332555735073) (lf 3342667)) (node (lf 101715094462601) (lf 1564847) (lf 7047258153) (lf 126454038577176)) (node (lf 125905692598437) (lf 1925325) (lf 2056439) (lf 876628))) (node (node (lf 10134560903) (lf 7315234853) (lf 972895731106496662) (lf 3326229)) (node (lf 7674566190327676371080) (lf 846777897163571364) (lf 6913040483) (lf 3318163)) (node (lf 14832607373) (lf 1459212463857246212) (lf 1925347) (lf 917539)) (node (lf 6912598055) (lf 14832771277) (lf 2023639) (lf 138553498501216))) (node (node (lf 9739988966106397196292) (lf 4228243495) (lf 8255168603) (lf 3211559)) (node (lf 3556974611) (lf 12416614552) (lf 9003074085041039229124) (lf 3309935)) (node (lf 53328528744465) (lf 113812943986823) (lf 1067481769849749676) (lf 12080283700)) (node (lf 468400752277372964) (lf 6375989263) (lf 68727731888189) (lf 468400752277372964)))) (node (node (node (lf 1161947396767268868) (lf 128104984289417) (lf 123709085556937) (lf 140754267586750)) (node (lf 1207006482650996740) (lf 26941055115281) (lf 15101305037) (lf 3342661)) (node (lf 10268893331) (lf 12685107381) (lf 9076843046387410583718) (lf 15771762704)) (node (lf 55528357437477) (lf 8560226109437932765320) (lf 1007715) (lf 14362935382))) (node (node (lf 11074117765) (lf 1532077) (lf 5704933445) (lf 3211529)) (node (lf 11745222791) (lf 3557187603) (lf 53332488618016) (lf 3293521)) (node (lf 972878685320454294) (lf 4161241136) (lf 128108608430249) (lf 138548666662936)) (node (lf 99517413499013) (lf 1794243) (lf 2056419) (lf 123159664394326))) (node (node (lf 13355835527) (lf 15906250925) (lf 1108003719927611542) (lf 3195163)) (node (lf 7674638256168252833928) (lf 1098981675319574692) (lf 59930162520133) (lf 3309923)) (node (lf 120958896832652) (lf 125907571875973) (lf 62129722662989) (lf 13423149096)) (node (lf 127005338443943) (lf 13758931085) (lf 8389615675) (lf 15301738596))) (node (node (lf 110510650499207) (lf 11879702695) (lf 14698569883) (lf 3162411)) (node (lf 5704458245) (lf 8254890043) (lf 9003074083391570215076) (lf 3195259)) (node (lf 1319065) (lf 127008023109831) (lf 62129856897071) (lf 126455917625396)) (node (lf 97318121824421) (lf 16040714439) (lf 68727664771132) (lf 97318121824421)))) (node (node (node (lf 1597575) (lf 8560081976655523119240) (lf 1008921229322191048) (lf 17249050849)) (node (lf 11611021453) (lf 7583703081) (lf 53332690034775) (lf 3260743)) (node (lf 118207768879239) (lf 139100905971885) (lf 62129454243941) (lf 92369177608216)) (node (lf 55528894341157) (lf 647245) (lf 811059) (lf 1638507))) (node (node (lf 1105927) (lf 1925307) (lf 52232641372183) (lf 3178765)) (node (lf 1187857) (lf 12148170899) (lf 141302345375905) (lf 3277149)) (node (lf 155037179535378) (lf 4026925088) (lf 128108407095464) (lf 1638435)) (node (lf 1026919682631049348) (lf 6241787981) (lf 1859763) (lf 15772336214))) (node (node (lf 7305658333200028598407) (lf 12684992653) (lf 123709622395033) (lf 3293473)) (node (lf 679955) (lf 3422871575) (lf 57731139018789) (lf 3244397)) (node (lf 12819062927) (lf 1630279) (lf 68726792429645) (lf 125355600674856)) (node (lf 126455515512999) (lf 1695823) (lf 16980599003) (lf 138553901154406))) (node (node (lf 84122371432581) (lf 12819226791) (lf 68725987057755) (lf 3309867)) (node (lf 1243039678253383684) (lf 12685107355) (lf 61029808365639) (lf 3342715)) (node (lf 15100813465) (lf 8486430125394151096454) (lf 16040911055) (lf 138550545711156)) (node (lf 97318121824393) (lf 1712209) (lf 141304224653533) (lf 97318121824393)))) (node (node (node (lf 73733) (lf 483373) (lf 6107603027) (lf 3195139)) (node (lf 13758734477) (lf 97318524493969) (lf 1843297) (lf 3195211)) (node (lf 2214797335) (lf 1564735) (lf 62129454243881) (lf 10201235480)) (node (lf 88255274414891845003001860) (lf 876635) (lf 2056437) (lf 14362001492))) (node (node (lf 2617434119) (lf 4094042157) (lf 51682885550102) (lf 3195157)) (node (lf 2951695233922430500872) (lf 4094074931) (lf 1153045214430625952) (lf 3211615)) (node (lf 14698111123) (lf 1859779) (lf 876643) (lf 15301640227)) (node (lf 56628003282983) (lf 5167947789) (lf 16980549813) (lf 126458870415456))) (node (node (lf 13745036271621) (lf 1433647) (lf 123159866572952) (lf 3227941)) (node (lf 14161207443) (lf 3355754518) (lf 468429893160960036) (lf 3211631)) (node (lf 104464343318670) (lf 1468220762757849094) (lf 110016824868412175078228012) (lf 11275206696)) (node (lf 26940786663461) (lf 6375989319) (lf 16846119099) (lf 16913358972))) (node (node (lf 110511187370117) (lf 16040452239) (lf 68725987057741) (lf 3277117)) (node (lf 1677910035) (lf 4094124085) (lf 495453140528414758) (lf 98965710602256)) (node (lf 15100813457) (lf 119311039013063) (lf 62129856946257) (lf 15033983072)) (node (lf 101716705222821) (lf 53331750395921) (lf 9445872513900345131196) (lf 101716705222821))))) (node (node (node (node (lf 155655) (lf 128104447385737) (lf 123709085573321) (lf 17248936127)) (node (lf 110512261243017) (lf 3288719377) (lf 15101305051) (lf 3195205)) (node (lf 5838659603) (lf 8389107757) (lf 131407143297191) (lf 125353990062096)) (node (lf 811043) (lf 128107668971721) (lf 508967238280806448) (lf 1597552))) (node (node (lf 4630814725) (lf 876603) (lf 14430134419) (lf 3326211)) (node (lf 113809185431687) (lf 1466419) (lf 53332622934096) (lf 3178833)) (node (lf 119309428007063) (lf 4228358177) (lf 7584161833) (lf 10201423896)) (node (lf 99517145063557) (lf 1695939) (lf 2023651) (lf 1925204))) (node (node (lf 11208302727) (lf 7315365933) (lf 1108004270019068054) (lf 3277079)) (node (lf 7674638247921714299016) (lf 9002857885867424759972) (lf 13060772241828668530722) (lf 3342687)) (node (lf 103364831690892) (lf 1459221259950268420) (lf 2056427) (lf 16912449571)) (node (lf 6912532487) (lf 15906513101) (lf 16577781975) (lf 126459138850916))) (node (node (lf 9740061023700435124228) (lf 7449468967) (lf 14832853203) (lf 3227943)) (node (lf 5704458259) (lf 12416516248) (lf 9003074085041039229092) (lf 3342703)) (node (lf 6509830169) (lf 127008023060679) (lf 1135037413930401964) (lf 117659824472116)) (node (lf 468396903785332744) (lf 14027448519) (lf 68726792364093) (lf 468396903785332744)))) (node (node (node (lf 1106053) (lf 128105521160329) (lf 114912724066449) (lf 140754267521214)) (node (lf 1207006484530044932) (lf 3288702993) (lf 16980386013) (lf 3162439)) (node (lf 118207768879251) (lf 139100906021045) (lf 9076870068535266164902) (lf 9664593936)) (node (lf 29139809902597) (lf 8560262138234951729288) (lf 1007699) (lf 15034024032))) (node (node (lf 13221601413) (lf 1925293) (lf 6241820741) (lf 3227913)) (node (lf 13892706439) (lf 483379) (lf 141302345474265) (lf 3342673)) (node (lf 972878684850667656) (lf 4161241120) (lf 128108474212521) (lf 11274616867)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 2056403) (lf 125358687682646))) (node (node (lf 11208417415) (lf 12684992677) (lf 123709622509769) (lf 3178785)) (node (lf 1204243) (lf 1098981675520925860) (lf 59930162520101) (lf 3342691)) (node (lf 12819112087) (lf 125907840311429) (lf 62129722662957) (lf 11274977320)) (node (lf 127004935774343) (lf 15906611405) (lf 8255135803) (lf 138553766936676))) (node (node (lf 92919001325703) (lf 12819243183) (lf 1126020867820241050) (lf 3195179)) (node (lf 5704687641) (lf 8254906427) (lf 9003074085041038983332) (lf 3219847)) (node (lf 1319057) (lf 118211393151111) (lf 13503521126143666995278) (lf 12080472116)) (node (lf 101716168335525) (lf 13893165199) (lf 68726725247036) (lf 101716168335525)))) (node (node (node (lf 1597587) (lf 8560118005452542083208) (lf 1008921229322190992) (lf 17249042656)) (node (lf 13758505101) (lf 62125695639569) (lf 53332690001999) (lf 3293511)) (node (lf 14429642899) (lf 16980091061) (lf 7047274597) (lf 98966247473176)) (node (lf 55528894275589) (lf 745549) (lf 679987) (lf 1925320))) (node (node (lf 1543577607) (lf 128655344124076) (lf 51682885648454) (lf 3244301)) (node (lf 44532435656713) (lf 12550824083) (lf 1153045214430691536) (lf 3293533)) (node (lf 1269907) (lf 1614019) (lf 1925227) (lf 688163)) (node (lf 1368103) (lf 7315529805) (lf 1728691) (lf 14362214486))) (node (node (lf 1122313) (lf 15906349229) (lf 123159866687688) (lf 3326241)) (node (lf 1812127763) (lf 4228177943) (lf 59930162274341) (lf 3260781)) (node (lf 855771900466610318) (lf 56630687948871) (lf 68726792429613) (lf 126455112319016)) (node (lf 1035923583082487942) (lf 5436465223) (lf 16980598971) (lf 917611))) (node (node (lf 92918464454789) (lf 16040452263) (lf 68725718605909) (lf 3326251)) (node (lf 1243039680132431876) (lf 12550824091) (lf 56631493189671) (lf 83572547584016)) (node (lf 15100813457) (lf 8486466157489704943750) (lf 16040911023) (lf 1638595)) (node (lf 128104984289447) (lf 62128917192783) (lf 141304224653501) (lf 128104984289447)))) (node (node (node (lf 2483101701) (lf 385059) (lf 5704933395) (lf 3227907)) (node (lf 918828891648401540) (lf 97318390276241) (lf 53332690051153) (lf 3244363)) (node (lf 1677910025) (lf 516155) (lf 7047274537) (lf 117657945423896)) (node (lf 88255274414894044026257412) (lf 1486246157188972620) (lf 2007267) (lf 15033172052))) (node (node (lf 4764917767) (lf 7315267629) (lf 119311441748167) (lf 3227925)) (node (lf 114910844559501) (lf 4094074917) (lf 1153045214162190496) (lf 3244383)) (node (lf 14698373275) (lf 1613893) (lf 1007723) (lf 15435874339)) (node (lf 2751782919) (lf 7315628109) (lf 16443547829) (lf 15033262176))) (node (node (lf 22541129293829) (lf 3288719399) (lf 1794139) (lf 3260709)) (node (lf 12013756563) (lf 4161060886) (lf 486445941139210276) (lf 3244399)) (node (lf 104464343285902) (lf 1468229558850871302) (lf 139104127590605) (lf 138549740404776)) (node (lf 22542605918217) (lf 7449731143) (lf 2072701) (lf 16912449648))) (node (node (lf 110512261111941) (lf 8781505959783715618958) (lf 68725718556749) (lf 3309885)) (node (lf 47830433718291) (lf 8389107771) (lf 468430992672604198) (lf 13422952464)) (node (lf 123705863905425) (lf 128107668906183) (lf 62129856946225) (lf 15302418532)) (node (lf 97318121808009) (lf 62127843418129) (lf 9445872513900345000124) (lf 97318121808009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17421c3c3870829 0x125c21b45d18a7e 0x168c16747e186ae 0x6b418982c5858a) (w 0xb3e0d382c4835b 0x10c22d1c41b0871 0xe323f1c5e90b1e 0xf3404f47e58a5a)) (q (w 0x1fa62df83528fcf 0x1806302859d0c01 0xb72302c5c50885 0x323f5c4ff0b2a) (w 0x13ba3f6c05b00c2 0xb62274c4e90b3e 0x16d428544ef8372 0x16bc30447ef8b56))) (q (q (w 0x165c21c47f18b52 0x1fd615482da8fe7 0x44c3fbc5c5088d 0xb3410182c88ff3) (w 0x1fee09b81468407 0x1ff608681110031 0x111622285a90895 0x9d40ec47ff86c2)) (q (w 0x200e26284fa9003 0x1b5a402c6ef0d39 0x174c2ff46d78dc6 0x174c18a85fe900f) (w 0x11543c548098c2a 0x146c2c4480b8f3e 0x1e3c22987ac901b 0x114422a878c901f)))) (q (q (q (w 0xd9c286480f901e 0x204e1b384489023 0x112a40ac5d30bf9 0x8da225c5c506d2) (w 0x205e0d081a90f96 0x201a40cc1cf00a9 0x1bbc32648078c2a 0x55e0b681568c9b)) (q (w 0x56240dc5ab0591 0x1524301481d82da 0x6dc16c481f88e2 0x19d436286a29043) (w 0xb22411c229073e 0xda400c4825856a 0x8a43148676904f 0xc5c2de85fe8cef))) (q (q (w 0x20ae18e83329053 0x20b61c783c30721 0x8da324c6290c91 0x1484391482f8496) (w 0xce441348318e56 0x20ce2a48600904f 0x8a241ac5d508dd 0x5d425f46758cea)) (q (w 0x20e62478828906f 0x11ba41dc13b02b1 0x1ff209ec429027a 0x1ff241ec1130ef6) (w 0xd8c3c647fd8ef2 0x20c095483f86da 0x210e14c83349083 0x1b72422c5b705f1))))) (q (q (q (q (w 0x79236ec39f100a 0x174c30448478312 0x212e374861e9093 0x159a426c00d0ce2) (w 0x213e27284eb04a6 0xc3e1878315046d 0xe7c006884b0d3d 0x214615482c09097)) (q (w 0x136a429c6e90d3d 0x122423748558b1a 0xacc11b48578276 0x216e2af84e490b3) (w 0x139a42ec2fb0661 0x175c2dc485f8abe 0xaa416c4861856e 0xc4418c823690c7))) (q (q (w 0xc6631486268623 0x1362313c5d90b71 0x1392314c4310b26 0x792432c431067e) (w 0x21a629188678322 0x10da435c5d50b71 0x176c11b486d8836 0x21c6182833490df)) (q (w 0x12aa439c5530bd5 0xfd425648758802 0x188430f800c90ef 0x21ee09c815a90f3) (w 0x21f63c8854b0f31 0x17a243fc3050bd9 0x73411b48818776 0x213642682289107)))) (q (q (q (w 0x8a2442c0ef0e91 0x165416c46718ce2 0x22262c684d8910f 0x8da34fc69f073d) (w 0x17b2186c313061a 0x11ba445c4310b1e 0x2182446c5d90276 0xa54434488f884e)) (q (w 0x224e01480889123 0x96a15cc0df0571 0x100437f4895812a 0x2266048814c912f) (w 0x1fb244dc2a70599 0x139a30fc6210c3e 0x11e421846218ac2 0x186c30c800c8fdb))) (q (q (w 0x186e082843a8c33 0x16e2437c54710dd 0xcfc218489d8852 0x22860808122913f) (w 0x182a451c13b075d 0xc7416f48a58ba6 0x22a615482dc914f 0x22ae21d859705b9)) (q (w 0x192a456c0950191 0x1d4062464b8dd6 0x22c609d814a915f 0x17aa459c54b0bd1) (w 0x1af245ac5530612 0x201624d839f100a 0xc6a457c091115d 0x21c09948b785ea)))))) (q (q (q (q (q (w 0x22ee14983349173 0x57c0ad83ef1145 0x164c27d48a38672 0x53245fc43b117b) (w 0x15dc11b48c1812a 0x231621284429187 0x1aa4343c6ef0d0d 0x23260c482c4918f)) (q (w 0x4ca465c59309fd 0x152c2f548cd80fa 0x23462b48608919f 0x234e0db83550a19) (w 0xbe2465c8cb0875 0xa416248d58272 0x2366283861291af 0x74a46dc1390295))) (q (q (w 0x20ba13ac275009e 0x124286426f84de 0x167c2da82c6905f 0x237e2e1850c91bb) (w 0x23862cf85b50595 0x142a18cc3190019 0x14943e648e38b86 0x6c416548e58a4e)) (q (w 0x131427e48e78b7e 0x23ae1b5839091d3 0x184a464c2fb1191 0x23be18e88ed8ad2) (w 0x23c614a82930e1d 0xfca479c4c509fd 0xa5c3ef48f58156 0xc7430642978e22)))) (q (q (q (w 0x23de2c885c905b6 0xd1c1cf88530d11 0x23e6293879890a7 0x21bc11b83230c19) (w 0x183c2d2861091f7 0x184601787e68c1f 0x15ea1bbc33906ed 0xce41ba457b8a86)) (q (w 0xdce19c837286eb 0xd4a215c33b0855 0xcdc3f44353866e 0xd4619b83508fcf) (w 0x15923f4c44f0ffd 0x15042b345658a82 0xae617b82b88acf 0x156a17bc5390ab9))) (q (q (w 0x14e42ac455b8a72 0x7260c181c88ab3 0x15c20ccc1810331 0x14ec2b9455d8a76) (w 0x15be29d856e8ae3 0x66a263c53d098d 0x6040cf419b8302 0x6760c0819c833f)) (q (w 0x112a2b9c5bd1011 0x16ec42f47ff8232 0x18862dd86209013 0x228a42fc179115d) (w 0x189400648a382e2 0x187630e800c8c4b 0x8a2006c6230019 0x19bc11446238cda))))) (q (q (q (q (w 0x8a633982288cdb 0xe7a337c69b073d 0x1a841cf46738d3a 0x1a76351839e8d37) (w 0x131a1cfc6a5073d 0x1b3c26346a18d96 0x1a9636484c68d47 0x1742263c6cd098d)) (q (w 0x1bd42e846c98de2 0x1b3637685d08d97 0x1a3a2e8c6f30ba1 0x1bac35d468f8dd6) (w 0x188e37586228d77 0x18f2337c6eb0cdd 0x1bbc32d463d8dde 0x1b3e37786d28cb7))) (q (q (w 0x19b230ec6ef0c39 0x1bbc339466d8dde 0x1a9637786a48ce7 0x18ba366c6ef0d99) (w 0x1ba431f462f8dd2 0x1976374865c8c7f 0x1a22333c6e90ccd 0x1ba434946898dd2)) (q (w 0x1a8637486a08d27 0x1b8232fc6e30cbd 0x1b8c34a46d38dc6 0x1aae37186aa8d2b) (w 0x8a2006c6e30019 0x1b8c34d42298dc6 0x18c636286308d37 0x1952321c6c50c85)))) (q (q (q (w 0x1b1434546558d8a 0x1a5e36286968d17 0x1ada356c6c50d59 0x1b1436146b78d8a) (w 0x189636286248d87 0x198a34ec6c50d39 0x1a0c33546638d06 0x18ce34186328cd7)) (q (w 0x1a02322c6830c89 0x1a0c32b46818d06 0x1a0e3c280188caf 0x621d3c3a70031) (w 0xcdc00c433b8676 0x1b163998018866f 0x62370c7830031 0xcf400c43398672))) (q (q (w 0xe8e1d18018867b 0x621d6c3ad0031 0x1dfc00c46e38e96 0x1bae3bb80188dd3) (w 0x62376c7790031 0x1e1c00c46ef8f12 0x1bce3bd80188de3 0x6237ac7810031)) (q (w 0x1df400c47198e32 0x663b080188e67 0xeba00bc017075d 0x541d740118022) (w 0xebe0c386a2802b 0x1a92263c187098d 0x61c35046a3830e 0x17bc2a484ec8d43))))))) (q (q (q (q (q (q (w 0x159412b85fe8d4b 0x6a415a82ca8e97 0x8fc1dd88228ec3 0x1dde26d84dd0a72) (w 0x1daa3bcc2990665 0x1e423bdc7730a42 0x14843ef477d8a42 0x1ea23c0c7cf0eff)) (q (w 0x1f4a3c1c7a10a42 0x17ea3c2c5170a42 0x644160474b8e96 0x1e2646785910f0f) (w 0x17a2457c6850689 0x212a47ec4db0b1a 0x12b220fc41f083a 0x174c306484b87f6))) (q (q (w 0x24062b4858491ff 0x240e0c481b703c9 0x2416311867b0615 0x184c2b485850a9e) (w 0xba42e285d30642 0xa541998335063a 0x1cdc2ef82bb02ce 0x3f443c49078f4a)) (q (w 0x1e0c48387a09213 0xfdc1fd839e920f 0x35e06b81349217 0x23a2486c54d0b05) (w 0x207c2c5490f8382 0x241c3ce481f895a 0x244615988d4920f 0x244e09182d703d1)))) (q (q (q (w 0xcd248ac2af1099 0x14ec2c24917852a 0x6040f249198a72 0x109442b491b8306) (w 0x45c07148578baa 0x38e09b82b5084e 0xbda48ec3670a21 0x10c248fc69d0db2)) (q (w 0x64c26b81bf083e 0xc62490c1eb03d2 0x48c07680e70202 0x18402d83189247) (w 0xb6a491c0e71246 0x249e07e89258562 0x10c209ac13505e1 0x171447f492988e6))) (q (q (w 0x1662496c31d1257 0x7ac0f482d509a2 0xc74307492f8246 0x24ce2cb82da9263) (w 0xa9c2c284cd0b31 0xd1c30982c90ad2 0x11cc254843108ca 0x248c20f868d1216)) (q (w 0xc742d583fb07ee 0x16c08f82a705b6 0x3b41a3892f0592 0x1074254843108ca) (w 0x248c346890b08e6 0x149c0ed811b05ce 0x174c0b3881f07f6 0x241c48c891b0b7a))))) (q (q (q (q (w 0x28c0af411f8a4e 0x212e23c884a920f 0x136426d81930689 0x244c30f8670925f) (w 0x91c482461f8642 0x24de0e084fe926b 0x47a49cc3610c09 0x6fc16e411f862e)) (q (w 0x24403c80cc9277 0x24fe2a48582927b 0x6040c384db0e79 0x250e1f185829283) (w 0x242208fc295023d 0x152c26c49098202 0x251e23d84ac928b 0x14e429f85eb0fb5))) (q (q (w 0xbb433b890a9293 0x17bc2f484ad0b96 0x152c23d88fc9297 0x6e41578674929b) (w 0x135c26681e50b32 0x18402d84310c4a 0x242c490841d08ca 0x246c25484ad07ee)) (q (w 0x12aa490c54f1096 0x242c1cf858907c6 0x2484480494f9232 0x248c4a784730c1e) (w 0xccc425831d01ce 0x246448d87cf02ce 0xc1c073861e9243 0x59c19a833305fe)))) (q (q (q (w 0x187e48c891b1242 0x19dc4a58475129d 0xbfc18383fb04d2 0xcd4199858b0b0a) (w 0x1eac3d0854b02ce 0x246c48c86170c3e 0x149c08f849d052a 0x187e29f85e8823f)) (q (w 0x24862f685cb1009 0x7ac26f80610689 0x253e15785989297 0x184a4a8c5cd0bd9) (w 0x6e40f449538b8a 0x60c01e861892ab 0x39c26b812303ce 0x1014218806301da))) (q (q (w 0x1b6433786ad083a 0xedc1ec855b0da2 0x59c29c84ad0952 0x248c3574957847e) (w 0x2564149840492b3 0x256e17382c492b3 0x16c091803d03cd 0xd044a0895892bb)) (q (w 0x12a41ec89570c52 0x255e08f8167095a 0x256633786d10ab5 0x25624afc06103cd) (w 0x258611f89598a72 0x1ea24b1c02509bd 0x1a9a4abc957023e 0x8fc2ad49658cde)))))) (q (q (q (q (q (w 0xd1418c868c92cf 0x18ec07b4969804a 0x78416e496b8c32 0x64c4b1496d8246) (w 0x3f4080861d12c7 0x2504497859512da 0x1aa434386cf12ce 0x14f426d4941880a)) (q (w 0x98412f82de92db 0x187e29c861e92df 0x79a4b8c4c50b31 0x17ba4b9c1830302) (w 0x25de2ab8975847a 0x15544bcc3410c51 0x19d4356840492f7 0xf6430f892105fe))) (q (q (w 0x254617f89509243 0xa0c3a289210959 0x2486149897b12ee 0x15541d988890bd1) (w 0x231e463840492ef 0x47c0b389210f51 0x6244ad492192ae 0x24840b384a892af)) (q (w 0x25f601f84fe9243 0x25fe131825f11d1 0x13ea4c0c4c509b5 0xc624c1c3dd07c6) (w 0x78c0c9812301a2 0x25f601e897c930b 0xb624c3c3b30689 0x131426c4989863a)))) (q (q (q (w 0x18644c2895e9317 0x10124afc6d10db6 0x25624c2c399072e 0x1ddc26d821d077e) (w 0xee41df84de931b 0x26460738482931f 0x1a7c34d88790d6a 0x24bc21784d89327)) (q (w 0x259c33b86da925f 0x11cc07b49958a72 0x265e230880481ef 0x137a4b4c42f12d1) (w 0xefc26c4999885e 0x1a2435984829337 0x137a359c42f068a 0x21e436a896712d2))) (q (q (w 0x26761b3850892d3 0x24ba4cfc4c512f9 0x3dc4b386730a7a 0x1aa431e86870d9e) (w 0x14f44c640f7880a 0x18f64c78461132e 0x1b3c1a2896709bd 0x101407386a90d0e)) (q (w 0x263c31e84ab01ee 0x264207bc12300c2 0x259c36c895f0d6e 0x3dc1cc86b309be) (w 0x2574091806103c2 0x1f5c33840f7931e 0xb1417d832f063e 0x48c07e810110f2))))) (q (q (q (q (w 0xa0c0c481e30326 0x263c4b441e18516 0x11844a084aa8c7b 0x1b6435b84830732) (w 0x3b401284df12ce 0x263c07b80fd0c7a 0x46c17381e112ba 0x248408f81db0576)) (q (w 0x1d14141829302ce 0x14e44b640f7823e 0x1784267859883c3 0x18f644485ea899f) (w 0x1ea2367c031066d 0x47c49080f708f6 0x24860b780cc81ef 0x79a497c05b1141))) (q (q (w 0x5437449418046 0x25d24aec011002e 0x3dc3e6495f847e 0xd9c22e40f7823e) (w 0x25a62d787f7089a 0x7aa4b6c6170c19 0x12aa4bac19300c2 0x12aa4c6c461130a)) (q (w 0x120c1ca83b50936 0x1aec35586b7131a 0xc2c33d867d0cfe 0x3f40ef82dc8907) (w 0x1a14312894b0562 0x25d448d86230cea 0x11f42f383070f4a 0x1aa44c686b28cff)))) (q (q (q (w 0x137c4c7894b0d0e 0x120c4ba818d048e 0x244c19080630cfe 0xccc17482bb125e) (w 0x91c4cc4483866a 0x3433e830b031a 0x120c23d80e7125e 0xccc48d82e912ea)) (q (w 0x3dc08f82bb066a 0x19fe2de87aa8907 0x120a359c95703d5 0x46c359448382ce) (w 0xedc31446b383b6 0xc8433646b78766 0xcd41998951060e 0x1aa407b861f1236))) (q (q (w 0x12a41ec8977080a 0x18c08f8483095a 0x244e48983329297 0x231a4a5c0f71296) (w 0x24d2463c9870766 0x7940f084df04ca 0x126a49ac2e91236 0x19f435d86ab130a)) (q (w 0x24d40c6830b0cf6 0x18c46382e907b2 0xcd419982fb0d66 0x12a41ec89750576) (w 0x120c07b811f095a 0x14f426c467b9296 0xa9c16446ab8a72 0x28404780ba8d67)))))))) (q (q (q (q (q (q (q (w 0x7ac0f4818d0372 0x101431c863500c6 0x39c357861d0c32 0xf640768923125e) (w 0x246c25684a90d6e 0x19ec24180f7023e 0x5c19c406382ce 0x18c08f87cc811f)) (q (w 0xecc1db87e280c7 0x2ee183884c8143 0x18a07bc47b0951 0x172c2f6406391ca) (w 0xa0c1458674823f 0x4400a86f28907 0x126a31cc7b5002e 0x16b4309467b8d8e))) (q (q (w 0x1aee20e84308d6f 0x146448783df09fd 0x1b3a463c1c1098a 0x16b42844923802a) (w 0x107449449358c12 0x252e2b885849253 0x184a4abc54b0b15 0xff4256498587da)) (q (w 0x150c2a38608931b 0x265e2d882ca9323 0x266607d83550899 0x268623d854b0c51) (w 0x23e1b08369011d 0x1f6400b80150de1 0x26962e585e89347 0x11124d3c3070669)))) (q (q (q (w 0xd4c1c749a986ce 0x9dc0e949ab905a 0xe224d6c50d0a12 0xe224d7c3910056) (w 0xbec2f749b186a6 0x6240e081e49367 0x26de13d857a936b 0xe2a4dcc92b1092)) (q (w 0x26ee03c834b081e 0x30a4dec4270675 0x25bc19949bf8146 0x60c0c282dc9383) (w 0xc844bf83329387 0x260e4c184aa938b 0x271e1a3868b0db1 0x91c01289c98ab2))) (q (q (w 0x15541a087e29397 0xc840e282d8939b 0x27460e382dc939f 0x19d433886251212) (w 0x13ec0e3835c93a7 0xf6c1eb84fa93ab 0xcd24c1c98313af 0x71c27f49d9851e)) (q (w 0x9140cc49db86b2 0x277e0d3821a93bb 0x184c4f0c56909f9 0x278e2f685c90b1a) (w 0x12fa4f2c3050bd5 0x9e405949e7880e 0x1b8a0acc15b02b2 0x94c40a49e980e2))))) (q (q (q (q (w 0x27ae21585b884a7 0x111a4f6c54b0c79 0x20ba4f7c4510226 0xc144f6482f808e) (w 0x1d54290875c93db 0x27ce200858a93e3 0x12b24fac0710675 0x11409949f78802)) (q (w 0x238427549f9825a 0x1864342834693f7 0x27fe2b0860293fb 0x2512500c4c909cd) (w 0x145426d4a03898a 0x257c19a4a05898a 0x71448a495f860e 0x245616f82db124e))) (q (q (w 0x281e0c1818505b1 0x1b3a3c4c3050f11 0x1b3e16282c9056a 0x2826307827d02bd) (w 0xb32505c2290d91 0xd8c2844a0d8352 0xb12507c5c30aea 0x253a508c2e10352)) (q (w 0x171c4ce4a1385da 0x1d862df8760942b 0x204a50bc087025d 0x14a44d648138b8e) (w 0x26c64d789b09433 0xc5c50dc48f100d 0x287e18b8806943b 0x57a510c1731081)))) (q (q (q (w 0x2040944a23864a 0xa4c1994a2582e6 0xfd423884b8944f 0x28ae0bb84be9453) (w 0x28b62218051088d 0x1112517c3cb0ac9 0x464226436f86de 0x20241a884ea9463)) (q (w 0x18244db860c9467 0x21d60b28874936f 0x166251ac59105b5 0x4445114a378552) (w 0x13240e788de9447 0x16bc5164a3986d6 0x113c3ff4a3b8b4a 0x112e08a844a947b))) (q (q (w 0x103425c4a3f88aa 0x290e0d482ca9483 0x159a1b7c11506dd 0x13242754a4584b2) (w 0x29262ec846e948f 0xe2a525c5d30c05 0xc1c4394a4d80fa 0x293e0cf81ea90e7)) (q (w 0x1234528c1710971 0x295612b856694a7 0x162252bc4251459 0xc141604a59852a) (w 0x204e213881294b7 0x4aa52ec0fb05b5 0x11ec2184a5f80e2 0x298e07d82dc94c3)))))) (q (q (q (q (q (w 0x111a532c1130255 0x6dc0f44a67884a 0x29ae0b4877894d3 0x162a536c0710261) (w 0xc741964a6f8a92 0x29ce133855c94e3 0x180a53ac4270fed 0x16fc5214a7788e2)) (q (w 0x94612881b29487 0xb7253cc0790715 0x5c3764a7b8fe6 0x29f63d380150022) (w 0x26f2488c3231221 0x171c222844706e2 0xdc40518818937b 0xc7c068884c9033))) (q (q (w 0x29fe16c89cf05ba 0x2a060d482b3058d 0x1422541c41b0875 0x11841cf4a858b86) (w 0x170c2874a87877e 0x6ce01881b28a1f 0xc6247ac40911e9 0x222a544c0e901e2)) (q (w 0x5c38c4a8b88f6 0x2a363948011002a 0x16bc2d486150c19 0x101c2068014951f) (w 0x4143f982da9523 0xbce17982368fe7 0x2a4e2ff85fb04ae 0x268e3ec80111345)))) (q (q (q (w 0x17ac0118319150d 0x231254ac2c10bda 0x20c22b4a978b8a 0x85254cc129025a) (w 0x2a6e03b81a3053e 0x1974084893b0335 0x2a7633a86710c4a 0x2a2454fc4650d95)) (q (w 0x106c27b85990b46 0x2a8e12285ee9543 0x18941cf867508fe 0xb0407880e91512) (w 0x166423283dd1542 0x168c20d8a8309ee 0xc0c1828a0a9543 0x13dc2cc84651542))) (q (q (w 0x282e2d18a830836 0x9f613e83f10af5 0x2a861848aa30581 0x42416e80410875) (w 0x2a961eb835e9547 0x2a9e0c0818514b5 0x246a554c69d0ba1 0x152c47e4aab852a)) (q (w 0x106c53b8430955b 0x2aae2938aaa94ef 0xb2a496c92d140d 0x5d40964aaf8b6e) (w 0x1b3a558c9c301f6 0x13ac0e681cf061e 0x1d12367c4c9042e 0xb843978ab39556))))) (q (q (q (q (w 0x1cd2558cab1156b 0x1ce2558cab108aa 0x24b649682dd020a 0x1c4c30a81850306) (w 0x6bc3104ab79562 0x60c49687129573 0x18cc032492d830a 0x246c2ae82930dce)) (q (w 0x13f427f835703ce 0x2ad449646338a3e 0x140c186329237 0x87c0c381810012) (w 0x21c0d486ce800b 0x1cd4397873f0e7a 0x144c293851b0a42 0x1d1448d85bd0e86))) (q (q (w 0x152418b8814843f 0x16f40c3818109b6 0xc5c508421f843e 0x1cf4559872f0c67) (w 0x180a10fc92d043e 0xcd4238854905f6 0x10040b484ad0b16 0x3ec51246cf8532)) (q (w 0x1be4555872f1386 0x1cec2e987450d9e 0x216248dc5bd156e 0x1d0c16282c90342) (w 0x2066035881890b3 0x1cfc2bb830f10b1 0x1714309856909fa 0x246c38981050e72)))) (q (q (q (w 0x270c0c387430306 0x281c555872f063a 0x21662de85d30e8a 0x14162dc85050899) (w 0x14140d384270d89 0x141c54d4505859a 0x113436282370a06 0x14142db82b50566)) (q (w 0x1cfc2bb8819061e 0x1714309856909fa 0xb8438981050e72 0x1cbc36786f910b2) (w 0x3ec5038aab063a 0x60c2e987451386 0x1cec2de81870e86 0x4144e14503956e))) (q (q (w 0x2672283c7130a0b 0x7343f748198992 0x2a0416382370aee 0x1b123a1c1a90e86) (w 0xd9c071850d039e 0xb8438981050e72 0x17dc1a682dd0e86 0x6a427384eb0c42)) (q (w 0x1cfc39e85c30992 0x146c290872f0e6a 0x140c28987450a4e 0x87c2de81850306) (w 0x140e2b4860e843f 0x184c3a1c5af0899 0x166242cc3550fdf 0x246e0c381850836))))))) (q (q (q (q (q (q (w 0x1cda496c5590bd5 0x12744b6491b9236 0x172410f8a07063a 0xb84512491b9236) (w 0x14145558004933b 0x1648d85c30e7e 0x21c48dc16d0251 0x61416e80fb0e6a)) (q (w 0x1439782e10306 0x1cea002c5050e26 0x1628380051562 0x13f427f856910b1) (w 0x61c0c187450a36 0x113c39a45058b8a 0x21661b387348a0f 0x1cfc42c85070889))) (q (q (w 0x141600287390a0a 0x87c30b89690c19 0x141400287390b8a 0xb7407d8a07063a) (w 0x183a283c1850306 0x1d1430b851b13c2 0x141410f81870306 0xb7407d8a07063a)) (q (w 0x1cfa282c1850306 0x1d12282c5050a0e 0x1fba283c73f0a36 0xc742b483550b8a) (w 0x281c27e84ff01f6 0x60c39f850705ba 0x1439c8187030a 0x12b41ec849a8a0f)))) (q (q (q (w 0x17b420e83270952 0x11ec4b685c90b32 0x42c32487370d8e 0x1cec16e8a07063a) (w 0x2c00481850306 0x46c10f8747030e 0x1ce428385c70a0a 0x2ac42824005800a)) (q (w 0x3ec2264005800a 0x1455387308013 0x73c1b5850c8017 0x126e1e384e4843f) (w 0x141600280ef0e61 0x20ca283c471113d 0x9642b2464985f6 0x5342dd883387a2))) (q (q (w 0xbec42cc5ff0c02 0x1cc40c081850582 0x115445c489f800a 0x123c30a889e9173) (w 0x1724005874702f6 0x106c0c381850b32 0x115a3a3c5050e26 0x227e0968129010e)) (q (w 0x118c23c83f71551 0x1d0411284a90956 0x1b24425869a92d3 0x8944b48497092a) (w 0x281c19387450e82 0x166400581810582 0x1d1c39d8187030a 0x2e20d80050e62))))) (q (q (q (q (w 0x1cda0c2c0870255 0x59c19a400b8016 0x8961aa838e830f 0x1cee1a6807d071d) (w 0x11123a0c10f1025 0x1cec3a086c5022a 0x1b16005873906ce 0x1cee00581130e71)) (q (w 0x149439e86c50e69 0x1cf601883508d8b 0x1cc43a2c0ef0e6d 0x1c4a3a3c713000a) (w 0xf3c2b347458e8a 0x1cd422987449027 0x14398800b0e72 0x2e0b68184800b))) (q (q (w 0x1414389873b0e6a 0x24f2282c737000a 0x1cfa389c17d0826 0x14289851f0d8a) (w 0x1be2362c5050e5e 0x1cec095829302f2 0x15c0c181e5000a 0x604282872f12e6)) (q (w 0x1b143a340058e8e 0xf445224005800a 0x60e22987408303 0x23a2282c51711e5) (w 0x145c4cf46c58a2e 0x1cbe29c8a868df3 0x290a398c5bf1501 0x145c4c0473585c2)))) (q (q (q (w 0x1ce623f89cc8e6f 0x247a225c4530895 0x17144dc473b8a72 0x1d0629089448e7f) (w 0x25b23a2c291134d 0xad439a47478b86 0x23ce28c890e8e6b 0x25da487c47f12f5)) (q (w 0x11fc050491f876a 0x147c29287c68143 0x11cc23c839e928b 0x248e00b892292d3) (w 0x1804419c8330299 0x3444be884c92db 0x794160826105d2 0x704154886305ba))) (q (q (w 0x8f4160484d800a 0x704154884d03ca 0x153c2ae484d803a 0x1436f853b0ce2) (w 0x25ce00289fc8dbf 0x1b624bbc6151091 0x3fc21d46ad8d5a 0xbac16c497b8846)) (q (w 0x221c27e49a785d2 0x25763e5895c910f 0x12624dcc2e10591 0x273633989c38d7a) (w 0x27862e284250899 0x10c24fec16d02bd 0xc644b9839f08ee 0xac416e4a07800a)))))) (q (q (q (q (q (w 0x22042184a43820e 0x9405d488188fe 0x2ee00284310bda 0x3ca522c2670ae1) (w 0x2a0600286190c76 0x67a543c2e1113d 0x43c0964a9b8476 0x2aa60828a7a954f)) (q (w 0x143a3bec77d0f31 0x15dc3094aab8aee 0x215642a88ce9563 0x2ace088810d0e65) (w 0x170c28885431185 0x2ad620087989187 0x41408381091501 0x2aee2478602956f))) (q (q (w 0x162255ec5c50899 0x1cea55fc25f04ce 0x2b062c18589047e 0x2762561c3070bd9) (w 0x95417949d982c6 0x20740a4814b04f2 0xf4085425582b6 0x1112085c2db05b2)) (q (w 0x208a13cc0450092 0x137426d83bb0a9e 0xd9c46242f3800a 0x1a641af4ac58b8e) (w 0x10442058010958f 0x12ac1da84a89593 0x2b3628b86289597 0x18623bbc0050eed)))) (q (q (q (w 0x140064619800a 0x1876002861c801b 0xc6220fc005083d 0x1443c4319800a) (w 0x1896002862490f3 0x19da33ac0050ce9 0x143384677800a 0x188e00286228ce3)) (q (w 0x8a2336c0050cd9 0x144114229800a 0x120e00284829047 0x264a482c0051209) (w 0x144b54993800a 0x2656002899492d7 0x274a484c0051211 0x1448a49d3800a))) (q (q (w 0x282e0028a0a922b 0x2a5253fc00514fd 0x145444a95800a 0x160028a9c9513) (w 0x2a7631286690391 0x19d240cc5291031 0x2a241cf4acf8c4a 0x156e1dd855a95a3)) (q (w 0x19c569c6190c55 0x66c312866095ab 0x4400a873295af 0xe7a56cc7c1002e) (w 0x12245464adb8632 0xc7c2414add8922 0x13f256fc32f066a 0x1c92570c2dd0b2a))))) (q (q (q (q (w 0x15544114ae391e6 0x17b42f785cd0b96 0x16ac296850a95cb 0x95c0a64ae78b6a) (w 0x220c287425984b2 0x45413c812a95d3 0xb040118ad695d7 0x73c1b8850c95af)) (q (w 0x114c4204aed8b8e 0x2bbe0688a809083 0x2bc624b84950d3d 0xf3e1e783c70971) (w 0x2bce154810505b5 0x20c06c809f028d 0x27e4099812d0d06 0x8bc0778729119a))) (q (q (w 0x1cf4273409f874a 0x15142a083a509ca 0x27e60db85108e7b 0x142226fc54b09bd) (w 0x150c029c50b00a6 0x1a4c1af4af58a8a 0x166c40d4af78d3e 0x151c2de85fc9037)) (q (w 0x7040f44af98a82 0xaa40e082d895f7 0x2bfe28d87d895fb 0x2c062a185470c25) (w 0x27c581c2c50ee1 0x13c429983850f4e 0x7940c484e709da 0x1f6428e85450a82)))) (q (q (q (w 0x7043ad409f8eb6 0x25964b28402960b 0x183a04fcb05013d 0x154c4114b058a86) (w 0x2c260e08aa8960f 0x1e9c585c0ef0ee1 0x1a0a587caf9161b 0x168c3d34b118222)) (q (w 0x150c2a389529627 0x2c5e2e1860a962b 0x1e5a563c319158d 0x2a0c3d34b198a5a) (w 0x1f642a585849637 0x2bd40e94b1d8fba 0xb742cb861a83a7 0xd540828b1a963f))) (q (q (w 0x151450a87b50a12 0x28543cb45098a86 0x139c0d984e49637 0x15142a0822f0367) (w 0x74e0e9850a9643 0x1e9a591c41b0f4d 0x108c2cc4b2581d2 0x2ca60838438964f)) (q (w 0x2cae028804d13f9 0x8cc117852d0545 0x15142a181d2965b 0x4aa0e9c5c30466) (w 0xc5c3ee4b2f82f2 0x2cb659687969663 0x20ac30941d383a6 0x150c14085470b86))))))))) (q (q (q (q (q (q (q (q (w 0x1dc407d899c9057 0xc740db886305be 0x151c2e186130a16 0x1ca4599c5450a86) (w 0x20ac0b481670e1a 0x20ae3e08b2d03a6 0x8cc3e5881709cd 0x2cd62a28541046a)) (q (w 0x2cde19682fb0589 0x151c2e18613063a 0x7b40f982810a86 0x24cc30d41d383a6) (w 0x74c4714933820a 0x2aea0e9c5450a86 0x6dc3ee850b0b36 0xcb443182fb060a))) (q (q (w 0x15142a085430a8e 0x170c30948e38502 0x2ce62a18547063a 0x20ac0e988e30ee1) (w 0x26e20e9cb2d1672 0x7f4166482b85f6 0x186a471c2fb0592 0x16442c782dd09f2)) (q (w 0x1f742a588cf0b0a 0x1f0430787d90c2a 0xa042a1810502ce 0x1f62596c1d30fa2) (w 0x85c0c487370a96 0x74c3e88797010e 0xcd4596872905c2 0xc742d588e30502)))) (q (q (q (w 0x17143da8b350a2e 0x2cee0e987d10b36 0x1f640c4849505e5 0x21c30a82170f82) (w 0x2a0c1ab87970c1e 0x150c59d87dd0b46 0xc8418f84c50a6e 0x2cb439487a705c2)) (q (w 0x74c3e88517063a 0xa0459a88e3066a 0x166c2e287b50b56 0x2cf604381289677) (w 0xb8459d80fb0f2e 0xcd40b08b2d0e52 0x16ac140831d11c6 0x2cd428b85c50f6a))) (q (q (w 0x2cb60e987d10b36 0x1f0427c8abb1639 0x24cc082816705be 0xcb417d882b0e52) (w 0x2cd428b8b2d0666 0x1f4414085410a8e 0x17143da85ab03a6 0x1284572482b8b36)) (q (w 0xd5c23286c90932 0x108c21d84390b32 0x131416e81c710f2 0x19b435e82290ce2) (w 0xb5c53f4ae58a6e 0x6540cb8ae50212 0xcb419a82c1063e 0xaa44e782810a6e))))) (q (q (q (q (w 0x21e2572c1d30fa2 0x2a8c218802501d2 0x1e9c301841b08e2 0xc1417e86710fba) (w 0x151c57282fb0606 0xaa44e785410a6e 0x10c258ec1d30fa2 0x29dc3d34b2d88e2)) (q (w 0xb0417d83050fba 0x139c2728189067e 0x1dc41548b1d0f96 0x166c2e287b51056) (w 0x20ae2a285410a8e 0x106c27285070c05 0xc143ee87a70b76 0x15142a0854705f6))) (q (q (w 0x29de0c488508a0f 0xe44095805106ed 0x2fc040835108aa 0x1ca40a686110122) (w 0x2a2c07784710f82 0x1e9c3ee831b1116 0x139c27485bb067e 0x141c19a816114ee)) (q (w 0xe9411a822f0866 0xa042a285410756 0x12e21bbc1d30576 0x5342288611017e) (w 0x3bc23887c10e52 0x1f7418d888b1516 0x13a42dd833f0f4e 0xcd40b08a7709ce)))) (q (q (q (w 0x15142a08235045e 0x1a0a18dc2bb0502 0x114c0978115021e 0x7fc0d580ef0e52) (w 0x16ec273873d03fa 0xc6c18287dd0f4e 0x15142a083770f6a 0x15b423282f283fb)) (q (w 0x13ec25387d90ad6 0xe3c1c9835507ea 0x16643948453010e 0xaf415f842d01de) (w 0x74c3e884c50a6e 0x180c23887a705fa 0xc143ee8abb0f82 0xcfc2a382fb0a82))) (q (q (w 0xc6e2c587d8857b 0x1f4428b82bd0f2d 0xafc26e42bd83a6 0x131428b82bd06ef) (w 0xaf60e987d10f96 0xdde262851706ed 0x53239ec1d30fa2 0x2141c980c1017e)) (q (w 0xcfc119822f054a 0x17cc4c840c18f2e 0x3bc39440c18182 0x1cf43cb80c108a6) (w 0xc143ee87a7057a 0x7f43e5882b05f6 0x1cf618e8b0083fb 0xa040fe888b865a)))))) (q (q (q (q (q (w 0xc7430941fd9056 0x123c30a860094ef 0xcb417d83050fba 0x2cee14085410e7a) (w 0x41c59fc0f110f1 0x273c16d8aa30ce2 0xbf43d3841b0552 0xa0429b832d0606)) (q (w 0x1ed439e81d30fa2 0x1a0a0fec1fd1056 0x2d0e0868b41834e 0xa04538882b1601) (w 0x1f2c2df8b3494e3 0x141421a82de966b 0x11ec23b8498968b 0xb5421d80bb06ae))) (q (q (w 0x71429b85990562 0x2d1e0e987d1038e 0x2b3426d83430331 0x1af45a385e30bca) (w 0x714338866d0cba 0x145c2628537168a 0xbfc18381d30fa2 0x1e5c1708b3c959b)) (q (w 0x10e43f980fb0e52 0xa041998161159a 0x151c53b877103b6 0x2c8c3ee87a70a86) (w 0x6623f9c7710b7a 0xb840944a778046 0x58407d81050e52 0xa9c140833305b6)))) (q (q (q (w 0x2cd453887f311c6 0x20ac0fe87710f6a 0x1a0a566c82b0e7a 0x2b3410488d700e6) (w 0x1fcc17d88e3056a 0x20ac3da8b3514e2 0x1fce3cb81fd0ee2 0x235e120824709b5)) (q (w 0x238e17081130251 0x1ca40b381630805 0x1dc4482891f11c6 0x14dc33686a902c2) (w 0x162c2b6856b11ae 0x1f6417f854b0b0a 0x59c3e089770fba 0xa042a188e30e52))) (q (q (w 0x1f4428b84c50ee2 0xccc471c16103a6 0x1cf419682810e7a 0x1dc459a882b0502) (w 0x2cda3f9c7f303fa 0x1fcc10481ff0e7a 0xa0441581fd0ee2 0x7fe2e2873c83fb)) (q (w 0x1822104c0870f2d 0x1fce2a185470b8a 0x20ae17e83030ced 0x1dc2538c3190d31) (w 0xd4c27380ef0fce 0x15142a083a50f4e 0xbfc18388228fcf 0x3ec4208728959b))))) (q (q (q (q (w 0xccc16f816102ce 0x192591c28103fe 0x59c0848ad395a6 0x232a59bc33305be) (w 0xcd2465c35b0212 0x2b4c33881670482 0xc7c19088cb10f2 0x2c8c3da8a43166e)) (q (w 0x1f4405a82810a6e 0x2c8e00f879703a6 0xa8a59bc0f70f4d 0x7f6119822f03fa) (w 0x79259ec1670665 0xa840e08afb1646 0xa04119822f03b6 0x7f428981d30fa2))) (q (q (w 0x1ed458e87708543 0x166c2d585c50596 0x1f2c10582011322 0xa843ad81fd0a5e) (w 0x2c7624a87b48543 0xcca150c2a10f2d 0x4345124b238502 0x2d260888128968f)) (q (w 0x5240a385f90c2d 0x217c0488a2502a2 0xe1c5a38b490d06 0x5840b387290266) (w 0x17e624e83ab074a 0x2440a381511449 0xcd434182fb10be 0x4cc5a383871692)))) (q (q (q (w 0x127414083ab074a 0xa8c106820b0bf2 0x7f415082a502f2 0x24125a4c22f0466) (w 0x13143d388d701de 0x185c3e583350bbe 0x1f4414085370a5e 0xa8c24e851303a6)) (q (w 0xc843cb8233045e 0x2c8c5a48729063e 0xa8c106820b0bf2 0xa841178233054a) (w 0x1974338420d83fa 0x17a22fcc1990543 0x261c591c5cb08ee 0x100c35486870ce6))) (q (q (w 0x162c01383b313ae 0xa0429b84db09b2 0x152c0e987d1098a 0x2d4289852f0f96) (w 0xa9415187970fba 0x8cc11786150fb2 0x1a1e10687c103fa 0x2c22354c5431261)) (q (w 0xa8a498c1c1168a 0x2c0a4c3c233045e 0xa0419682fb060a 0x261c10582010d52) (w 0x1dc20fec68703fa 0x17f457c859b1676 0x15042a3832d05f6 0x1f0434386a90502))))))) (q (q (q (q (q (q (w 0x7f60fe87dd041a 0x1ca2100c1130889 0x113c22987c102ce 0x11c0fa81d6841b) (w 0x7dc0f684e6808f 0x75e0fe85450a82 0x13a20fac6770dcd 0x1e5a2fec1f703da)) (q (w 0x76c151468788aa 0x261e119822f0d53 0x16ec3ee83051115 0x2cd40eb87710b36) (w 0xa044c3875b03ee 0xe42445c7cb03fa 0xa94151841303ee 0xd541198047045e))) (q (q (w 0x6dc0e987d10a0a 0x1a1c4c3c79703fa 0x238c59a488b9116 0x7dc19683050ee2) (w 0xc743ee82a30666 0x17143f98b010c2a 0x11c140822f08b6 0x222c0e9823303fa)) (q (w 0x17f41a687e691c7 0xa8c0fe854103da 0x222c3948233045e 0x7dc15147e791c6) (w 0x275e0fe8233045e 0x3c0ec47e78fce 0xa94209838d06a6 0x1f2c282835513ae)))) (q (q (q (w 0xe9411788e30fce 0x8cc0fe8047036e 0xa963e081d30fa2 0xa9615289870f81) (w 0x8bc1518b351615 0x222c39487a70466 0xa964eb82a50f82 0x214a1a9c1890581)) (q (w 0x172c4b984ff06b2 0x9407483bb0b1a 0xc1454585ed0bde 0x1f440fe81b70a6e) (w 0x1e9c23d84cb03a6 0x211c2734359854a 0x150459a85bf0eb6 0x7f40db82810a8a))) (q (q (w 0x75c59047e78996 0x1dc41ac87dd0b76 0x2a2a1acc9d70fce 0x16ec19f87dd060a) (w 0x2cd40eb85fd0ee2 0x275c1ac851f0eb6 0x1f440fe85410996 0x75e15287a703a6)) (q (w 0x1f440eb83770f95 0xa0418d435983a6 0x1f440eb87cb0a2e 0x208a18dc3f503a6) (w 0x14dc4ac83778ada 0x129c1068b1c8bfb 0xc6c2fe8473095a 0xd04060838d07ea))))) (q (q (q (q (w 0x235c17e8359067e 0x1e9c119804705f6 0xd5447483df098a 0x1f2c15285170a0a) (w 0x7f40db81d30fa2 0xaec2e085df0b36 0x2b943da40c183ae 0x59c394813308a6)) (q (w 0x30418dc33502c2 0xa9411980470502 0x7cc0eb87cb03a6 0xa0418d40c183fa) (w 0x74c1528233008e 0x7f40f981d70f96 0xfd457884a68637 0xd04074838d10f2))) (q (q (w 0x11c4218833f0686 0x1ed4301841b06b6 0xbec18282bd0fba 0x14dc2a380c10636) (w 0x1e9c11980470a82 0x1f2c152850506aa 0x6dc0e987d103ae 0x1d6c0fb879703fa)) (q (w 0x7f40db828110ce 0x1f440eb87cb0a2e 0x13c34140c183a6 0x2fc5a38033150e) (w 0x59c106870d0e52 0x7cc24e816102d2 0x7b43cb838d071e 0x1f2c152850506aa)))) (q (q (q (w 0x7dc0db87d103ae 0x8cc0e981fd008e 0x3045814047867e 0x75e0fe81f303da) (w 0xcd40238a8b1661 0x1e9c14081d705f6 0x7540608771054a 0x11e0fe81d30466)) (q (w 0x4ca060c2651045 0x5a4394870d0102 0x208a0e9c16102ce 0x4b20eac54f0a9a) (w 0x21e20ebc1750226 0x1341ba41ed92ea 0x7de07289d283e7 0x13620fecb350eb5))) (q (q (w 0x1a0a106c4dd13ba 0xaac16042a58146 0xc6e15782d8857b 0x1aea1acc6f90c49) (w 0x38c3b844d988ee 0x28f43d3868301de 0x1c340b08047127a 0xd0c26e45fd82c6)) (q (w 0xd6c28247e78326 0x99c33b48478386 0x238e22784b89117 0x151c2de83171575) (w 0x4840f549598a82 0x150429484e70312 0x293a4bac7970a8a 0x1964012812101de)))))) (q (q (q (q (q (w 0x14dc41186230d76 0x275e20984b8930f 0x21e24eec9590ee1 0xcb2527c671037e) (w 0x2c1418e8abb852a 0x1f6430a8b0f05f6 0x168a572c7290eb6 0x17143da8af9820a)) (q (w 0x27c4ba87d09607 0xc143b885bf05ce 0xccc196816105f6 0x2c0c04fcb01063a) (w 0x1f743ad85270e52 0x1d6c14a87d915ca 0x290c50349758fb2 0x2bec0e0835b00c2))) (q (q (w 0x14dc2e187d10c36 0x2afc16f4a078836 0x154c2a58105130e 0x179c2c483e30aa2) (w 0x149c18e832d05fe 0xccc394875b0fb2 0xf8c5038613063a 0x152c2a185470b12)) (q (w 0x1d6c29387290aa2 0x4844aa4abf8fb2 0xcb42f382ff130e 0x281c309831d0666) (w 0x150c2a38abf07b2 0x1ca42a885530a96 0x25d43ec875b0a4e 0x2b943ee854b0f96)))) (q (q (q (w 0x171404f49558fb2 0x149c39489550f6a 0x1f742a587cb0eb6 0x1d6c14a87d915ca) (w 0x2c243e8409f8fb2 0x1ed239ec73d0b86 0x1cf618e873d162a 0x1e9a4aac1c10fa1)) (q (w 0x1cf4394409f813e 0x17f43cb473d8eb6 0x162c1fa8af90f6a 0x1d6c3ec8527013e) (w 0x1cf419987a70e52 0x1f643ad82950f82 0x172c23085e88bfb 0x19cc05087a68e7b))) (q (q (w 0x1cf429b84990d7a 0x149c2c283e30b16 0x2b943ee809f0eb6 0xa543e085fd0fb2) (w 0x30204fc75b0fb2 0x1e9c181886908e6 0x16ec2de87cb0ee2 0xfdc17d82e90c06)) (q (w 0x12ac19a8acb08e2 0x14dc2a381670952 0x27c3ad87290a82 0x4742d140c18fb2) (w 0x4744a987b4823b 0x4762a1854701ee 0x12a425584751215 0x1f7408e87a68bfb))))) (q (q (q (q (w 0x27c394831d0182 0x3fc08183188183 0x1ca40608b3c81ff 0x91433a40c1813e) (w 0x242c27e858b04d2 0x189418c8595055e 0x16c0f28a4305ba 0x41457d81c100c2)) (q (w 0x170c3da87d1092a 0x151c18e86130b8a 0x149c39485370a86 0x3043ec809f0eb6) (w 0x18604f8729167a 0x27e2e683010bd5 0x182060c3f71045 0x1863ec875b052a))) (q (q (w 0x1e9a08ec4d70581 0x1fca339c72915f2 0x19cc3da87f38c2a 0x1ed2434c7dd0f82) (w 0x14224bac67303fe 0x18439487970a5a 0x5240aa80c28a13 0x13b41a8802f0056)) (q (w 0x205c38685bf0a5e 0x58c23887cb166a 0x17b4467877102c2 0x8d411980ef065e) (w 0x11c2a28541074a 0x1e9c39487d900c2 0x19bc4ed861882ab 0x17a40cc84770cb2)))) (q (q (q (w 0x152c4878737098a 0x69c10a852f0f96 0x764341801b00fe 0x11c29b844f0ffe) (w 0x1f44119806103b6 0x261e3b887d910e6 0x1f2c40b85bf09d9 0x38c4c38796902f)) (q (w 0x249c0aa83050ee2 0x2c5439487a70a12 0xa4419641558b8a 0x3b44e94987860e) (w 0x14dc2c885cd139e 0x146c0aa49db8e52 0x14243e8898713b6 0x1f0449385c50f4e))) (q (q (w 0x19cc3da87d910d2 0x160a339c9750e52 0x1dc2434c589047e 0x208c30182fd0b7a) (w 0x11c423983f705f6 0x2b2c19782910512 0x59c59e84a90956 0x1f642a085370a8e)) (q (w 0x25d43ee87290ce6 0x59c59b49758f4e 0x19ce4ba87290ce6 0x12024bac0ef13b9) (w 0x1f7234dc69b0d6a 0x1e9c39487c112ea 0x3b401d88788d6b 0x41430d812301ce)))))))) (q (q (q (q (q (q (q (w 0x19cc29b841b15e2 0x24f415249758e52 0x214071816f0196 0x11c425683f50f2e) (w 0x16f4367870d0c06 0x18402385410a8e 0x1f640ff832f05f6 0x1ed4585872902ce)) (q (w 0x1ca40b3884b12ea 0xa963ee86b50fb2 0x41401d8039163d 0xa9615287a68d6b) (w 0x144c2908b351619 0x1f6439482a5127b 0x14dc4e642a580c2 0x152c19f881692eb))) (q (q (w 0x8cc230873d0d76 0x1842a28541046a 0x205e3ec82a50ce6 0x220430e85911545) (w 0xa9424c89750d7a 0x19cc20d861b07ba 0x205c39480ed01ce 0x199240bc7710f6a)) (q (w 0xca42c449dd8cda 0xf641ee83e31266 0x2afe1da858a940f 0x154419383290bde) (w 0x2c0618e832e95cb 0x1f441ee83e3117d 0x1e9a45fcb3912ea 0x172c54a4817902e)))) (q (q (q (w 0x3943e888bf038e 0x281c16e8b3915ca 0xc14154810515e6 0x1ca43da86730a6e) (w 0x25d640b87d9054a 0x15442f483b50b05 0xc141a98210940f 0x48c0db805705ca)) (q (w 0x25d4154810505ba 0x11c3da88170576 0x205e15280610e52 0x552284c5c70a11) (w 0x14243e887a713b6 0x1ca40ff8987124e 0x205c3e087d9054a 0x14264ee81c882ab))) (q (q (w 0x183a40bca071045 0x177c2a1831d0c2e 0x25d60aa82a5093a 0x13e40e28873102d) (w 0xabc0db88c30fa2 0x28d416d82df06aa 0x125408289751266 0x14dc11a822f092e)) (q (w 0x1ca40aa86730a8a 0x1e9a339c7d9054a 0x185c3044817929a 0x151c33987b50b8a) (w 0x55424e85df0a86 0x184394893d054a 0x1be454140618fb2 0xa9620d888082ab))))) (q (q (q (q (w 0x1f62339c12d00c1 0x15c0f48729852a 0x182440c75b036e 0x1a1c030493382ea) (w 0x230c1c0850a927b 0x1c341498afb0fa2 0x8d42a1822f0106 0x25d602b80610a8a)) (q (w 0xa4c4edcafb0fa1 0x20c4ba870d0b86 0x18402b88810f2e 0x5d409548818eb6) (w 0x2552440c0611102 0xc7413a82df0a22 0x15142a185470c26 0x22fa4aac0fb0eb6))) (q (q (w 0x164405d82a508ee 0xb7c16e831f0642 0x1f440e0835b1486 0x2a0c1aa89550b86) (w 0x1d6c29b841b0b46 0x1f7444087a701f6 0x22063e0893d12b2 0x220417088b90f2d)) (q (w 0x22063e080611266 0xcbc3ec829902d5 0x151c309831d065a 0x22fe030811b0a86) (w 0x1a1e03086870f81 0x5ec49ec48f0975 0x276a4aac0610c2a 0x4cc19680571672)))) (q (q (q (w 0x1843ad82e30e52 0x8ec514858a92b3 0x233a4bac2451542 0x25d456b86710b9a) (w 0x1f644bac2c10a6e 0x22fc2e187d1139e 0x3a455188790ca6 0x76c16080230836)) (q (w 0xc1449982a912b2 0x1a1c3b889550fba 0x25d2343c7c11102 0xb6c12f803d10f2) (w 0x8c499832d10c6 0x220618282a90582 0x1a0a343c6870f4d 0x2bac09582cd0052))) (q (q (w 0x1d6c394832d05f6 0x16dc213867305c2 0x44c0ba87f90b42 0x2c5418e806108a2) (w 0xc14394832c8ce7 0x1ca407488808e53 0x1fcc3ee86730ee2 0x1e9c3ec8b15063a)) (q (w 0x1a1c3da806108a2 0x149c0fe46738f82 0x19cc28987d90a42 0x1a1e57f867283fb) (w 0x7f43b88b3910c5 0x15142e1850b036e 0x144c2a186870fa2 0x5b403041fd8ce6)))))) (q (q (q (q (q (w 0x1a1e2c684fc8ce7 0x6440c58b250009 0xaa429b82c10046 0x1f060e08a428e53) (w 0x170c16689b50fa1 0xc5c30987f38b56 0x1dc42de85430a8e 0x2a02440c295063a)) (q (w 0xb6c16f82b1037e 0x106c2188025156e 0xbec30184710f4e 0x151c14a8881065a) (w 0x16f4030811b0a82 0x2b7a2a0c7d90ee2 0x189456982fb02d2 0x7940c4801f059a))) (q (q (w 0x7044658afb1486 0x182c3e8859b0b56 0x14dc2a18547162e 0x22060fe80610236) (w 0xbec4c8859b0fe5 0xa54440831d065a 0x7f424e87d90c2e 0x2d1c1678b108fe7)) (q (w 0x184170899d062e 0x1504367875b0e1a 0x7f43b885470b7a 0x86c1c380cc8a83) (w 0x44434181a70122 0x1c345a38081133a 0xe940b0816903a6 0x7f424e80470756)))) (q (q (q (w 0xb2a0e9c06105c2 0x16ac08681111682 0x1c34305899d0b36 0xcd41978299063a) (w 0x18417085430a8e 0x1f2c0c48816870f 0xe1c17d8a11058a 0x185c3ad82e103a6)) (q (w 0x1f642a087dd0fe6 0x7f43b8849d00c2 0xe1e23e898c83a7 0xcb418f83210e51) (w 0x297454c43a583a6 0xaa424e8061064e 0xe940fe81690e1a 0x19cc15d82e30866))) (q (q (w 0x1f640e9875b052a 0x12ac1fb8968874b 0x15060fe85370952 0x150424b8495073d) (w 0xc843d386771096 0xcd4199830305fa 0x74c29b8295074a 0xe960fe87d90eb6)) (q (w 0x29ec2a0c10910f1 0xc7c33845479486 0x1ca616b8b128ce7 0xfec48589731251) (w 0x65431d858b01ea 0x186418c8291048a 0x29ec2a381090ce2 0xc7c19087291486))))) (q (q (q (q (w 0x8c030811b0a6e 0x74c15481fd0582 0x15341a083c08a8f 0x173c34f89691216) (w 0x131420d85990fc2 0x19d40e4808b01ea 0x21e433286350c76 0x187430c83190c4a)) (q (w 0xa24084810715ae 0x218c16d82910532 0x46c29b8547065a 0x8c1d281db00c2) (w 0x74c15481fd0582 0x3c4312408b8fb2 0xaa429b89cf0cea 0x14b422b81308783))) (q (q (w 0x230c54281f903f6 0x3ec08383c10fa2 0x168c0b68aa306aa 0xbf43d3841b10da) (w 0x150c117808b0606 0x12740308545046a 0x7f40e982a90866 0x25c40cd408b874a)) (q (w 0x189432e86c90846 0x14dc33a86710452 0xcd4251858a8263 0x232a0fcc291048a) (w 0x177c09881fb838e 0x2ce430787d10c2e 0x150c18e831f0642 0x12541d281db093a)))) (q (q (q (w 0xb043ec81f90046 0x7f40e9808b0552 0x15344bc80f48263 0x186456b8af10c76) (w 0x1284084810710f2 0x7e4098832f05b6 0x18408d85370fb2 0x8c04583a503b6)) (q (w 0x74c15481fd0582 0xc9c42588228263 0x7e60fe85370642 0x1f442e18b190a15) (w 0xb6c0db81070782 0x15142a181f910c6 0x7f424a84970552 0x1f643d382fd0606))) (q (q (w 0x4c43d3841b1546 0x22c1d281d30552 0x99413484fc8117 0x218c0ee82c08263) (w 0x7e6154832d03a7 0x36085800d0c8d 0x17b2085c453142d 0x171c48e423588f6)) (q (w 0x150c0db81c10fa2 0x114c00543a58a8a 0x7fc3fa400b80c2 0x21340f343c181f6) (w 0x1f422a3c191098a 0xd541b3859509fe 0x114c1d2844505b2 0x1e5c04587b500c2))))))) (q (q (q (q (q (q (w 0x1d6c04587b503fe 0xe960b48a2683ff 0x1e5c2a6c4530309 0x22c3da806102da) (w 0x1ed4030811303fe 0x149c3ec408b8116 0xb020ffc08b0eb6 0x8540c481b50a0e)) (q (w 0x5640ad8b331002 0xeac1178683026e 0xaa40458513008e 0x1840b681ff0ee2) (w 0x8be57f87d0836b 0x7fc04585131666 0xbf4567450780c2 0xcbc083828f04be))) (q (q (w 0xc743fa82d90666 0x1c34059816913fa 0x8cc0da801b0a0e 0xaa455185370756) (w 0x21c0fe87710836 0x2a1c3cb81ff00c2 0x1ed424e806102da 0x2bd2059c1ff03fa)) (q (w 0x8bc04585130b86 0x7fc005808b0166 0x2c6c3e8400b8f2e 0x144c2a285430a3e) (w 0x13c5a140b38116 0x11c17082190436 0x2c045851300c2 0x282c3e841b583fe)))) (q (q (q (w 0x2a8c16e831f0642 0xd5415487f5150a 0x151429b85431506 0x2c07d808b0a26) (w 0x8240da41fd8836 0x7fc03081fd0ee2 0x11c17089de836b 0x1a0c03d808b0a26)) (q (w 0x1d6c0058115021e 0x1840da87b50166 0x6d41e087b4808f 0x1e9c02387710016) (w 0x1a740c686748017 0x18602081e8808f 0x1622045c35f0076 0x1de2059c3e307b2))) (q (q (w 0xfc57741b582c6 0x106c2d1843703fb 0x22c0688a8283ff 0x1a7c322869301e6) (w 0x64c0f54209873e 0x2cc4e6422f803a 0xa3e08483188467 0x10c21d5c61511fd)) (q (w 0xd6c21d43c192e6 0x1aea283c0ff0632 0x1a341cf834708c2 0x7a401b8a828a6f) (w 0x10c20e1c1c306b6 0x13f22a1c3411336 0x1b9c16e85950aba 0x151608285070382))))) (q (q (q (q (w 0x18d624084630b31 0x12020aac35b02a9 0x2a9421b46478732 0x10ec02d80608d07) (w 0x47a030c0ff0632 0x11cc34f411f88ee 0x10dc56584a907ae 0x2872364c41b0956)) (q (w 0x1cf44b2470d8b7a 0x1ca63ae854b0b16 0x23cc521853b15b5 0x63439b475b8382) (w 0xc8429d86df0ce2 0x24c44798879063e 0xf7456346df908e 0x1e5e07380ed0ee3))) (q (q (w 0x16c16f832903d1 0x1b7c3cb892f037e 0x186c1ee80ed01ce 0x1b7e08285a30836) (w 0x2b0c3cbc3211229 0x1c34157875f0176 0x118423287530b32 0x150c43c839f15e2)) (q (w 0xf74262835b0a0e 0x4142d1841b0c36 0x1b7c3ac80e701da 0x106c3b8861a8f4f) (w 0x39c07681050b46 0x1ca43af47718f4e 0x58c19487530e1a 0x48c16f854302ce)))) (q (q (q (w 0x2a8c35a80410b2a 0xf7436f87590ee2 0x106c082861b0b46 0x1dc602081e68e53) (w 0x1e9e081805b0876 0x24b2240c6b10901 0x19bc41186d10b9a 0x17342f546b188ee)) (q (w 0x19bc35884808f6b 0x1ac62c187d68903 0x12623e5c61d1385 0x12b23e8c397072a) (w 0x1f664b484310766 0x18418c8a9b0f4d 0x1b1c24c40618cc6 0x1ca407680e700c2))) (q (q (w 0x41421d83dd0576 0x1e9e57c84610836 0x1f7621d83dd0931 0x14ec2c18545158d) (w 0x25a424f892f0446 0x18439787a70942 0xaec39480ed01ce 0x106c082843b07ba)) (q (w 0x17442cc422395f2 0x1e9e1cb85368a8b 0xe743d347f38932 0x2be421d83dd0932) (w 0x39c08280610d8e 0x106c15d872901da 0x12b41d983469003 0x184346880102ce)))))) (q (q (w 0xaec39480ed01ce 0x88e20d82230862 0x20061a383970931 0x205e0f38a9b03d1) (w 0x2862426c02112e5 0xd6c3ab84c90b86 0x1d344b98881806a 0x1f2a45fc3550eaa)) (q (w 0x1d3444087cb87ba 0x168c3aa88bf072e 0x1ca420d843b06aa 0x88c08280e701da) (w 0x1103 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614299400529598587940015374877212676),(4,1108003719927611415),(5,235),(6,25994192743172843956649988),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,810728206269186100),(35,2150185509078721687464053985058853),(41,9076870068535266394247),(48,67958890902716908795084137445997035524),(49,8412530502476195242009),(69,98531291680769657035685929),(71,70730204196258027646017668),(79,68726724976693),(80,68725181653069),(89,508963938873499696),(93,20771662150582052776581281220162371590),(96,2292174757820739162945698367127596),(107,155037179535383),(113,14429888659),(123,563003286044188704),(127,1842020078028251140),(133,7933005276386621071510),(142,4021845109568224796722),(143,68725584339004),(152,468430992672546863),(154,698235057715145910666859528210),(158,137453719216275),(170,463926292795531271),(171,855768601864618126),(172,7600779218981177393286),(192,16913375373),(193,1040449724912705683),(194,7969898756287098986646),(195,53330340872217),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599102173188),(207,10773348927599370608644),(214,101167217877125),(217,604186074354943536044875022504),(218,62126567923729),(225,31435871731119442756968455),(228,10847144907794660253702),(233,2287666510258040610857),(234,279807396018245097444260397102),(235,1013428677844074649),(240,58830852235300),(246,982955826990360416841556443142),(249,1035941177416278159),(250,1652879341253935148),(251,2150190451166549817764247190577156),(252,34088887427113),(253,57181517570055),(254,319784162456428548),(255,3468379745757710974980),(256,118761685827737),(257,9002857884217955917961),(260,9683608124917716708978354171954023709796573839364),(262,722988418740655753939327975428),(271,74357498236005667703169159),(273,54710091911992932271726617),(274,8560262138234817019975),(276,1806001728584532012),(279,468429889805295621),(281,279806489250070894928988831792),(282,563017030140862524),(296,810740302977540228),(297,9445872510598051635365),(298,8634067106385357906070),(300,130306893258912),(311,1053947328648847525),(314,105014636109975),(316,118761685328007),(318,16040902799),(327,1842020077893992452),(331,1134986279256465449),(336,1319612968828518444),(338,563017029469773901),(348,12081062043),(350,32989308690468),(354,103366442524836),(359,846777897163497605),(377,18777495633401980946102784999156989988),(379,13429788191944442740780),(390,128655545508014),(391,1139539361270243502),(392,139103925936302),(396,224851335888900),(397,4161232934),(411,108311694327940),(412,109411205955716),(413,116008275722372),(414,124804368744580),(424,112163609419908),(425,90713736257586),(428,14942326625993236824068),(439,972895730904801415),(441,963883583378350214),(442,1035941177416278150),(443,2292187139941694766760776815820844),(451,563003284902903825),(463,1837526928123871308),(465,112709740839044),(466,53330475032593),(467,113809252466820),(469,139104731537598),(470,120406322233476),(471,224307217989731),(480,247615816287243020933561106436),(487,1067476821242126496),(527,32039670540121858879045636),(533,119861130453138),(546,118761685827734),(549,118210990121095),(576,1248986027458586662751958940080021878379757612),(577,1819512527466668073),(589,73753035317191154398240964),(611,222108194734179),(615,37782953708079925550268453),(620,68725584339012),(623,4612194982366663966756),(628,1062977070777794724),(631,34088216289321),(641,17181425775),(642,56631627399206),(643,123616465476733266517180420),(644,262474118076930293647676858374),(647,1071984270166769830),(667,1010191112280866795431804895236),(672,1787976882365546500),(673,3837377684775725842509),(674,122106083015010073623085106),(675,32040371606481295229919270),(678,7933005268139679883414),(684,13429734148748914294828),(685,13429788193594314104876),(686,1648379043718479918),(690,130307430383788),(691,138554371571884),(695,1648379043718676558),(696,1648378493358686254),(697,1139534415548293293),(701,131407076245678),(721,51682885672982),(744,1819522427433730106),(764,262460819671553603842240454660),(766,123315045795675641727402016),(768,1153060608667254972),(770,118761685926086),(775,17181819070),(776,108313439240333),(780,213856219611140),(781,47834259308569),(782,216055242866692),(783,8389484636),(784,9335097462319832473764),(785,1751958533056086060),(786,222652312633348),(787,9076897086833690296498),(788,3984965149814021595204),(791,3252489),(792,3318025),(793,1139536611954204825),(794,861643747659026959978300276786),(796,981902380337037398),(798,4612172464368527114300),(799,3252501),(801,3318037),(802,3350805),(803,12839492374438441771084),(804,1153060607592603709),(805,3186971),(806,3219739),(810,3318049),(811,3350817),(813,3219749),(814,3252517),(815,3285285),(817,3350821),(819,3252519),(821,3350823),(822,1769972931565568044),(823,1751958535203831884),(824,1783483730447679532),(825,1783483730783223852),(826,1819512527466643500),(827,1842030525603495980),(829,1837520880809984078),(831,134702322122836),(832,3350845),(833,98531217857769513719308294),(835,554003234286264358),(836,3252549),(837,3318085),(839,3187015),(841,3252551),(842,3285319),(843,3318087),(845,37480611550193828399530060),(846,1824016129241759820),(847,1783483732595425356),(848,218259904036963),(849,216060880781411),(850,604183958513249628683049336892),(852,97318457409577),(853,58830852235332),(854,2990417),(856,495455339820154960),(857,1098981675520925747),(858,47830433603591),(859,135255903985854),(861,50583642480708),(865,3318111),(866,60480052568102),(868,119687567288492761461465120),(869,1837536825943212090),(870,1769982831532654650),(871,76473782561602588541460497),(873,3285359),(875,3285357),(878,1652879343401680972),(879,3837377678728411553817),(880,80273342496875),(881,756685010740740136),(884,1026900988382969956),(885,109960961769604),(886,80273342496852),(887,1134987379439861884),(888,80273342496880),(889,963850593599782998),(890,1035908187637710950),(892,56631627014151),(902,16980385973),(905,1013420428889301125),(908,684627416702812184),(916,54710091912000628987699225),(919,1837528577726980174),(920,8449455565305607004329),(921,1008886589873487968),(922,1031423831812808851),(923,59380540940324),(924,68726255427661),(925,37480722248671019093557292),(926,68726725271643),(927,1153060608264560846),(928,563012082607079492),(929,1130538760830238870),(930,68727060406304),(931,1135044560554819774),(933,77380587633871626778149068),(941,2089338280268098726602633526689796),(944,1031425481885687955),(952,3837242545447534395399),(955,2109620692289712716710386317246500),(956,62126567981073),(957,125356406022196),(958,15302459497),(959,138546787459173),(960,138553766936681),(961,15301681236),(962,15435898981),(963,454896551270432809),(964,563012082606710825),(971,262474419902547810037536964612),(979,1010191112280866798730809556996),(986,68726724984891),(992,56630687637523),(997,29017724957488105341894660),(1000,192420978090061),(1004,1010191112170141293344006447136),(1006,105784551419033653483290646),(1008,463924093772251215),(1009,563009333223923780),(1010,69823140833611887920095368),(1011,3837377684775725506565),(1012,1013428127551529110),(1013,468430990793293846),(1014,436895898602676292),(1015,9076870059187202670742),(1016,17181819091),(1017,8276089708357605300163119686467588),(1018,4161183766),(1019,118761685926038),(1020,118761685926041),(1021,103364831633548),(1022,84122774044756),(1023,118761685852295),(1024,866655954180936189930713423876),(1025,495453140528439366),(1026,3911137635074820390988),(1027,1139544861244620988),(1028,9335097462319832735908),(1029,119307280056404),(1030,508967237945262128),(1031,119307280056406),(1032,74357498236005668642955430),(1033,138554371711148),(1034,1153060609204256956),(1035,722988418703555085364703068164),(1036,9076870067985376272585),(1037,135802304004277),(1038,84672664223886),(1039,42041906573270440252408935167459459104),(1040,11207688242),(1041,32039854985043497118449708),(1042,1098981675520925843),(1043,968384434159108228),(1044,1153060609606779061),(1045,1842030525804879918),(1046,8560262140434176327816),(1047,9076843046387410083975),(1048,125354526973976),(1049,1067478470777864352),(1050,1139531666702352538),(1051,1153045214162190489),(1052,1153060609606820021),(1053,120407261888654),(1054,84122774044758),(1055,127007486173270),(1056,7933005263191407771793),(1057,62126433763345),(1058,9224322400842373619866),(1059,463926292795170823),(1060,140754468913390),(1061,508960089911697440),(1062,3689691126247949672454),(1063,623995532908949338447685451972),(1064,4026966052),(1065,32040223973969267557703684),(1066,37783101313563761207377956),(1067,16980336855),(1068,9445872513898734125216),(1069,76473561146694288360972484),(1070,103908009967648),(1071,936832844864536709),(1072,76473634987712128386293907),(1073,4161183782),(1074,604186074354943536038968729682),(1075,3837377660034230853670),(1076,508967238012370989),(1077,76473634987712128990462130),(1078,51682885673030),(1079,16845750444),(1080,68723033899040),(1081,68727664943149),(1082,508960090515251217),(1083,114905475416096),(1084,218254266122244),(1085,104466155307158),(1086,125357748363373),(1087,68727664771125),(1088,448185072943086634669095559193),(1089,8634116660276118233255),(1090,810740297608003609),(1091,495453140528119846),(1092,554002134774620228),(1093,15089936610131060293671),(1094,14765744338),(1095,76473634987712128721838227),(1096,508962286787174438),(1097,7379454324941129851014),(1098,8707709976289488437393),(1099,900799097895395409),(1100,990895282853126277),(1101,1098981675319459891),(1102,75566940623001157109170323),(1103,67707741933638032379027606),(1104,17593863831559),(1105,8634089648575770771606),(1106,1153060609338491070),(1107,12818104342),(1108,3557081110),(1109,47833453740054),(1110,7674638263316085088398),(1111,1747442840008957956),(1112,120960977436832),(1113,563017031214735452),(1114,563017031214342189),(1115,1135011022027194523),(1116,8301940157860812161177),(1117,32988100558865),(1118,495453140528291910),(1120,990895283725664401),(1121,8523413684433733386406),(1122,1108005919353659590),(1123,56631627472937),(1124,101167216959525),(1125,468430991934144519),(1126,7969898764533436194949),(1127,563017031214735420),(1128,140754267586671),(1129,9076843046387409543207),(1130,1126004373065261234),(1131,468429893160902701),(1132,9224480049370058178727),(1133,120958897053856),(1134,1022420481855627428),(1135,1044962122311188646),(1136,124806919266468),(1137,8302025743298780012704),(1138,15301681193),(1139,1031425481885761669),(1140,495453140528439334),(1141,70126220906302428157116551),(1142,137455463809135),(1143,137455463161919),(1144,9664077865),(1146,1071970524258156689),(1147,140753998143510),(1148,13422633001),(1149,1153056760241963180),(1150,4612172464368527310884),(1151,140754468913342),(1152,1076422440597127216),(1153,752191854459879465),(1154,37480611392548597437677612),(1155,855771900198133895),(1156,218254736023556),(1157,15053052129185513554001),(1158,4169459613798752714829),(1159,563007134804648013),(1160,137451571470517),(1161,3837138962655836577800),(1162,262474420455950132248823513092),(1163,62126433837088),(1164,62129588469808),(1165,101165338640520),(1167,563007134804615245),(1168,936845489248239752),(1169,8634058124478226407589),(1170,4160929811),(1171,4160954387),(1172,53332421550148),(1173,140754468659390),(1175,22542136057863),(1178,9445840982105078423750),(1179,468430992672604201),(1180,972895731106570441),(1181,27490542338055),(1182,1153060607929024672),(1183,1067415241476603984),(1184,468396903785103365),(1185,4169450606599095320655),(1186,126459138875433),(1187,563003285440167968),(1188,16912310332),(1189,906206264896267624863181963310),(1190,37783101295547713162223652),(1191,67076786634811),(1192,8389361723),(1193,137454927143102),(1195,4612194982366664065072),(1197,846776247023599768),(1198,1026940575633997924),(1199,68725651120160),(1200,37480832969667857997201457),(1201,486445941138989061),(1203,13429788193594314162225),(1204,15053020599040051159118),(1205,378330957209452548),(1206,9445872501804106219680),(1207,3288719382),(1209,3689691126247949647876),(1211,139104731644129),(1213,47833453633555),(1214,468430992672219143),(1215,468430992873758767),(1216,486445941273698340),(1217,3837386691975785865248),(1218,1126035160666005694),(1219,68727060545581),(1220,12818202662),(1221,486445941273698372),(1223,468429892825489444),(1225,2515281262251981704483687859535876),(1226,307042983687456031321362907180),(1227,1130537659238097060),(1228,1108003719926571031),(1230,815244451555491985),(1231,468430992873545735),(1232,37783101295547713162223684),(1233,119860593524848),(1234,68726725247067),(1235,4094124070),(1236,1040450275608436886),(1237,70126110225834137407783044),(1238,74357498236005667501834374),(1239,8560262142083443769477),(1240,70126110225837986101665990),(1241,103912238317660),(1243,1153058960070983886),(1244,9002857884217955917977),(1245,7969916788280344584325),(1246,1040450275608019076),(1247,6493974569610130817159),(1248,34088014839830),(1250,468430992873742368),(1251,1643868844672458756),(1252,33853944789819434383802372),(1253,4132561619851005173821),(1254,3911142141423495266380),(1255,6912622639),(1256,56628204453895),(1257,2150190451166439119284305637031940),(1258,807170154911494033511581073447),(1259,8302025743848065728657),(1260,32988368936977),(1264,120410953269398),(1265,609123927916993239555825434662),(1266,68727664902197),(1267,9445746394416597770400),(1268,60754721230774898969837608),(1269,619044377583625478490983645330),(1270,4612194982366663966773),(1271,1108009217821393049),(1272,125355600715816),(1273,4169450606599229276177),(1274,7785431306752970793092),(1275,508960090381090833),(1276,9076870067985174806567),(1277,73753035317174660045906084),(1278,104463873523854),(1279,76473782561666368001245357),(1280,9003074085041173471396),(1281,4612194982366798454852),(1282,508966138433806372),(1284,1153025969956847766),(1285,144296839149703742156088276086323543195654),(1286,9003042535651170205865),(1287,1044962122311262409),(1288,1031427680908943513),(1289,53881573187643),(1290,8781695141208057897161),(1293,139104597319868),(1295,1139544861244620981),(1296,972888030699503761),(1297,788217905988878471),(1298,828755250437603473),(1301,1153045214162190481),(1302,1108004270019068039),(1303,130307430326444),(1304,1108003719927611527),(1305,626471412913719610252750782596),(1306,8254898198),(1307,67076786634805),(1308,8560329707622726180999),(1309,138003206561927),(1310,123709488177287),(1311,1013428127148482695),(1312,8302025743848334500000),(1313,5838782483),(1314,1648378493358686247),(1315,9003056070092773687460),(1316,120960977617050),(1317,1139544861982818492),(1318,65289669010057028514816133),(1319,262460819450183666109136388100),(1320,123709823844560),(1321,123709555343565),(1322,138554371571901),(1323,1108005919353659527),(1324,508967238012370985),(1325,68723033915428),(1327,7969898751338826875015),(1328,563003285440184388),(1329,10133848102),(1330,972895727750684808),(1331,1108005919353659542),(1332,752158315597078536),(1333,62128917037073),(1334,65289410679057909309161607),(1335,1067415241073754160),(1336,179771359150084),(1337,1648379043718479911),(1338,118761685434515),(1339,1315079681447624741),(1340,65289669010057028514750597),(1342,119860593524820),(1343,32040334474271030471868420),(1344,234200375970807812),(1345,47834460635158),(1346,1071984270166999238),(1347,67707741920127233496916118),(1348,224855832567814),(1349,563003285440069692),(1350,981897982155882520),(1351,139103322136766),(1352,8634089656273023344775),(1353,633901773896676369865131942062),(1355,120411020517574),(1356,67707741933633084106915985),(1357,10773348927599706152964),(1358,30829305680793252013326340),(1359,1837536825943253050),(1360,563000534513369133),(1361,47834259144711),(1362,1468229559052197894),(1363,7969961814928219381907),(1364,51682885287961),(1365,1044962120431952038),(1366,4612194982366664163364),(1367,1098994319904645284),(1368,1126035162276544687),(1369,1008890439305035872),(1370,109957673000977),(1371,47832245657604),(1372,9335097462319832539309),(1373,62126568210473),(1374,118211594469526),(1375,4169450606598961078320),(1376,2515298598550983041090666382344268),(1377,68727664771117),(1378,1040451924943102153),(1379,3763487110841554223108),(1380,8634089656273022886021),(1382,37782842978067640652111918),(1383,32038674249289996760563716),(1384,32039855016569795229687814),(1385,885524789128048197636),(1386,1475820599486753849348),(1387,247606143699950350403966746630),(1388,1008926177124515936),(1390,1139532215585275928),(1391,1819512527600820256),(1392,495453140527923222),(1393,8486186881529671917592),(1395,8781690621112601616550),(1396,589330189420618157237992784041),(1397,972895727750684807),(1398,8560329705974398263431),(1399,234200376306352132),(1400,14610298741271156154444),(1401,47832916992025),(1403,32040297760945562395926534),(1404,51682885672985),(1405,468430989316923400),(1406,56629010014249),(1408,12818284576),(1411,2535581007852476998544657566089262),(1425,68726725238869),(1427,549493036447842323),(1428,51682885648403),(1429,109414158901383),(1430,121501739794500),(1431,972861642219069576),(1438,53330475089945),(1439,1787975784867184646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2060716,get4 s2060716 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2060716 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ec1ee87591399 0x287c3af48bf88c2 0x10c423888bf08fe 0x1d542df87531102) (w 0x106c08285a30e52 0x1f641cf47298446 0x1254091803b0632 0x3b43ac872902ce)) (q (w 0x106c21d83dd01ce 0x88e11181050b46 0x1ca629c853f13c9 0xf74363876f0fe5) (w 0x3bc36f80610c36 0x88c57c841b01ce 0x1e9e1cc87a68dbf 0x1fb236fc0ed0dbd))) (q (q (w 0x59c09147d98682 0x21e407f805b0fdb 0x125424b8af1073e 0x2be43b780e701da) (w 0x12b23ecc41b0fb2 0x10c41d987f382ce 0x1f64030839f12d2 0x106c3b780ed01ce)) (q (w 0x88c57c8495092e 0x2214030c0ef0dbe 0x1c3439642238446 0x229236fc7170e42) (w 0x1f662e18577064a 0x1bba440ca590ee5 0x67c0f248a580e2 0x208c17f8480917f)))) (q (q (q (w 0xbfc3da448188ee 0x247622a8a2091e7 0x14a446fc4c911bd 0x246614a8918925b) (w 0x6f441149318fae 0x24b43e9493386ae 0x2502496c7cd0f32 0x8c0f54941803a)) (q (w 0x201c3e14955803a 0x16624acc5bd062e 0x1e624b2c53f0a7a 0x247607d870f123a) (w 0xa4c14a872b0f86 0x25c62d181ff12aa 0x25d61eb83df0b05 0x152142c2850ce1))) (q (q (w 0x1a241a349798146 0x11fc23b869e931b 0xa1614682849323 0x79a146c48f0f1d) (w 0x19c4142825f15a6 0xc0415e428590f2 0x191e1ca8646857b 0x266e0f281b90ce1)) (q (w 0xf024dac1c114fd 0x1b2a1e0c3950c8e 0x266a231c46305da 0x120c4cd49c3850a) (w 0xaa4160830305fa 0xc6435c83c09337 0x25940c589b48783 0x106c1e08ac70552))))) (q (q (q (q (w 0x8f44d3828493b7 0x7044ed81e50582 0xaa44b283c1158e 0x6444cd423d8836) (w 0xaa44b2823d050b 0x8f643c86250836 0xcb417783210ce1 0x5ac26382930b32)) (q (w 0xc140c58adf136a 0x194c15489651336 0x21e4312841b13b7 0x21e4312823d050a) (w 0x106c154896501e2 0x8f608481070446 0xb64142c2ef0b31 0x277e2c885e893bb))) (q (q (w 0x10dc11e822312e1 0x259211ec41b0b46 0xb5c19649718552 0x2b4c4cd81e9057e) (w 0x189443c86c902d2 0x10dc01f80d101e2 0x106c4b885a30836 0xbf419481d292e3)) (q (w 0x21e424186c90556 0xfc06880f10c4a 0xa543eb841b086e 0x88c11e85a312e2) (w 0xd540e0892c83a7 0x79c21b8295036e 0x7fc00e802303d6 0xaae0e982230836)))) (q (q (q (w 0x106c218802503fd 0x189443c899a925b 0xbc419584aa92e3 0x1b4432582d701ae) (w 0x25844b3899507ae 0x163414a823f04be 0x1f9c4b181e70b2a 0x7fc00e8023045e)) (q (w 0x8f4111847308f2 0x10dc2d181d30556 0xd0c0ff40d78836 0xaac11180d70862) (w 0x24b206bc41b03a6 0x8f411180d708f6 0x18543e140d783a6 0x7fe01d877083a7))) (q (q (w 0x79a04ec09d0299 0x7fc21d803d006e 0x8f61dd858a83ff 0xaae34d83bf157d) (w 0x13b4016c02d04a1 0x2cc23082aa84a3 0x242c11e839e8557 0x162c1dd873a847b)) (q (w 0x62c15f83350946 0x246411e8a8903fe 0x125420d82950166 0xcd415f81fe85e3) (w 0x10c44b484a11512 0xa54059891905e2 0x125c42942f18836 0x1b1c1e084988c97)))))) (q (q (q (q (q (w 0x166417786ca8da3 0xaa44318501075e 0x2a243d386d08ee3 0x106c154896501d2) (w 0xaa455180f101ae 0x77419646d18836 0x15bc21d877105ae 0x62c15f89b506be)) (q (w 0x1a6431282f11336 0x2a2424b84950dce 0x3c4074887912ca 0x1b4420d82a91546) (w 0x3a44b842f181ae 0x259455182f10322 0xbc620d82a901e2 0xeec1cf80b30ab1))) (q (q (w 0x120c08f8aa10bde 0x106c4b2830512a2 0x11942cc456f8db6 0x118423d89cc8da3) (w 0x1a8436a477188fe 0x1b562cc85eb0ab2 0x276a3d3c1c10a01 0x3a443c862508f6)) (q (w 0x3c420d82a91546 0x25842b7843092c3 0x88c0748a890c4a 0x2a8c07882f101ae) (w 0x218a2b7c41b0552 0x19d40dc886704c2 0x3a418083090c4a 0x2a8c2b781910582)))) (q (q (q (w 0xbc415480f112ca 0xa5415542f18836 0xd1c34586608adf 0x10ec01b803d102e) (w 0x214c433c00107ba 0x9442949618002 0x17ec1fa8a6e92e3 0x174c30a8295097a)) (q (w 0x1dac2dd87690ee6 0x266e22a8762932b 0x26d62e1857712ed 0x79a492c1071249) (w 0x290c18c80270042 0xf8c52c87de8043 0x1f6c4e681e787b2 0xa544aa8a8093b7))) (q (q (w 0x285e0128ac6940f 0x6fc40bc03b102d 0x6fc40b843a9433 0x196e32d861d0212) (w 0x1c5c0ba848f1329 0x205e17882230ed2 0xd7a4cac2950b15 0x843478a1d8382)) (q (w 0xd1c33186851432 0x861cb839d0a6e 0x2624307439d804a 0x1e9c27f85690b2a) (w 0xbc455b45378382 0xe74012841b0876 0x10ea1cec2f101ae 0x1c0838a43143a))))) (q (q (q (q (w 0x1af4360865b0d2a 0x35c20d839d0932 0x25ca1cec02505e2 0xf74433843b01a2) (w 0x106c012839d072a 0x15ba1cec0d705e2 0x11c44ac856f9232 0x35c1ce841b0862)) (q (w 0x8424c439d902e 0x1a1620d865b0d7a 0x6dc28685290f35 0x170c26486851486) (w 0x1f2a342c3550f9e 0x7041ad8a430042 0x2002010c6850faa 0x196c18c86bd0d1a))) (q (q (w 0x8421d80d10212 0xbc4012839d0836 0x35c1ce81e701ae 0x10c42b787de8043) (w 0x35c20d839d0042 0x79e55b843a8043 0xc4211bc00b046d 0x2c18643118016)) (q (w 0xe76005884e861b 0x9ba2b7c00b1145 0x2c187426f8016 0x1a1600588fa861f) (w 0x52008c00b0021 0x2c00b40158016 0x23e005808e802f 0x2a42347c00b1525)))) (q (q (q (w 0x2c56446958016 0x95600582549003 0x2ba240bc00b1245 0x2c441484f8016) (w 0x76c2ef80208017 0x220e15789dc90cf 0x3ca451c0251501 0x22a47dca431282)) (q (w 0xb7c1d984ad0652 0x4240df89610876 0x106c32d86911146 0x125424b806105e2) (w 0x10bc43381db01ae 0x1b342cc465b804a 0x1a441af46a38d46 0x249421d831f0d46))) (q (q (w 0x196c003810701a6 0x125424b85df0836 0x196e0ed80d710ce 0x174419982d10b31) (w 0x2b7c47d8a130906 0x25a434e8645098e 0x196c21884a108f2 0x125c03082f10836)) (q (w 0x177c4338931092a 0x2a02168c1db01ae 0x70452188cb1282 0x76c03082f105a2) (w 0x196e30f87da85a3 0x1a46320865f033d 0x2b02351c245033d 0x10ea366c7df148a))))))) (q (q (q (q (q (q (w 0xf744e6486786be 0x1bba491c43b1197 0x17344a74959821a 0x70c32f8a9a929f) (w 0x3cc540864103fe 0x76c03082f10836 0x258600880188387 0x70a4eec99b0975)) (q (w 0x6fc45141c38f82 0x192a3e0c92505be 0xc9c2f7464b892a 0x192c1d983bb095a) (w 0x196c0128ab70f82 0x35c20d847b14c2 0x76c168806105e2 0x1f060de81e48c97))) (q (q (w 0x1c0ff869101e5 0x1a8436884988d23 0x6e411486710d82 0x1a4454080d31486) (w 0x1a4655b843b07ba 0x47c2f783bb1399 0x25443258691060e 0x2adc21d83dd0386)) (q (w 0x1841788431004a 0x70e0ed80d70836 0x106c348cab71245 0x35c230864b05e2) (w 0x1b460e1847f03b6 0x179433886a10b31 0x19542414a1985fe 0x1b5419785cd02d6)))) (q (q (q (w 0x10ec16a82d71432 0xa540e0848107ba 0x2504141828b0526 0x70c23f86d112aa) (w 0x76c03080d70836 0xcd20e1c9310c96 0xc8433a42d582d6 0x10c43ed89708903)) (q (w 0x35c24a84970836 0x76c0e182d10042 0xeec4ca87de8c97 0x106c218864b0766) (w 0x1b32325c1c305a2 0x1f6c34e86e50382 0x11e44b4864511f6 0x125c24a864b093e))) (q (q (w 0xb440e187db0042 0x76c03082f101ae 0x7a401b843a8043 0xb4646485ee8387) (w 0x792325c54b11fa 0x2bdc499882312fe 0x7fc577843b07ba 0x17bc2e684d70aae)) (q (w 0xbc406b811f0bda 0xd0c48781db00c2 0x1b36010841b0862 0x7fc2cc80d31501) (w 0x119439e84d7099a 0x1b5606889228da3 0xf4464c03703d1 0x76c4e680d691fb))))) (q (q (q (q (w 0x9a41d280649267 0x1c0de88e903d2 0xc1c07982090cee 0x1b34317863f0906) (w 0xe7c34e89510686 0x125423d8a6115e2 0xbc406b841b092e 0x76c010890f00c2)) (q (w 0xf740dd81c2837b 0x190c33786230906 0x6ee0798a810c76 0xd0c18386d10daa) (w 0x106c21889510d9a 0x243c17880d700c2 0x6f60de81db0042 0x84487841b0da9))) (q (q (w 0x76c06b846108f6 0x82608489228387 0x18be010890f1265 0x13342ab894f1385) (w 0x21e44e146cd90f2 0x135c0ff86cc8da3 0xbfc18386d08d9b 0x7fc26d858d0bd6)) (q (w 0x6e4190826a8da3 0x19c424183e507c6 0x82443c86251322 0x1b440c684d1129e) (w 0x18420d83430d9a 0x118423d8021121e 0x6f40e181db01ae 0x193409a866c8413)))) (q (q (q (w 0xb5c197816b0ca2 0xa4c31783dd0876 0x2a0411789410506 0xbc426e81ff0b2a) (w 0x35c230847b00c2 0x106c10481c303b6 0x179c01085570bc2 0xabc0dd4135837a)) (q (w 0x155c09a8023099e 0x118448782f100c2 0x6f40e181db01ae 0x6ea09ac0210836) (w 0x18f44b182ff060e 0x11840e18209026a 0x35c030841b037a 0x8448781db05e2))) (q (q (w 0x1d6c43341359262 0x19d20ddc007020e 0xb7c0c6808b04c2 0x7fc423843b055e) (w 0x21e40848aa3037e 0x2bc434e86930376 0x1d6a0ddc497092a 0x231c42385430fce)) (q (w 0x6f6010841b098a 0x180c1e882590ac9 0xd040dd41c3829a 0x35c20d84310686) (w 0x258a0ffc1db0042 0xc2a104c22f12ce 0x8240dd422f848e 0x1b9447d8a4514b2)))))) (q (q (q (q (q (w 0x25a434e86450db2 0x6f40ff849f08f2 0x35c20d8497092a 0x4d4010806105e2) (w 0x10342b241bb83b6 0x174c2b984b70bf6 0x27320ffc5bd0c2a 0x106c21883410376)) (q (w 0x76c06b83dd0042 0x9ae00b86ee8413 0x103420386950022 0x6fc0678a708bc3) (w 0x2bec0f486ef0116 0x1c403e8083052e 0x117c2f0838b00ae 0x35c1aa83dd0412))) (q (q (w 0x11542188343067e 0x1cb4010841b0f36 0x4d43e281db00c2 0x10c41a181e70376) (w 0x76c01082f10836 0xc7c11486c08117 0x2adc16d84990642 0x150c0c9818d0b2a)) (q (w 0xbc420d869b131e 0x11840dd81350042 0x276a067c1db01ae 0x22c23080cf072a) (w 0x6ec0ed813501ae 0x33e2b48ae28117 0x4d647f860f0b86 0xc3c11b825312b5)))) (q (q (q (w 0x185409a83250646 0x18438b87210b7a 0x22c0dd802105e2 0x29643e1419383b6) (w 0x35c4e683d907c6 0x8420d84310682 0x70a104c1bb03b6 0x70e18b85d30b7a)) (q (w 0x7044238a431501 0x281c0df82de8453 0x184c18e892503a6 0x1ef42e185751092) (w 0x70c2488ad90452 0x1da42658ab702da 0xbc4104845f0ba6 0xd0c04581bb00c2))) (q (q (w 0x8420d81db0862 0x115449e42098326 0x1c343b1822982ea 0x76c04582f10c2a) (w 0x70a0c9c2090326 0x1c843b4847102da 0x4d419286848413 0x1c9430a85730b86)) (q (w 0xf1c3a541358e2e 0x18542fd8175097a 0x82409a85d30b7a 0x11840de84cb0376) (w 0x84045819308e2 0x76c03082f101ae 0xfd42b4888084a7 0x5d42e184bd12ee))))) (q (q (q (q (w 0x4d4129876d0c2a 0x11c423081bd0412 0xbc4030808b0326 0x76c01084cb01ae) (w 0x1c52010c9310376 0xe2a030c0210446 0x2a8c568408b810a 0x1c5c53082a90682)) (q (w 0x2a8a06bc41b0e5a 0x64e54481358552 0x1cf44e683d91285 0x22e43cd41bb8a96) (w 0x8264258852837b 0x2582129c5bf13f5 0x2b5a14bc017002a 0x8ec11e42f19542))) (q (q (w 0x4d41608a8915ae 0x3a4010841b0552 0x238417d86a48ae7 0xb32317c5bf058a) (w 0x13a42da85491366 0x6a4317464d89d6 0x4400b86e28c5f 0x2bc2366c6950d4b)) (q (w 0x174c42c46d18682 0x64e20d81928dab 0x242409186b510f1 0x1b660c9871701ce) (w 0xccc43c810912dd 0x19d2372c321124a 0x1b641cf475b92be 0x125c1d984a315e2)))) (q (q (q (w 0xbc236cc025092a 0xc1409a80e90552 0x1fcc39680d70e2e 0x125424b80210db2) (w 0x1d6a06bc41b0862 0xd4c27442f192a2 0xd4e2f685490b22 0x1d7c3adc6e505e1)) (q (w 0x34408488a28fcf 0x155c2f748478876 0x19d44b885990ba2 0xc7c19381c909ee) (w 0xac44928a430642 0x18fc33380f3000e 0x125424b8af10d3a 0x2440194557804a))) (q (q (w 0x197426b819a90b3 0x164457882c11542 0xc142f785ed0776 0x1dd2433c75f0e92) (w 0x940c986e505e2 0x1a74178c41b0862 0xecc2518af1073e 0x106c2188495092e)) (q (w 0x2adc2ab843a8dcb 0xe7c463c1931103 0x10c40128495092e 0x17ba47dc11b0836) (w 0xc9c51a4931860a 0x2adc499c2a50bde 0x10c41dd80250eea 0x22043f3493d8836)))))))) (q (q (q (q (q (q (q (w 0x125424b8af10d3a 0x2adc51a47e7804a 0xa9425685ef064e 0x1d7c3f383b30776) (w 0x9415d82e10fcf 0x250608d841b0862 0xe7c34e88c705e1 0x46c24a849715e2)) (q (w 0x106c21880251282 0x88c3f342f18042 0x106c21880250042 0xc6401d843a8447) (w 0x59c07380ff0246 0x22043ad40ff8836 0xe7c34e80ff0e5a 0x9424a849715e2))) (q (q (w 0x1c8a3f3c41b0862 0xecc3f9872d0c5e 0x843f3833f0682 0xaec111841b0862) (w 0x1bbc0d388588c5f 0x2044ce810d0222 0x1d6c3ef84010e22 0x10c4012833f095a)) (q (w 0x2bc434e88810836 0x9424a84970042 0xaec111841b0862 0x24ca440c62f0236) (w 0x231e20d84310776 0x94e0d4852f04a5 0x231c499c7cf0f36 0x12b40b08a8701f6)))) (q (q (q (w 0x10cc44083410766 0x106c218833f093a 0x88e31782bb0446 0x282a317c5910581) (w 0xb7450b8321063e 0x3ec440c43b0fea 0xaa44988711144a 0xeec49e80e9026a)) (q (w 0x1b94256816911f6 0x88c433849701ae 0x8420d8431004a 0x1cb455b88c68447) (w 0x1f9c1d987f3095a 0x9401082bb1282 0x35a372c41b0862 0x220206bc6e505e2))) (q (q (w 0xbc615480e90836 0x64c11e832b0ae5 0x24f449887df047b 0xd041d983bb095a) (w 0x125424b86e501ae 0x35e111841b0862 0x88e396887f0e2d 0x1fcc07f83b3073d)) (q (w 0x15ce20d8431004a 0x1a420f3c3dd03cd 0x35c15d8431004a 0x192c39546918836) (w 0x1e5c56346e58e46 0x2b0c4a886b50176 0x235205dc41b0876 0x245456347e78646))))) (q (q (q (q (w 0x48c19382df0082 0x1b9407380bb8176 0xb140d48ab70876 0xaec2f68ac305f6) (w 0x18420d8431004a 0x1b9634884650732 0xc8419a88d70ce9 0xabc3ef81b50532)) (q (w 0x18ac26280670b32 0x1864312884d158e 0x186c08281230d6a 0x1e5e3cb867090cf) (w 0x1e5c148854f0b15 0x166443c8403055e 0x141c26281550d5e 0x2143f287d50fbe))) (q (q (w 0x41419f879b0bc2 0x58c388861b06aa 0x943e280e710ce 0x1e5e20d80210862) (w 0x14bc2b3845b079d 0x238427584ed0626 0x1f3c0d485bf058a 0x1cb43e281710f2e)) (q (w 0xe6422f84650dca 0x35c21980610d22 0xe6620d8431067e 0xf3e09684550e99) (w 0x10c401282bb03cd 0xc8416f46918836 0x2a0431d80410c46 0x19dc1d746e581e6)))) (q (q (q (w 0x166419084cd09ee 0x21fe06989251486 0x2b0c55b843b0dca 0x22064e684650e7a) (w 0xaec06b89510d22 0x46c20d8431004a 0x1f140ba81bc8d23 0x841cc86910ebe)) (q (w 0x1b0c3ad41bd81ae 0x2adc24c88c70d7e 0x10c41cb8395004a 0xaec49983958836) (w 0x106c2188341067e 0xe641ca875e8733 0x35c01081bd0576 0x10c401281e6837b))) (q (q (w 0x2ec37241e78836 0x2b0c55b843b10fe 0x2734232873d023e 0x9415d80d703ce) (w 0xe664a8841b0862 0x119408f8ac30175 0x79c44040bb939a 0x16d427546918236)) (q (w 0xe541cc46bf859a 0xe321ccc2bb01ae 0x178629785e1010a 0x1e6a39ec52b148d) (w 0x58c3e787110bc2 0x117c23288670f2e 0x10c4012833f139a 0xd5407380d70f8a)))))) (q (q (q (q (q (w 0xb84396861b07ba 0xe640de80210ebe 0xd6c3e545e18836 0x14bc27584c90faa) (w 0x1f3c3cd81a90b7e 0x186c2f083970682 0x1d7c170872d01ce 0xcfc01281bd0732)) (q (w 0x35c010841b0862 0x4400a826a837b 0xb0426b8ad684d7 0xaa449883051542) (w 0x106c21880e9026a 0x186c08280ba86b7 0x9438b81e701ce 0xd6c348841b0862))) (q (q (w 0x10c401280d70042 0x2ee0de89510836 0x2ec1dd89310729 0x2ee20d843101ae) (w 0xcb20c2c4550309 0x79e1608ad70476 0xe5607d81850f35 0x27341ee83998876)) (q (w 0x1f14010875f0836 0x7222f0c6c70fa2 0xb6c16e832109ee 0xc0c33a4691886a) (w 0x1a441cc475b85fa 0x19a42f084650b32 0xaa4396862502f6 0x3bc0748193026a)))) (q (q (q (w 0x2ec3af87750f8a 0x10c401280d70042 0x22e205dc41b037a 0x3bc3b440d782f6) (w 0xc1408e41bd8e42 0x88c38b85911262 0x88e31785ec823b 0x1b3c37b439989ae)) (q (w 0xe2c042872b0bc3 0xd542ab84ad07ea 0xcfc2e985bd0576 0x10cc24e8459108e) (w 0x153c33847978576 0xc3c0c4825d09b6 0xa9c15782c90596 0x13140aa859910f2))) (q (q (w 0x1b7a0aac5bd0836 0xaec2ef80210f2e 0x10c41a080610176 0x15ca3cbc41b0e36) (w 0xe3a2b9c497092a 0xa9c10182cd040a 0x106c26281550b32 0xa9c10141558b7a)) (q (w 0x2b1c2968aa3071e 0x80e3c783550f7a 0xc5c10181550f85 0x106c21984590f1e) (w 0x5561aa80610b7a 0x554101c6151071 0x186c1ee89cd08ca 0x39c07680bb0ba6))))) (q (q (q (q (w 0x106c2188341067e 0x162a0aac7970ae6 0xa9c1dd82db0652 0xc5c21d82cd0aae) (w 0x8410484a3156e 0x6a405d85bd0576 0x9403081550e46 0x125424b841b0862)) (q (w 0x2ec2ef872b0dbe 0x14bc35f47978576 0x1eec3c781a9062e 0x10c419f82030b7a) (w 0x15cc05d85d30836 0x55603081550f2e 0x10ec348831f0a89 0x2adc00380d3124a))) (q (q (w 0x177c010854581e6 0x1a7401282bb0176 0x199c31f8495092e 0x106c218834115e2) (w 0x228a35fc1550236 0xca449282df0082 0x128c2ab83bb0b16 0x2adc21d875d0412)) (q (w 0x125c0aa811b0576 0x106c2188025092a 0x1f32104c6bf0042 0x12b4194858b0c66) (w 0x249442983b30776 0x155e20d8431004a 0x12b417d83290491 0xef40ce82c90dca)))) (q (q (q (w 0xabc16f83b30776 0x104429865f054e 0x3cc45186411546 0x8455b843b0aae) (w 0x9408d85bd0576 0x824170841b0862 0x2ec24b84950d7e 0x279c366419d82aa)) (q (w 0x122c22a8175106e 0x185422a81ff090a 0x2ec01087530e9a 0x1cca0ffc19d02aa) (w 0xb3c54382b50222 0x16f418b816d1372 0x174c101843305c2 0x132c0ff819d0176))) (q (q (w 0x131426e41ff82aa 0x16ac19288fe8407 0x16f450882cb061e 0x9f40af42098352) (w 0x8dc2e183230c1e 0xc9450442cf8d0a 0x155e192860e877b 0x1906010870d0ea5)) (q (w 0x82447085f709d9 0xb842de81a91422 0x5d445c87908413 0x190417082090f76) (w 0x6740ff8431067e 0x5560aa80bb0836 0xe7c1a0823d0e55 0x15cc25687170326))))))) (q (q (q (q (q (q (w 0x10c424b84950db2 0x3bc3b9419d8836 0x5c425e41ff8e56 0x174c2fd874b078e) (w 0x25b2104c48f0c2a 0x123c30a81710622 0x166c4bb88ff04f6 0x6f430a84cb0412)) (q (w 0x1dac07787228413 0x15a42ab83108ae7 0x5c425e83f50b06 0x15240ff848f0c2a) (w 0x15cc2dd88070bf6 0x123c30a85d30412 0x2ec0aa819d037a 0x25404b8564833b))) (q (q (w 0x10ea104c14d0c06 0x49e07d8127044a 0x89620483630fc9 0x155e2e183251561) (w 0x15961928323046d 0x18fc33381930a89 0x106c578869d073e 0x1f322b9c495092e)) (q (w 0xecc3b584ad047a 0x177c01085730682 0x46c20d8431004a 0x5540ce8495092e) (w 0x3ec17845fb8176 0x1d2437d8a99026a 0x127420d843305c6 0x2a02320c16902c2)))) (q (q (q (w 0xca449282df0082 0x2adc21d87730b16 0xd9419c465f8236 0x1024055838d10be) (w 0xd9609b813b1346 0x207424480ab1345 0x21c297836504aa 0xbc407d87990e1e)) (q (w 0x190432f8135047a 0xeec256816102d2 0x842b983b10766 0x10c4012833f0bbe) (w 0x125424b811b0836 0x132c05d8155033a 0x1854114423d8bf6 0xd963b4876305e3))) (q (q (w 0x17ee3a982f10e99 0x10ec07d81850f85 0x190232fc3dd0c83 0x273423285990d22) (w 0x220c33846418cbe 0xa2414884cd0392 0xf8c05985831006 0x161232fc3dd07b2)) (q (w 0xc84144886304ce 0xb0417e83030ce2 0x11942cc84cd09a2 0x99e154865f139a) (w 0xf741f188030391 0x17444e682211106 0x886334859908ca 0x74c320828d0da9))))) (q (q (q (q (w 0x134416082fb04ce 0x177c01085fb0442 0x1b1c3e888790176 0x4d431286690326) (w 0x106c0748431004a 0x67411e82a902da 0x1a3436387d1068e 0x10c401283650326)) (q (w 0x2ec0ce841b02aa 0xa242b840bb847a 0xef416741558b06 0x88618886d4833b) (w 0x264a11ec16d113d 0x99e07681230d6a 0x3fa167c72d020a 0x208410a40ff81da))) (q (q (w 0x14bc157831f010a 0x82433b871b0352 0xa04144829102de 0xc5c40f86cf0dee) (w 0x174c2de80ff0e56 0x11842388061059e 0x11e4250849f08f6 0x3fe05d849712d2)) (q (w 0x444377801b0a89 0x1d7c0b68a87021a 0x1b8a104c11b0866 0x6c11b80a91446) (w 0x151409c81370df6 0x28442b0875d0d9e 0xc5c0e186030296 0x5b42de85d30236)))) (q (q (q (w 0x8420d80ff0412 0x1a7423d849d08e2 0x1914335847908c2 0x3fe24b80bb12d2) (w 0x2a32104c41b0c35 0x139c1a485b3111a 0x16fc0d4852f09d2 0x6ec2c187230a92)) (q (w 0x106c30d871b0e56 0xf641ea806108e2 0x11844e683dd07c6 0xaaa167c0bb08fe) (w 0x1b4c28387df02aa 0x1cb424c86c10d8e 0x118434d83b5077e 0x8241ee80ed01ce))) (q (q (w 0x2ec20d82cf0e5a 0x39c283857082ab 0xaac369826301da 0xed436086c70b06) (w 0x15241ee869b0932 0x1b7c30181d30412 0x11c420d83171052 0x177c07f80bb08c2)) (q (w 0x3fc0aa85bd0ba6 0x1e6c17088b882ab 0x70a0e9c75f0f8a 0x11fc0e985fb0c66) (w 0x11842388021139a 0x55407f816d0176 0x98e543875283a7 0x4ac34a807d0dc5)))))) (q (q (q (q (q (w 0x4ec3a684550972 0x84167c255026e 0xf7454180fb08e2 0x1bac09b815886cb) (w 0x4a403d808100de 0x98c1b282e11172 0xf540b680210866 0x74c1ee8a8301f6)) (q (w 0x3fe0aa80ff0176 0x1cf20aac2ff065d 0x4ba0acc5bf0352 0x2ea0e9c08708aa) (w 0x8241ee82638ee2 0x128423c826686cb 0x8241ee810508c2 0x8240b887688413))) (q (q (w 0x99e05d871706ca 0x1bf410482990555 0x12f43b9845b0826 0x1da430a82670976) (w 0x1c5c1b287750412 0x3fc05d84710866 0x106c07d89228413 0x2ec23d847f08c2)) (q (w 0x1d240c2876284cf 0x11ec3b4817b0557 0x82413380210176 0xc7c117426781fe) (w 0xa643bc83350b16 0xc4414e80c2845f 0x2440a4814d02a2 0x1bf4117877288b7)))) (q (q (q (w 0x44400c807b08b6 0x128424f8471021a 0x125c0b689690d02 0x99c3ba80210e92) (w 0x2ec07f87690412 0x46c00d857288b7 0x824133802108f2 0x151607f87690176)) (q (w 0x8da2b9c0ff0ee5 0x57c19283111182 0x15cc11786fd0146 0x4e409b85450032) (w 0x1a040b6845b04aa 0x125c24f84a112d2 0x82405d84710ed2 0x8be07f82670eea))) (q (q (w 0x2732110c6150441 0x5d44ee445b88c2 0x99c3ba822f0c2a 0x3fc05d84710412) (w 0x82623f845a81ff 0x27b405982910335 0x3c430c86590f86 0xaa4083842f0582)) (q (w 0x11ec1828021026a 0x98c20d83dd0876 0x25a2117c0ff0176 0x3fc05d84970326) (w 0x25409c823684c7 0x99e188814d0296 0x118424c8a890d8d 0x191c0c986b888b7))))) (q (q (q (q (w 0x116e20d813508b6 0x3fc05d822f04c6 0x98e32c819a845f 0x2b5a24cc45513ad) (w 0xa4456b454581d2 0x6ee18281bb0166 0x41c0dd83650e55 0x11844e683dd0876)) (q (w 0x4d415480bb08fe 0x3fc117849d0836 0x133c31e45738042 0x90c11d80bc899f) (w 0x15cc48e84cf15ae 0x186431580690376 0xb04217810701e2 0xf641f283050876))) (q (q (w 0x11fc1b289cd07ba 0x127405d84610042 0xaa420d8135045e 0x127405d845b01fe) (w 0x25a205dc0ff045e 0x10dc25583d71512 0x15e447a40ff8836 0x4ec11b8a8d0e36)) (q (w 0x52c12c83d10272 0x11c42de8603029a 0x11ec39683170ba6 0x1b3c37b816f0e2e) (w 0x1cb42e985bd0e56 0x2be438b892d08f6 0x2ec20d843706aa 0x1bdc045871a8377)))) (q (q (q (w 0x129c19f816907ea 0x116420d84310952 0x22e1aa849d0866 0x4ec2ab83110295) (w 0x14b4042882d151a 0xf543f087250e36 0x116420d819312d2 0x11c41aa849d0866)) (q (w 0x1bdc23d872d0ba6 0x22c07f816102d2 0x168c08484370376 0x2ec20d806115f2) (w 0x3fe08d892c8117 0x9220ddc13b04a9 0xc0c2a781950522 0x2342cc85cf0ce2))) (q (q (w 0x18dc20289cf098a 0x1abc563839f0552 0xecc1eb887912e6 0x5a406880251512) (w 0x12a42538431125a 0x168c20d8437007e 0x8be0b68a86811b 0x3ec219875f0eea)) (q (w 0x1bec05489fc8493 0x4e411b86cf064a 0x180c0a582590eba 0x1d240b685bd062e) (w 0x127411743658ba6 0x9241b2877307a3 0x11c4010847b093a 0x168c07d811b011a))))))))) (q (q (q (q (q (q (q (q (w 0xf96219808b0176 0x16240db832905b1 0xf5c1ef850d0956 0x1db457b85c30a5a) (w 0x13742ca84c3098a 0x55a22dc76306aa 0x2b402a41578152 0x96430140558396)) (q (w 0x6402a8311046e 0x55a2b9c139026e 0x15cc0a58311064a 0x1dac2dd86cf0dfa) (w 0x6c3b1808708b6 0xd542178a810046 0x11cc20d8437007e 0x5b42e9810708f2))) (q (q (w 0x1274124836507a2 0x11c423d843301f6 0x168c010811b011a 0x55e04580bb07ca) (w 0xa2419481c910c5 0xf7c3ef82498b12 0x1b2433287e107ae 0x2a2443c861d12d2)) (q (w 0x11ec010810701e2 0x106c21b85a3007e 0x46c05d808d02ae 0x5a436443658116) (w 0x3c454c88790df6 0x10cc08382e302da 0xaec07d849d0042 0x106c21b85a3007e)))) (q (q (q (w 0xf4604580bb02ae 0x3340a6829d0621 0x268a1f2c40f012e 0x3ec38783e50376) (w 0x20409541bb810e 0x5a40dd84570dfe 0x25a436483d502c2 0x41c0788a8910f2)) (q (w 0x11c407d849d0866 0x106c21b85a3007e 0x46c05d808d02ae 0x6ee1e883650116) (w 0x19943f083df0491 0x18744b4890b0d92 0x41c0788a8910f2 0xfc23980210376))) (q (q (w 0x55c20d84370b46 0x22c08d80bb011a 0x2360c484da8117 0xcc20abc13704a9) (w 0x1cc1c641bb92fe 0x159c09b83c70746 0x13a40c082590292 0xc9418642498a5e)) (q (w 0xad409b82cd02b6 0x6042da84e684ab 0x154186814d059a 0x6a42df852f00e6) (w 0x6a412a87190e36 0x8c26f87230b7e 0x1c5c2178aef0036 0x11c40b885df01f6))))) (q (q (q (q (w 0x424030892d0e56 0x22c57c87210b46 0x2ec20d843706aa 0x22c05d8af90dbe) (w 0x10cc117875280ab 0x5b401083ce80c3 0x74c0ab86ea845f 0x3ec094806f00f6)) (q (w 0x5b407d822f08e2 0x8bc17082ce845f 0x3ec010806102da 0x18607f84710b46) (w 0x1da40bd80210555 0x1542d180fb00c2 0x1c8202ac0bb0116 0x18604580bb15f2))) (q (q (w 0x90c11d80bd05a9 0xf5c1f08ad700d2 0xb042178991099e 0x18b432882a906b6) (w 0x344078861d10f2 0x46c010841b060a 0x173c33a4069807e 0x13144e7839f0b32)) (q (w 0xbb433a40bd86ae 0x135c14485990582 0xf7c4ba8589099a 0xaa405e8ac7154a) (w 0xb0207fc6990c4a 0x1f0a117c303032a 0x106c1a0822f01fe 0x3fe0788a890552)))) (q (q (q (w 0x162c27c829114fd 0xeec56387c30b06 0x3fc4b983c10766 0x3fe07882a90836) (w 0x8bc26285430179 0x19d205ec2a90836 0x18d2121cad705fa 0x162c2c283b509ea)) (q (w 0xc0c14882c1048a 0x273c05e87c30486 0x3fc2188647158e 0x189415480210836) (w 0x41c54486b901e2 0x168c21b803f00d2 0x22c05d841b00c2 0xeec1a3406180aa))) (q (q (w 0x106c218811d1262 0x25d205ec5df0576 0x133c395819b0aa6 0x2f4160842f1322) (w 0x2be41548021060a 0x1964544868d10f2 0x10dc01f80f10c32 0x1542d181070836)) (q (w 0xef411040bd8176 0x1cb407fc615091e 0x1840b880fb017a 0x2f605d8af90b46) (w 0xe5208ec0ff0ebd 0x84034811d01fe 0x106c21b816d01f6 0x15405d85a300c2)))))) (q (q (q (q (q (w 0x1a9202ac0bd0116 0xa241994061802a 0x236c11b40698642 0x9940e4408b8622) (w 0x2f652189250177 0x55a07fc2f9046d 0x115452f410d821a 0x39c0768318823b)) (q (w 0x88618682cc82af 0xb02000c00101e5 0x16fc50640f3848a 0xbec21786ab0f92) (w 0x1dbc29c85eb0bd2 0x166415380210eb2 0x15429e841b0a7e 0x6a40f087c88487))) (q (q (w 0xc5c16642558312 0xa9c12187db0b7a 0x14f420d853f0b32 0x843ac876f04aa) (w 0x106c51b402180aa 0x8402a853d0a7e 0x15619f838c8043 0x13a4121c1810065)) (q (w 0xaae13e815c84ab 0x1882167c099028d 0x21bc48842d5834a 0xc5c1624331846e) (w 0xd962b0823686b7 0x1cc446e8621046d 0x85c10d826d061e 0x6a4043852f072b)))) (q (q (q (w 0xf3e44488b28783 0xf4603d806f0ddd 0x139a1efc30d0589 0xf8616288e10bee) (w 0x2b1a1cac1a90729 0x68411b43e58082 0x115e16482c50566 0x71427e445b861a)) (q (w 0x154458341c58ada 0x121c2468016899b 0x162c1ed8584899f 0x10c419f864c89bf) (w 0x150e2bc861289eb 0xc422b9c3510739 0x170c4bb45cf84f6 0x122c14b45d18aea))) (q (q (w 0x4444ac45fb890a 0x57c13e86128c43 0x6ac1a684e88c57 0x6ac1a682430a5e) (w 0x166c2d384ea8487 0xb741ee83e48c67 0x18d620d843b0b46 0xb720ecc26d03b1)) (q (w 0x25a4218426d836e 0xfd414085888c6f 0x11fc23b88228c83 0x191e32a86748c8b) (w 0x21ea0b2c16513ed 0x1a0c253464d8646 0x19560b188428ca3 0x2b3a32fc0571235))))) (q (q (q (q (w 0x10042c44683838e 0x1a562978a388d23 0x1a6e14f829d046d 0x27ca352c2a10335) (w 0xc7c24046af8532 0x1ae62b088148903 0xae615c813713d5 0xc9418786b90d09)) (q (w 0x235411b46b991fe 0xd340d884ea8d7f 0x1b1e027850c8d83 0x106c3288a890d31) (w 0x1b2647289f08ca3 0x1eea366c8f90e99 0x142a369c7c30a42 0x149c3e946d58aee))) (q (q (w 0x1c54293872a8db3 0x1dcc29387488dbf 0x1b6636c87568dcb 0x1c361a681ab0e79) (w 0x5c00880150dd5 0x1f3428d87c68e63 0x8dc00586d48e7b 0xd2442d46d58b86)) (q (w 0x1dc628c89808e97 0x1de62ea84890c05 0x3123cbc1611601 0x9c415147c78812) (w 0x1d6a40ac0cd018a 0x175c1b2481d8c4a 0x175e02d812286cb 0x20864b687d90621)))) (q (q (q (w 0xc442ff83650c01 0x15ac1bb4365891e 0x103c04b83d286ef 0x20e62af83490922) (w 0x10aa421c18b0581 0x2b12070c0e108da 0x171c40c442b889e 0x118e2f2846288db)) (q (w 0x8922f2c5271231 0xb8406b4225810a 0x5fe0bf849881af 0x2bea24cc5bf0d81) (w 0xc3419846c18a3e 0xf0617083c08663 0xd92121c07f0485 0x14940f243658b76))) (q (q (w 0x133629c84cc9033 0xdda0eac53903a9 0x1c05e43778a76 0x4960928126817b) (w 0x922093c1e105e5 0xc5c41241e18486 0xec42642498b7a 0x209622881d685e7)) (q (w 0x1a3a325c5210c95 0x206a423c8ff136a 0x11c4414484d862e 0xae609d82b89053) (w 0x4242dc64d0da9 0x23d2433c40d080e 0x4fc17c487b8aea 0xbe61208904827f))))))) (q (q (q (q (q (q (w 0x15c228ec51d03c9 0x4ec0ad41f583ea 0x22060b1812290ff 0x4aa2a1c3250a85) (w 0x2ac3e3488380ea 0xb7a444c0950f8f 0x3b4082861b07ca 0xcda1f2c9250836)) (q (w 0x1d841ca834d00e6 0xc3c22b425384a6 0x1d5428b875688af 0x147c3ae4761928a) (w 0x155c19848a38a36 0x1b6426482e31572 0x174c28986c91146 0x149c3eb48c78042))) (q (q (w 0x17d443248db8eb2 0x1a122fac5bb08e2 0x228c36c85c30fb2 0x17dc0a548658042) (w 0x144c2b088650bea 0x3bc36f816d0836 0x170c2dd85d30572 0x1b2445186d90992)) (q (w 0x219621980210dca 0x6cc40b824f0ef1 0x1d2c43284e509ce 0x13242898a0f0b76) (w 0x1b3436488a30db2 0xdac19c41b38042 0x9241988577150a 0x132424c8ab9118e)))) (q (q (q (w 0x1b6428986cd0d92 0x6ce01081b31146 0x48c24b86b5158d 0x59c57c81050c36) (w 0x1de620d80e701da 0x25ca22bc5bd08ad 0xec3bc83b30a2e 0x41430d8123095a)) (q (w 0x9401080e702ce 0xcf21d9c41b0862 0x219600a80170022 0x8441884f10ef1) (w 0x1cf63c2873c918f 0x17fe2d6859f0bfd 0xf9418e85c30755 0x1b4c57c861b07ba))) (q (q (w 0x13c420d8831118e 0x74a1f2c0210e7a 0x19420e9c77d01f6 0x194620d84310da2) (w 0x194423888c10115 0xc4419981690e1e 0x218c54e825d04be 0x1484117848102da)) (q (w 0x189443c896503b6 0x13c4369841b026a 0xaa407880e90e7a 0x843bd81b307ca) (w 0x212c0b487068ca3 0x257419f8973044a 0x11c424484910862 0x22c4608706844b))))) (q (q (q (q (w 0x212c2ab81690622 0x5b42e9843112e6 0x3c43e6822507ca 0x843be873d01d2) (w 0x2b5a112c41b0366 0x11cc23186cb043a 0x19441d78a37044a 0x177c36981350326)) (q (w 0x1cf427881db0836 0x1dec0d982a901d2 0x3ec0c242258042 0x894231c63502da) (w 0x1dec07480f10552 0x1cf4278877d0366 0x2a1a112c3e50042 0x2a0c19a80fb02c2))) (q (q (w 0x74c54146518866 0xd5416482fb0ca2 0xa04139884f15ce 0x8ac11881cd0432) (w 0x8942de82e108ae 0x1df439e83e5010e 0x74e0d980210a26 0x8963b9851b0ed9)) (q (w 0xf963de851b0f85 0x2a3438c84291119 0x1c3434a874b15ba 0x144c3bc871b141e) (w 0x13c42dd81b30042 0x10a60de81d30992 0x3bc0ff851b0e49 0x10a62148021044a)))) (q (q (q (w 0x115e10e82fd15ad 0xe5c23983470d75 0x227400b46518d96 0x283c34a8019056e) (w 0x170c36a870d0e96 0xb542dd87630ba6 0x144c0e981b30992 0x3ec42d46d18042)) (q (w 0x3a4078863502da 0x132416a86d10552 0x6cc010851309e2 0x28da214c42903a6) (w 0xe5c27586cb0986 0xb0419f89730312 0x273c4b4875b0862 0x84289841b0fc2))) (q (q (w 0x189426582a908ae 0x28da368c0e901e2 0x1a3436883af0ca2 0x3a4078819308ae) (w 0xaa44b281350996 0x10a411283e50836 0x6cc0ed80210bbe 0x1a120c9c1d30b76)) (q (w 0x18542e186d50462 0x8428984c905aa 0xf960c981d30366 0x10a63c984630e49) (w 0x146c0ff82f10f31 0x3bc07480f10852 0x841f282250552 0x1cca0c9c1930366)))))) (q (q (q (q (q (w 0xf963bc8ad9027a 0x1b542fb82b50fcd 0x283c1f288290e32 0x139c278870d0d2a) (w 0x11c40d488090b76 0xcfc20d84310ba6 0x74c26482d502b2 0x8428981b30326)) (q (w 0x1e3c3bc871a87cb 0x20a21f2c4f107ca 0xb8450883e10be2 0x139c20d843107ca) (w 0x16ec01085130992 0x6cc0ac833f0352 0x25a21f0c1d30326 0xecc07380ed0a0e))) (q (q (w 0x1f0c3e9872b0fc2 0x1c921f2c41b0fae 0xf9428d87bd0ef2 0x1ec51943e58042) (w 0xb841ca88e104a6 0x8428983e107ca 0x74c0c981a90b76 0x170c35c42538366)) (q (w 0x64c12985bb0c2a 0x226c16e425383a6 0x41430d84f3062e 0x16ec20d87d30e56) (w 0x6cc0e981930352 0x18d21cac2530042 0x41407683171136 0xe5428d872501ce)))) (q (q (q (w 0x74c0c981a90b76 0xe5612980210366 0xf863cc851b0f25 0x8412983950782) (w 0x64e0c981d30366 0x4ec0a888010189 0x6ce055815e82a3 0x5420e9c6cf0e01)) (q (w 0x211a0a8c09102e2 0x94e2e985c30c2a 0x42416e80410879 0xf060b3832e872b) (w 0x12081c1030bad 0x1615481910316 0x5a214c41114f9 0x16ec4104457827a))) (q (q (w 0x1854247825302e2 0x2072231c1930f3e 0x7ac0f2805b04ca 0xc9413f405b857e) (w 0x15dc0e6829d0152 0x8da283c16f04ce 0xcd22ebc8d50ac6 0x59c14a833300b6)) (q (w 0x16e29380e501d6 0x17c608286b50fd9 0x9942f8805b1539 0x4141548af305ba) (w 0x13c40c987a50f52 0x16e23180e501d6 0x312231c1930eca 0x10e22f8c02f0056))))) (q (q (q (q (w 0x18ec07a44218842 0x108c59446518c32 0x99e0b782668d2b 0x118e0c984630e39) (w 0x1ad614a82990df5 0x5235cc0a30189 0x24ea368c3c307d2 0x195c0b547338212)) (q (w 0x1de615487868caf 0xaa43c3c1c105b9 0x1a3a3f3c1050fc3 0x14323f6c5d3064a) (w 0x101c25b426d84da 0x151e0e08546903b 0x1b163b881dd0d89 0x13923b8c6950ca1))) (q (q (w 0x7c0cf48218a92 0xcbc14884809053 0x1a541474847866a 0x15ac1ab8802851f) (w 0x17962f287d6909f 0x2276207840900c1 0xcd2453c1b7114d 0x41c2a048c78502)) (q (w 0x14e429d86b08a83 0x237618f866c8d63 0x9b61aa843504d9 0x10d634e875b108d) (w 0x23ee07580e50631 0x1caa334c6970cd1 0x2a3a488c7250a36 0x275a3f6c6150fda)))) (q (q (q (w 0x16d44d6491582fa 0x235c48249198b56 0x16a4296821e923b 0x344328421f8b66) (w 0x19e631186788b53 0x65c33682fd0581 0x8bc0e48a9d0cca 0x218c49282db0212)) (q (w 0x113c22141978552 0xd9c296850c9247 0x24ce2d08442925b 0x293a49dc01f03c9) (w 0x148c2c2493d8372 0x242416e49418a96 0xaa407280eb127a 0x166c2d3839c9287))) (q (q (w 0x1cfe30a873e928b 0x253e24281710975 0x11bc3f6c5a10fd9 0x17562ea84850276) (w 0x1d9a4acc5a10d1d 0x1bb24b0c7650326 0x64c53e49638326 0x16cc28849678c72)) (q (w 0x25da4b6c5c70886 0x541ba496f8b8a 0xcec221497587ce 0x166c499497f8672) (w 0x248e2e289229267 0x260622785c70885 0x263e2ba836d1509 0x19c200ec01d0245)))))))) (q (q (q (q (q (q (w 0xeaa4c9c95f12a2 0xac10a43ab8b8a 0x1d8a4d1c1ab09d6 0x210a4d9c6fd0106) (w 0xec27f48438612 0x1be637c81230072 0x48c1578039159d 0x270416d82df003a)) (q (w 0x16dc22149b5924e 0x11ec37649b98b56 0x19dc36d82f69387 0x24361fd890c93af) (w 0x276e2e685cb0999 0xcb24eec1930f3d 0x104452949e7860a 0x27b601086ec93d7))) (q (q (w 0x13b24f8c2951281 0x123452049f38abe 0x180c2af883293f7 0x3c400648338922) (w 0x1fba006c2a901d2 0xfc62e283ef07e2 0x153417147ef82be 0x3a459f49fd825a)) (q (w 0x28261f38374940f 0x13f20e4c0390391 0x11d44d249d593aa 0x26061b38980934b) (w 0x1baa505c4510401 0xcec19c8605089e 0xcec19c844c8dd7 0x59c546883d0b8a)))) (q (q (q (w 0xe9c1d686eb15b2 0x1132506c4330746 0xc1c2404a11907a 0x1b844da4a17908e) (w 0x110c22987190012 0x171419d83390e62 0xe9c50683330522 0x242a004c3ad0746)) (q (w 0x12b442583470d76 0x1a2c376801d1166 0x1d1450b85c90cee 0x177c4e186170c1a) (w 0x1bac56c8a0d0dc2 0xc741d683a3074e 0x1c6407d831f0642 0xcec19c844d0226))) (q (q (w 0x1bd24e1c0090b8a 0x91c46185850a36 0x19d442382390522 0x6dc01c80e70c4a) (w 0xcf416e801d0246 0x15a437683390dc2 0x16e430982a70566 0x270c37785d30b7a)) (q (w 0x113407d81130e32 0xce419e8321063e 0xc742e28a0d0676 0x15442f440098012) (w 0x6407786ec8dc3 0x143437a40098012 0xce419e85130a36 0xcec19c8a108deb))))) (q (q (q (q (w 0x1c624e1c5c50866 0x1892004c9c30012 0x27524e1c0e701da 0x2572349c69f0d26) (w 0x28362898521073a 0x148450685bf12b9 0x285e04a81469423 0x2431c852713d9)) (q (w 0x28661d683a3074e 0x11f423a84971045 0xc240ca862e943b 0x7bc0f048b5916a) (w 0x11540b6889f0926 0xb7407d8105151a 0x8437a81b70552 0xce419b895d128a))) (q (q (w 0x1bb450c86e30e62 0xeb400489670c72 0x28320f0c3a70746 0xcdc19e80210b82) (w 0x244b386ed0c72 0x132c1d383a3075a 0x820f0c2bb03c2 0x2431c81e10a26)) (q (w 0x1bb41d183a7075a 0x21c077871883c3 0xcdc0108513071e 0x1cc400486390672) (w 0x1b8c1d183a7075a 0x7860f086ed1432 0xcf44b18a1113d9 0xeb40048639066e)))) (q (q (q (w 0x78400c83a3074e 0x7be2b384ec83c3 0xe7219bc615129d 0x143219ec3890936) (w 0x1bca1d1c4c90c66 0x18721d3c06f00f6 0x4c40dd43ad81ca 0x34416d4131898a)) (q (w 0x6ee336861d063e 0x1ddc0f1823b0bf1 0x4c419a832f05de 0x23a2098c4c50006) (w 0x6640ef89950aba 0x178c3738659123e 0x241433b86231046 0x136a001c2ed0006))) (q (q (w 0x271448280030bc6 0x119409882ed11ae 0x394069859912ca 0x1ae2001c4c50246) (w 0x5a445d413180da 0x98418f8a1c83c7 0xcd419784ad0956 0x126e23e84ac88cb)) (q (w 0xfae06683eb0185 0x279a28ec2950a39 0xfb4222455d852a 0x170636389ac87db) (w 0xcd2085c2e10215 0x24f22f1c247047e 0x210c07280eb0602 0x187615482dd10a2)))))) (q (q (q (q (w 0xa6e14d831f0cf1 0x432336c2a914b5 0x22dc0a6410d82da 0x298c09546798292) (w 0x12b20efc05703be 0x112235cc47b0142 0x26cc38b46c7821e 0x42376c16902ce)) (q (w 0x2a047c08f06c2 0xb544968019111e 0x13243868aed0b8e 0x1dec37282250b76) (w 0x234c21e400b8a26 0xa5a16ac1051552 0x12fa21ec4110816 0x260c34946f5829e))) (q (q (w 0x45c4bf46939096 0x26da38cc9bd0232 0x1d923bbc36106ce 0x9e419d488f88f6) (w 0x227e157893c84f3 0x201245bc0270c49 0x295c1ba48bb87ee 0x843b248d3952e)) (q (w 0x10243b148e98ece 0x1dcc18e8a6b0dfa 0x17141f485d30c26 0x25bc3b4492d92c2) (w 0x24b64b083e9125a 0x24b41e28489052d 0x1da42388876925b 0x21dc0b3871690ef)))) (q (q (q (w 0x940fe48778ed2 0x2a5c1b3822483fb 0x124c43b876308a6 0x13a24a2c92d078a) (w 0x69419f814714aa 0x9ec3428431012a 0x170c30b87470c12 0x1b94112877b02f2)) (q (w 0x25143b3841b082e 0xea4234846b10ee 0x24b41e284710926 0xa5a234c7650a26) (w 0xf14304c407090e 0xa5a234c76308d2 0x1fda43bc4070856 0x23c233811308a6))) (w 0x119e2298201078a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1243022086067339271),(1,17282053283485685419283147776214614035),(2,2150150837085292667578302660231172),(4,968354193227153521),(5,9335020885729916821556),(6,3173222820734786797574),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,810728206269186100),(14,17593863946245),(16,6980034645),(22,98967322140813),(35,2150185509078721687464053985058853),(41,9076870068535266394247),(42,8560226109437932273733),(45,1139537705156648985),(48,981897982156013608),(49,8412530502476195242009),(52,7583686688),(69,1139531663682142368),(70,743153319124181090),(71,981902929958609095),(78,990904630581239968),(79,68726724976693),(80,68725181653069),(89,508963938873499696),(93,10847144917140509089798),(94,1324114371378741267),(96,2292174757820739162945698367127596),(103,8818579578717122928664),(107,1013420429225042073),(112,14363025563),(113,14429888659),(121,490925348289396781),(123,563003286044188704),(127,75564874335436931207626906),(129,391835709717291015),(133,7933005274737353629846),(134,14765203603),(142,8301940144665598804103),(143,68725584339004),(146,574464933982809009617204076626),(147,2292169807269803029477903456124964),(152,7674750846158937096327),(154,47834259169287),(158,137453719216275),(159,9224358429639392583858),(168,8301732974134400450693),(170,68723637968928),(171,224855832338438),(172,1040457421158785193),(178,508960090381033489),(191,1013430875927552145),(192,16913375373),(193,1040449724912705683),(194,8301940149613870915734),(195,53330340872217),(201,16979255381),(203,262474119663534941467897610280),(204,10773132750418941878276),(205,10773348923201055662084),(206,140749032390806),(207,10773348927599370608644),(214,101167217877125),(217,932349587208978577),(218,62126567923729),(221,118780872712086215928627204),(222,1008905282778824789),(225,1139536064815734944),(226,508963939410526255),(228,10847144907794660253705),(233,626473226744788021868365619284),(234,34156176249234388490338350),(235,1013428677844074649),(236,126455716831366),(239,65287897906371796020797449),(240,80273342496881),(241,53330340814865),(243,247606748421128088847904817158),(246,982955826990360416841556443142),(247,623995532724454862366916837540),(249,1035941177416278159),(250,33551602663459632861003820),(251,2150190451166549817764247190577156),(252,34088887427113),(253,57181517570055),(254,319793510184321047),(255,98966247964757),(256,118761685827737),(257,468430992873914404),(260,37782843005098585406218318),(262,722988418740655753939327975428),(271,1040447525889581191),(272,1098977826827518116),(273,563000534983155748),(274,126455917649972),(276,1153060607928901785),(279,55528894382125),(281,279806489250070894928988831792),(282,563017030140862524),(283,12483674284),(286,8265105216508548817046),(289,1135033013669011589),(292,139100570427539),(296,604186074244249544311061151885),(297,1139544861647315164),(298,76170886956403917052772485),(300,130306893258912),(305,14315123785353289572356),(307,139102986289297),(309,1135026966690889852),(310,609136625549358371544742027314),(311,105015844151461),(314,105014636109975),(316,7969961829770686701700),(318,16040902799),(322,441397847687389234),(326,139103053611104),(327,1842023930479697924),(331,981897982156111924),(333,277330607658655424211398754320),(336,1319612968828518444),(338,563017029469773901),(341,1076486767530737818),(348,75566940623001156773642395),(350,68723436593188),(354,103366442524836),(359,846771848440135813),(360,6789217039384394301477),(362,74357498236005660521848857),(376,139103322054809),(377,3689691127350883926025),(379,13429788191944442740780),(380,37480611392548597437677605),(390,12685058222),(391,139100905971886),(392,16980091054),(396,224851335888900),(397,4161232934),(408,12148129964),(411,139103322202328),(412,109411205955716),(413,116008275722372),(414,5111771404985539376775385736331460),(424,112163609419908),(425,574473396463276071850569334837),(428,14942326625993236824068),(429,139100570427556),(434,1153060608197533870),(439,972895730904801415),(441,963883583378350214),(442,1035941177416278150),(443,34156250045217882449068076),(451,563003284902903825),(458,51682885386247),(460,37782953708079374922121269),(462,76171329691790631067287748),(463,1837526928123871308),(465,70126220964843725419495588),(466,53330475032593),(467,7895967656007152246870),(469,139103322169534),(470,1769943792292511748),(471,224307217989731),(473,436899747228983321),(478,140749233717398),(480,53330475188249),(487,37783101313563761207640132),(488,9297920205609078169724),(495,101167217885348),(496,15436677225),(498,1035951069798785109),(501,7637744768020833730696),(502,1076479072627450006),(504,968387732090044559),(527,32039670540121858879045636),(528,51683154124822),(532,8302016732800855711828),(533,1040455223679312073),(538,279806488733480985623984980000),(542,8302016732799110881332),(546,118761685827734),(549,118210990121095),(555,1126020866947776659),(557,1098979476296286377),(561,1139537711398584407),(562,309517049934625063849637019680),(563,995413729176264857),(564,995410428694437940),(566,1071983720276877513),(576,222108462866476),(577,1819512527466668073),(588,8560320698774204096645),(589,563003285104599072),(611,222108194734179),(614,37783101318059662709833774),(615,123709890871443),(620,68725584339012),(623,508966138500735024),(628,1062977070777794724),(631,34088216289321),(634,4949482416686917632841950157250642),(641,17181425775),(642,56631627399206),(643,1139537714083078289),(644,262474118076930293647676858374),(647,1071984270166769830),(654,508963385493471268),(667,1152978686124277801),(672,218258896773124),(673,137455463948463),(674,247613699744590872965927993350),(675,3911178174619298734121),(678,7933005268139679883414),(683,16779108527),(684,13429734148748914294828),(685,13429788193594314104876),(686,563012079989465129),(690,1564844),(691,138554371571884),(695,1013422079700615318),(696,1648378493358686254),(697,623995532835148849703221264516),(701,131407076245678),(721,51682885672982),(724,378315564382208004),(736,74357498236005667501834391),(743,139104261497021),(744,139103724904655),(746,16980386011),(747,626473226486808366750536974510),(752,5132068673493598762667367226679320),(753,7315234848),(754,876585),(760,7674732831760427630725),(762,636377653311096785368995504210),(764,262460819671553603842240454660),(765,9335065932723052249140),(766,123315045795675641727402016),(767,1153060608063275196),(768,1153060608667254972),(770,118761685926086),(772,68010231755567956495859764),(775,17181819070),(776,108313439240333),(780,213856219611140),(781,47834259308569),(782,37782842811414110789640214),(783,8389484636),(784,1134991228871409788),(785,1751958533056086060),(786,222652312633348),(787,9076897086833690296498),(788,3984965149814021595204),(789,9224480048819698139286),(791,67623992074276),(792,3318025),(793,1112516666678870180),(794,30830818516475327010717700),(795,123314344747331700847657028),(796,981902380337037398),(798,4612172464368527114300),(799,3252501),(800,941349636483694696),(801,3318037),(802,309517049787042102961060036652),(803,1301598570319036460),(804,1153060607592603709),(805,6789217039384729919580),(806,12550668438),(808,378315564046663684),(810,62126433706001),(811,1842025026367455248),(813,16912310364),(814,3252517),(815,101165338640393),(817,3350821),(819,3252519),(820,2679079),(821,3350823),(822,8389042212),(823,1751958535203831884),(824,1783483730447679532),(825,1783483730783223852),(826,1819512527466643500),(827,1842030525603495980),(828,9298149904035226058892),(829,1837520880809984078),(831,134702322122836),(832,3350845),(833,262474420308385197304903254020),(834,140753998561452),(835,554003234286264358),(836,3252549),(837,3318085),(839,77380587633871626241040558),(840,4169459613798484017169),(841,153825908883399168727402027755621711519776),(842,6308945939),(843,3318087),(845,102266461036689),(846,1824016129241759820),(847,1783483732595425356),(848,218259904036963),(849,10773389486384832880644),(850,262473513614020486333089488900),(852,97318457409577),(853,58830852235332),(854,2990417),(855,508966138500882449),(856,7181500496),(857,1098981675520925747),(858,92368641335345),(859,135255903985854),(860,563003285440143392),(861,50583642480708),(863,9224227824150016016556),(864,56628070391816),(865,3318111),(866,4058770141607484596265),(867,74356907868128918665109651),(868,15302197353),(869,1837536825943212090),(870,13423149161),(871,76473782561602588541460497),(872,1076480171736342663),(873,125359358812256),(874,8560329705972452130985),(875,3285357),(876,126455112343654),(878,1652879343401680972),(879,92369178140696),(880,563017031214661709),(881,756685010740740136),(882,98967321649204),(884,1026900988382969956),(885,1013428123457339524),(886,810723255983177761),(887,1134987379439861884),(888,80273342496880),(889,963850593599782998),(890,9445746394416664797335),(892,31435871794176983291863047),(902,9003051565391755419781),(905,1013420428889301125),(908,1108012516423426180),(916,8389484597),(919,1837528577726980174),(920,119860593524936),(921,47832111587335),(922,1031423831812808851),(923,59380540940324),(924,68726255427661),(925,37480722248671019093557292),(926,15436906601),(927,1139537164663185614),(928,563012082607079492),(929,1130538760830238870),(930,68727060406304),(931,1135044560554819774),(933,76473561146694288360972489),(941,1819512527668027438),(944,126459139391593),(952,3468379745206075965444),(955,9445859000900493320391),(956,55529364168745),(957,125356406022196),(958,15302459497),(959,138546787459173),(960,138553766936681),(961,15301681236),(962,15435898981),(963,56628204609558),(964,563012082606710825),(971,12819111996),(979,495453140528185385),(986,68726724984891),(992,3837386664484639416356),(995,7637857358011517993096),(997,29017724957488105341894660),(1000,192420978090061),(1004,140754468790447),(1006,105784551419033653483290646),(1008,56628405936150),(1009,563009333223923780),(1010,69823140833611887920095368),(1011,463918593932075033),(1012,1013428127551529110),(1013,468430990793293846),(1014,139103322210515),(1015,968387732090126486),(1016,17181819091),(1017,53332488618009),(1018,4161183766),(1019,118761685926038),(1020,118761685926041),(1021,103364831633548),(1022,84122774044756),(1023,118761685852295),(1024,1013429776952729733),(1025,495453140528439366),(1026,3911137635074820390988),(1027,1139544861244620988),(1028,9335097462319832735908),(1029,119307280056404),(1030,508967237945262128),(1031,119307280056406),(1032,74357498236005668642955430),(1033,138554371711148),(1034,62870489056614781230874760),(1035,981897982156251301),(1036,454889953395261476),(1037,135802304004277),(1038,9445746396616225054921),(1039,42041906573270440252408935167459459104),(1040,9003056068993060733037),(1041,32039854985043497118449708),(1042,123709488038041),(1043,968384434159108228),(1044,10773348927599370608649),(1045,1842030525804879918),(1046,8560262140434176327816),(1047,9076843046387410083975),(1048,125354526973976),(1049,9335178535358053187744),(1050,1139531666702352538),(1051,1153045214162190489),(1052,1139536613565079697),(1053,120407261888654),(1054,84122774044758),(1055,127007486173270),(1056,7933005263191407771793),(1057,562979093835259945),(1058,9224322400842373619866),(1059,1819516378978680864),(1060,140754468913390),(1061,508960089911697440),(1062,139104798310581),(1063,4169432591651232735311),(1064,4026966052),(1065,32040223973969267557703684),(1066,37783101313563761207377956),(1067,16980336855),(1068,882795696649994373),(1069,70126220951318631074234518),(1070,103908009967648),(1071,936832844864536709),(1072,76473634987712128386293907),(1073,4161183782),(1074,124809201172684),(1075,1013429776953188485),(1076,508967238012370989),(1077,76473634987712128990462130),(1078,51682885673030),(1079,16845750444),(1080,68723033899040),(1081,68727664943149),(1082,508960090515251217),(1083,571996308160240326075376631860),(1084,218254266122244),(1085,1040445326866563217),(1086,125357748363373),(1087,120409275236502),(1088,13745371881480),(1089,7969714099905612619909),(1090,810740297608003609),(1091,495453140528119846),(1092,7637857365159350247560),(1093,15089936610131060293671),(1094,14765744338),(1095,810716658913746996),(1096,508962286787174438),(1097,7379454324941129851014),(1098,8707709976289488437393),(1099,900799097895395409),(1100,990895282853126277),(1101,1098981675319459891),(1102,8043721778971679006760),(1103,32038415985864117714042884),(1104,17593863831559),(1105,11275149415),(1106,76169742915970285777748092),(1107,12819161110),(1108,3557081110),(1109,47833453740054),(1110,7674638263316085088398),(1111,1747442840008957956),(1112,120960977436832),(1113,563017031214735452),(1114,563012082606710829),(1115,1823995784719384582),(1116,8301940157860812161177),(1117,279806488991811971548380274764),(1118,495453140528291910),(1119,5922721126019523290836145675747332),(1120,990895283725664401),(1121,8523413684433733386406),(1122,1108005919353659590),(1123,11878760480),(1124,3837138962656239214599),(1125,3911142141423495249991),(1126,7969898764533436194949),(1127,563017031214735420),(1128,140754267586671),(1129,74357424394980680718205128),(1130,1126004373065261234),(1131,468429893160902701),(1132,9224480049370058178727),(1133,11275165801),(1134,1769972931901112364),(1135,1044962122512515238),(1136,124806919266468),(1137,8302025743298780012704),(1138,15301681193),(1139,1031425481885761669),(1140,117659824619572),(1141,70126220906302428157116551),(1142,137455463809135),(1143,137455463161919),(1144,9664077865),(1145,8389492795),(1146,1071970524258156689),(1147,140753998143510),(1148,13422633001),(1149,224853684854790),(1150,468400752277250055),(1151,140754468913342),(1152,1076422440597127216),(1153,752191854459879465),(1154,37480611392548597437677612),(1155,855771900198133895),(1156,218254736023556),(1157,15053052129185513554001),(1158,4169459613798752854093),(1159,563007134804648013),(1160,126454038601752),(1161,3837138962655836577800),(1162,1013430876934578321),(1163,62126433837088),(1164,8560329690578819547270),(1165,101165338640520),(1166,2515281265576933626857288125284398),(1167,563007134804615245),(1168,936845489248239752),(1169,1013428127752855750),(1170,5838979091),(1171,4160954387),(1172,53332421550148),(1173,140754468659390),(1175,22542136057863),(1176,68726725247029),(1177,134704671678662),(1178,9445840982105078423750),(1179,468430992672604201),(1180,972895731106570441),(1181,3837138962656239099909),(1182,32038674240281149647765508),(1183,1067415241476603984),(1184,4612194985665198686249),(1185,119989798567733490413281305),(1187,563003285440167968),(1188,16912310332),(1189,906206264896267624863181963310),(1190,37783101295547713162223652),(1192,8389361723),(1193,137454927143102),(1194,57177826205701),(1195,4612194982366664065072),(1196,77380587633858431497527470),(1197,846776247023599768),(1198,1026940575633997924),(1199,68725651120160),(1200,139102583685172),(1202,7181320242),(1203,1139530566855147724),(1204,15053020599040051159118),(1205,378330957209452548),(1206,8781690629361354981542),(1207,139104194666711),(1208,3911160153072420356165),(1209,3689691126247949647876),(1210,8486484173537817460935),(1211,139104731644129),(1212,7305658333200229924999),(1213,47833453633555),(1214,468430992672219143),(1216,1040455223410835657),(1217,3837386691975785865248),(1218,1126035160666005694),(1219,68727060545581),(1220,12818202662),(1221,486445941273698372),(1222,1787984032748314628),(1223,1044962122311327951),(1224,14610384314611744284750),(1225,14610384314611676856352),(1226,508966138500743209),(1227,1130537659238097060),(1228,1108003719926571031),(1229,1013429225250824244),(1230,815244451555491985),(1231,468430992873545735),(1232,37783101295547713162223684),(1233,604184865318429918686031954053),(1234,68726725288027),(1235,4094124070),(1236,1040450275608436886),(1237,70126110225834137407783044),(1238,74357498236005667501834374),(1239,8560262142083443769477),(1240,70126110225837986101665990),(1241,810732054760554512),(1242,3910988990994725412886),(1243,1153058960070983886),(1244,118761685827763),(1245,7969916788280344584325),(1247,6493974569610130817159),(1248,34088014839830),(1249,222656809082886),(1250,468430992873742368),(1251,1643868844672458756),(1252,33853944789819434383802372),(1253,4132561619851005173821),(1254,3911142141423495266380),(1255,6912622639),(1256,56628204453895),(1257,2150190451166439119284305637031940),(1258,98531513050719486512644174),(1259,307042076882518952194490089516),(1260,32988368936977),(1261,4612240023311276949550),(1262,139103254085719),(1263,68726725247027),(1264,120410953269398),(1265,609123927916993239555825434662),(1266,68727664902197),(1267,68723637919792),(1268,60754721230774898969837608),(1269,123709555318929),(1271,1108009217821393049),(1272,563012083211083817),(1273,76473561133181838802059428),(1274,7785431306752970793092),(1275,508960090381090833),(1276,9076870067985174806567),(1277,1013428677173125280),(1278,65289927264464162427969686),(1279,76473782561666368001245357),(1280,9003074085041173471396),(1281,4612194982366798454852),(1282,508966138433806372),(1283,218258762801158),(1284,1035942826683719814),(1285,123709488152729),(1287,1044962122311262409),(1289,53881573187643),(1290,8781695141208057897161),(1291,846771848440135825),(1293,139104597319868),(1296,972888030699503761),(1301,1153045214162190481),(1302,1108004270019068039),(1303,130307430326444),(1304,1108003719927611527),(1307,67076786634805),(1309,138003206561927),(1310,123709488177287),(1311,1013428127148482695),(1313,5838782483),(1316,120960977617050),(1317,1139544861982818492),(1318,65289669010057028514816133),(1320,123709823844560),(1321,123709555343565),(1322,138554371571901),(1323,1108005919353659527),(1324,508967238012370985),(1325,68723033915428),(1328,563003285440184388),(1329,10133848102),(1330,972895727750684808),(1331,1108005919353659542),(1332,752158315597078536),(1333,62128917037073),(1334,65289410679057909309161607),(1337,1648379043718479911),(1338,118761685434515),(1339,1315079681447624741),(1340,65289669010057028514750597),(1342,119860593524820),(1343,32040334474271030471868420),(1345,47834460635158),(1346,1071984270166999238),(1348,224855832567814),(1349,563003285440069692),(1355,120411020517574),(1356,67707741933633084106915985),(1358,30829305680793252013326340),(1359,1837536825943253050),(1360,563000534513369133),(1363,7969961814928219381907),(1365,1044962120431952038),(1366,4612194982366664163364),(1367,1098994319904645284),(1368,1126035162276544687),(1369,1008890439305035872),(1370,109957673000977),(1371,47832245657604),(1372,9335097462319832539309),(1373,62126568210473),(1374,118211594469526),(1379,3763487110841554223108),(1382,37782842978067640652111918),(1385,885524789128048197636),(1386,1475820599486753849348),(1387,247606143699950350403966746630),(1392,495453140527923222),(1397,972895727750684807),(1399,234200376306352132),(1400,14610298741271156154444),(1401,47832916992025),(1403,32040297760945562395926534),(1404,51682885672985),(1406,56629010014249),(1425,68726725238869),(1427,549493036447842323),(1429,109414158901383),(1430,121501739794500),(1431,972861642219069576),(1438,53330475089945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2060716 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fca155c2ab0c25 0x119c38b847107ea 0x119c304876888cf 0x18121e2c763078a) (w 0xf1447444678fe2 0xf9c23343c588d2 0x25f44e8446787d2 0x181608b801888d3)) (q (w 0x17d2005c00b12c1 0x139a2fac5930986 0x45c0f046099206 0xe444d7844500da) (w 0x25c4218406d92c2 0x240e0898a208fe3 0x36c48c870d03c1 0x10944f085b9009e))) (q (q (w 0x14342ba874b052e 0xd9c23684c90a52 0x25842e287730b76 0x5bc31540db8ba6) (w 0xb6407d831d0e1b 0x6dc27e859505ba 0x174c36786fd0b8a 0x1dcc005844f0ed2)) (q (w 0x25842dd80db0eda 0x55c08082dc9233 0x25a4349859509ee 0x22844b944f788e6) (w 0x10c401280e705e6 0x1932179c84b09ee 0x21410c869b02de 0xf5417987a70e92)))) (q (q (q (w 0x278422682970832 0x59c26584330ede 0x1bf42e287650e2e 0x113c3b485d30d9e) (w 0x36c3b687730016 0xb9448c85bb0e96 0x2b5210cc96108a6 0x48c0e081c701ce)) (q (w 0x86407d8ae1003a 0x1b3c38b81670eca 0x16ec22787690ba6 0x1dcc005896108a6) (w 0x1d2210cc0db0eda 0xa0414a83391346 0x1524237858501be 0x26dc27285b90bea))) (q (q (w 0xdec21f808f09f6 0x8641aa836106d2 0x1d942dd874b1232 0x25842e287730016) (w 0x37e06d876d0ba6 0x1a4c4c1841d05e5 0x10cc3b784c309f6 0x1c5c0b387650996)) (q (w 0x2584229844f0ed2 0x36c3b687730016 0x275c0c487c08433 0xba42a485e309da) (w 0xa5448b85850666 0x37c29783850e92 0x1dbc06d876d0432 0x2c42585bb0996))))) (q (q (q (q (w 0x1dcc229871702ce 0x258422787690eca 0x11cc40240df8bbe 0x16043f984ab0433) (w 0x15ac309831d167a 0x11b43b685c50ba6 0x59c42580df0ad2 0x114c3b487650e2e)) (q (w 0x2584219876f089e 0x212c10c40df8ee6 0x16043b284ab095a 0x1dbc309831d0666) (w 0x1da42b585c50866 0x11b43b685d312de 0x8663b989610ad2 0x20e4179c08f0889))) (q (q (w 0x59c38b88570226 0x16ec36786fd0432 0x25bc3b485d301be 0x1dcc00589610ad2) (w 0x122441c82968433 0x174c2dd86cf0dfa 0x258449c800b0ee6 0x165416d433981be)) (q (w 0x3ec18e835509f6 0x37c3fb86130886 0x174c4b085c50432 0xe1600580db0eda) (w 0x1bf414b808f11e9 0x1dcc2e985bb0d9e 0x25841c284250016 0x16ec36786fd1072)))) (q (q (q (w 0xe1600587730ba6 0x9e221fc8390df9 0x10fc047838b00f2 0x10642138431067e) (w 0x11c41e284890672 0x1bf43b280df12c2 0x1dcc2e985bb0d9e 0xa5448942798016)) (q (w 0x2144d987490e2e 0x1b3c37e80570dda 0x2c3b985d30b76 0x5842f1873a8673) (w 0x32c2c283fb07ee 0x1d24139829514b2 0x23c297857b08be 0x132c1c5839306c2))) (q (q (w 0x1b3c37e821901be 0x2c3b985d30b76 0xce406d838504fa 0x223206dc5df12c2) (w 0x258413c808f084a 0xc442718a4a8433 0x10242bc80db00da 0x37c10c8a97052e)) (q (w 0x16ec36786fd12c2 0xe1400587730ba6 0x1b3c37e883904f2 0x2c3b985d30b76) (w 0x185413d836480db 0x1b43b4896f0756 0xf14283406d92c2 0x78410d8031071a)))))) (q (q (q (q (q (w 0x21408c811705ca 0xa5437e87490a5a 0x25841b382810532 0xcd42a789048063) (w 0x1da42b481670b0a 0xc7c19083ab0c26 0x17143b5876f063a 0x2c03685d312c2)) (q (w 0x104c51540db8bbe 0x37e3b4844f0c2a 0x6d459e82198dfa 0xc438b896101b6) (w 0x2582018c9610226 0x6ec31640db8226 0x1be456a806701a6 0x3ec3b78123003a))) (q (q (w 0xc43b6876b098a 0x1b406d87170016 0xa5414c82890522 0x19c0b380de80cf) (w 0x1c5c4b082990dfa 0x58c10c406781b6 0x2472069c96102ce 0xcd44e280df85d2)) (q (w 0x1c5c03380d30666 0xc43b684c501b6 0x1b43b5800b0ede 0x23b42c240318bbe) (w 0x2412033c5c50a9e 0x124414b40db8ede 0x184c2d085751496 0x9a42c28549089a)))) (q (q (q (w 0x17141b389e101b6 0xc7403382fb05d2 0x174c01883350666 0x2584005806d0ed6) (w 0x271406d41bb8bbe 0xba403381bb0eda 0x1dac1998335063a 0x2c03685d312c2)) (q (w 0x23410a40678bbe 0x13fc40181b70afe 0xd541b3876d098a 0x2c3fb844d06fe) (w 0x25842e2806d0ed6 0x1d2404282810062 0x23614c86fd052a 0x1a4c1a1857f1315))) (q (q (w 0xbac2cc841d083e 0x260c37c890505da 0x2584219876f098a 0x2c03687650ed6) (w 0x19c14482910bbe 0x36c39f876881b7 0x86604680668377 0xe844b084f10375)) (q (w 0xd2c19d41bb8762 0x1db41b3821f0fca 0x1d24042840f0376 0x19c14c86fd052a) (w 0x6ee4b08219084e 0x1db429685751429 0x1fa43b4884b01b6 0x16cc21281bb052e))))) (q (q (q (q (w 0xc43b289610432 0x36e03382950e92 0xc4404a814101fd 0xfc42bc80c70196) (w 0x16dc21282970812 0x174c2e2808d0c26 0x1d2404282810062 0x258414c86fd052a)) (q (w 0x21404b8920811b 0x200c3b640c7881e 0xc74063808c81ff 0x1bf43a480db065e) (w 0x19c1408299052a 0x23603e89f480cf 0x11141aa836701fd 0x1b43b5800b0ad2))) (q (q (w 0x1b6018896108a6 0x100414c885d103d 0x31c59786fc818f 0x1684213831d011a) (w 0x171400584470c26 0xc44b084530ba6 0x2e033871700da 0x1fdc2fd827b12b1)) (q (w 0x25bc1d586150fd2 0x1c5c229800b0ed2 0xc42e9896100ce 0x109c046812a8017) (w 0x34c38b84530ff2 0x2584018800b02c2 0xf1425d400b8ee6 0x12543f84031897e)))) (q (q (q (w 0x235c2fc40678836 0x23608c860480db 0x2122063c5d9136d 0x174c306868f04f6) (w 0x36e220861281a7 0xbe01783cd06a1 0x210a07fc0eb0759 0x4c20a0c8730b22)) (q (w 0x9441e941bb881e 0x87e4c283728433 0x6bc27382570599 0x78437842518b7e) (w 0x9ee212886a84f3 0x6c4008834f13e5 0xc5416642eb8b7e 0x230a176c5bf035e))) (q (q (w 0x64c3a843158bb6 0xedc41143398e9e 0xcd419785ef04c2 0x22aa130c95f12a2) (w 0x2ea01cc03b0072 0x7821a5c35f0cd2 0x16fc0d882c9056a 0x29cc40141e1858a)) (q (w 0x2ec16e434f8a0a 0xdd422440bb85b6 0xdfe09c815c86cb 0x22621c2c8a30db1) (w 0x16ec3a543ad82f2 0xf360bb81b2878b 0x1b1a1f8c44f1039 0x102c214441d884e))))))) (q (q (q (q (q (q (w 0x10fe29c89d68853 0x21da220c5c70e31 0x16b418a44bb881a 0xd2e020834a862b) (w 0x2702271c5d31065 0x14642a344f78642 0x146622989fc8a0f 0x1be22a3c61f1325)) (q (w 0x187c130457b8a2e 0x21c22a839084c3 0x1d7c29387de8aff 0x17d628d87d48b03) (w 0x17e639680ef0ee9 0x15dc136830d0d65 0x186c1aa8a850b86 0x1b942df82e715f2))) (q (q (w 0x144c20d811b01de 0x8436483850992 0x18fc00380008bf7 0x11fc23b899115ee) (w 0xf7419e833f0862 0x64c54185a306aa 0x601085130836 0x2bbc08680251659)) (q (w 0xeec4b9433d8dbe 0x47419e82788c0b 0x407d810902ea 0x160445188db0836) (w 0x17ec36f84550326 0x144c26484990b7e 0x841c286c90dca 0x10bc1a989308003)))) (q (q (q (w 0x53219ec305067e 0xb60168679049e 0x93e0c082590cf1 0x4aa1a9c6110cf1) (w 0x12e41c183790b82 0x93c27484e70b36 0xcf42188471005a 0x115400082bb02f6)) (q (w 0x160426485fb0dbe 0x144c20d86c9070a 0x9e2000c1930042 0xb62ce84570222) (w 0x3a407881350f95 0x106c01082250223 0xb450043798b46 0x1dea016c243034a))) (q (q (w 0xd4c1bc802d0222 0x11842038413049e 0x10c42bf882d08e2 0x2a0c2d1833f06aa) (w 0x22e40c280fb024a 0x84289841b093a 0x35c04384550326 0x17d43ef402d8002)) (q (w 0xb60ba802c81af 0x39c12882a70c69 0xd242b3810501da 0x16fc0d4815909ce) (w 0x1f7c28d872d0a26 0x64c3c080d70992 0x64c088c5f90042 0x3ec11c885a830b))))) (q (q (q (q (w 0xaa431a8ad702e2 0x3a40788305026a 0x144c20d84f10992 0xb40c281db0042) (w 0x2442128c4cb0002 0xb4010825101de 0x944077883084a3 0x1f5a128c02d0042)) (q (w 0x27321bcc7c90a42 0x1f9419f843108ee 0x1ce438780850826 0x10c21c1c49d0a42) (w 0x1f9419f84578412 0xe0c38380850826 0xec091816306f2 0xf7407680e7158e))) (q (q (w 0x41454185a306aa 0x1274418873d09e2 0xb40c2841b0042 0x127422b43798002) (w 0x2a0c2d183dd0836 0x48c19385ec8707 0x10401d859105be 0x39c2178ac70c6a)) (q (w 0x168c1ee838301da 0xb40c28a8309e2 0xf74104403b8002 0x84289841b09ea) (w 0x6a42df85a31506 0x8424e803b044a 0x944000802d030a 0x96201dc10506f2)))) (q (q (q (w 0x159c0c2c47102e2 0x139c19f83490862 0x13242df81a902b2 0x144c20d89110e2e) (w 0x401681930042 0x226a016c37904a2 0x25942df81a905f6 0xb401d876f1292)) (q (w 0x64c000825106f2 0x187c4b840018836 0x272c35d402d8862 0xe5c23b811f1646) (w 0x82618389d88077 0x2c8c01d84d30d75 0x93a01dc02108ee 0x3bc38d817b091a))) (q (q (w 0x1df41f081590ec6 0x840c980010d9a 0x13a40c48a5a84a3 0x5643b182a904a2) (w 0x1df41f081930f36 0x8400085130d9a 0xaa409a854482b3 0x1b5411c83130ec6)) (q (w 0x5240a682fb05ea 0x1b34289841b02e2 0x1df426484cb11f2 0xf24010800107c2) (w 0x5260008159005e 0xdcc00a804d1075 0xa9c2df8220809b 0x56643182d90ec6)))))) (q (q (q (q (q (w 0x1342ba850b036e 0xc742b28325034a 0x2a0c07d81710ade 0x5242e184c906aa) (w 0x144c366877d07c2 0x13601080010866 0x4dc128c01104f1 0xc740ac42598276)) (q (w 0x1b540d2825902b6 0x132436685130c9a 0x8820acc3e10efa 0xaa43b185bf0352) (w 0x8863be86cd054e 0xb740b880fb02b1 0x73c0e685750442 0x1342868a85036e))) (q (q (w 0xf8426485c30292 0x8428986cd0efa 0x11842f6404d8002 0x64c3d041498b96) (w 0x4040ab41598f5e 0x8ec26d41018246 0x14a41a684ea8443 0x1324294881085eb)) (q (w 0x25c0dd43738b8e 0x102c20887308377 0xe0e279863486f3 0x115e3d881930f45) (w 0x28ec221840d06e9 0x16bc2d283a1096e 0xee61dc86e089eb 0x8b611682310545)))) (q (q (q (w 0x1e6a118c16d10fd 0x843d542a388a6 0x4ac15185458f72 0x146628c85448547) (w 0x56c09b83d10545 0xd343c085188547 0x2640d180330f36 0x4a41708139046e)) (q (w 0x2660ad813707a2 0x6ac3c085190f35 0x26c33c83c90066 0x26411580b104d6) (w 0x4a4170823102be 0x2660ad813707a2 0x35c0d283490745 0xa8c289879b0f02))) (q (q (w 0x2b40258015046e 0x2643778b2b015e 0x4dc09c823102be 0x119c25f404b82b6) (w 0x2b603e812a8133 0x2be1c483c91361 0x1faa058c0ab0be1 0x249a09cc51f0382)) (q (w 0x186415780d5050a 0x91410686590c46 0x1314101898b0046 0x8364fd808e8347) (w 0x8ae09d848708dd 0x26d2135c2ef153d 0x876113821d063e 0x26a210fc21f1185))))) (q (q (q (q (w 0xa16089822788a6 0x1602151c4531205 0x8408d879b0222 0x79c18e804a8223) (w 0x5b43ba82a903b6 0x237a025c775057e 0x273c43187d5036e 0x2144181875b0902)) (q (w 0x18943bf87cf0096 0x1a541aa80fb01e2 0x144c3ed84370b46 0xaa420d81350042) (w 0x44439682e10eea 0x28dc4e784c68713 0x1b2c33884310682 0x21e43128969073e))) (q (q (w 0x3c454482fd0606 0xaa43ed885101d2 0xcfc092879a8747 0xc644b484310096) (w 0xe8c01085130fb6 0x4d41c48497092a 0x44439682e10eea 0x12e20d804d0f8a)) (q (w 0x249454184f30695 0x41e01081071486 0x12c18c84d50c6d 0x12541d180f1020e) (w 0x1dd409a8389092e 0x1f1420d87db05c2 0x4443968021009a 0x1e04010404b83b6)))) (q (q (q (w 0x1cb4219823c824b 0x12e026804b0222 0x12c31082430f35 0x1604088872d024a) (w 0x4ec155404b8042 0x1f445241118bb2 0x8f62ec860c824b 0x1eaa01cc0370071)) (q (w 0xcd2121c7b90096 0x44c3dc42ab82c2 0x42a18cc7ab0096 0x1eac02587b90226) (w 0xd2e2ce89968217 0x1e6a1c4c5a1155d 0x114c536410b8216 0x1b043ea43a3822a))) (q (q (w 0x15c09282930306 0xc64420812b0e22 0x12c3dc879b08a6 0x42e08587ab0ebe) (w 0x1144092c10f14e9 0x42e0b6810a8527 0x126a18cc5171315 0x125c24a839f1216)) (q (w 0x222c37343d18bfa 0x26cc229813288df 0x5d4018449b8ec6 0x1d9c02687648063) (w 0xa5c1ba88c4898f 0x1356005876286eb 0x19bc45744f38eea 0x9a402384da8a33)))))))) (q (q (q (q (q (q (q (w 0x233c196858d0b96 0xa544a083db0f6a 0x148c2a58995123e 0x12ec2278a50808f) (w 0x23a4238847b0ed2 0x15c534896c89b7 0xcfc4a0838b0ad2 0xa542a585230c52)) (q (w 0x23a425d844f06ce 0x148c279876309b6 0x25042e488d08a8b 0x136c2a286171166) (w 0x148c2e187650ec6 0xa54279876d0bbe 0x15160b3894689b7 0x25022bfc88f0ed1))) (q (q (w 0x1d922c0c54b0d8a 0x160448f83771646 0x11c17f8307132a 0x136c2a585230ede) (w 0x2694485404789e6 0x295c1ba44db8a96 0xdd621e84110816 0x3da208c3c709d1)) (q (w 0x1564591443d82ce 0x27fa291c6db073e 0x236422645818b76 0x17c62e986168b4b) (w 0x12b22fac4531441 0x266427f426184c2 0x165c20c859305ba 0x165e190862289ff)))) (q (q (q (w 0x59c0b4849b0e2d 0x941a3449b82c2 0x19dc344890b0d76 0x212c25687450a8e) (w 0x254424d85fb80d2 0x1dbc26a877508f6 0xb8c3b48773008e 0x1d24372876511d2)) (q (w 0x11ec1eb84a6808f 0x25843ba876510da 0x126e3b484970866 0x10cc4b0857f0ee9) (w 0x15fe55b85a289ab 0x19c1dc8ab711ed 0x148401285c30afe 0x8420d8431044a))) (q (q (w 0x135424d876f0eca 0x25843ba86170ee6 0x1532033c7690866 0x11c25481610226) (w 0x1da4005877508f6 0x1d8c03387670eca 0x59c07b84f2808f 0x1da402387170eca)) (q (w 0x152c4c68546808f 0x1aec3b9816700d2 0xf6440280ed1646 0x1dbc23d86b90a8a) (w 0x1c5c0b3804700ce 0x11e27987690eca 0x111430b85af0eed 0x2c22981130ff2))))) (q (q (q (q (w 0x11c03387670b8a 0x11e4cd800b8ec6 0x1d8a033c4c70015 0xee600580670976) (w 0xc600580470061 0x1714005841306e9 0x694276437580ce 0x7041e185650e92)) (q (w 0x16cc3f582970c56 0xf9c53385af0b42 0x44c4f7876b06aa 0x162c2a4854b1416) (w 0x12d41ba86fd0532 0x171400580470062 0x8943b683f500ce 0xa5a018c7730772))) (q (q (w 0x103420381710222 0x2c0da8763063a 0x1c5c3b980670b8a 0xee41ba86fd0062) (w 0x11e22787628063 0xc6033800b0062 0x19a063c3a9018d 0x2c515800b008e)) (q (w 0x29e400c40478062 0x5dc0338a3d041a 0xcfc00cc7630016 0x106421384250862) (w 0x12bc238803100ce 0x62112c00b008e 0xa5a00cc00b090e 0x123424380190162)))) (q (q (q (w 0x8943fb8117011a 0x12bc018817700ce 0x663b2800b008e 0x64023c8e30ec5) (w 0xc4005806702ee 0xc40b880468033 0x282a018c00b00ce 0xc42468487011e)) (q (w 0x1d92018c0670016 0x164338887901ce 0x87427b874500ba 0x1bf43b781630246) (w 0x1d8a00cc7730032 0x13cc00c87170062 0xc60b8800a8033 0x1112023c44f0419))) (q (q (w 0x1d8c2278a67041a 0x19c2e2800b0062 0x7ca005c01901f6 0x122c31c401987de) (w 0x19041c84031890a 0x19e1b888c280bb 0x236177867704d5 0x3d449283210ce5)) (q (w 0x66c330865d0c86 0xe543b840b18046 0x9fc05f83f283e7 0x51446a40bf8af2) (w 0x1ba42ee813d056e 0x2a4051895d046e 0x24404b80950156 0x14402780be827b)))))) (q (q (q (q (q (w 0x4dc11b895d0dd2 0x5741bf815f0276 0x25c04a816f027a 0x14604a85650122) (w 0x227a05fc95b0015 0x1a5c1ae413d8562 0x83651e8278828b 0x1872112c1930f51)) (q (w 0xeec4e4426b8322 0x2a8411185ef09ae 0x8d42c780f10862 0x19c2111c2a908f6) (w 0xd44b94297940e 0xb7413286828563 0x9e215bc2a90fea 0xbbe056812b00e2))) (q (q (w 0x9e21aec5c514cd 0xdd64668aa70746 0x821bfc07910b1 0x8943ef4395870a) (w 0xab61568b26844b 0x638e80010e3d 0xe8e31c804d14f9 0xee63d8804d0f45)) (q (w 0xedc20286ad0ab1 0xeee085872c876f 0x11321e1c0210f3d 0x27743d643e7811e) (w 0x1016073897287df 0x19e224dc3e90829 0x123c30044af82e2 0x12ee1838676896b)))) (q (q (q (w 0x2a263c30d0591 0x152c42a406380c6 0x12242488a7c89ab 0x13ce01f8ac689af) (w 0x10822a6c0a11045 0x152c1e74421892a 0x55618f8154879f 0xe422acc2fb108d)) (q (w 0xe461c7850f0da2 0x18920cbc25f032d 0x8bc24081090046 0x218c16e8a430582) (w 0xf400641098552 0x3615482db05b2 0xb7a2bcc32103e9 0x259a09ec2db027a))) (q (q (w 0x4400a80170012 0xd8c43d40098916 0x15fe41788ea86c7 0x11ec2a582d11299) (w 0x2a4192815c85a3 0xcc41868a168bbb 0xcc22fec1370bba 0x51e2ee8147012a)) (q (w 0xe3a308c867135d 0xe4230cc36b105e 0x942027c045009e 0x133c2438251802a) (w 0x5c1284391891a 0x133e55a870e84a3 0xb6c09e855313bd 0x122424882508c3b))))) (q (q (q (q (w 0x103620682508c43 0x3ce18480f30bd5 0x25bc23386f507d9 0x10bc2f743098e7e) (w 0xed41bb43ed8c7a 0xfb2217c5850b16 0x106c53043ed8a96 0x14760e0851c88cf)) (q (w 0x31a2cbc31f0b2d 0x145450145eb8b8a 0x18b6234841e8c53 0xa942f484d30059) (w 0xe0c16e42a58836 0x2a0c01282a50b22 0x11ec0108467020e 0xa96026874e820f))) (q (q (w 0x1b8a1c1c3610401 0x12450444d38ffe 0x6404a88ad0186 0x215c41c80608187) (w 0x1d3c01087508b23 0x18d627883948bd3 0x9406883d709e5 0x1d7c23384370872)) (q (w 0x1d3c19c86350836 0xf5e21982a50ea6 0x1d42279c2e30265 0x299c1794635809a) (w 0x18de0b9888285e7 0x18e649c85af0a85 0x2a31ec3a911a5 0x28c12c42b5856a)))) (q (q (q (w 0xf340ad815f13d6 0x279411d862e879b 0x18be18185e3066a 0x12f231fc657073d) (w 0x190624781770c2a 0x10a409d87ed1069 0xf4a320c48f0c82 0xc4c00543d38ac6)) (q (w 0x6860d0800a8627 0x2a163c2c70015 0x6b400542cb8596 0xb26164800a835b) (w 0x2a166c2cd0015 0x16f400542c5858a 0x16fe2df800a8b7b 0x2a170c2e10015))) (q (q (w 0xb0c00541a7834e 0xace159800a8587 0x2a0d4c1a90015 0x6c400541af835e) (w 0xb9615d82e48363 0x2a171c2bb05c5 0xaec4424317862e 0xc36186800a8caf)) (q (w 0x2a187c30f0015 0x38c005466991c2 0x19ce33f800a81c7 0x2a33fc8e70015) (w 0x267400546838e6a 0x192e325800a8d1f 0x2a0dec2bb0379 0xaec0ff43318662))))))) (q (q (q (q (q (q (w 0x70e0e1800a83ff 0x2a349c81b0015 0xd6c00543df87be 0x1a6e55c800a86b7) (w 0x2a356c84d0015 0x126400542498492 0x118e15d84628933 0x17e233cc2bb0cf1)) (q (w 0xbac00545f98576 0xd4e15d835285d7 0x2a10cc2bb0431 0x78400542ed85da) (w 0x93e15d824e83c3 0x2a085c10b0015 0xe24005434b8696 0xae615d82b88713))) (q (q (w 0x2a1ddc3bb0015 0x131c005445b88b6 0x12be15d84ae898f 0x2a168c2d10015) (w 0x51c00545fd8bfa 0x51e15d84f28017 0xbd215dc4510c79 0x17c430742f58992)) (q (w 0xc22279c5c30c26 0xc261d58615089e 0x16e62ed82b30b71 0x208a206c4070819) (w 0x265413483db123e 0xf3a1edc54b13e2 0x2c8c32288230682 0x230419843cf8a96)))) (q (q (q (w 0x38c10645db861a 0xd342da81ee841b 0x27ec33f81b1035a 0x113c2df8171041a) (w 0x103421585ea83df 0x19a427544bf897e 0x12ee17f84ba8be3 0x14b44b682750c25)) (q (w 0x16bc2228a0f0aea 0xd9c2e384430b66 0x2c2ee830c84eb 0x154c15086a28017) (w 0x170c2e042a18a96 0x122c04745dd8992 0xacc09f460f890a 0x191610187a0827f))) (q (q (w 0x12a110c23f0441 0x16ac165404b8326 0x44c226423f8b36 0x114c08a812a8d47) (w 0x1a0436d46b380e2 0xe5c4e48b228d03 0xc1425a87b88d8b 0x165c13144b585f6)) (q (w 0x3c4006885104c7 0xc1419e8a8a8d8f 0x1d441538786867b 0x1b3619f88588d97) (w 0x1a9236ac3170591 0x2a842f785cd0a96 0xad416446a58bda 0x1bcc038891a8db3))))) (q (q (q (q (w 0xb240d882b5107a 0x1c617d85bf058a 0x1e3236fc1b11079 0xa643db407180e2) (w 0x6dc531868e8dc3 0xa0437082110e06 0xb2c1538683074e 0x184a347c1a90b7e)) (q (w 0x6dc108845b04e6 0x3ec19682dd063a 0xd2c34183a700e2 0x16fc16582a7047e) (w 0x4a222dc68f0352 0x1c4347845b0556 0x20f2155c683074e 0xc4c10f43a7801e))) (q (q (w 0x1b2c3d882b3063a 0xb6c15382dd036e 0x1bcc36587b105ea 0x8fc1a582c501f6) (w 0xe9c16582a70cd2 0xb2c15a85bf0556 0x1eda10fc6df0b7e 0xaac3a88071122e)) (q (w 0x4a4041878c874f 0x116e1d3821f02c2 0x1c0c0f1880f0259 0x1c41d3816108b6) (w 0x1c610f82ab0ea2 0x2bc20f1c5a70d6d 0x87e43c84ab070e 0xaae2708a55017d)))) (q (q (q (w 0x23ea1d3c5290bb9 0x22f421b41038206 0xd5e24b856b06ae 0x142222dc1af0599) (w 0x22a431780e513a6 0x87627b821d0552 0x79a25bc40d096d 0x9142c244e1924a)) (q (w 0x169e18182910582 0x1bec08985f50e99 0x13c41ca875102d2 0x44c17945dd8e9e) (w 0x15641d642f388a6 0x17d408a810f0dc6 0xfdc200869d0df6 0x12a4255874d08e6))) (q (q (w 0x1d743ac85dd1096 0x1d3c27883950ea2 0x1a421a8248872b 0x20521d6c75905ce) (w 0x10d6048807902de 0x55a1d6c3ad0dc5 0xc5a2eec74f006a 0x158421a468381de)) (q (w 0x17743418a4b075a 0xfdc3af890b0b76 0x1bec3a6847307ea 0x212c25484ab01ee) (w 0xe5438a816710ea 0xe563a787590eba 0x16ec30a85c501a5 0x113c3a643ad8672)))))) (q (q (q (q (q (w 0x17144db84f5086b 0x1d321d0c4f10742 0xe84063806107e2 0x1d32063c5c509e2) (w 0x1d4c21a817113f6 0xc740f143a1872a 0x92c126832d09ce 0x33440a827d0502)) (q (w 0x93c15543f1818a 0x224c01584eb09d2 0x16cc22640898112 0x3c02280490ae6) (w 0x9bc06d40458112 0x13ec0658569045a 0x22627883550032 0x113408c81170dc5))) (q (q (w 0x16b42d984c30112 0x2440c0839d09d2 0x14cc02283f1005e 0x46c2e284b9089e) (w 0xe1432a86fb02fa 0x11627883ad0eba 0x104c205863d00c1 0x195437d80450962)) (q (w 0x31c278875d0b8a 0x1d3417381ee808b 0x1d7c08d8045060a 0x25d41004045875a) (w 0x5ec25c82f30576 0xe84022871508a2 0xe543a985c509e2 0x27bc0778714808b)))) (q (q (q (w 0x2262d085c50e9e 0x16fa063c44f1229 0xe543a980450112 0x1d3c1ca87530c6a) (w 0x1764212822a808b 0x36e21e874e8113 0x119c2d181fd086d 0x1343a980db067a)) (q (w 0x1d3c3a8804b0836 0x10342bf89ac82fb 0x14a4264842b089e 0x26b20f7c3670b8e) (w 0x105a009c5c70026 0x22741f480290822 0x7f61a689af071e 0x1b8c30c86d10afd))) (q (q (w 0x14a4264801303fa 0x7bc1b3846d0b8e 0xf144c780608027 0x114c38a80db0ebe) (w 0x7bc3a984c90026 0x1d5c3a6852902fa 0xe9c4f040db808a 0x5f41b380db03df)) (q (w 0x1143ab874d0a52 0x36e1b381ee808b 0xb9c22685b7098d 0x1c5432b85bf0b82) (w 0x9dc06d801308a6 0x14a4236837306ce 0x4e3a785c70992 0x1274535831d09e5))))) (q (q (q (q (w 0x4e009874c81b7 0x1bea0bec0ef0019 0x59c0b487150546 0x2034477833283df) (w 0x1bec35a875302d2 0x1d741fa889d081a 0x157c10c82ea83fb 0x86452986168433)) (q (w 0x16cc1b0808f136e 0x10942d081fd069a 0x4c3ab85c50b5e 0x1c5444086fa8433) (w 0x3ec02b807d00f2 0x7f410c84450716 0x10942d785c5069a 0xcea03cc0130eae))) (q (q (w 0x1e621380790ffe 0x6c401983810be1 0x23a019c34d0b7e 0x110c44680330136) (w 0x1c5407785c500f2 0x45c37182e70e9e 0x1e43fb85c5145a 0x1642019c0790ff2)) (q (w 0x1bec402807987aa 0x174c3ae83850d9e 0x151423984790ebe 0x1d3c2198759095a) (w 0x1d4c38a81670026 0x1140198453089e 0x1bec0d8837e8137 0x26c3ae840101de)))) (q (q (q (w 0x1d4c38a874f069a 0x26e0198453089e 0x39c07682b10dc5 0x3bc40280e30d76) (w 0x7f6219874f0eb2 0x127c0fe83fb0eb9 0x113c3a987150996 0x866022803308a6)) (q (w 0x12b423984791009 0x10cc02287590432 0x1c54227875302ce 0x26c019874f08a6) (w 0xe1435a80b28137 0x15143af80790eba 0x1c54009874f07b2 0xcc229844f0ea6))) (q (q (w 0x3bc2df4013808a 0x114c38a80130136 0x4e3a6874f0066 0x2a0a019c8a30bd1) (w 0x152455b89df04da 0x1d5c26485c309ca 0xcfc01285bf0066 0x1d4c23d8467067a)) (q (w 0x1142f4804d0a26 0x1d3c00987510096 0xce0d882cc8027 0xf6431803d0fe9) (w 0xc141548aa10d8d 0x38c35986e2808b 0x44c0b68453015a 0xdbc01986e280f3))))))))) (q (q (q (q (q (q (q (q (w 0x23c030841d1372 0x124418b85c508a6 0x1d3400983390912 0x125401640338b7e) (w 0x1ae403c87510836 0xf6425180330ebe 0x1d3400984710996 0xf5c3a8409b8e9e)) (q (w 0x26e3a6809b00f2 0x19a427683171025 0xd340d881ad058a 0x86600985bf0e9a) (w 0xd41cb81570cf5 0x38c10c86e303fa 0x4c23884a90996 0x12a41ec874f0ea2))) (q (q (w 0x1c5417381670766 0x1d3c00984710136 0x124c1d8802c8137 0x11ac20d8497092a) (w 0xcc00587510ebe 0x5a438a86fb03de 0x12b4253816102ce 0x4c23884cb0136)) (q (w 0xb63a7849d0e9a 0x17a402585130679 0xce016874f0ea2 0xd742228491011d) (w 0x11422981130ebe 0x11c426587590e2a 0xb43a7874d0026 0x1d3c07780330866)))) (q (q (q (w 0xa943a9402d805a 0x121c0304033805a 0xb43a98013091a 0x113c08b84d280c3) (w 0xb43a980330ea2 0x1fa44dc867f0e9a 0x12342438061011e 0x1d44227801305ce)) (q (w 0x1d3401687530066 0x45e32b874e8137 0x293204dc09b0e2a 0x1fa408786e3069a) (w 0x121c030808f080e 0x113c04d844b091a 0xb43a980330ea2 0x1b8a009c0130e9a))) (q (q (w 0x114c08980ad0526 0x70a016ca3f02f6 0xce22988cd05c6 0x4c20e89e91355) (w 0x494371406188a6 0x1d7c019806106d2 0x171422987550a96 0xa1400985310eba)) (q (w 0x1bec04181468067 0xb43a984530d5e 0x4c3ae87610066 0x2a2a016c079050a) (w 0x11ec18289310732 0xb60b6802c8067 0x18843af854b1261 0x4c3aa80790706))))) (q (q (q (q (w 0x1d74016847108a6 0x1861828222805b 0x23c13a8531015d 0x4c24684870722) (w 0x1e62278a51089e 0x1d5c3af851512ad 0x103435a842b066e 0x113c03c83f50826)) (q (w 0x1e63ae80130eaa 0x2cc13482e903a9 0x2cf419a858b0b12 0x2272047c1670956) (w 0x1d7c04786b510ae 0x1b24256847b08e6 0x59c3ae80130eaa 0x1c543a780790ea6))) (q (q (w 0x2812047c3f5005a 0x1a640c489d50afa 0x12b40778157017e 0x1d543a784c50af6) (w 0x26e38a81670026 0x15ec04d815712d1 0x4c3aa8759098a 0x1c540b3874f0866)) (q (w 0x2ac37d409b87aa 0x1d5c2ba80db07e6 0x4c364808f0136 0xb403c87530eba) (w 0x1c543a7868306c2 0x5bc0e1408f805a 0x18842de86cf0df6 0x1b2408b85d3011e)))) (q (q (q (w 0x1d7403c87530026 0x22ea047c02d0e2a 0x152c2a280f7134a 0x1d7a04dc1671096) (w 0x1e43a9809b011e 0x1d3c00987550eb2 0x1d7401687150866 0xeac2e78600805b)) (q (w 0x1e6247861512de 0xcd2016c02d0e99 0x18d2047c0b70172 0x41a04dc74f005a) (w 0x12c55b85a3092e 0x10c40198343015b 0x11ec2f485210076 0x12c20d809b0ea6))) (q (q (w 0x4c3aa802d0ea2 0xcdc25b40138e9e 0x22016c44f0c2a 0x16f450d4009890a) (w 0xc8446e409b862e 0x34405d87f50cca 0xada003c2a9000e 0x2bcc0728457063e)) (q (w 0x64c3d2805b020a 0x2be17e893c80b7 0x13ea05dc30507d9 0x16343438a070082) (w 0xc144a885ed0ce2 0x1c040c987028083 0x34610d8012817f 0x36e2cf85b50591)))))) (q (q (q (q (q (w 0xb22083c1a90025 0xb2a087c5a10b6e 0x225c2674117856a 0x1f41c48364824b) (w 0x3e007812f0052 0x4bc024810f0891 0x119c0254049822a 0x43e292802080fb)) (q (w 0x4562ce85b10591 0x82097c5270785 0x70457041478a4e 0x1be03780128353) (w 0x9e20eac2170025 0x276c4a541838306 0x1a8437381dd0b32 0x1433886771486))) (q (q (w 0x6460c8818f0552 0x16a20cbc19710c5 0x1fd401e81dd8046 0x11c42ab85da83df) (w 0x152c46785ef0b92 0x1c0c026870083fb 0x8662098378842f 0x86e37b81670e09)) (q (w 0x88e0b181690e41 0xb32115c1370295 0x9b6545822d85f6 0xe0a137c5c50d45) (w 0x88c10d42a388a6 0xa9628a884e8437 0x2320ddc16f0375 0x1d442c408d8a7e)))) (q (q (q (w 0xaae22784be80eb 0xdd2158c5bd0da9 0x171431c42bb88a6 0x7d629d81f48593) (w 0x15e201dc03b0095 0x14e415042cb8a76 0xbae28b834e8543 0x2a179c5c30b49)) (q (w 0x5bc2ed400b82de 0xd3e2908aac8673 0x121b0c04d07c9 0x13142bd4005831e) (w 0xa7e14f801286cb 0x4a0d0c1a10025 0x14bc009436f8a56 0xde6296801286eb))) (q (q (w 0x4a14ec29d0025 0x204009420b8416 0x21604280128103 0x4a043c0870025) (w 0x1dc009407b80f6 0x1ae035801280ef 0x4a039c0730025 0x83c00941a7834e)) (q (w 0x8161028012841f 0x4a0e5c1cb0025 0x73c00941cd839a 0x6960d28012839f) (w 0x4a0d5c1ab0025 0x81c009407f80fe 0x7c60f88012840f 0x4a170c2e10025))))) (q (q (q (q (w 0x84400942138426 0x4e10a80128423 0x14d210ac1db05cd 0x76c17142e783b6) (w 0x68e28b81a283b7 0xb8e2df810709d5 0xdfe2298087071d 0x19421c0c1ab0ff9)) (q (w 0x524130438381aa 0x2012130c4ad07b2 0x21e42a34385934a 0x12a21c5c365138a) (w 0x1dc066426184c2 0x13ca049c093053e 0xb3a1c7c3250aee 0x53c2b281530626))) (q (q (w 0xb3e2a1833082a7 0xe56226837b088d 0x57c2d780190d45 0x5b408985c50c56) (w 0xe8623d89308733 0x4b409581db010d 0x6ac1a68254825b 0x33402180c884ab)) (q (w 0x10cc23184568087 0xe9e011819a8193 0xcd40b081130339 0x292a1d6c7c3052a) (w 0x23cc1e743d78c42 0x26244a943cf8a96 0x1e9c49b85690b2a 0x73c28743e58382)))) (q (q (q (w 0x69c16243f186d6 0x101e213882687e7 0x76606881d903a9 0x1eea205c3b51399) (w 0xb342df879f021e 0xb840dc82d9054e 0x20643dd410f858a 0x6840d782830372)) (q (w 0xc8408783310312 0x43e12e830d04ba 0x24944e7819703cd 0xaa40fc803d065a) (w 0x43c18281978642 0x10cc1f787c50f7e 0x79e09787c2821f 0x97621d83dd0871))) (q (q (w 0x1ec103811704f1 0x120418d411780de 0x1f12103c28b0906 0xa0e21983ef0cda) (w 0x19642cb803d09c1 0x8ec15480230336 0xfbc3e283050f7e 0xf60f382830866)) (q (w 0xd4c27483750f1d 0x1f144388161016a 0x244559819c816b 0x8e433c80b50e0a) (w 0x1a94238824f04c6 0x43c3df82a90046 0xa0c0c483050c2e 0x1f0c4f387bb03ce))))))) (q (q (q (q (q (q (w 0x1f1401e887102c2 0xb1201ec43307de 0x2d608382e10626 0x9dc10881170425) (w 0x159411b860b04e6 0xd2c33485b9016a 0x41c1708389047e 0x16fc21983ef0c2e)) (q (w 0x5aa01ec7bb007a 0xf205ac2ff0c8e 0x1cda01ec7c3025e 0x7d40fd8319116e) (w 0x19d4492858509be 0x23cc18383270656 0xf0a087c54b0a42 0xf63e1803d0a42))) (q (q (w 0xc5208bc06b137d 0x221a097c1d106e2 0x5c375419b8382 0x122c2428011002a) (w 0x113c0a784448023 0xaac1d5802d0c1e 0x200c23782ea802b 0xa7c12d40178a0a)) (q (w 0x139a016c1a5012a 0x53e2dd8561034a 0x1be037807b04f1 0x1eb203dc0210f19) (w 0x1ec3ce403d807a 0x694010878a834b 0xc740be41a587c2 0x1e2c219839903cf)))) (q (q (q (w 0xcc23d80448427 0x69211fc79b008b 0x5cc09441a58426 0x9ce04081130427) (w 0x174c2de86cf0dfe 0x843c6879905c2 0x204109428387c2 0xb8425681250103)) (q (w 0xa2e0d083de8427 0x84c0b0819d077a 0x185c085847b0226 0xf84010878d0506) (w 0x1e3c0d2878b05c2 0x696077871a833b 0x1592109c19d0f16 0x1714222862b0186))) (q (q (w 0xa9c0d382cc8187 0x3ec08c82db04f2 0x126c062428381c6 0x9e402b84e30122) (w 0x9f407d81190246 0x16f42e986130c56 0x5bc07183170b8a 0x18342e482348557)) (q (w 0x30a16dc31d064e 0xc742b28283053e 0x1b3c37f82ab02de 0x1e642e985bd062e) (w 0x1362061c3e102ce 0xf3c155c0ed068e 0x257c1ec8689100a 0x11ec07b85450a8e))))) (q (q (q (q (w 0x212c03480c30f36 0x1e6438d878d02ce 0x1e54109845d0042 0x200a061c3e1033a) (w 0xefc21f882307ba 0x184c2b4858310d2 0x118418e831f0642 0x30e061878a833b)) (q (w 0xfd404880770189 0x9f408c858904f2 0xca4309862b0ad2 0x84e0b085c5063a) (w 0x982061c0c30f1d 0x1b1a130c30508f6 0x8442883350476 0xbae39487da8477))) (q (q (w 0x1cb218ac2610bf1 0x8418a8167008a 0xb641db89de862b 0xc84199828704be) (w 0x12b41ec85230cee 0x254425486b912be 0xada12fc47b0c3e 0x1144532428786b2)) (q (w 0xfa425e431980de 0x185439f896f091e 0xa4c0bd83188637 0x694026878d0633) (w 0x1042a883768657 0xd4e19580c28083 0x90a1acc2e100e1 0x29c12843898136)))) (q (q (q (w 0x86402180cb012e 0x16bc00c8abc814f 0x662e2862b02be 0x32c04a80a5046d) (w 0x17ac46984b10086 0x171403580a70752 0x2c03b81508087 0x29607181190dd6)) (q (w 0x200404940a78032 0x5c40534151890e 0x5340a886ea814f 0xa7c0214399812a) (w 0x29c2b283230732 0x10ba021c17101c6 0xb8441243239646 0x15921d4c78d0733))) (q (q (w 0x1bfc02180a70626 0xd4c1d4871b0caa 0x30c026878d0f32 0x16f41468806814f) (w 0x1644e1428d893a 0x3ec05281230dfe 0xc7419384810032 0x1e540b8804d0f1a)) (q (w 0x6d402186fe80b3 0xa343cd830700b2 0x29c17d83990e36 0x1341a987990f1a) (w 0x1e5c04c40438186 0x16630a873f0756 0x34a021c0430f15 0xa2c19840998022)))))) (q (q (q (q (q (w 0x15a44a940a585c2 0x30e2d78442814f 0x34e22981130259 0xa36021828b82da) (w 0xa8c089835d04a1 0xa64348435388a6 0x1bdc07d870c86bb 0x15a42d3835d056e)) (q (w 0x5f418e831f12a6 0x171421980e901e2 0x1c94393872b0552 0x3bc39383150ba6) (w 0x84218ac0ef1222 0x1594431829f036e 0xc540de4211863a 0x185400a428d851a))) (q (q (w 0xa340bd80d2802b 0x103447140d38086 0x1a9423881710112 0x273c182866d01e2) (w 0x54392872b0e5a 0x5417580ef0552 0x34e021828d01a6 0x61c18f829103ed)) (q (w 0x3ac03482a90782 0xbf40fb428d82ce 0x1a4075828d0606 0xa2c38e81670552) (w 0x1e8c3d280430f52 0xada0fbc0d30f3e 0x11c407d89511542 0x6240638211079a)))) (q (q (q (w 0x21440b880eb01ca 0x1c0404282e50552 0x1e9402c86550f56 0x1ea418c871d089e) (w 0x34c02187a303ee 0xc1400a87aa80b3 0x7dc069804300b2 0x13142348624802b)) (q (w 0x3a4154823b108e 0x120414386c680b3 0x31e006831f01d2 0xcfc21885930c59) (w 0x12941fd86130c66 0x15ac3d7858b06ea 0x169c11782450ad2 0x174c02c8329018e))) (q (q (w 0x340c48243063a 0x1ecc1548851008a 0x3608d80f10042 0x3402cc0ef0e3d) (w 0x24a41bb400d8042 0x71c01f83470a02 0x3c450382b7133e 0x1d6c345884b01d2)) (q (w 0xc0c15489cf0ce2 0xc9c0be403f85fa 0x3401087b3007e 0x843d687b70f62) (w 0xcf4025400d8086 0x1f5201fc7c30f6e 0x146c3de8457067a 0x34289873d007e))))) (q (q (q (q (w 0xfe01e81bc801b 0x20da006c0150019 0x4aa063c337081a 0xbc40bd8255107a) (w 0x1ebc1ba8455010e 0x34e0268059009a 0x16430a82290085 0x10c06980bb0486)) (q (w 0x1eda069c04d0f6e 0x134069817d8a36 0x3600a800d0772 0x22a421184f90875) (w 0x2c40ee86510b4e 0x7ec15488510046 0x8c40d9825081a7 0x158401641b382e6))) (q (q (w 0xe041a68858805b 0xb42b281b30ffa 0x1e9441c80d305f6 0x1c043d080870236) (w 0x1e8c02187a90d9e 0x1eac3d085bb0ba6 0x194404682ac81a7 0x214401181ef0ee2)) (q (w 0xe5c0128344811b 0x1a2c15f81270c8a 0x1e9404682fd0eb6 0x273c1ab84c50996) (w 0x1e7c154822f03f6 0x156c39b41278236 0x20ac36d82bf0c8a 0x131426587a5011a)))) (q (q (q (w 0xaa411781fb139e 0x1e7c3d180d3024e 0x1284550408d8236 0x155449840d38c5e) (w 0x34c41180b108fa 0x1dc418f842104ba 0x8c0f781dd0706 0xaa433689cf03f6)) (q (w 0x1e8c3d2811b011a 0x343cf80150f3a 0xc0c4ec8ad4811b 0x3ac091805b01ca) (w 0x1e743d1810503f6 0x3ac10e405b82ce 0x16c3d5810503f6 0x1e7c046871d02ce))) (q (q (w 0x343ce87a30f4a 0x15ac266405b802a 0x117c14c85890b16 0x5fc1fa840d042e) (w 0x1fd4238831f0972 0x4b43d480fb0d4a 0x19b44e7802302ea 0xbc43d583050552)) (q (w 0x1e8c3d2804308aa 0x23602d8015001a 0x17540b8840d0979 0x10e2093c615091e) (w 0x3cc2c785cb0fba 0x39407f89d30d7a 0x273c0fd80eb063e 0x1eac08282a915e6)))))))) (q (q (q (q (q (q (w 0x10c046871d024e 0x343ce87a30f4a 0x5602d849d002a 0xaa405880d303e5) (w 0x1ea202dc66d0046 0x343d180150a36 0xcc42a18250801b 0xc5c41c802d10ae)) (q (w 0x96200ac5d30b8a 0x32c0ae8409081e 0x254c315827d0232 0xcbc19a831d0502) (w 0x101a046c16f0b8a 0x44c10087f9001e 0xb8422985c50546 0x34e0068043001f))) (q (q (w 0x19d207fc3691461 0x107c4e188471426 0x80c39b83430a9e 0x49e1b28069098a) (w 0xf141f3811904f1 0xb342da85b70932 0xc5c2de8375020e 0x942096c85701c6)) (q (w 0x2140b787c709c6 0xc5c2de870700a2 0x171442b812d00a3 0x5762de85d30d9e) (w 0xe520bfc33f05c5 0xb8c24c82790232 0x16d42db82b503e7 0x235c53b41f786ea)))) (q (q (q (w 0x49c4e18661108e 0x212c100c98306ca 0x113400d88268407 0xa0c2348419083e) (w 0x247418f82af1426 0x17144258983011a 0x13140e285bd0ba6 0x84604280e3062e)) (q (w 0x1f1c10ec56304a1 0x68414f809504b6 0x84c141862b0aca 0x2140b782110427) (w 0xc5c2de85d30b8a 0x1bda108c85701c6 0x844262821b0406 0x1b3c069804302ba))) (q (q (w 0x57600685bd0ba6 0x27540e381570d31 0x14ec29e872709fa 0x1cea0abc0210736) (w 0x19542b5824708e6 0x71e1ae86af02ca 0x18344db88890ac9 0x16bc0f9420382de)) (q (w 0x2140f9c2030b5a 0x1f3c1ba81c70e22 0x71e07183bb0b8a 0x37e32a80df0369) (w 0x16742d885590599 0x2140c482031386 0x260c06f8711024e 0x212c0e384c506ca))))) (q (q (q (q (w 0xeec30b816700d2 0x34021815702ba 0x10fa093c0d30b8a 0x20342c283ff048e) (w 0xc7418f89530ad2 0x19540da829900d2 0x5438241578446 0x1f142e987bb02ae)) (q (w 0x71406f41578e42 0x25c1e940df898a 0xf9c2b2837d0922 0x18ac2268447072a) (w 0xc7c50982830832 0x215c0b7808d123a 0x16f42e985c5062e 0x1efc3e2815d810a))) (q (q (w 0x84a0e3c705098a 0x5842fe831710ae 0x37c3828085038e 0x16f40ab84c5038a) (w 0x1efc3e287210ba6 0x17140068043024e 0x1f1c31040d381a6 0x5bc00581c30286)) (q (w 0x1b3c3848085002a 0x1ef43ea85d30b7a 0x34e006804301a6 0x37e170816d0575) (w 0x17ea093c16913ed 0x11ec4a885df0cb6 0x9b42d6817e8287 0x41c2df81f70406)))) (q (q (q (w 0x86c391808506ea 0x37c2e2814302ce 0x9c0e2806c82af 0x151a036c4c50e82) (w 0x6640b3865d00d2 0x268401383070e4a 0x25342a585ef00da 0x196c4a880df02ae)) (q (w 0x19520abc5df08f6 0x38c0f9417f845a 0x70e04283750b8a 0x1c840fb817f0e0a) (w 0x171408385bf001e 0x5fe2ef861702ae 0x195438280850405 0x233c2e480df0e42))) (q (q (w 0x152c4798a0500da 0x1efc3de817f0f76 0x34c2ef861702ae 0x34e2e2800d0086) (w 0x37e18b81f70599 0x17142de87cd020e 0x150c1eb41578fbe 0x68439b83310a92)) (q (w 0xc5c2de85d30312 0x12040a2801682ff 0x5e1e089d9063e 0x2474509842d0345) (w 0x5743878017028b 0x59c4e283651306 0x1f5c262800f0e56 0x68e0ab80210fa6)))))) (q (q (q (q (q (w 0x59c1b289c50289 0x88414d4145898a 0x51419a83c1002e 0x59c4e283651306) (w 0x1f543ed83bb098a 0x5e01081570346 0x3440b082fb118d 0x21c17082bb058a)) (q (w 0x1cac1ba8107028b 0x9436241578f9a 0x257c1ec880509b2 0x59c2a280f70d72) (w 0x11ec32d802102ae 0x3c39541578bbe 0x39c1c587d2801f 0x55c007816701da))) (q (q (w 0x34c3e1801708f6 0x292a007c00d0086 0x11cc40283e3127e 0x1ab40bf401788e2) (w 0x1ebc069c2e106b6 0x90a073c02106b2 0xd643d780e705a2 0x39e01087ad05c2)) (q (w 0x9dc30985ab0599 0x1594198829d0026 0x174c1ba8107005a 0xb604283170b7a) (w 0xb43d784c50401 0x174c2de86cf0e06 0x843d981671096 0xfdc2a58384805b)))) (q (q (q (w 0x90c2a280f70286 0x1c7c0b3884b005a 0x1ec4006804301ce 0x3c01087ad0f66) (w 0x3e010800f0f6e 0x952016c3090085 0x162a073c20d00fe 0x55e59184df0a9a)) (q (w 0x5fe27385b50599 0xdd407341a38b7e 0x55c2a481a281cf 0xa6410482fb05fe) (w 0xb320d1c0690caa 0x24cc4dc82c9061a 0x8340238251034e 0x113c0b889fb0112))) (q (q (w 0x3c0068043038f 0xb840bd813283e7 0xcc2099c455010e 0x28c04a80cb053a) (w 0x9e2065c0850262 0x4c62fe80cb04aa 0x68a0fbc375010a 0x104c0fb41a382c6)) (q (w 0xdd408381a3042e 0x90c01087b302e2 0x32c42c82788347 0x85c20980850bfa) (w 0xcfc0c4806d0caa 0x152c3148a0511e6 0x90c0b881a30f5e 0x8438f87b30136))))) (q (q (q (w 0x7cc3d881330f6e 0x340218021001e 0x144c0a28042801f 0x34007873d020e) (w 0x4b62e2812c828b 0x11ec0e181650e11 0x1cf409680d70c2e 0x514488851b0f7a)) (q (w 0x4b6007800d0086 0x51600781451221 0x171412f80df01ad 0x16fc08381670f0a) (w 0x4b40a287c30e7a 0x35e007800d0086 0x3c00680e70e79 0xb606b802d0086))) (w 0xf7c0ea81cb03b1 0x115a06bc08705c2 0xeca06fc19302fa 0x39e3de87b108f6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1013427577392660504),(1,17282053283485685419283147776214614035),(2,262469584605138265085242023954),(3,3911169139928427986963),(4,1139534415615606897),(5,10335952948),(6,15435472936),(7,126450817212456),(8,1139534415615680718),(9,8560081975006121230376),(10,76473007667795484809265192),(11,23112715587120240550298159071322809358229323776076),(12,8486470657790193172630),(14,17593863946245),(16,6980034645),(22,126458266296360),(23,13423386765),(24,9335065932723589333078),(25,563005485268770869),(28,5838544903),(29,61578758774869),(30,123159664861280),(31,1008923970718310453),(32,11419241682132122386772746965506830342026527359020),(33,15436677160),(34,309517049934620562998318923800),(35,8302016736099055493280),(36,609131789255613014816194617396),(37,8322211925),(38,15100207189),(39,574474001738252496559116836999),(40,626466576693806147603452461072),(41,9076870068535266394247),(42,8560226109437932273733),(44,963853888913055797),(45,2535563673971511854187064672452632),(46,4706053878899986966134732150915176),(48,563011532582723637),(49,8412152194057900466201),(51,69823804979442337566736519),(52,7583686688),(53,79723788034088),(54,170159960956102634317206866157255394656293),(55,84122438541352),(56,8449572657244570042420),(57,110510113611816),(58,882795697186939013),(59,79723788017704),(60,139104060448983),(61,117661166796885),(62,53332153114692),(63,110510113595432),(64,828746454143213608),(66,110510650499112),(67,110511187370024),(68,15101288663),(69,1139531663682142368),(70,619039540810323233571036692512),(71,44534247596041),(73,7674624745369370665000),(76,77380587615857228067299534),(77,16980385844),(78,990904630581239968),(79,68726724976693),(80,68725181653069),(82,95667779698728),(83,137453383434351),(86,29319771931447925521317892),(87,262461726402802794112951140356),(88,262473514684102779394083561496),(89,508963938873499696),(90,2535563672761257684329552112975888),(93,4612194982366664106037),(94,1324114371378741267),(95,139102583390224),(96,2292174757820739162945698367127596),(97,1130538760897487046),(99,9445872500154570449049),(100,1139494275454263349),(101,62871558931734012356886568),(103,8818579578717122928664),(104,8560118009300698333224),(105,9334741608671648055336),(107,70126183945236093849731112),(109,124807187726388),(111,1139537163924086869),(112,14363025563),(113,14429610036),(115,69521499733025246004551705),(121,563017027187785773),(123,563003286044188704),(127,1108003719927636103),(128,1842018978986401800),(129,15089828494601804316697),(131,125905154768936),(132,3911164655021572136998),(133,138548733771828),(134,14765203603),(135,309519165886913837020605693985),(136,1108011966868734112),(138,138001327259700),(139,6493974569610130808872),(142,8301940144665598804103),(143,68725584339004),(146,109960827248721),(147,62128917282833),(151,9261305974725362942087),(152,41875387953292306735644178077352099880),(153,1013420427345035304),(154,47834259169287),(156,56629546786838),(158,3910988990995329368068),(159,9224358429639392583732),(160,563012079385419817),(161,4612194980167372415008),(163,62128246136873),(164,68725852823612),(167,9335097462319832473640),(168,68010231593414176896229416),(169,105013494980660),(170,8389091360),(171,20771479613851612010047423596588285996),(172,139103523487844),(174,189338087576936192101700823567098131304987742550949920),(178,508960090381033489),(190,117654791446614),(191,73753182904656190814584884),(192,16913375373),(193,8523364146484884848772),(194,130307228803165),(195,53330340872217),(200,93546427826572506203079498659104715490163182245584933),(201,16979255381),(203,477429393284046895),(204,10773132750418941878276),(205,495453140528119849),(206,340323243197107446968523634488457573302335),(207,10773348927599370608644),(208,95118829191208),(210,109961364021301),(211,90718635196456),(212,495453140527947798),(213,125905155432488),(214,101166680678452),(215,125905692565556),(216,125905155432500),(217,918838787857105041),(218,62126567923729),(221,112713431916679),(222,1008889885857849397),(225,633894821798319712115406307368),(226,508963939410526255),(227,1013428127147655208),(228,10847144907794660253705),(230,127005338427432),(231,127004801294376),(233,626473226744788021868365619284),(235,1013428677844074649),(237,12415574057),(238,378322711275036678),(239,65287897906371796020797449),(240,8449455563652983562292),(241,15973769406),(243,105009132511285),(246,982955826990360416841556443142),(247,378336457116655640),(248,128104313167912),(250,4095636594410358423596),(252,34088887427113),(253,57181517570055),(254,571976660532749065628760375348),(255,83570400600117),(258,128105521127464),(259,1819512526862622758),(260,68722496839697),(261,128105521225768),(262,1013428127148310580),(263,128105520898088),(266,12416385065),(267,123709420601360),(268,123709689569425),(269,123155504037921),(270,1139541012484047021),(271,20771337609743962300750492118846324740),(274,8322416727),(275,1040449724912705686),(277,120958896832659),(279,55528894382125),(281,279806489250070894928988831792),(282,563017030140862524),(283,12483674284),(286,140753998930110),(287,5111662428176048374438940511633432),(289,16913186940),(292,139100570148916),(295,1135037412990517301),(296,14631420108),(297,1139544861647315164),(298,76170886956406663952769064),(302,47834259382294),(304,563003285439946784),(305,32040223852353383504846852),(307,139102986289297),(309,37782843027593490308734998),(311,118211594469529),(313,968375085223256104),(314,1040450275608486089),(316,9798992004),(317,76473634987712128990503090),(322,127008023060633),(325,118210990121013),(327,1842023930479697924),(329,123709487784083),(331,32039670427518122286481414),(334,97318524297256),(335,97318390079528),(336,309519165997400627436425879556),(338,508963389520404559),(341,97927603525213386760093721),(344,139100570402868),(345,12550823988),(346,12013690932),(348,75566940623001156773437493),(349,968384433152589977),(350,68723436593188),(353,101716839407668),(354,103366442385460),(355,9002857885867223318580),(357,4095636594410694066220),(358,1098981675118133300),(359,1126035160665784372),(362,74357498236005660521848857),(365,77380328816423817720619041),(368,101715093651496),(370,12416385077),(371,128108407095337),(374,1139536611752910900),(375,7969898751338826875026),(377,75566387090065758589608086),(378,9003051565391755378821),(379,13429788191944442740780),(380,37480611392548597437677605),(390,12685000756),(391,139100905914420),(392,16980091054),(393,12684992564),(395,16980090932),(396,123709487783976),(397,1139537164663185568),(401,20771479613851007510280171775678873644),(405,1013419873025826856),(408,11678351412),(411,139103322202328),(412,120957957185588),(413,116008275722372),(414,8560320643241886785589),(421,138001058660404),(423,563012082607030308),(424,112163609419908),(425,118211191840921),(427,4169432591650964299855),(429,139100570288180),(430,508967238012510225),(432,126454038454357),(433,127007486189713),(434,463926289104052231),(439,128108608659496),(441,1040457422434017446),(442,128108474212392),(444,128108608430120),(447,70125630542932577147363368),(449,378348000042336260),(450,309517654729621308735352324172),(451,563003284902903825),(452,123709420437556),(455,15503982767),(456,15101305038),(460,1013428123926429736),(462,76171329691790631067287748),(463,1837526928123871308),(464,563009333559468085),(465,1013429777288773836),(466,53330475032593),(467,1315106069726691365),(469,139103322169534),(470,633893007892887774932232536105),(471,224307217989731),(476,126458938441830),(477,138546787024920),(482,9335097462319832735945),(488,123315045795675641727344672),(493,20771479608899247279338151487734120489),(498,9224340367956177895465),(501,7637744768020833730696),(502,4612194982366664106044),(503,139103255052384),(504,8781695141206379520040),(505,846777893941313576),(514,30226281779169766500515844),(517,32040076422542923294974030),(518,123709689569481),(528,53332421566486),(532,1013429776952729684),(533,1040455223679312073),(543,37480722248663321169739820),(544,127008090284164),(546,118761685827734),(555,139103657705574),(557,9003042535650968838196),(562,309517049934625063849637019680),(576,222108462866476),(588,8560320698774203703348),(599,9298172444023595302965),(602,77379960331966627763953717),(605,1842040974185308206),(618,4612194982366663901220),(619,139103053660244),(620,68725584339012),(621,123315045795675641995862097),(623,508966138500735024),(625,1139544859902181536),(628,1062977070777794724),(631,34088216289321),(633,130857387688126),(635,3154378774),(639,9076766415366501589030),(641,17181425775),(643,477438192128532521),(644,262474118076930293647676858374),(647,1071984270166769830),(652,32039855012066195602448388),(654,62129319518244),(667,1152978686124277801),(672,218258896773124),(673,137455463948463),(674,563003285440167961),(675,1783494178089844768),(683,16779108527),(686,563012079989465129),(690,1564844),(691,138554371571884),(695,1013422079700615318),(696,1648378493358686254),(704,9335178527112722612397),(715,213862125658156),(732,9076897086833086128180),(734,16980549684),(735,16443547700),(744,139103724904655),(747,626473226486808366750536974510),(752,5132068673493598762667367226679320),(753,7315234848),(754,876585),(762,968384431072133265),(764,1134990677303271477),(766,87970796412980),(767,1153060608063275196),(770,4021840605965778468868),(772,4949492321115697447272464794386473),(776,70125999554385140944257157),(781,47834259308569),(782,309519165886873290878721638404),(783,8389484636),(784,16980353230),(785,1751958533056086060),(786,222652312633348),(787,9076897086833690296498),(789,9224480048819698139286),(791,68723033874464),(792,3318025),(795,972861642219069573),(799,262472305868936625201118117904),(800,139103321595988),(801,3318037),(804,1153060607592603709),(805,6788964831207722025012),(806,12550668438),(810,62126433706001),(813,16912310364),(814,3252517),(815,101165338640393),(817,3350821),(819,3252519),(821,3350823),(822,8389042212),(823,1751958535203831884),(824,1783483730447679532),(825,134698496589876),(827,1842030525603495980),(832,2990397),(834,140753998561452),(836,3252549),(841,135802304004148),(842,6308945939),(843,3318087),(845,9335097462319832473652),(846,1824016129241759820),(847,1783483732595425356),(850,170159960956072910758540519196124294455300),(852,97318457409577),(853,58830852235332),(855,508966138500882449),(856,7181500496),(860,563003285440143392),(863,9224227824150016016556),(864,56628070391816),(865,3318111),(870,738670062609670213),(871,76473782561602588541460497),(873,125359358812256),(875,3285357),(876,1098981675520647220),(878,1652879343401680972),(905,1013420428889301125),(919,1837528577726980174),(921,47832111587335),(923,59380540940324),(924,68726255427661),(925,37480722248671019093557292),(926,15436906601),(928,563012082607079492),(929,1130538760830238870),(931,1135044560554819774),(952,3468379745206075965444),(956,55529364168745),(958,15302459497),(960,138553766936681),(961,15301681236),(964,563012082606710825),(995,7637857358011517993096),(1000,192420978090061),(1004,140754468790447),(1008,56628405936150),(1009,563009333223923780),(1011,463918593932075033),(1015,968387732090126486),(1019,118761685926038),(1020,118761685926041),(1021,103364831633548),(1022,84122774044756),(1023,118761685852295),(1026,3911137635074820390988),(1028,9335097462319832735908),(1029,119307280056404),(1030,508967237945262128),(1031,119307280056406),(1035,981897982156251301),(1039,42041906573270440252408935167459459104),(1040,9003056068993060733037),(1041,32039854985043497118449708),(1043,968384434159108228),(1044,10773348927599370608649),(1045,1842030525804879918),(1046,8560262140434176327816),(1048,125354526973976),(1052,1139536613565079697),(1054,84122774044758),(1055,127007486173270),(1057,562979093835259945),(1058,9224322400842373619866),(1059,1819516378978680864),(1061,508960089911697440),(1065,32040223973969267557703684),(1067,16980336855),(1071,936832844864536709),(1072,76473634987712128386293907),(1073,4161183782),(1074,124809201172684),(1079,16845750444),(1080,68723033899040),(1081,68727664943149),(1082,508960090515251217),(1084,218254266122244),(1086,125357748363373),(1087,120409275236502),(1094,14765744338),(1096,508962286787174438),(1098,8707709976289488437393),(1100,990895282853126277),(1107,12819161110),(1108,3557081110),(1110,7674638263316085088398),(1112,120960977436832),(1113,563017031214735452),(1114,563012082606710829),(1119,5922721126019523290836145675747332),(1124,3837138962656239214599),(1125,3911142141423495249991),(1127,563017031214735420),(1131,468429893160902701),(1138,15301681193),(1144,9664077865),(1145,8389492795),(1150,468400752277250055),(1151,140754468913342),(1152,1076422440597127216),(1154,37480611392548597437677612),(1155,855771900198133895),(1156,218254736023556),(1157,15053052129185513554001),(1158,4169459613798752854093),(1159,563007134804648013),(1160,126454038601752),(1163,62126433837088),(1169,1013428127752855750),(1170,5838979091),(1171,4160954387),(1172,53332421550148),(1173,140754468659390),(1175,22542136057863),(1178,9445840982105078423750),(1181,3837138962656239099909),(1182,32038674240281149647765508),(1185,119989798567733490413281305),(1190,37783101295547713162223652),(1192,8389361723),(1193,137454927143102),(1194,57177826205701),(1195,4612194982366664065072),(1199,68725651120160),(1205,378330957209452548),(1207,139104194666711),(1211,139104731644129),(1212,7305658333200229924999),(1213,47833453633555),(1216,1040455223410835657),(1219,68727060545581),(1223,1044962122311327951),(1226,508966138500743209),(1232,37783101295547713162223684),(1234,68726725288027),(1235,4094124070),(1245,7969916788280344584325),(1249,222656809082886),(1250,468430992873742368),(1251,1643868844672458756),(1255,6912622639),(1263,68726725247027),(1264,120410953269398),(1265,609123927916993239555825434662),(1272,563012083211083817),(1276,9076870067985174806567),(1277,1013428677173125280),(1282,508966138433806372),(1283,218258762801158),(1287,1044962122311262409),(1290,8781695141208057897161),(1296,972888030699503761),(1302,1108004270019068039),(1303,130307430326444),(1304,1108003719927611527),(1313,5838782483),(1316,120960977617050),(1317,1139544861982818492),(1324,508967238012370985),(1325,68723033915428),(1329,10133848102),(1333,62128917037073),(1343,32040334474271030471868420),(1355,120411020517574),(1356,67707741933633084106915985),(1358,30829305680793252013326340),(1365,1044962120431952038),(1368,1126035162276544687),(1371,47832245657604),(1373,62126568210473),(1374,118211594469526),(1382,37782842978067640652111918),(1385,885524789128048197636),(1397,972895727750684807),(1399,234200376306352132),(1401,47832916992025),(1403,32040297760945562395926534),(1406,56629010014249),(1425,68726725238869),(1438,53330475089945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2060716 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c28d83610f6d 0x41c28980d71222 0x10c06f82430e7a 0x37e016800f001a) (w 0xec03e80250159 0x1340be83b881cf 0x3e007802d01be 0x174c36780150e01)) (q (w 0x179c32a40158b7e 0x70c38086af02ca 0x1c7400a87ab0c2e 0x10c1ba810701ae) (w 0x1e8c3d4851b001a 0x9e200ac00f0f3e 0xb841f986d90092 0xb618b85bd08a6))) (q (q (w 0x1b3c0b3815d0e01 0x174c2de802d0e3a 0x1e9400680430bbe 0x146c26281c50b8a) (w 0xb600787a30f52 0x12617081790575 0x59c46785c90119 0x214024871d00da)) (q (w 0x1abc50288f30e02 0x1e8401687ab0a96 0x1e940068043002a 0x1e7c3d187a90a36) (w 0x3402181c7001e 0xdd408380d6802b 0x11f400d8518805b 0x192c3a087fd08ea)))) (q (q (q (w 0x34c0b687ab0252 0xb843cf87a90f4a 0xb43d08357098a 0x1e740068043010e) (w 0x1e7c3d187a90a36 0x4a016c015001e 0x6dc1aa84f900ba 0x25ac02b8a4312f6)) (q (w 0x4140fd801d0246 0x12608383750a36 0x25ac21180030d29 0xe1b28105003a) (w 0x59c1ab80490f42 0x1e7c01684590e3a 0x543ce800d0086 0x3c3d187a90a36))) (q (q (w 0xbec2a4817e805b 0x4c14083350b0a 0x290c4bd81b709f2 0x74091896b00ae) (w 0x7ec08285bf020e 0x190409840498a36 0x58c3808413010a 0xdd4099871d02c2)) (q (w 0x1c743d483750092 0x69c36640498266 0x17f43d582790e82 0x104c04286410196) (w 0xc0b081630e02 0x1c7428d82a5098a 0xb402487a10266 0x543ce800d0086))))) (q (q (q (q (w 0xe00787a30f52 0x1c8c1f682bf1299 0x3bc392400d8e5a 0x5604280d0801f) (w 0x17cc086806f0251 0x12b2016c16d0226 0x5e42584ab002e 0x10cc00b81690dfd)) (q (w 0xc44021c1250f2a 0x155c01680810f32 0x1e3c30b85d30226 0x96c1e384148093) (w 0x17604a80cd07d6 0x12ac059831f0595 0x5a414c8a6b06ba 0x17409287990dfe))) (q (q (w 0xc4432682370472 0x13c42ab811302da 0x16cc137406d8ba6 0x83c036878e80df) (w 0x144c30b8049040a 0x10cc0f3892a8093 0x1e54219823e80db 0x1b43e2408180da)) (q (w 0x2043dd87c30176 0x1261b785130092 0x1934021829f046d 0x44c0b6802d0622) (w 0x1e6438d838f0c2e 0x1c6c024820b0102 0x942016c78f0a26 0x215c021c621013a)))) (q (q (q (w 0x5b432682370622 0x1261c7871b0226 0x10cc4c7883f00dd 0x1143cd804900db) (w 0xc219871b0f2a 0x3bc3c78003005a 0x126025878c805b 0xb4001836f067a)) (q (w 0xf601e872080df 0xf4037877d00f5 0x172016c0ef005a 0xcac016405d853e) (w 0x27841538a62805b 0xf142dd825104f6 0xdfc1a6818280df 0xdcc0e7836706f2))) (q (q (w 0xcf4037872c80f7 0x6ac17a406f8e42 0x8dc212886104f2 0xf142dd814f04a2) (w 0x7340e784c906f2 0x3bc037408186e6 0xdcc50781b700f6 0xd9c1bc85c30992)) (q (w 0x9d4416825080df 0xde40438453152e 0x181c2eb407b86ce 0x167c2da85ff0c06) (w 0x174c2e1850d0a1e 0x175c301408d8622 0x3ec17985a10b6e 0x6dc43188a9063a)))))) (q (q (q (q (q (w 0x174c3108251011a 0x1782046c8570622 0x2344c783630b3e 0x20c400685d3071e) (w 0xd9c1bc87210e56 0xb4077806f00f6 0xc4435f400d8006 0x22341c785650b6e)) (q (w 0x53c1e2862104a2 0xcf450782430ba6 0xfc00183790992 0x1c0a037c00d005a) (w 0x15a42bb835d04ce 0x170c507850b0c42 0x22a068c7b706f2 0x25c066829d053e))) (q (q (w 0x18844468865081e 0x16cc367870306c6 0x174c3db80870b3e 0x27404540d382da) (w 0xc7407d887f04a2 0x73443188a90622 0x283c0688621036e 0x114121816d01a6)) (q (w 0xc1bc80210f66 0x3a40788604808b 0x106c03e83a1026a 0x1eda045c7af0096) (w 0x22c2908033044a 0x84022871e8067 0xfc037803301de 0xcea006c00d005a)))) (q (q (q (w 0x11143088427009e 0x113c21583671302 0xcdc1e283a28067 0xd2452483a2807f) (w 0x9e427480dd01b2 0x5ec12a824f0256 0x21c16081890722 0xfc12183050552)) (q (w 0xcc22a84c9141e 0xc0168379001a 0x170c286836b007f 0xb400183790992) (w 0x1140e7803e808b 0x1034260403f8006 0x1744004833702f6 0x148405d82430c2a))) (q (q (w 0x1edc22a803f0f5e 0xc01683790066 0xcc02c800d009a 0x134001802d06f2) (w 0xde4019400d801a 0x7c40338278805b 0xfcc06d82b30342 0xc5c158824906b6)) (q (w 0x15dc029403f85c2 0xacc0d08279046e 0x9241ad83f301b6 0xb842e183170562) (w 0x13245078080808b 0xce2027c3790b86 0x285450785770c42 0xcfc3f1405386f2))))) (q (q (q (q (w 0x16627384eb0a92 0x19e26481070b7e 0xc006803f0215 0xc0068044807f) (w 0xfe006810b007e 0xcc2037c6dd0ae1 0xe3c0d3807700ba 0x1bfc18b816f0882)) (q (w 0x1762de85d30d9e 0x1e6c3c787990a26 0x16e41c7823680ef 0x263c4048251084a) (w 0x170c2648107029e 0x1743cc40818b7a 0x1dc040878f0efa 0xc006803f08ba))) (q (q (w 0x215c028405d8f36 0x103c42b825080a3 0x62416640778812 0x1dc1c6833f09ba) (w 0x21402985b50986 0x1742de836706f2 0x14e00683170006 0x1ce039807f04f1)) (q (w 0x40442381c9134d 0x242c34e88230cd6 0x1cc1c6833f1252 0x38c1c783310472) (w 0x212c00b83f507ee 0x14c37b821b00d2 0xde421984f1062e 0x174c367805106ce)))) (q (q (q (w 0x174001804f0b7a 0xe3203bc00d007e 0x1c2c1fa833f010a 0x14403b86b10d56) (w 0x174c1b383790d9e 0x174027800d0b7a 0x158c19840778006 0xe3c52583d504a2)) (q (w 0x11c4239880510ae 0x59443a884b05f6 0x1f2402881670caa 0x10cc03b85211062) (w 0x174027800d0b7a 0xcca028c03f0006 0x1a7408084810172 0x1de0b383f9073e))) (q (q (w 0x201452583d50439 0x12ac238847300ff 0xd041c683f5095a 0x11e403f4081867e) (w 0x1fe25684ab08e2 0x5bc04a829f0199 0x1c3c1fe80768117 0x24a403f83f50116)) (q (w 0x1cc19882390102 0xc5c0718857071e 0x1f5c3e6872b02ce 0xde401f843300a2) (w 0x13c00685bd06ce 0x2412028c00300ba 0x19540da8069063e 0xcc4382821b0472))))))) (q (q (q (q (q (q (w 0x1eec3e1800d00a6 0x17402786d3071e 0x1443df803f0e42 0x73c13c403f8006) (w 0x1461b985bf05ea 0x160c38885491129 0x2cc1f182810532 0x12b42558473100a)) (q (w 0x1c42029c84b0fb6 0x14c1fa84010116 0x1cc0d080510f02 0xe3c071830d0d0a) (w 0xeec3e287df02ce 0x170c02e803f0c2e 0xfe219800d0006 0x1c1a029c36f00cd))) (q (q (w 0x49c170864b04e6 0x21f41c2405d88f6 0x151407b86b907ee 0x10cc02e871b02ce) (w 0x1e642ef847b0cb6 0x188c14484de80bb 0x235c0cc86590cde 0x13440138b230bde)) (q (w 0x243c4a689a10a96 0x196c4a887231062 0xaaa013c5df08f6 0x19dc411868909b6) (w 0x1ae44af83f70a8e 0x9c0b3854500d2 0x177c23d865b12a2 0x1cc02a84d8804f)))) (q (q (q (w 0xfd41ec80e3100a 0x1ce40b3854501ee 0x1ec01387cd0e56 0x14c02e837906ce) (w 0x10cc00680030cb6 0x15601f847b0bbe 0x38c028405d8f1e 0x1de2e1893480cf)) (q (w 0xfd414c808b0e09 0x1dc2b485830b0a 0x1b4c2a580e300e6 0x1a140d080670f76) (w 0x1741bc8367071e 0x177c30b80550f86 0x3400185c3007e 0x1161bc8044807f))) (q (q (w 0x53c2b28ab10661 0xde42e985c30992 0x18845178a4a80ab 0x2141b1808b0726) (w 0x1b3c00b870307ea 0xc5c02a87af0a42 0x11422c871f02ce 0x174c2de804906f2)) (q (w 0x12c12187b70f66 0x5e01f800d0006 0x9455b84210159 0x192a022c7af00fa) (w 0x39c3db404988f6 0x9c170804880ab 0x11ec029804500aa 0xfc0068003002e))))) (q (q (q (q (w 0x186c46582d4802f 0x1324029847708fe 0x8420d85130da6 0x1eb41f7803d0f8a) (w 0xc2e180170f7e 0x26200bc03f001a 0x170c30a85bd0ba2 0x1ac08c8978804f)) (q (w 0xcc201ec371039e 0x6b41a5803f8aae 0x9c016879a808b 0x126001800d002e) (w 0xb7418e80fb05e5 0x16c42db81b705b2 0xac1668013054e 0x159c126825706a2))) (q (q (w 0x16fc27384eb0796 0xc264836f020e 0x16c410282cc8027 0x155c0f1850b0b3a) (w 0xcc42b28577039a 0x1a40ab402b8b86 0x23cc14c820902c6 0x7f417d802a80ab)) (q (w 0x9e40d380450126 0x15437f8219007a 0x21f40b8808901c6 0xe643cc871b0f22) (w 0x4c016877d0f2a 0xc01680270092 0x94a009c017001a 0xc2de85d10062)))) (q (q (q (w 0xae00b804d001a 0xf2c2b3818500a5 0x41c2df84e709d6 0x3400184c906de) (w 0xc600b802b0486 0x9e4198829d0e25 0x104c04280cb0116 0x1540b882170bfa)) (q (w 0x343c681330002 0x1ebc2a585210f66 0xac12187b70062 0x600b804d0026) (w 0x1eac001804f0f15 0x43c5400d8002 0xd8c2cf81d28027 0xd9c1c7808d141e))) (q (q (w 0x1e7c001801306f2 0x1e0c3d585d30f52 0x18ea006c001001a 0x8c07a81ef0b2e) (w 0xa0400a8700802f 0x1c7417281870caa 0x6243c5837900f6 0xc00683050cda)) (q (w 0x3600087a90f3e 0x2cc18f85e30595 0x29ac357835d0956 0x560b482990802) (w 0xd8c26b838f04cd 0xc00080130057 0x7d439785868063 0xc7c181882b092e)))))) (q (q (q (q (q (w 0x1a419a84ab095a 0x5a414c840114d6 0xc27880310e02 0x343ce87a90f4a) (w 0xe9a018c0010f3e 0x19dc47982bd0a96 0xf4431782890cc6 0xf61828167030e)) (q (w 0x16c0ca8007002d 0xc4121803d0cda 0xc278800d0f3a 0x43d4879f0f4a) (w 0x199c05e8878800f 0x1e2c40580c6801b 0x1c00bc615093a 0x87434240318002))) (q (q (w 0x1e7403c88570fb2 0x18542e880310192 0x1c00185c309e2 0xc6400340318002) (w 0x163c09a8508807b 0x22d44678109013e 0x12ba022c3050a96 0x2c42748239005e)) (q (w 0x1e840c487a5049e 0x1ea401186a508e2 0x1e743d28305032e 0xbe15487ab14b6) (w 0x21c09582550ff9 0x1e841b7802f08aa 0xc140cb8175008a 0x1eac3d487a509e2)))) (q (q (q (w 0xc01e879d0236 0xbe0008031000e 0xc016c02d0f15 0x98a003c001000e) (w 0x3cc1548a5b008a 0x99454e81350b1e 0x41407580e51152 0x1c74003879d15e6)) (q (w 0xaa401887ab005e 0x1ea43d2800309e2 0xe3c05240078002 0x1c02017c0070006) (w 0x13c3c186cf0056 0xc2e985bd0f16 0x43cf87a9000e 0x23cc06085828057))) (q (q (w 0x15a42a5890d134a 0x14403b87a10f06 0x684009837906ce 0xe3c07183310472) (w 0xac30b87ab00d2 0xc017871d02ce 0x1e7c3d480070f4a 0x15dc1f8402b8002)) (q (w 0x2264115827904ce 0xc5c0b7836309ae 0x16f42e986cf0e02 0xc1bc8001000e) (w 0x17dc09f8236805f 0x9442b2823d0aae 0xf1450784e70d36 0xbc3c184c9020e))))) (q (q (q (q (w 0x174c2e1878b06f2 0x1e7c00180070b7a 0x9fa017c0010f52 0x73419280a9053a) (w 0x12ec1e840318aee 0x4140b3846509ee 0x8e4045871d07ea 0x2140188331014a)) (q (w 0x400387a50006 0x125c24a8acc807b 0xe1c03484ab066a 0x1c040b482990802) (w 0x1ea43d2878b007a 0x1eac015879d0f3e 0xb4015c001005e 0x94a016c0010006))) (q (q (w 0xc2de85d10012 0x401587a9000e 0x5340a882788013 0xc3414f8095022e) (w 0xc40bb85fd0662 0xe4006402f8e02 0x554091801d0ce2 0x4140b1820900d2)) (q (w 0x4c099871d005e 0xc27880090f56 0xac3d480070f4a 0x6000802d0f3a) (w 0x3ec315816d0349 0x174c57e87e1063a 0xa5a001c5c50f26 0x1b0418f818b006e)))) (q (q (q (w 0x273c57e87e10a3a 0x1c92003c2950552 0x3bc00180070516 0x192001c0010bca) (w 0x16ec24086cf0c62 0x5640c5818f006e 0x2bf43f0851d0d82 0x3bc00184570a0e)) (q (w 0x174c2f282950a4e 0x5b40ff40038002 0x171418e80fb0c56 0x1f4c3db8afd0fc2) (w 0x64c2e980010006 0x18ac0b687208007 0x62c0c786711212 0x171418e831f01f6))) (q (q (w 0x273c57e87e10a3a 0xc3de87c307de 0x42f282a90ba6 0xd543a1860c8007) (w 0x1f8429b831d01f6 0x245a003c5c515fa 0x1f54182855d05b6 0xc30b85c5000e)) (q (w 0x102004c0010a4e 0x47c1d089cf12a2 0x1ec423d83051086 0x149c0a380090486) (w 0xc00085e50552 0x2403087de8013 0x197c0de40038006 0x1f8414a80fb0d82)))))))) (q (q (q (q (q (q (q (w 0x76c00187bd0f86 0xd541f240038002 0x171422384450b5e 0x113c25980188013) (w 0x1c18e80fb0012 0x147c0018afd0fc2 0x3ec004400d8002 0x11440ed81d68027)) (q (w 0x4006800f0033 0x152425a400d8006 0x15a418e85851576 0x185414a897711fe) (w 0x7c0c58a7e801f 0x1f84360851d006e 0x1ecc14a82a90382 0x13400683b90f6e))) (q (q (w 0x218a001c0010006 0x9bc18e85b313f2 0x10c2ba836d0fde 0x5b4188864d046e) (w 0xc2e1838f10ae 0xa2c3cd400d8226 0x89c3c7400d801a 0xb6c145878e8057)) (q (w 0x177c2ae88710c2e 0xa5400185c3001a 0x3a4057400d8002 0x1de40788891045e) (w 0x173411a402d8552 0x44c015402f8602 0x14a41b1808c8057 0x1b3c37b871b06ce)))) (q (q (q (w 0xb439185570b76 0x149c00185e501de 0x17e42e9800d0002 0x185c16d4031801a) (w 0x24f443185df04c2 0xbc421861f01d2 0xc2e1803108f6 0xbe00080f10552)) (q (w 0x6f2018c83904a1 0x1e62006c00d005e 0x340ff800d0516 0x660008019001b) (w 0xa5455d86490b09 0x442b4831d005f 0x18542e8896f0756 0x4293800d0006))) (q (q (w 0x22a2006c0190bf2 0x24f431280119192 0x3c4074831f0902 0x210c14a855d0bca) (w 0x429382a9001a 0x3400c81fe801b 0x132429483c4801b 0x159442282368033)) (q (w 0x18841288581111a 0xc443c683630032 0x16ec36780bf071e 0x174c3d680010a4e) (w 0x1ebc26485bb0572 0xc2e185d3005a 0x40a3800d0f66 0xcf4294878c8033))))) (q (q (q (q (w 0x6412187890f5e 0x51c00687ad0006 0x170c00740198002 0x3e00081470a4e) (w 0x24f43388011140d 0x5040fc831f0642 0x90c18280e901e2 0x1ecc2938003001e)) (q (w 0x340a38019052a 0xcf447240038002 0x8402587c30a26 0x3400187b7009a) (w 0x15b448240038002 0xc74315400d934e 0x3e48b8abb02c2 0xc7431581730dfd))) (q (q (w 0x340cd40118ba6 0x159411c87930382 0x4419981610c56 0xa542e28113001e) (w 0x429386cf0bca 0xc08585d30b7a 0xcec31b8708801b 0x1fe43ff8009084e)) (q (w 0x1b3c00684530226 0x149c08585bd0ba6 0x22006c0010006 0x343de8113101e) (w 0x3600085270866 0x9bc17385b705d9 0xcc4128836d00da 0x16f40b6885709c6)))) (q (q (q (w 0xe3c1878113044e 0x4001810b001a 0x6a418e80a6801b 0xc2a007c1c105be) (w 0x161412382f70d02 0xc7417489530ad2 0xa5448b884b0666 0xb140c4851c8023)) (q (w 0x85439283170033 0x18c067402d82ce 0x4418e84cb12a6 0x34219802d0666) (w 0xc0008527052a 0x1b5c17b40118ba6 0xc5c10a8018805b 0x1ef40018001001a))) (q (q (w 0x271c49440118022 0xfdc123873b05ee 0xc74281880d0b0a 0x2cf407684cb1096) (w 0x185c0318167030e 0x443e2872d0faa 0x149c2198003052a 0x28c2008c00d0002)) (q (w 0x1b0200cc279104e 0x188430140378242 0x15a42ba85850a92 0xccc17d831d09e6) (w 0x149c14a8011122e 0x174c00185bd0002 0x6ec1b18250807b 0x110413c845d0083)))))) (q (q (q (q (q (w 0x38c42b8331035a 0xf410d8215071e 0x4400680030002 0x1d1c11c886e807b) (w 0xc74174838f120a 0x59c59e818700d2 0x1f140018011052a 0x3401e872d0fb6)) (q (w 0x22cc0a1400d8002 0xccc18e860d0b92 0x4623d82950b8a 0x7c01ec2a102ad) (w 0x66c28e86c10ada 0x10e2938987052a 0x177c00086170021 0x23f45774011801a))) (q (q (w 0xa5416d89550c3a 0x11ec293861f0b8a 0x342ef81670c2e 0x4600180110002) (w 0x1a418382ff0079 0xf614a8527122e 0x10e55d82ff0085 0xa8411c832313c5)) (q (w 0xc9c18f8321075a 0x7c01e8043063a 0xa540e0851d0d82 0x1efc2ef85c50c2e) (w 0xf428e40458a4e 0x6422e8a2c8093 0x3b4024401984f2 0x1ef402287210f7e)))) (q (q (q (w 0x4400680010006 0xde14a8036809f 0x1ef40228721009e 0x4400680010006) (w 0xae008802b008b 0xccc18389c30901 0x13e4978295122e 0x1c8400087bf001a)) (q (w 0x102008c0110056 0x6413c845d084a 0xe3c34281ad0882 0x185c10a821b01c6) (w 0x177c2e280030002 0x254c45385108083 0x1462d985af0b8a 0x11401580410021))) (q (q (w 0x16bc491400d801a 0x3ec09c800f06aa 0x243c940118012 0x114400085270226) (w 0x155c1864009801a 0x16842db8029059a 0x9e43fb812b0b5e 0x44c149845115d6)) (q (w 0x2600680030012 0x114400489fb06a5 0x260068175001a 0xa62df831308b5) (w 0x16bc2ec80471245 0x10ac13a82508057 0xb3a020c44f13f6 0x2241068251035a))))) (q (q (q (q (w 0x2438d4045842a 0x13c01b8792808f 0xc6c00085e50f36 0x112029c047001a) (w 0x14c22789fb0056 0x3400485c50006 0x6c413c402b8002 0xc342ab834b025e)) (q (w 0x1e6a022c0e30626 0x34001802b004e 0xb1c12588ac80a7 0x57c2d085b70aca) (w 0x1561b880a3157a 0x9e408a81ad007d 0xfc08c8054807f 0x7f43c8405581c6))) (q (q (w 0x86402a82fb008a 0x13c0b186ff0112 0x3400185e500a6 0x400482150056) (w 0xac0068041008e 0x3a004c00d02e2 0x114c006c51f0026 0x30a009c5d30f32)) (q (w 0x171429b800d06aa 0x185c3cc84530a3e 0x1e62006c7d30026 0x2400682850012) (w 0x81c0f2400d8002 0xb1407e81890c4a 0x147c2e98317001e 0x1014218400f8382)))) (q (q (q (w 0x3c3ef847b0d72 0x171428f81c109fe 0x59c49780ed042a 0xc21980630996) (w 0x4006872b0f86 0x62007c0090fae 0x6bc0d682c70b6e 0x1f4c1c78331061a)) (q (w 0x18c2df80e3001e 0x4006872b042a 0x1f0c2e284330006 0x113c008400d8012) (w 0x3e3e987990a3e 0x113c13a89fb04a1 0x3c04481710f32 0x26004800d0002))) (q (q (w 0xb7418e80fb0365 0xb3438182a705b2 0x16f418b84e30d9e 0x17ba006c16d0ba6) (w 0x254419383210542 0x7c23d803d0086 0x3e28e82950d82 0x6240e0800d0e3d)) (q (w 0x51c3d685270a3a 0x1a44d382f8801b 0x90c0068167030e 0xc14a851d001e) (w 0x51c00487ad0f66 0x243d880010382 0x942006c001028e 0xd8c310800f9162))))))) (q (q (q (q (q (q (w 0x138c36787030f1a 0x342e985bd062e 0x1eb4293816d0006 0x4e0048001028e) (w 0x15a41bd88210b09 0x14a4264850b0a1a 0x7940c480588033 0x20f45108019036e)) (q (w 0x16fc26485290932 0x13ba00cc527028e 0x277c25d818d07b6 0x136c1a789a50bde) (w 0x643d7854b12ae 0x49c4a887030f1a 0xc009824308f6 0xa5400685c30f66))) (q (q (w 0x2438f87ad0a4e 0x2aaa009c001028e 0xcc4294836b03a2 0x78448282390f1a) (w 0x1a402782fb05d2 0x59c0c38b3d042a 0xa54009811b00c6 0x243d687b30006)) (q (w 0x360068001028e 0x9e4009c2b50051 0x14342bb836b0662 0x14a424c85c30a16) (w 0x7c02440198992 0xa614a851d0d82 0x1e3400c85290c11 0xa43d880198992)))) (q (q (q (w 0x15242a587af0b7e 0xcd418382ff02ae 0x51c14a87b300d2 0x26c12180010a4e) (w 0xa60048003001a 0x137c050808f0c7d 0xc9c150811f132a 0x10c00f831f0642)) (q (w 0x149c14a851d0d82 0x7a441481e48057 0x55c34f81b90cba 0x21fa01ecb2309be) (w 0x283c24c83a3107a 0x1352020c4c90a52 0x1043d783db031a 0x47c18e831f13f6))) (q (q (w 0x149c0ba87b31576 0x26c1218001028e 0xd2431388168083 0x38427384e50586) (w 0xe440a6814b0302 0x1c42648529141e 0x1162e1809b0b7e 0x1a9c0f480b70805)) (q (w 0x137c0ab866f0372 0x152c4878b23132a 0xc1c17f80450f5e 0x1e34407804105f6) (w 0x90c014802b0f62 0x12743d980030136 0xa54293871f02ea 0x40048147001a))))) (q (q (q (q (w 0xae01b804e8053 0x137c2c280a100dd 0x6201bc295132a 0x15242a587af0b7e) (w 0xac3d880370033 0xa5455d811f0642 0xa400187b30712 0x340008527028e)) (q (w 0x7b401e402b8012 0x265426f80a10d3e 0xd400c82951646 0x10c49387b1007e) (w 0xbec193830705fe 0x58c10b85fd0056 0x8541c4804f02c2 0x3414a80290236))) (q (q (w 0x429381470f66 0x1a32006c0090006 0xd1c24b825d051e 0xe7401283b110a6) (w 0x132401d8431067e 0x239423d87d30b7e 0x1f0c289851f0a4a 0x84025841b0326)) (q (w 0x343eb87b7009a 0xe00080030012 0x26001828b0f15 0x1c0408985f50f15) (w 0x43d485270d9e 0x2433987ab0ba6 0x18a006c0030f3e 0x10fc33884cb1286)))) (q (q (q (w 0x161452c824707f6 0xc7c19086130ad2 0x59c0c38333063a 0x1eac2e9800d0e3a) (w 0x171421985270f4a 0xc3d482950f3e 0x3542cc400d8002 0x19dc07a85c9075e)) (q (w 0xc844aa86430c1a 0x1c240831d063e 0x1e2415481410aba 0xbba003c2950b8a) (w 0x5b4071878b08a6 0x1e9408d8113000e 0x400187a90a4e 0x16bc07f878a800f))) (q (q (w 0xc74031860d03c2 0x61c59e887105f6 0x1c38e821502ce 0xa5400685df0c2e) (w 0x42e284330f52 0xba003c0030f3e 0xeac2b4831d091e 0x149c003861512de)) (q (w 0x3600180010f52 0x14a407d826b0f41 0x1e8c1b38033088a 0x1e943c5844f0022) (w 0x149c004871d000e 0x343d580010f52 0x66c3d140098006 0xeac0138569063a)))))) (q (q (q (q (q (w 0x1ea429387ab12de 0x2400380010006 0x152c47889008013 0x3ec3d089bb00a2) (w 0x1104222852904a2 0xcc4c0842b04ea 0x113c00887a306ce 0x2400385270f16)) (q (w 0x1e00080030f52 0x672004c10307a1 0xe9409384ab0b36 0x5a420080150d9e) (w 0x2a62006c5d30a4e 0x4003816d03b6 0x135c2ab82668023 0x1f8404887a30f8e))) (q (q (w 0x20c00880fb0ffa 0x5b43c5800d0e02 0x43cf87a90f4a 0x3600187ab0ba6) (w 0xc7c24b87e10321 0x1dc41c181dd032e 0x19b4182855d0046 0xaa442187330a4e)) (q (w 0x1e743cf811b001a 0x43d287a9000e 0x59c004400d8006 0x1c743f380c90f56) (w 0x43d487a5001a 0x1c001879f0f3a 0x290c00f8ad28013 0x7040fd851d0d82)))) (q (q (q (w 0x3a006c527052a 0x1e8c3c5836309ae 0x5b418b84e3001a 0x19cc2e986cf0e02) (w 0x46c3cf879d0f56 0x1ea429380070012 0x87a007c0010006 0x290c00f81690802)) (q (w 0x7ec28e86c1001a 0x3629382950382 0x1fec1e4807504f1 0x314138830d0672) (w 0x5b404b81bb019a 0x4ec00540118106 0x9c412586a88017 0x103c06680c50022))) (q (q (w 0xd8c0058251012e 0x1e8c00a87010106 0x3c0b6878b001a 0x1ea429387a50236) (w 0xc3cf879d0002 0x1612006c009000e 0x9a44e2867d005a 0x3e17489050616)) (q (w 0x1cdc2a180310f41 0x8e412382410662 0x13c40b78111001e 0x1b3c3808b3d063a) (w 0x207c3c583fb0f4a 0x24339818705f6 0x59c29387ab0ba6 0x414a800d0e3a))))) (q (q (q (q (w 0x3e001879f0f52 0x3c1fb83fb15ed 0x25ac349881f12f6 0x854497801d05f6) (w 0x1e9414a8167030e 0x1eac2e980090ce6 0x3438e81050842 0x1e7c00087a90a4e)) (q (w 0x3e00180070f3a 0x9a413289f1117d 0xc1c33184bb12aa 0x2cf40b3818707a2) (w 0x1c740078527052a 0x1e943cf8009001a 0x1c3ce80010f52 0xc00b80098006))) (q (q (w 0x1e743f380c8801b 0x3438e8001000e 0x243d5809b0006 0x524119400d8006) (w 0x1436186950fa2 0x19b40cb831f0902 0x210c29383050aba 0x3424e87a50552)) (q (w 0x1ea4003879d0012 0x1ea414a80010006 0x77a002c0010006 0xb4c0f481e51016) (w 0x1ff42b7400f85ae 0x1324294801b0a1a 0xb2a008c7a1033e 0x442a589f109be)))) (q (q (q (w 0x6dc0e087a30b86 0x165c32c831f052a 0x17c31240118f4a 0x4452181e90072) (w 0x202c4fd85270902 0xa543d2878b093a 0x1e74006800502ea 0xc00087a9000e)) (q (w 0x102c21c40118012 0x172c4ca84df0bde 0xc1c43985530b1e 0x17c07c4015852a) (w 0x165c008863b03d6 0x149c3d2800f002a 0x3414a8175093a 0x1ea4003879d0012))) (q (q (w 0xc38e80050002 0x9e408e878a801f 0x202c09540118036 0x24f400bc1e900ae) (w 0x1e940ad81370022 0x660ba849d0a4e 0x3ec3fe801b0279 0xcb449282ff0032)) (q (w 0xa543d2800f130e 0x1c3ce8009001a 0xc38e80010f52 0x4400987a0801f) (w 0x1e940dc893d021e 0x149c00b82ff02ea 0x4614a8175093a 0x249400881530ff9))))))))) (q (q (q (q (w 0x15944c38333065a 0x1c7414a800f063a 0x1e74004800d000a 0xc00087a9000e) (w 0x150449d81e8801f 0x9e2009c2d70023 0xe4200bc7fd120e 0x5c42f88990156)) (q (w 0x2c48b842905f6 0x12743d4816b0bfa 0x193c380871d02ea 0x2400087a50b2e) (w 0xc002831d001e 0x4c1da869e800b 0x172c4ca84df0bde 0xc1c4398553002a))) (q (q (w 0x127429387a5000a 0x1e74004800d052a 0x400187a9000e 0x194c00882de800b) (w 0xcb405a816b0372 0x3c00289870666 0x127429387a5052a 0x1c3ce8009001a)) (q (w 0x1600080030f52 0x1a544bd80b306bd 0xa540e081bf127a 0x542408697063e) (w 0xe4312400b820a 0x12040058a4303d2 0xa544aa8105002a 0x544aa813d0a4e)))) (q (w 0x140828527052a 0x24006849d0f4a 0xc3d480070f3a 0x2) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h15 h27 h28 h32 h33 h36 h44 h58 h60 h64 h78 h79 h81 h91 h106 h111 h120 h127 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2060716 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1028,Z2031,Z3208⟩,⟨Z184,Z1182,(R Z2353 u14 14),Z3604⟩,⟨(R u27 Z520 27),Z1507,(R (R Z2619 u59 59) u179 179),(R Z3907 u106 106)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1854,Z2869,Z4090⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1050 21),(R u57 Z2076 57),Z3322⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1229 u96 96),Z2439,Z3666⟩,⟨(R u10 Z576 10),(R u32 (R u27 Z1558 27) 32),(R u60 Z2658 60),Z3931⟩,⟨Z920,(R u101 Z1889 101),(R u121 Z2933 121),(R Z4116 u106 106)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1081 21),Z2204,Z3417⟩,⟨Z399,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2487,Z3754⟩,⟨(R u78 Z699 78),Z1729,(R u101 (R u85 Z2736 85) 101),Z4005⟩,⟨(R u27 Z945 27),(R Z1931 u166 166),(R (R Z2998 u106 106) u124 124),Z4136⟩⟩,⟨⟨Z155,(R u21 Z1131 21),(R u37 Z2278 37),Z3495⟩,⟨(R u65 Z450 65),Z1434,Z2574,Z3822⟩,⟨Z777,Z1796,Z2797,Z4037⟩,⟨Z995,(R u37 Z1971 37),Z3166,Z995⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1032,Z2044,(R u127 (R Z3258 u111 111) 127)⟩,⟨Z191,(R u32 Z1191 32),(R u78 Z2365 78),Z3635⟩,⟨(R u27 Z532 27),Z1518,Z2641,Z3911⟩,⟨Z883,Z1865,(R (R Z2884 u64 64) u184 184),Z4100⟩⟩,⟨⟨(R u65 Z64 65),(R u21 (R Z1059 u5 5) 21),(R u121 Z2109 121),Z3328⟩,⟨(R u79 Z334 79),(R u57 (R u27 Z1239 27) 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3690⟩,⟨(R Z612 u74 74),(R u32 Z1614 32),Z2676,Z3935⟩,⟨Z924,(R u101 Z1895 101),(R u121 Z2937 121),(R (R Z4120 u106 106) u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1102 u150 150),Z2220,Z3430⟩,⟨Z403,(R Z1337 u74 74),(R u121 Z2516 121),Z3767⟩,⟨(R u78 (R Z719 u74 74) 78),Z1750,Z2753,Z4017⟩,⟨Z959,(R u101 Z1936 101),Z3105,Z4142⟩⟩,⟨⟨(R Z165 u36 36),(R u21 Z1144 21),(R u101 Z2310 101),Z3505⟩,⟨(R u10 Z469 10),(R u21 Z1449 21),Z2590,Z3854⟩,⟨(R u32 Z797 32),Z1800,Z2806,Z4041⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1987 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1036,Z2052,(R u127 (R Z3262 u111 111) 127)⟩,⟨(R u78 Z284 78),(R u32 Z1197 32),(R u78 Z2375 78),Z3644⟩,⟨(R u79 Z543 79),(R u78 Z1536 78),Z2646,Z3916⟩,⟨Z898,Z1869,(R u57 Z2925 57),(R Z4106 u36 36)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1066 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3357⟩,⟨(R u79 Z346 79),(R u57 (R u27 Z1251 27) 57),Z2478,Z3742⟩,⟨Z616,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2695 u120 120) u124 124),Z3983⟩,⟨Z929,Z1905,(R u121 Z2941 121),Z4126⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1108 85),Z2256,Z3470⟩,⟨(R u10 (R u1 Z408 1) 10),(R u27 Z1352 27),Z2551,Z3810⟩,⟨(R u79 Z761 79),(R Z1760 u106 106),Z2767,Z4024⟩,⟨Z981,(R u101 Z1941 101),(R Z3129 u63 63),Z4149⟩⟩,⟨⟨Z176,(R u85 Z1158 85),Z2329,Z3521⟩,⟨(R u10 Z479 10),(R Z1470 u157 157),Z2594,Z3870⟩,⟨(R u79 (R u78 Z807 78) 79),Z1811,(R Z2830 u63 63),Z4045⟩,⟨Z1019,(R u101 Z2000 101),Z3193,Z1019⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1040,Z2064,Z3317⟩,⟨(R u78 Z290 78),(R u32 Z1202 32),(R (R Z2406 u15 15) u63 63),Z3651⟩,⟨(R u79 Z556 79),(R u78 Z1546 78),Z2651,Z3927⟩,⟨Z904,(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z4110 u36 36) u120 120)⟩⟩,⟨⟨(R u1 Z91 1),Z1076,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3384⟩,⟨Z372,(R (R Z1282 u81 81) u91 91),(R Z2483 u111 111),Z3749⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3997⟩,⟨(R u27 Z941 27),(R u37 Z1910 37),(R u121 Z2945 121),Z4131⟩⟩,⟨⟨Z146,(R u85 Z1112 85),(R (R Z2272 u106 106) u124 124),Z3488⟩,⟨(R u65 Z443 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2562 u58 58) u178 178),Z3816⟩,⟨(R (R u79 Z772 79) u111 111),Z1784,Z2776,Z4028⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1960 37),(R u127 (R u121 Z3143 121) 127),(R Z4155 u120 120)⟩⟩,⟨⟨Z180,(R u85 Z1169 85),Z2340,Z3545⟩,⟨(R (R u10 Z485 10) u14 14),Z1496,Z2613,Z3898⟩,⟨(R u78 Z814 78),Z1845,(R u127 Z2852 127),(R Z4082 u106 106)⟩,⟨Z1024,Z2020,Z3200,Z1024⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1029,(R Z2033 u36 36),Z3209⟩,⟨Z185,(R u32 Z1187 32),(R Z2354 u14 14),Z3613⟩,⟨Z521,(R u32 Z1511 32),Z2626,Z3908⟩,⟨(R u21 (R u1 Z842 1) 21),Z1857,(R (R Z2880 u64 64) u184 184),Z4093⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R u21 Z1052 21),(R u57 Z2080 57),Z3323⟩,⟨(R u79 Z331 79),(R (R Z1230 u96 96) u120 120),Z2444,Z3668⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u127 (R u79 Z1595 79) 127),Z2660,Z3932⟩,⟨Z921,(R u101 Z1890 101),(R u121 Z2934 121),(R Z4117 u106 106)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1082 21),(R Z2217 u111 111),Z3418⟩,⟨Z400,Z1316,Z2488,Z3755⟩,⟨(R u78 Z706 78),Z1732,(R u101 (R u85 Z2742 85) 101),Z4006⟩,⟨Z946,(R u101 Z1932 101),(R u127 (R u121 Z3036 121) 127),(R Z4137 u120 120)⟩⟩,⟨⟨Z158,(R u21 Z1133 21),(R u37 Z2284 37),Z3496⟩,⟨(R Z455 u74 74),(R (R (R Z1442 u91 91) u96 96) u124 124),Z2579,Z3823⟩,⟨(R u32 Z794 32),Z1797,Z2799,(R Z4038 u36 36)⟩,⟨Z1001,(R u37 Z1972 37),Z3167,Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1033,Z2046,(R u127 Z3259 127)⟩,⟨(R (R Z268 u5 5) u14 14),(R u32 Z1193 32),Z2369,Z3639⟩,⟨(R Z534 u15 15),(R Z1525 u14 14),Z2642,Z3912⟩,⟨Z894,Z1866,(R (R Z2885 u64 64) u184 184),(R (R Z4103 u36 36) u106 106)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1060 85),(R Z2112 u106 106),Z3351⟩,⟨(R u79 Z335 79),(R u57 Z1242 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3692⟩,⟨(R Z613 u74 74),(R u32 Z1620 32),Z2677,(R Z3936 u120 120)⟩,⟨Z925,(R u101 Z1896 101),(R u121 Z2938 121),(R Z4122 u106 106)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1103 85),(R Z2221 u111 111),Z3441⟩,⟨Z404,(R Z1338 u74 74),Z2541,Z3769⟩,⟨(R u78 (R Z720 u74 74) 78),Z1751,Z2764,Z4021⟩,⟨Z968,(R u101 Z1937 101),(R u57 Z3111 57),Z4143⟩⟩,⟨⟨Z173,(R Z1154 u151 151),(R u101 Z2311 101),Z3506⟩,⟨(R u10 Z473 10),(R u21 Z1452 21),Z2591,Z3866⟩,⟨(R (R Z799 u14 14) u15 15),Z1801,Z2812,Z4042⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1988 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1037,Z2055,(R u127 (R Z3263 u111 111) 127)⟩,⟨Z285,(R u32 Z1199 32),(R Z2376 u106 106),Z3645⟩,⟨(R u79 Z545 79),(R u78 Z1543 78),Z2647,Z3920⟩,⟨Z899,Z1870,(R u57 Z2926 57),(R Z4107 u36 36)⟩⟩,⟨⟨(R Z87 u74 74),(R u85 Z1068 85),Z2170,Z3359⟩,⟨(R Z349 u69 69),(R u121 Z1268 121),Z2480,Z3745⟩,⟨(R Z617 u74 74),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2698 u120 120) u124 124),Z3990⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),(R u121 Z2942 121),Z4127⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1109 85),Z2258,Z3471⟩,⟨(R u10 (R u1 Z414 1) 10),(R u27 Z1353 27),Z2553,Z3811⟩,⟨(R u79 Z762 79),(R Z1763 u106 106),Z2768,Z4025⟩,⟨(R (R Z983 u81 81) u91 91),Z1957,(R u127 (R u121 Z3132 121) 127),(R Z4150 u120 120)⟩⟩,⟨⟨Z177,(R u85 Z1159 85),Z2330,Z3522⟩,⟨(R (R u10 Z480 10) u14 14),(R u85 Z1475 85),Z2604,Z3871⟩,⟨(R u79 Z808 79),Z1813,(R Z2832 u63 63),(R Z4046 u120 120)⟩,⟨Z1020,(R Z2009 u111 111),Z3196,Z1020⟩⟩⟩,⟨⟨⟨Z35,Z1041,(R u57 Z2067 57),Z3318⟩,⟨(R u78 Z291 78),Z1205,(R (R Z2408 u15 15) u63 63),Z3661⟩,⟨Z565,(R Z1548 u96 96),(R u60 Z2652 60),(R Z3928 u36 36)⟩,⟨Z906,(R u37 Z1880 37),(R u121 Z2930 121),(R Z4112 u36 36)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1077 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3412⟩,⟨(R Z374 u136 136),Z1288,(R Z2484 u111 111),Z3750⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3999⟩,⟨Z942,(R u37 Z1911 37),(R u121 Z2977 121),Z4133⟩⟩,⟨⟨Z149,Z1128,(R (R Z2273 u106 106) u124 124),Z3489⟩,⟨(R u65 Z446 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R Z2563 u58 58) u178 178),Z3817⟩,⟨(R (R u79 Z773 79) u111 111),Z1785,Z2777,Z4029⟩,⟨Z989,(R u37 Z1961 37),(R u127 (R u121 Z3144 121) 127),Z4158⟩⟩,⟨⟨Z181,(R u85 Z1170 85),Z2341,Z3598⟩,⟨Z512,Z1500,(R (R Z2615 u59 59) u179 179),Z3900⟩,⟨(R u78 Z816 78),Z1846,(R Z2855 u120 120),Z4084⟩,⟨Z1025,Z2025,Z3205,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1030,(R Z2034 u36 36),Z3210⟩,⟨Z186,Z1188,Z2358,Z3632⟩,⟨(R u27 Z522 27),(R u32 Z1513 32),Z2632,Z3909⟩,⟨(R u21 (R u1 Z847 1) 21),Z1858,(R (R Z2881 u64 64) u184 184),Z4094⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R u21 Z1053 21),(R u121 Z2102 121),Z3325⟩,⟨Z332,(R (R Z1232 u96 96) u120 120),Z2450,Z3670⟩,⟨Z599,(R u127 (R u79 Z1599 79) 127),(R u60 Z2662 60),Z3933⟩,⟨Z922,(R u101 Z1892 101),(R u121 Z2935 121),(R Z4118 u106 106)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1083 21),(R Z2218 u111 111),Z3420⟩,⟨Z401,(R Z1335 u74 74),(R u57 Z2490 57),Z3756⟩,⟨(R u78 Z717 78),(R (R Z1734 u33 33) u36 36),(R u101 (R u85 Z2745 85) 101),(R Z4009 u120 120)⟩,⟨(R u27 Z954 27),(R u101 Z1933 101),(R u127 (R u121 Z3037 121) 127),Z4139⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1140 21),(R u37 Z2290 37),Z3500⟩,⟨(R u10 Z462 10),(R (R (R Z1443 u91 91) u96 96) u124 124),Z2588,Z3824⟩,⟨Z795,Z1798,(R Z2802 u120 120),(R Z4039 u106 106)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1973 37),Z3168,(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1034,Z2048,(R u127 (R Z3260 u111 111) 127)⟩,⟨(R (R Z269 u5 5) u14 14),Z1194,(R u78 Z2370 78),Z3641⟩,⟨(R u79 Z539 79),(R u78 Z1532 78),Z2644,Z3913⟩,⟨Z896,Z1867,(R u57 Z2923 57),(R Z4104 u36 36)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1062 85),(R u10 Z2126 10),Z3352⟩,⟨(R u79 Z343 79),(R u57 Z1245 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3694⟩,⟨(R Z614 u74 74),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2683,Z3938⟩,⟨Z926,(R u101 Z1898 101),(R u121 Z2939 121),Z4124⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1106 85),(R Z2222 u111 111),Z3443⟩,⟨Z405,(R Z1339 u74 74),Z2547,Z3773⟩,⟨(R u78 (R Z723 u74 74) 78),Z1754,Z2765,(R Z4022 u36 36)⟩,⟨Z969,(R u101 Z1938 101),(R u57 Z3112 57),(R Z4144 u120 120)⟩⟩,⟨⟨Z174,(R u85 Z1156 85),(R u101 Z2320 101),Z3517⟩,⟨(R u10 Z474 10),(R u21 Z1456 21),Z2592,Z3867⟩,⟨(R u79 (R u78 Z804 78) 79),Z1808,Z2813,Z4043⟩,⟨Z1016,(R u101 Z1996 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1038,(R Z2058 u120 120),(R u127 Z3293 127)⟩,⟨(R u78 Z287 78),(R u32 Z1200 32),Z2383,Z3647⟩,⟨Z547,Z1544,Z2648,Z3922⟩,⟨Z901,(R u37 Z1873 37),(R u57 Z2927 57),(R Z4108 u36 36)⟩⟩,⟨⟨Z88,(R u85 Z1073 85),Z2188,Z3372⟩,⟨Z353,(R u121 Z1271 121),Z2481,Z3746⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2699 u120 120) u124 124),(R Z3993 u36 36)⟩,⟨(R Z934 u81 81),(R u37 Z1907 37),(R u121 Z2943 121),Z4128⟩⟩,⟨⟨Z139,(R u85 Z1110 85),Z2267,Z3473⟩,⟨(R u10 (R u1 Z415 1) 10),(R u27 Z1355 27),Z2557,Z3813⟩,⟨(R u79 Z764 79),Z1765,Z2770,Z4026⟩,⟨(R (R Z984 u81 81) u91 91),Z1958,(R u121 Z3137 121),Z4152⟩⟩,⟨⟨Z178,(R u85 Z1166 85),Z2332,Z3524⟩,⟨(R (R u10 Z481 10) u14 14),(R u85 Z1481 85),Z2606,Z3872⟩,⟨(R u79 Z810 79),Z1814,(R u127 Z2849 127),Z4048⟩,⟨Z1021,Z2011,Z3198,Z1021⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u21 Z1046 21),(R u57 Z2070 57),Z3319⟩,⟨(R u78 Z293 78),Z1214,Z2435,Z3663⟩,⟨(R u10 Z566 10),Z1553,Z2654,(R Z3929 u106 106)⟩,⟨Z907,(R u37 Z1885 37),(R u121 Z2931 121),(R Z4114 u106 106)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1078 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3413⟩,⟨(R Z376 u136 136),(R u10 Z1294 10),(R Z2485 u111 111),Z3752⟩,⟨(R u78 Z651 78),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z4001⟩,⟨Z943,(R u37 Z1912 37),(R u121 Z2979 121),Z4134⟩⟩,⟨⟨Z152,Z1129,(R (R Z2275 u106 106) u124 124),Z3491⟩,⟨(R u65 Z447 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2565 u58 58) u178 178),Z3820⟩,⟨(R (R u79 Z774 79) u111 111),(R (R Z1787 u33 33) u36 36),Z2778,(R Z4030 u120 120)⟩,⟨Z990,(R u37 Z1969 37),(R u121 Z3150 121),Z4159⟩⟩,⟨⟨Z182,(R u85 Z1171 85),Z2343,Z3602⟩,⟨(R u27 Z515 27),(R u32 Z1501 32),(R (R Z2616 u59 59) u179 179),Z3901⟩,⟨(R u78 Z818 78),Z1849,Z2862,Z4086⟩,⟨Z1026,Z2026,Z3206,Z1026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1031,Z2042,(R u127 Z3246 127)⟩,⟨Z187,(R u32 Z1190 32),(R u78 Z2359 78),Z3633⟩,⟨(R u27 Z528 27),(R u32 Z1515 32),Z2639,Z3910⟩,⟨(R u21 (R u1 Z849 1) 21),Z1861,(R (R Z2883 u64 64) u184 184),(R Z4096 u120 120)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1057 21),(R u121 Z2106 121),Z3327⟩,⟨Z333,Z1235,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨Z601,(R u32 Z1609 32),(R u60 Z2665 60),Z3934⟩,⟨Z923,(R u101 Z1894 101),(R u121 Z2936 121),(R Z4119 u106 106)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1085 21),(R Z2219 u111 111),Z3427⟩,⟨Z402,Z1336,(R Z2511 u33 33),Z3757⟩,⟨(R u78 (R Z718 u74 74) 78),(R (R Z1735 u33 33) u36 36),(R u101 (R u85 Z2746 85) 101),Z4013⟩,⟨(R u27 Z956 27),(R u101 Z1934 101),(R u121 Z3039 121),Z4141⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1142 21),(R u101 Z2307 101),Z3501⟩,⟨(R u10 Z463 10),(R (R (R Z1445 u91 91) u96 96) u124 124),Z2589,Z3825⟩,⟨(R u32 Z796 32),Z1799,(R Z2803 u120 120),Z4040⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1985 101),Z3178,(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1035,Z2050,(R u127 (R Z3261 u111 111) 127)⟩,⟨(R (R Z272 u5 5) u14 14),(R u32 Z1196 32),(R u78 Z2371 78),Z3642⟩,⟨Z542,Z1533,Z2645,(R Z3914 u120 120)⟩,⟨Z897,Z1868,(R u57 Z2924 57),(R Z4105 u36 36)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1064 85),(R u10 Z2135 10),Z3353⟩,⟨(R u79 Z344 79),(R u57 (R u27 Z1248 27) 57),Z2473,Z3696⟩,⟨(R Z615 u74 74),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2689,Z3981⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z4125⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1107 85),Z2254,Z3469⟩,⟨Z406,(R Z1340 u74 74),Z2548,Z3774⟩,⟨(R u79 Z756 79),Z1757,Z2766,(R Z4023 u106 106)⟩,⟨Z972,(R u101 Z1939 101),(R u57 Z3124 57),Z4146⟩⟩,⟨⟨Z175,(R u85 Z1157 85),(R Z2325 u111 111),Z3519⟩,⟨(R u10 Z475 10),(R u21 Z1462 21),Z2593,Z3868⟩,⟨(R u79 (R u78 Z805 78) 79),Z1809,(R Z2827 u63 63),Z4044⟩,⟨Z1017,(R u101 Z1997 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1039,(R Z2061 u120 120),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R u78 Z288 78),Z1201,Z2387,Z3649⟩,⟨(R u79 Z551 79),(R u78 Z1545 78),(R u60 Z2649 60),Z3923⟩,⟨Z903,(R u37 Z1875 37),(R u57 Z2928 57),(R Z4109 u36 36)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3375⟩,⟨Z371,(R u121 Z1280 121),(R Z2482 u111 111),Z3747⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 (R u65 Z1692 65) 101),Z2700,(R Z3995 u106 106)⟩,⟨Z936,(R u37 Z1908 37),(R u121 Z2944 121),(R Z4129 u120 120)⟩⟩,⟨⟨Z141,(R u85 Z1111 85),(R (R Z2270 u106 106) u124 124),Z3475⟩,⟨(R u1 Z417 1),(R u27 Z1358 27),Z2560,Z3814⟩,⟨(R u79 Z771 79),Z1782,Z2771,Z4027⟩,⟨(R Z985 u81 81),(R u37 Z1959 37),(R u121 Z3138 121),(R Z4154 u120 120)⟩⟩,⟨⟨Z179,(R u85 Z1168 85),Z2335,Z3525⟩,⟨(R (R u10 Z484 10) u14 14),(R u85 Z1490 85),Z2610,Z3895⟩,⟨(R u79 Z812 79),Z1817,(R u127 Z2850 127),(R Z4080 u36 36)⟩,⟨Z1022,Z2019,Z3199,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1049 21),(R u57 Z2074 57),Z3321⟩,⟨(R Z296 u69 69),Z1220,Z2437,Z3665⟩,⟨(R u10 Z567 10),(R u32 (R u27 Z1554 27) 32),(R u60 Z2656 60),Z3930⟩,⟨Z908,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z2932 121),(R Z4115 u106 106)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1080 21),Z2198,Z3415⟩,⟨Z395,(R u10 Z1305 10),(R Z2486 u111 111),Z3753⟩,⟨(R u79 Z660 79),Z1712,(R u37 (R u21 Z2720 21) 37),Z4003⟩,⟨(R u27 Z944 27),(R u37 Z1913 37),(R u121 Z2981 121),Z4135⟩⟩,⟨⟨Z153,(R u21 Z1130 21),Z2276,Z3493⟩,⟨(R u65 Z449 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2567 u58 58) u178 178),Z3821⟩,⟨(R (R u79 Z775 79) u111 111),(R (R Z1788 u33 33) u36 36),Z2796,Z4032⟩,⟨Z992,(R u37 Z1970 37),Z3158,(R Z4163 u120 120)⟩⟩,⟨⟨Z183,Z1180,Z2346,Z3603⟩,⟨Z516,(R u32 Z1504 32),(R (R Z2618 u59 59) u179 179),(R Z3906 u36 36)⟩,⟨Z821,Z1852,Z2863,Z4088⟩,⟨Z1027,Z2027,Z3207,Z1027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
