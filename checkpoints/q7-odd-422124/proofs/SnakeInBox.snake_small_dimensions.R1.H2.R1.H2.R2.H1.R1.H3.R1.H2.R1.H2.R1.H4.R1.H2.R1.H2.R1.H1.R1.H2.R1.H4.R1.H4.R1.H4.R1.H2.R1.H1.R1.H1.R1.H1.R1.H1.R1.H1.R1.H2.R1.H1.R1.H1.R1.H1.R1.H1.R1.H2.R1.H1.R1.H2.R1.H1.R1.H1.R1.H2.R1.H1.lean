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
private def s2060716 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288703013) (lf 5704933395) (lf 3326211)) (node (lf 110512261177481) (lf 4094074917) (lf 1576312652513886286) (lf 3293509)) (node (lf 18143619768329) (lf 141300197744829) (lf 62129454227497) (lf 12886147096)) (node (lf 99517413531813) (lf 1695949) (lf 2007251) (lf 14362894422))) (node (node (lf 303109) (lf 8707709976289488437388) (lf 119311441649815) (lf 3162395)) (node (lf 927837190414786694) (lf 106115288703145) (lf 1153045214430625952) (lf 3260753)) (node (lf 103364831690892) (lf 1728707) (lf 1925347) (lf 1638435)) (node (lf 56627600613383) (lf 7315628109) (lf 138554908639412) (lf 14362001492))) (node (node (lf 9597689991) (lf 12819226791) (lf 6376104027) (lf 3211559)) (node (lf 1812127763) (lf 9224227824150620029082) (lf 486445941139210276) (lf 3195245)) (node (lf 1319065) (lf 1468220762757849094) (lf 139104127393965) (lf 123156577386536)) (node (lf 468396903785332744) (lf 6375989319) (lf 68727731888189) (lf 126458870415456))) (node (node (lf 9740061023700435124228) (lf 11216124826914795126800) (lf 68725987057749) (lf 3178813)) (node (lf 1677910023) (lf 12953559213) (lf 495453140528185382) (lf 92368640737296)) (node (lf 123708011454609) (lf 119310502125705) (lf 62129722499121) (lf 15772057652)) (node (lf 8560118009301034107016) (lf 62128917192781) (lf 140754267586750) (lf 16913358972)))) (node (node (node (lf 1161947396767268868) (lf 7315234853) (lf 14430134419) (lf 3326217)) (node (lf 11611021453) (lf 1098981675520925874) (lf 53332690051105) (lf 3227975)) (node (lf 119309428007063) (lf 141300197728417) (lf 128108608659625) (lf 117657945423896)) (node (lf 125905424130181) (lf 1794255) (lf 2023635) (lf 1597547))) (node (node (lf 13221568645) (lf 3288719375) (lf 9076770979996205891734) (lf 3178785)) (node (lf 2951695233922430500872) (lf 105565532881064) (lf 6913040483) (lf 3277149)) (node (lf 120958896832652) (lf 55531042021381) (lf 62129722662989) (lf 15301640227)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 2056315) (lf 876628))) (node (node (lf 11208351879) (lf 16040583343) (lf 8255168603) (lf 3162411)) (node (lf 5704458259) (lf 1423171021246464044) (lf 9003056068993060733092) (lf 3342701)) (node (lf 10805780625) (lf 127007486189767) (lf 62129856897103) (lf 15771959336)) (node (lf 101716168335525) (lf 6375989263) (lf 68727664771132) (lf 138553498501216))) (node (node (lf 110510650499207) (lf 106114751766673) (lf 12839492374438441861196) (lf 3309885)) (node (lf 5838659591) (lf 139100905971885) (lf 9076870068535266394278) (lf 13422952464)) (node (lf 811043) (lf 128107668906121) (lf 508967238012370992) (lf 1638592)) (node (lf 385059) (lf 12396644407632502292496) (lf 17249050849) (lf 385059)))) (node (node (node (lf 1597575) (lf 12685025453) (lf 6241820741) (lf 3211535)) (node (lf 918828891648401540) (lf 4228276263) (lf 436900847076114464) (lf 3162443)) (node (lf 972878684850667656) (lf 7121298999747529801888) (lf 128108407095464) (lf 10201423896)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 2056371) (lf 1638484))) (node (node (lf 882795696314450053) (lf 7449468967) (lf 123709622509721) (lf 3293473)) (node (lf 114910844559503) (lf 4228358203) (lf 59930162520133) (lf 3277151)) (node (lf 104464343318678) (lf 112713432342661) (lf 68726792429645) (lf 917539)) (node (lf 126455515504774) (lf 15906611405) (lf 2072827) (lf 123159664394326))) (node (node (lf 13356032135) (lf 26941189333009) (lf 16846135515) (lf 3309867)) (node (lf 5704687641) (lf 12953559227) (lf 57731273252903) (lf 3309935)) (node (lf 15101075617) (lf 127008023044231) (lf 13503516619794991923246) (lf 13087703092)) (node (lf 97318121808009) (lf 14027448463) (lf 9445872513900345131196) (lf 15301738596))) (node (node (lf 84122371432581) (lf 434227) (lf 16980353243) (lf 3244351)) (node (lf 10268893319) (lf 1564735) (lf 1908841) (lf 125353990062096)) (node (lf 29139809902597) (lf 8560262138234951729288) (lf 1007667) (lf 15302393956)) (node (lf 10994736881380318609442) (lf 123709085556937) (lf 141304157438144) (lf 10994736881380318609442)))) (node (node (node (lf 73733) (lf 15906218149) (lf 51682885648454) (lf 3277077)) (node (lf 11745239183) (lf 4161159206) (lf 123709890961617) (lf 3293515)) (node (lf 1269907) (lf 9445602264933327044768) (lf 876643) (lf 11274616867)) (node (lf 3154452519) (lf 7315529805) (lf 9224480056518695862450) (lf 15436677222))) (node (node (lf 4764803079) (lf 11879702695) (lf 123159866687640) (lf 3227941)) (node (lf 7674638256168252850312) (lf 8254906427) (lf 59930162274341) (lf 3228003)) (node (lf 53328528744465) (lf 1630279) (lf 110016824868412175078228012) (lf 13087604776)) (node (lf 26940786663433) (lf 1695823) (lf 2056379) (lf 15772336214))) (node (node (lf 22541129293829) (lf 62125695672361) (lf 53332555817045) (lf 3244337)) (node (lf 1243039680132431876) (lf 16980091067) (lf 61029808136231) (lf 3219847)) (node (lf 12953329809) (lf 110514274869385) (lf 1076488969238724782) (lf 123157382692916)) (node (lf 8560118009301034123428) (lf 1071971074416623758) (lf 9445872510601273245884) (lf 138553901154406))) (node (node (lf 110511187370117) (lf 12550840499) (lf 16980353229) (lf 3350935)) (node (lf 14429642887) (lf 12953575599) (lf 7584161895) (lf 138548129792016)) (node (lf 55528894275589) (lf 745549) (lf 67076786634802) (lf 1572976)) (node (lf 1925295) (lf 1008921229322190992) (lf 3227907) (lf 1925295))))) (node (node (node (node (lf 286725) (lf 4094042157) (lf 6107619411) (lf 3350935)) (node (lf 110512261243017) (lf 32988906012708) (lf 1576312102422495310) (lf 3342661)) (node (lf 2214797321) (lf 141300197728441) (lf 7047258153) (lf 13087473688)) (node (lf 125905692598437) (lf 1679555) (lf 2007219) (lf 15033983072))) (node (node (lf 565253) (lf 1433647) (lf 1108004270019068102) (lf 3195163)) (node (lf 1187857) (lf 106115288703129) (lf 1153045214162190496) (lf 3293521)) (node (lf 120957017735308) (lf 1859779) (lf 2056427) (lf 688163)) (node (lf 3154436103) (lf 6241755149) (lf 2023655) (lf 15033172052))) (node (node (lf 10134560903) (lf 11745419407) (lf 6241869907) (lf 3227943)) (node (lf 10403111059) (lf 1548349) (lf 9003074085041039229124) (lf 3244397)) (node (lf 1319057) (lf 1468229558850871302) (lf 1067481769849749676) (lf 125355600674856)) (node (lf 468400752277372936) (lf 7449731143) (lf 68726792364093) (lf 15033262176))) (node (node (lf 9740061028098481635332) (lf 106114751783081) (lf 68725987057741) (lf 3195197)) (node (lf 47830433718279) (lf 139101174472877) (lf 131407143297191) (lf 98965710602256)) (node (lf 303139) (lf 128106595147913) (lf 508967238281003088) (lf 12080513076)) (node (lf 385069) (lf 53331750395921) (lf 140754267521214) (lf 16912449648)))) (node (node (node (lf 1106053) (lf 4094009357) (lf 14698569875) (lf 3178765)) (node (lf 13758505101) (lf 1098979476296319140) (lf 53332689952801) (lf 3260743)) (node (lf 828750302635278472) (lf 141300197695665) (lf 128108608430249) (lf 123155503644696)) (node (lf 99517413499013) (lf 1925327) (lf 2023603) (lf 1925315))) (node (node (lf 11074117765) (lf 7449485359) (lf 1108004270018969750) (lf 3211553)) (node (lf 2951695242168969052172) (lf 101716906541208) (lf 13060772241828668530722) (lf 3342685)) (node (lf 10403111055) (lf 1459212463857246212) (lf 62129722662957) (lf 15435874339)) (node (lf 127005338443943) (lf 14027432077) (lf 8389615707) (lf 1925204))) (node (node (lf 13355835527) (lf 16040452239) (lf 6376087579) (lf 3195179)) (node (lf 5704687635) (lf 1423205656064114732) (lf 9003074083391570215076) (lf 3211631)) (node (lf 12953329817) (lf 127008023060679) (lf 62129856897071) (lf 11275206696)) (node (lf 128104447402149) (lf 4058707078566841466894) (lf 563017030879117372) (lf 126459138850916))) (node (node (lf 92919001325703) (lf 106114751733905) (lf 12839492372788973043788) (lf 3326269)) (node (lf 10256777027746147745798) (lf 16980091061) (lf 9076843046387410583718) (lf 9664364560)) (node (lf 1351717) (lf 8560262142083443769540) (lf 508966138500743216) (lf 1572948)) (node (lf 483375) (lf 12396716465226540220432) (lf 17249050817) (lf 483375)))) (node (node (node (lf 1597587) (lf 11879686285) (lf 50583239802948) (lf 3244303)) (node (lf 1216014783430647814) (lf 4228276247) (lf 53332622934048) (lf 3195211)) (node (lf 7969822190145161576584) (lf 9445602264933595545776) (lf 1925227) (lf 15771828248)) (node (lf 810742502202318980) (lf 1679437) (lf 1859795) (lf 14362935382))) (node (node (lf 1105927) (lf 4228243471) (lf 119311441666201) (lf 3326241)) (node (lf 6493974569610265067656) (lf 4094124083) (lf 59930162520101) (lf 3318163)) (node (lf 104464343318670) (lf 125907571875973) (lf 68726792429613) (lf 16912449571)) (node (lf 1384489) (lf 14832738445) (lf 16980599003) (lf 125358687682646))) (node (node (lf 7305658333200028598407) (lf 62125695688745) (lf 14832853147) (lf 3326251)) (node (lf 5704687621) (lf 139101174472891) (lf 61029808365639) (lf 3342703)) (node (lf 10805780625) (lf 7896134315035445444742) (lf 16040911055) (lf 13423247412)) (node (lf 128104984289445) (lf 16040714439) (lf 9445872513900345000124) (lf 138553766936676))) (node (node (lf 92918464454789) (lf 3959857203) (lf 139103322218701) (lf 3277119)) (node (lf 14429659287) (lf 174826577149998) (lf 62129454243941) (lf 126453501706256)) (node (lf 55528894308389) (lf 8560262142083443769480) (lf 811091) (lf 15436611686)) (node (lf 1433773) (lf 114912724066449) (lf 3162371) (lf 1433773)))) (node (node (node (lf 2483101701) (lf 12684992653) (lf 51682885648406) (lf 3326229)) (node (lf 13892722831) (lf 4161159190) (lf 141302345441441) (lf 3342667)) (node (lf 1532059) (lf 9445602263833815416992) (lf 1007723) (lf 12080021539)) (node (lf 56628003282983) (lf 6241755205) (lf 16980549861) (lf 1925320))) (node (node (lf 2617434119) (lf 12819243183) (lf 119311374549144) (lf 3260709)) (node (lf 7674638256168252833928) (lf 4501284810151336230938) (lf 486445941139456068) (lf 3309923)) (node (lf 158331889188880) (lf 56630687948871) (lf 139104127590605) (lf 13423149096)) (node (lf 26940786647049) (lf 5436465223) (lf 2072701) (lf 14362214486))) (node (node (lf 22541666164741) (lf 62125695672337) (lf 68725987057755) (lf 3260721)) (node (lf 1237015) (lf 106115557138605) (lf 495453140528414790) (lf 3342715)) (node (lf 15101075617) (lf 119311039013063) (lf 62129856946257) (lf 125356405981236)) (node (lf 8560081976655523119240) (lf 1712209) (lf 17249034479) (lf 917611))) (node (node (lf 110512261111941) (lf 12148170899) (lf 1135030266232520908) (lf 3178821)) (node (lf 1253401) (lf 1581247) (lf 62129454243881) (lf 10200834072)) (node (lf 88253503491431971867082756) (lf 745551) (lf 2023669) (lf 16913006716)) (node (lf 1925307) (lf 1728595) (lf 3252619) (lf 1925307))))) (node (node (node (node (lf 155655) (lf 7315267629) (lf 5839151123) (lf 3178761)) (node (lf 1207006484530044932) (lf 846777897163571364) (lf 1843297) (lf 3162439)) (node (lf 17593863946248) (lf 106115557105825) (lf 7584161833) (lf 13423018008)) (node (lf 99517145063557) (lf 1925325) (lf 2056439) (lf 15302418532))) (node (node (lf 4630814725) (lf 3288719399) (lf 972895731106496662) (lf 3277083)) (node (lf 1771031555610981269512) (lf 101716973658265) (lf 9445746396616225063072) (lf 3342673)) (node (lf 120958896832666) (lf 1613893) (lf 1941613) (lf 14362001443)) (node (lf 6912598055) (lf 14027432133) (lf 2023639) (lf 15301640276))) (node (node (lf 11208302727) (lf 16040452263) (lf 8255152219) (lf 3260711)) (node (lf 945853788618670227) (lf 68723570860085) (lf 9003074085041039229092) (lf 3260781)) (node (lf 1581217) (lf 1468229559387742214) (lf 1135037413930401964) (lf 126455112319016)) (node (lf 468400752277356552) (lf 5302181903) (lf 68727664902236) (lf 15772418144))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 68725718556749) (lf 3244349)) (node (lf 5838675991) (lf 16980123837) (lf 135805189808295) (lf 12886081552)) (node (lf 319523) (lf 128107668906181) (lf 508967238281003056) (lf 138550545711156)) (node (lf 368675) (lf 62128917192721) (lf 140753999085758) (lf 368675)))) (node (node (node (lf 1597573) (lf 7315365933) (lf 6241820755) (lf 3244301)) (node (lf 11610988677) (lf 1098981675319574692) (lf 53332555735073) (lf 3293511)) (node (lf 972865490711134344) (lf 141300197695649) (lf 128108474212521) (lf 125354526933016)) (node (lf 125906229502117) (lf 1794243) (lf 2056419) (lf 1597552))) (node (node (lf 13221601413) (lf 4228243495) (lf 1108003719927611542) (lf 3244321)) (node (lf 114908697059469) (lf 105565532782744) (lf 15504023779) (lf 3162463)) (node (lf 855771900466610318) (lf 1459221259950268420) (lf 68727060930637) (lf 876579)) (node (lf 127004935774343) (lf 14832738501) (lf 8389615675) (lf 917588))) (node (node (lf 11208417415) (lf 8781505959783715618958) (lf 4501428942933745877018) (lf 3244331)) (node (lf 3556974597) (lf 1423205656064065580) (lf 9003074085041038983332) (lf 3260783)) (node (lf 15100813465) (lf 118210990497927) (lf 13503521126143666995278) (lf 138549740404776)) (node (lf 128104984289447) (lf 14027448519) (lf 68726725247036) (lf 15301697636))) (node (node (lf 110511187370119) (lf 797232803100295312) (lf 139103322218715) (lf 3162431)) (node (lf 10268893331) (lf 16980091053) (lf 9076870068535266164902) (lf 117657408552976)) (node (lf 29140078370853) (lf 7969930299079227113608) (lf 1007715) (lf 14362869846)) (node (lf 876591) (lf 123709085573321) (lf 17248821441) (lf 876591)))) (node (node (node (lf 106662426886276) (lf 15906250925) (lf 1761367) (lf 3178773)) (node (lf 9731956871) (lf 3422871575) (lf 53332622835744) (lf 3244363)) (node (lf 972878685320454280) (lf 9445602264933595545760) (lf 893035) (lf 10201464856)) (node (lf 1026915284316102788) (lf 5436448837) (lf 1859763) (lf 15034024032))) (node (node (lf 1543577607) (lf 7449600047) (lf 123709622395033) (lf 3178789)) (node (lf 7674566190327676371080) (lf 8254890043) (lf 55531981545509) (lf 3342687)) (node (lf 104464343285902) (lf 125907840311429) (lf 110016382146554406048989228) (lf 98967321215016)) (node (lf 26940786663461) (lf 15906480269) (lf 16980598971) (lf 126458199326806))) (node (node (lf 1122313) (lf 62125695688721) (lf 1126020867820241050) (lf 3178801)) (node (lf 1243022086067339268) (lf 12685107381) (lf 61029808365607) (lf 3252619)) (node (lf 12953329817) (lf 8486430125394151096454) (lf 16040911023) (lf 12080283700)) (node (lf 128105521225897) (lf 13893165199) (lf 9445872513899808129212) (lf 15772467302))) (node (node (lf 110510650499205) (lf 483379) (lf 15101305037) (lf 3309887)) (node (lf 118207768879239) (lf 12953575611) (lf 7047274597) (lf 15771762704)) (node (lf 55528088969221) (lf 8560262142083443753096) (lf 811059) (lf 1572971)) (node (lf 1925293) (lf 123709085524113) (lf 3187075) (lf 1925293)))) (node (node (node (lf 4630585349) (lf 15906349229) (lf 47834259308566) (lf 3211543)) (node (lf 11745222791) (lf 3355754518) (lf 1013430876934635680) (lf 3178833)) (node (lf 1794203) (lf 1614019) (lf 1941739) (lf 1572899)) (node (lf 2751782919) (lf 7315497029) (lf 16980549813) (lf 1638512))) (node (node (lf 4764917767) (lf 11879702671) (lf 123159866572952) (lf 3309861)) (node (lf 188435) (lf 12819341499) (lf 486445941139456036) (lf 3342691)) (node (lf 158336117121048) (lf 56630151012359) (lf 139104127590573) (lf 11274977320)) (node (lf 216195324652584968) (lf 6376005711) (lf 68727732019293) (lf 138552827412566))) (node (node (lf 22541666230281) (lf 62125695639569) (lf 68725718605909) (lf 3309873)) (node (lf 1677910035) (lf 12953559221) (lf 495453140528414758) (lf 83572547584016)) (node (lf 106113677861009) (lf 114912455614601) (lf 62129856946225) (lf 126455917625396)) (node (lf 8560118005452542083208) (lf 62128917192783) (lf 140754267586798) (lf 1925232))) (node (node (lf 92919001391241) (lf 12550824083) (lf 53332690034775) (lf 3195205)) (node (lf 2214797335) (lf 1564859) (lf 7047274537) (lf 92369177608216)) (node (lf 88255274378863047984037892) (lf 876635) (lf 2056437) (lf 1638595)) (node (lf 128655344124076) (lf 5839167571) (lf 3260675) (lf 128655344124076))))) (node (node (node (node (lf 286727) (lf 4094009381) (lf 14698602707) (lf 3211529)) (node (lf 9731940485) (lf 9002857885867424759972) (lf 53332690051153) (lf 3211591)) (node (lf 101715094462601) (lf 141300197728433) (lf 128108608659657) (lf 10201235480)) (node (lf 125906229469349) (lf 1695939) (lf 2023651) (lf 15436636262))) (node (node (lf 11074084997) (lf 4228259887) (lf 1108004270019068054) (lf 3326235)) (node (lf 2951623176328392572936) (lf 106115288604825) (lf 1859683) (lf 3178845)) (node (lf 990895282853200012) (lf 55531042086981) (lf 68727060930661) (lf 15033172003)) (node (lf 6912532487) (lf 14832771277) (lf 16577781975) (lf 15435874388))) (node (node (lf 13355786375) (lf 12819226767) (lf 6241869851) (lf 3309863)) (node (lf 3556974611) (lf 68723570810925) (lf 8707908163813707907236) (lf 3309933)) (node (lf 1843361) (lf 118211393167559) (lf 1957999) (lf 11275165736)) (node (lf 97318121824421) (lf 7449862223) (lf 68727664902204) (lf 15033303136))) (node (node (lf 92918464454791) (lf 106114751766697) (lf 12839366271999406669900) (lf 3277117)) (node (lf 5838659603) (lf 12685058221) (lf 9076870068535266394310) (lf 13087408144)) (node (lf 417827) (lf 128107668971721) (lf 4169459615997977296944) (lf 1597632)) (node (lf 483373) (lf 12396716473473078771788) (lf 137455464202430) (lf 483373)))) (node (node (node (lf 1204359) (lf 11879686309) (lf 5704933445) (lf 3326221)) (node (lf 13758472325) (lf 1098981675520925860) (lf 53332622934096) (lf 3342663)) (node (lf 972878685320454294) (lf 141300197630113) (lf 128108541313192) (lf 126454038577176)) (node (lf 125905692565637) (lf 1925339) (lf 2056403) (lf 16913031292))) (node (node (lf 13221798021) (lf 3154436111) (lf 123709622509769) (lf 3277089)) (node (lf 97316511015049) (lf 1531963) (lf 1876069) (lf 3211615)) (node (lf 87971266216078) (lf 125907840344261) (lf 68727060930605) (lf 1925155)) (node (lf 95668787273862) (lf 13758931085) (lf 13946297033705294348346) (lf 16912449620))) (node (node (lf 13355901063) (lf 1450033) (lf 14832853203) (lf 3260715)) (node (lf 5704458245) (lf 106115557187765) (lf 1892455) (lf 3285391)) (node (lf 12953329809) (lf 127007083520135) (lf 13503521126143666798638) (lf 12886376500)) (node (lf 101716705222821) (lf 16040730831) (lf 9445872513900345131228) (lf 15772450916))) (node (node (lf 110512261111943) (lf 1466419) (lf 15101305051) (lf 3211583)) (node (lf 118207768879251) (lf 9298023808194401697964) (lf 9076870067985174806694) (lf 123154966773776)) (node (lf 55528357437477) (lf 8560226109437932765320) (lf 1007699) (lf 15033958496)) (node (lf 483363) (lf 114912858284177) (lf 141304224555201) (lf 483363)))) (node (node (node (lf 1089541) (lf 11611185293) (lf 52232641372183) (lf 3227925)) (node (lf 113809185431687) (lf 4228177943) (lf 53332488618016) (lf 3260747)) (node (lf 155037179535378) (lf 9445602264933595480224) (lf 909419) (lf 138548666662936)) (node (lf 1368103) (lf 6241787981) (lf 1728691) (lf 15302459492))) (node (node (lf 2617319431) (lf 4058562945784431820814) (lf 123159866687688) (lf 3195173)) (node (lf 7674638256168252850316) (lf 4228341787) (lf 59930430971973) (lf 3195235)) (node (lf 1318945) (lf 918844288368394372) (lf 110016824881924623630434348) (lf 12886278184)) (node (lf 22542605918217) (lf 8707854109071898083468) (lf 2056411) (lf 14362173526))) (node (node (lf 22541666164743) (lf 26941055115281) (lf 1810525) (lf 3211569)) (node (lf 1243039678253383684) (lf 139100906021045) (lf 56631493189671) (lf 3187075)) (node (lf 15100813465) (lf 119310502125765) (lf 16040714415) (lf 117659824472116)) (node (lf 6789194545579406164104) (lf 16040714383) (lf 9335178535360133824700) (lf 15435956326))) (node (node (lf 92919001325701) (lf 417811) (lf 16980386013) (lf 3326271)) (node (lf 14429642899) (lf 12953575611) (lf 57731273498665) (lf 9664593936)) (node (lf 55528894341157) (lf 647245) (lf 679987) (lf 1925312)) (node (lf 1532079) (lf 1008921229322191048) (lf 3195139) (lf 1532079)))) (node (node (node (lf 106501) (lf 15906218125) (lf 51682885550102) (lf 3277079)) (node (lf 13892706439) (lf 4161060886) (lf 1153045214430691488) (lf 3211601)) (node (lf 14698111123) (lf 1630403) (lf 1958123) (lf 1597475)) (node (lf 6912548903) (lf 5167947789) (lf 16443547829) (lf 16913072252))) (node (node (lf 4765048839) (lf 16040468655) (lf 1794139) (lf 3326245)) (node (lf 417811) (lf 12685107355) (lf 468429893160960036) (lf 3178861)) (node (lf 158336117121040) (lf 56630687883271) (lf 130307497500845) (lf 117659019165736)) (node (lf 468400752277372964) (lf 7449747535) (lf 68727732019261) (lf 125359358771296))) (node (node (lf 9739988966106397196292) (lf 11215841098488869093392) (lf 53332555767885) (lf 3326257)) (node (lf 47830433718291) (lf 139101174472885) (lf 468430992672604198) (lf 9663963152)) (node (lf 123708011454617) (lf 128107668906183) (lf 62129722695761) (lf 12080472116)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 1153058960071049406) (lf 16912449643))) (node (node (lf 110511187435657) (lf 1482805) (lf 53332690001999) (lf 3227973)) (node (lf 1677910025) (lf 1564847) (lf 7584161893) (lf 98966247473176)) (node (lf 88255274414894044026257412) (lf 1486246157188972620) (lf 2007267) (lf 1597524)) (node (lf 1417261) (lf 6107603027) (lf 3293443) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ba1b3c36707ed 0x11fc20c43f78a36 0x160c14745af8676 0x62c1738285850a) (w 0x1f9e0c282848fcb 0x104a3f4c3fd0835 0x7f23f5c5c50ade 0x12923f6c2f705f2)) (q (w 0xebc04847ef8bda 0x17642be85d48fe3 0xb7415182888bab 0x1fce2d284228bb3) (w 0x1fd626f85750539 0x131e263857f0999 0x282266c1990531 0x165427447f78496))) (q (q (w 0x163c2ee47f98b16 0x15dc20d47fb8b12 0x1ffe138829a8ffb 0x3cc400c5a5084d) (w 0x201608c81209007 0x201e07680f10029 0x109621285890855 0x1dea322c6cf0c89)) (q (w 0x1cda404c7c902a2 0x44a405c2a50546 0x12a426d480d8296 0x2046153880c901f) (w 0x204e2d885eb0ba5 0x1b1240ac6d90d25 0x205e35486c58d9e 0x204a40cc5b10ba5)))) (q (q (q (w 0x127a40dc2df0b3a 0x207e0a8881d8bda 0x20863d184350f21 0x1ec2411c4f90ad1) (w 0x1e4a412c7950866 0x20964128431086a 0x1782413c34d00a5 0x14343b8482985f6)) (q (w 0x13aa415c7370ed2 0xd2c214482d8696 0x1bf41508700905f 0x10d43b748319016) (w 0x16c42e848338ed2 0x16941a6842a906b 0x61c3e781fc8857 0x17a440c48378302))) (q (q (w 0x188e36c86229033 0x3aa41cc58b0511 0x99c0fe461d8c3a 0x8cc11782989077) (w 0x20f60a0812e845f 0x20fe22b85250bad 0x202c3a782a70e69 0x194435986989083)) (q (w 0xa22421c1f106fe 0xd3400a484584f6 0x21260c08284908f 0x212e2ce82df0ba5) (w 0x21360a582fb0631 0x194e0f886030ca5 0x12fa427c2fb0269 0x16742e948518aea))))) (q (q (q (q (w 0xe941b9485385d6 0x83c0fe485586e2 0x1c5427f870c90af 0x216e2d8885290b3) (w 0x1daa423c31f108d 0x1dba42ec7a302be 0x175242fc15702aa 0x52c08548618a4a)) (q (w 0x194632881f090c7 0x214a432c14d0945 0x474097486788ee 0x102c08f845490d3) (w 0x213e0a8884e823f 0x21ae0798781100d 0xc6a403c77f100d 0x432436c15505ca))) (q (q (w 0x2054365486f80fe 0x16c42ee487186fe 0x21d636a85f890e7 0x151243bc0090c9a) (w 0x86626184c90432 0xb5e16b82e903f9 0xdfc00488750d29 0x21d6138828285d3)) (q (w 0x12f243cc6d50d29 0x11c422a487b8ada 0x14ec261487d823a 0x9f42da859890ff) (w 0x220e13882989103 0xb6616c82ed03f9 0x12ea176c6030c01 0x6fa300c4130ae6)))) (q (q (q (w 0x2216280860382e6 0x7f2443c3fd0831 0xb843f648898b72 0x222e0a2831b0632) (w 0x125a446c3e50929 0x17e4004488f87b6 0x46c09845f98bf6 0x1e5c293879c8bf7)) (q (w 0x224e02e81049123 0x7f244ac39d0b89 0x46c09348978356 0x21de43b81f09133) (w 0x7c244dc0d10e69 0x15d414c464d8c9a 0x227e2b684ba913b 0x7f234ac69506fd))) (q (q (w 0xb540fe48a1859e 0x228e3bb82d585ce 0x2296209856f0b91 0x229e2db811d08a9) (w 0x1ba2454c53f0989 0x21c09448ab87ca 0x22be137828c915b 0xba2458c53d0989)) (q (w 0x117c20948b388b2 0x17d42f98008916b 0x17d608c81308be7 0x107245bc2c30621) (w 0x148c44448b981ca 0x22ee2db85e69113 0x41245ec05d0dd9 0x53c18848bf81c2)))))) (q (q (q (q (q (w 0x230e08e83909183 0xa7a462c5b10bbd 0x9c414e48c785e2 0x10742bb829c9193) (w 0x188636b86209197 0x179a466c0db0269 0x36c08548cf85fa 0x234e29385c491a3)) (q (w 0x235629782c70b8d 0x120c1bf88150d5d 0xbbe15f82ee902b 0x282467c5b9119d) (w 0x20c08a42438486 0x23662be85e691af 0x230a450c2db1141 0xc7c09a813107aa))) (q (q (w 0x10742b984da9187 0xc5429e87ec91b7 0x23762d882df0ba2 0x7f246fc0890251) (w 0x101c21148e18aaa 0xc6c107828491c7 0xb7c3f088a091cb 0xb4417081fc91cf)) (q (w 0x19f636c867c91d3 0x5ac14248eb8d3e 0x23be2b984de91db 0x129623983f10949) (w 0x452478c46f093d 0x149c2e348f380f2 0x23de2a385dc91eb 0x23e60cb833909d5)))) (q (q (q (w 0xb02477c8ef0839 0x9c14248fb8236 0x23fe2f6831491fb 0x906120804d035d) (w 0xa3c13c823b10ad 0x177a11dc31b0512 0xa3e2d184ef0b1a 0xa2a42bc5a309d5)) (q (w 0x22480c57f0b2a 0x168c27442ed85da 0xb0c17883149207 0x141428187d0920b) (w 0x242625484dc920f 0x4a2476c2c311d9 0x12a426f490b8056 0x1b7412e8714921b))) (q (q (w 0xf6604d83d8921f 0x244637c825d0fc5 0x244e375825d0f59 0x245602280490165) (w 0x245e3ce825d0dd1 0x7f248cc23f1111 0x1de248dc2e305a6 0x247e372891d84ba)) (q (w 0x21e61bf88790cfd 0x149c2968921865a 0x2496282879c9247 0x22240fe82fd0bc1) (w 0x164428e85d0924f 0xb7c18a82890476 0x178c2c285e48477 0xac10b81948bc7))))) (q (q (q (q (w 0x6561eb87f68057 0x90a10bc02d0fe1 0x147c2ac42438092 0xd5618f83548ab3) (w 0xcda1a9c31f06a5 0x14742a14337863a 0x151628e85448a87 0x14da29cc5150a71)) (q (w 0x145429a45378a2a 0x6a60b281a88a6b 0x153a0bdc16302f5 0x145c2a8454f8a2e) (w 0x153628b854c8aa3 0x5f2255c5190955 0x58c0bf417d82c6 0x10ae07c842a82ff))) (q (q (w 0x230a2f2c59b1161 0x145449147f1828e 0x22c62cd88dc8fef 0x222ffc5ff0011) (w 0x17f400445f78bee 0x17f632481f08013 0x7c2324c64b03e1 0x1a441bf41f18c9e)) (q (w 0x193e349837e8c97 0xdfa348c69706fd 0x1a6c1bf46938d32 0x1a5e35c84aa86ff) (w 0x12aa34cc6bd0955 0x1aec255469b8d6e 0xfde36d83f68957 0x1a12336c6d70cd9)))) (q (q (q (w 0x1b5c35646858dae 0x17f636b85fc8d5b 0x18da325c6d70c95 0x1b6433146378db2) (w 0x1ade36c86c08cc7 0x19222fbc6d90bed 0x1b6432746498db2 0x1a6e36c869a8c9f)) (q (w 0x18e230bc6d50c2d 0x1b5432146398daa 0x19fe36a867e8c87 0x1a5a344c6d50d11) (w 0x1b3c31d46978daa 0x1ae636786cc8c77 0x1a2a32dc6cf0cb5 0x1b3c350468b8d9e))) (q (q (w 0x2636780088d43 0x1a420f8c6cf03e1 0x1acc31846918d9e 0x1a0635986808c63) (w 0x1a8a346c6b30d19 0x1acc2ff46a38d66 0x1a4e35986928bff 0x18fa33bc6790ced)) (q (w 0x19e4313463f8cf2 0x182633c86088c4f 0x19aa30dc6790c35 0x19e4307466b8cf2) (w 0x18ce33c86328c1f 0x5232fc6790cbd 0xe1c00a46798f16 0xc861908014870f))))))) (q (q (q (q (q (q (w 0x5218ec31d0029 0x1e2400a46b38e3e 0xc7e18f80148d77 0x52191c3230029) (w 0xe3400a43838706 0x1af639c8014871b 0x52360c7850029 0x1dfc00a46cd8efa)) (q (w 0x1b563b380148d9f 0x5236bc78f0029 0x1e0400a46d98f1a 0x1c7e3c380148db7) (w 0x52381c7030029 0x1d4400a47398f06 0x5637380148ea3 0xe42009c0130721))) (q (q (w 0x441c8400d801a 0xe460b486988023 0x1a6a255c1690955 0x5a434b469982d2) (w 0x1a6e2f588b08d2f 0x1b9e2e685250995 0xa0a3b3c1730981 0x1d6a3bec17310a2)) (q (w 0x1e5a3bfc76309fe 0x13fc3f1478189fe 0x13fc3d647838fa6 0x13fc3eb47858f4a) (w 0x1740e2478789ea 0x178c10889188f13 0xc6418a85e10423 0x1e223c5c5a505f6)))) (q (q (q (w 0x5cc141478984ba 0x22c1f980ba8f1b 0x23d42b8878c8f1f 0x22c6137829a90a3) (w 0x4a2461c67b0655 0x171246ec2850056 0xba248cc4bd0ada 0x125a200c40107fe)) (q (w 0xac4421492387c2 0xa140b584be9253 0x21da495c4130ae6 0x1782496c19b0342) (w 0x151c2b2492f8b62 0x8ee2ce823a9263 0x125c1f2814f0dd5 0x16441444933826e))) (q (q (w 0x8ec49984570ba6 0x24ce2ce876b05be 0x24d6134826503f9 0xac0e280550175) (w 0x17e249bc1b302d6 0x17ac3b5493981ba 0x1442499c9331277 0xdfa288c4ef0696)) (q (w 0x45a49ec3dd07c2 0x16442eb40c18182 0x224045828d0a86 0x45e2ce81290056) (w 0x15aa49fc19f1211 0x23ea41fc497107e 0x24d42da894184f2 0x250e17d85b5862e))))) (q (q (q (q (w 0x1592174c0dd05d1 0x16c441a852511ee 0x23de3c2859d0b4a 0x12f4253851109d1) (w 0x14460d98197036a 0x5d44a2c27510ed 0x14424a3c1c10532 0x1e9c2d385470aba)) (q (w 0x14463d28785033e 0x15d44a381bb0979 0xa7c14c80e101ba 0x1e943c2855d0a22) (w 0x96412987a90e46 0x252617d83168a23 0x23dc489814f049e 0x6cc07d893b055a))) (q (q (w 0x23de17587a11266 0x24ce28a85170ac9 0x24ee0b28163037d 0x5d40ce80c910ed) (w 0x252e0e281c302de 0x21f62d9840710f9 0x9ec20480f70189 0x21c36080c58232)) (q (w 0xadc15c844c929b 0x1004176894b127a 0x33c064819d0332 0xf741f081030386) (w 0x13ba15bc48d0916 0x3f414d444d8696 0x3f4458828c929f 0x1a4c36385389163)))) (q (q (q (w 0x674200841292a3 0x7140e181750972 0x32407082ec92a7 0xbb24aac105019e) (w 0x3244aa805b00ae 0x255e13b829a92ab 0x5ac458495981ba 0x1164209495b838a)) (q (w 0x257e2d2892e92bb 0x115c430496185e2 0x256a430c4970ad6 0x258e2ce895b8206) (w 0x70c14a84b50af1 0x19424b2c105038a 0x6640db84bd0a56 0xa6c14f857504ea))) (q (q (w 0x259402b80ff0bfe 0x104c22480cf065a 0x24f422c83ff0926 0x21844aa83e10d06) (w 0x178a430c95912c6 0x15942a3886105e2 0x24cc2ce88350a4a 0x14142f588f71276)) (q (w 0x259e1d8854290c3 0x25a62f385470ad1 0xa6a4b5c2f1056e 0x25ac4b1496d8aee) (w 0x1db43b885a50b62 0x25ae258857892c7 0xa242a3826f0aca 0x104c224832d0bce)))))) (q (q (q (q (q (w 0x1a0c49e84590926 0xf841ee89550802 0x9bc14d82f10b16 0x2594144805701fe) (w 0x104c22480cf065a 0x24f422c83ff0926 0x3ec15689550d06 0x20fc1f085050366)) (q (w 0x21842ce85b112c6 0x141447b89331276 0x258e04a813490c3 0x257a4b2c45f1245) (w 0x25c62f5896f85f6 0x12ec25e81750655 0x25d60a186e492e7 0x12a44bbc19f09bd))) (q (q (w 0x25ee1a387f292f3 0x1b524bec3dd092d 0x25fe00680110026 0x2ea430c2eb10c1) (w 0x1bcc38f8981810e 0xd2c1a6835b06c2 0x261608081c09307 0x5940b38163053a)) (q (w 0x26260ce829c930f 0xa6c067819d1289 0x2ea4c5c959053e 0x26024c6c08700ea) (w 0x1b9415686d511fa 0x10b407c892f0bd6 0x263e12781b3018a 0x16944c8c5eb125d)))) (q (q (q (w 0xce41a589790ee6 0x1b541f9800c9327 0x147c1e780f90dca 0x24bc2f3842d0bd6) (w 0x31443e898f0b62 0x165c1568288931f 0x1694497898f0bd6 0x9742ce81b31326)) (q (w 0x1a404a8826931f 0xd2c3f2842d0642 0x1ddc156877303fa 0xbec17f82fd0dca) (w 0x209e0d980c50b4a 0x209a4c9c5250ac5 0x4044a38197033e 0x25644c580db01c2))) (q (q (w 0x141407d898f05e2 0x4dc12e825904a6 0x1e6c2f58942904f 0x4dc4138769122e) (w 0x2522413c505130e 0x250e3ba89178bd6 0x250c41389710ee1 0x2ea413c137049e)) (q (w 0x21c03a800d07de 0x251e07c89629287 0x45e4a18479022d 0x93c41389170ed9) (w 0xbac09b88f710c2 0x250e1278916904f 0x263e28a85170ac5 0x58c0b484bd0e51))))) (q (q (q (q (w 0x265e1e38562932b 0x11642eb837f0a4a 0x125c24a845708be 0x1a401580ba9333) (w 0x31408b86d5050a 0xf6c49e8769087e 0xab42d889551332 0x1b943bb871d0eea)) (q (w 0x16740d980fb12e2 0xae282825d049e 0x974015897112e9 0xae41388f710c2) (w 0x1bb40a789430ed9 0x218412e802b0eda 0x38449c402b85d6 0x362413c29d022f))) (q (q (w 0x7040ba882704ee 0x149c25d48278c2e 0x23de230849690c3 0x145428d85c70fbd) (w 0x250e33082c89273 0x266e15a89998bfa 0x149c23085cd0b8a 0xad4329893c933b)) (q (w 0x17342e284970b56 0x149c2308918933f 0x268e0ac89109343 0x58c39489a10e65) (w 0x2cc0958120934b 0x3e436b8075010e 0xfcc4c649a7818a 0x26c08e86d7001a)))) (q (q (q (w 0x269c09a8131012a 0x1e7c48882fb018a 0x26a609b824f0fc2 0x17142b880fd0539) (w 0x11844d08527036a 0x33c06485f89357 0x16b414e864d033a 0xac44cc49ad8ae2)) (q (w 0x262c4d685c91333 0x26be1d882209317 0x7f400681290316 0x47408d86c1129a) (w 0x4c404a809b0132 0x26c606287cf026a 0x26c43e680db1315 0x11844d586f105f6))) (q (q (w 0x93c13f81371352 0x269412c825304ba 0x4d404a86d69353 0x269c4c682fb018a) (w 0x93c24b83db1346 0x62c11049ab9222 0x46c36b81fd010e 0x4d409880950132)) (q (w 0xbec06289a70a4a 0x24f424a83c70ac6 0x117c22c837f1346 0x1f843cf89111356) (w 0x24f24d1c24f0fbe 0x171428d89ab8b56 0x268c23084970ac2 0xb744d289a912aa)))))))) (q (q (q (q (q (q (q (w 0x6d4413864c9347 0x246415a89a58376 0x23d24d4c5cd0b8a 0x14442f385a91332) (w 0x26a424685630a8e 0x964129850505f6 0x1e9429387a90e46 0x269425e49998b4a)) (q (w 0x24a24d2c56d0b5a 0x12542b18511078e 0x1c8c12c82530a0a 0x8c2fc45118f52) (w 0xa640da819d0982 0x194c13a82b112b2 0x14441ee893d0d2a 0x118c22d89a511ea))) (q (q (w 0x1ea42938999133e 0x268c3d787a50e46 0x964129850504fe 0x26743b545118056) (w 0x1dec3b8871d0eea 0x9fc12982590a22 0x40c4a945118056 0x15a424783c71253)) (q (w 0x266629489331276 0x14a449d83dd1251 0x256a494c9331332 0x159415b854711b2) (w 0xade499893b0ad6 0x10b419c89791305 0x24d42c789a7084e 0x15a42a388cf0bce)))) (q (q (q (w 0xbec15b8929091a 0x1be416e80c50b4a 0x4dc3e987e10f3e 0x192c4a142b78272) (w 0xf842d582b511b3 0x15ac2e685c507ba 0x24cc4d0852702de 0x9c059492988c2)) (q (w 0x2534090828d0256 0x16444d880f90d82 0x233c2f389350afa 0x169416e80c50f9e) (w 0x7c4339497985f6 0xc20f8c2b105e6 0xd941b486c1129a 0x13ac216842301f2))) (q (q (w 0xd2c062857f0b02 0x7c44d685c8929b 0x22444a6895b052e 0x4e437884610a5e) (w 0x65c0e2816b0b4a 0x70c0cf87cb0332 0x151c2b2893b0206 0x24a437882dd12f2)) (q (w 0x9fc09b8139056e 0x194215bc5051266 0x6fc2bc819904ea 0x104c2ff84b90962) (w 0xffc224805b00ae 0x125c1ee893d12a6 0x14ac4b2893b0926 0x15a41e384948a57))))) (q (q (q (q (w 0x1bc6499893d06fe 0x15f42c889370519 0x151c46785e7126a 0x15940a282fb0df2) (w 0x125c29583db07ca 0x25542d286f108b2 0x1f844b282dd0192 0x14ae499893b0fa6)) (q (w 0xffc20980cf0659 0x24a44aa86830de2 0x14ac230849707c2 0x24ec015827f056e) (w 0x25ca15bc5050a22 0x14ae2b685ab10f2 0x5bc16481eb0aa1 0x13bc0cb81bf0df3))) (q (q (w 0x12a43d385a70696 0x19ec3658973094e 0x24f4325864f0cd6 0x14ac47a85c508b6) (w 0x1e441ee83e10a8e 0x1e94293856b0aca 0xac13f82b70f5e 0xade28285111266)) (q (w 0x9fc3bd89290ee1 0xac28882b70ed6 0x146c4cd42b78a0a 0x1712288c5cd0b8a) (w 0x16ac40a48798a36 0x16c19548918b92 0x12a437c81c50982 0x19ac33d86cb12e6)))) (q (q (q (w 0x1234378864b0c9e 0x14ac47a85c508b6 0x15ac2b283dd07c2 0x15e2295c9330a4e) (w 0x16942f346f184ea 0x144423087a08df3 0x1c9413f825304b2 0x14aa499c7b30a4e)) (q (w 0x1ecc3de89331252 0xac282827f056e 0xade2f588348057 0x1de4175859d0a4a) (w 0x15c44a7452b8fc6 0x4dc17589169253 0x51448b49338ef2 0xdfa48bc24f05d6))) (q (q (w 0xa1249bc77512aa 0xec0e0494d855a 0xaea4a9c057020a 0x7041668651052e) (w 0x17412b8251020a 0x17fc33386a507d6 0x15d44a9800905da 0x3244a6816b097a)) (q (w 0x24dc1be844b0892 0x9fc07d82eb122e 0xca419389950366 0x124c1de852b0c02) (w 0xac1278933092e 0x14ae0a289488897 0x112e015844b0fc5 0x98429b86b70cad)))))) (q (q (q (q (q (w 0x192c35f85368d6f 0x24ce02d81c0922f 0x1a04130832b044a 0x14dc36486c70cbe) (w 0x197e10284b9073a 0x81448bc515122d 0x9842fe8654926f 0x253601184c09293)) (q (w 0x112c4adc02b0f59 0x15d40da82988897 0x14da4bcc4bb0982 0xbb43414983840a) (w 0x3624ccc0230656 0xa724cdc5f30c2a 0x25324cec1050372 0x1abc241494d82ea))) (q (q (w 0x5ac457499f8bee 0x269e28c84bc9347 0x26a628f824505ad 0x26b61138225053d) (w 0x262e10280fd1316 0x80c49482270a21 0x262a494c5cd0b8a 0x9fc4c389290a2a)) (q (w 0x2524159894e9253 0xa624a7c20503e2 0x26940da898b844e 0x171448c82030ae2) (w 0x253c2e449a58b9a 0x253e10289490b5a 0x5d416485f90cc9 0x3842b881c10b92)))) (q (q (q (w 0x256414f82990202 0x4060f58227044a 0x261c4d28205129e 0x21e628a8878934b) (w 0x9fc09c89291349 0x58c0e0492990f2 0x14c41f549a582ca 0x19742d686a30b8a)) (q (w 0xef443c82611292 0x26ce10185cc9363 0x1a841f549b58a66 0x21e444882c90cce) (w 0x1802350c497077a 0x1a82448c531064e 0x125c4da89b103d6 0x1a8c1f546a19122))) (q (q (w 0x1a840f482610cba 0x224424b83bd136a 0x70414a85788cbb 0xffc20984b90962) (w 0x269440a85110b56 0x197402e8251020a 0xef44da88791122 0x227c2e2465d892e)) (q (w 0xfaa350c531072a 0x19743d646a391d6 0x112c015827f1252 0x21e44a785108cbb) (w 0x26d408048eb936a 0x124c4c3813911d6 0xac13f844b0cba 0x112e01e84de8203))))) (q (q (q (q (w 0x197611582251211 0x9d42fb80e11339 0x23ae13089490cae 0x136a494c4a90979) (w 0x25e24a7c3c1078e 0x260c4b949879306 0x5d417686830d92 0x12f432f84be92e7)) (q (w 0xa64070857512e6 0x89c1128959053e 0x266436489868cbf 0x25ce4ac817505da) (w 0x5d408280bd05d9 0xec22549878376 0x26c64c184bc8897 0x260a4dac3950655))) (q (q (w 0xbc414c49b78732 0x26ee15c82f29373 0x24ca4dec4a90975 0x1afc36485f3130e) (w 0xe6c1d084c09267 0x1aa4064846a930f 0x26fe34a86910bf2 0x17da35bc2050d6d)) (q (w 0x270e07089c181ba 0x146401182e91339 0x265425e84c10aea 0xba64a98987126e) (w 0xb7c14685910ba5 0x194c36449c58b3a 0x3624e3c5151306 0x21405349c988b2)))) (q (q (q (w 0x1adc36483c90c1e 0x11041d08983126e 0x1f7c40d87748c1f 0x272e2f58778926f) (w 0x17e4053860d0109 0x41405e80e111d6 0x5d41008457126e 0x24dc40a83c90376)) (q (w 0x1224220848708ae 0x18543568482939b 0x11041bb845f01b2 0x4144e680d9817a) (w 0x9fc0ba84890376 0x10442ba84ba939b 0x24cc4c189730532 0x41405e81b501c2))) (q (q (w 0x3644e682270376 0x9fc0dd8175020a 0x110440a40d98912 0x1adc00f80a692e7) (w 0x10444cc460f8c1e 0x1304102860e939b 0x2f44b983c9139a 0xaea307c987020a)) (q (w 0x270432b4973859a 0xbcc14c49cf84c2 0x79c06e85f90ce2 0x12f42ba899d139e) (w 0x16c02e81b90d6e 0x121c22b89370c1e 0x3644c3848912a6 0x15d449989b08c1f))))))) (q (q (q (q (q (q (w 0x89c112829912b2 0x3644a989870c1e 0x209a06cc7310912 0x195c32c864f08b2) (w 0x115c49b827f04c2 0x6d40dd82010272 0x384459865e8c1f 0x183c11389ad12b2)) (q (w 0x5d409c8457126e 0x195c4e1829c8c1f 0x195e4a4826104ea 0x8ac30783450795) (w 0xbb4347865d0452 0x26b4070822712b2 0x4e410081b50cae 0x5d42468457126e))) (q (q (w 0xe6c1d089788453 0x5d432b82270452 0x115c49b8201036a 0x272c3f142298272) (w 0x1adc20884c0868b 0x26144d643cb930e 0x8a43d683cb044a 0xac08080d90272)) (q (w 0x8a616e828481b3 0x266a1e5c3a10975 0x18644e4837f08be 0x37407082ed0012) (w 0x27143f1460f820a 0xd1422b816b0ef2 0x9dc4e684be8c33 0x261c4a9899d0aea)))) (q (q (q (w 0xaec33582cc8caf 0x8144c189c70d92 0xba44a68447088a 0xa5c11289870c1e) (w 0xb3632b81c1052a 0x1b0c4c189cd0981 0x3744c389530bf2 0x205c23542e98cae)) (q (w 0xba4067894d1306 0x24dc13f82cd06f6 0x23aa166c98708ae 0xa6411382f303ce) (w 0x19cc4c184bd0aea 0x1740dc80091266 0x195c06e82cd00b6 0x36430c8953130e))) (q (q (w 0xac0808457126e 0x1ccc40d871c81b3 0x366080845701b2 0x112a166c34b09cd) (w 0x14544d342e98952 0x11ae44f85c6888f 0xc72307c0bd1335 0x11843d64619805e)) (q (w 0x366015810101b2 0x22fa080c40d0af1 0x840e0465780ae 0x4c00886c08cbb) (w 0x8144d9465f801a 0xac06c87d08d6f 0x1b0e2f885e081b3 0x205e0ba805b0389))))) (q (q (q (q (w 0x70c082803b0c1d 0x16743d7460f9276 0x1dec1a2885a904f 0x204c3f1485b88ae) (w 0x16743f1489f85ba 0x256c230885b113e 0x25fa42dc4570056 0xe64300489f8eee)) (q (w 0xac414d48b3872a 0xa6c158894a917f 0x104c452857701fa 0x21e40cc85110972) (w 0x40c0e2816f0386 0x26d41ca86a291d7 0x17242d584828d47 0x17dc15889588907))) (q (q (w 0x24ec48c85330592 0xa7a499c663102e 0x6dc16482b11382 0x24ec13f893302de) (w 0x120c3318057102e 0xfac34f869d0d5a 0x1a8424983bd00ba 0x9fc3074483892e)) (q (w 0x1f8a241c8170906 0x2fc14d82f112be 0x1a7c2fb89c1068a 0x267a307c3bd07d6) (w 0x15d40db829d01ba 0xde41cc84bb0982 0x1a8c02b893b0c1e 0x183e40b83bd00ba)))) (q (q (q (w 0x1a7628a85190975 0x20a234fc2df0f5d 0xa342c58591068a 0x1a7c0e2816b104e) (w 0x125c24984830c1e 0x216c06c802b0ed6 0x183e13782888907 0x66404980850149)) (q (w 0x1740e281c302de 0x17cc1f586110c16 0x195c06486a50bee 0x22cc1de80cf12aa) (w 0xac49d84970926 0x296241885b01b2 0x1de21f5c96f0fc5 0x23ac3d644838056))) (q (q (w 0x29442d802b04fe 0xfaa052c0d91276 0xac05280d9868a 0x4c18f40a58906) (w 0x29401587d087d7 0xe541cc87ea814b 0x1a7e23084928907 0x1722052c9070149)) (q (w 0x4436d46a18b56 0x1a8e3dc8013001a 0xae01580a50f75 0x104a052c58d0bcd) (w 0xbec2f146ad87fe 0x205e0a783168db7 0x13dc49f83c309bd 0x2572413c19f0952)))))) (q (q (q (q (q (w 0x15442b2485b87fe 0x23ae293856a9167 0x10b2499c3e3092d 0x18024a5c0db0672) (w 0xfaa300c4610a4e 0x1b621a6c347069a 0xfae3ee80130022 0x4824a9c5ab0b89)) (q (w 0xd2c2124955823a 0x139c12281ae92b7 0xa41b5495d89d6 0xb0c2e6402986e6) (w 0x25be124855892bf 0x1d419883f306d9 0x25fe204832092f3 0x1cf24c2c63f02f5))) (q (q (w 0x59c14e499d88c2 0x253c24a499f82ca 0xcb434086c6929f 0x83401185358a6a) (w 0x14c419387ea8d8f 0x26c60d3829c934f 0x194432685ff022e 0xefc1dd84da9367)) (q (w 0x21c36a494f929e 0x270605c80bb012a 0x5ea4e1c16b0515 0x6140f049c58412) (w 0x179c2a384dc9393 0x272e2e485a90ada 0x2824e6c3ed0945 0x4be098812f048e)))) (q (q (q (w 0x17b43f682db11c9 0x273e29284c691cb 0x27463a184ff0e95 0x15aa4e9c5eb1189) (w 0xf9424b49d587ca 0x276611f826c93af 0x276e08780430229 0x27762f9867b0659)) (q (w 0x4d24efc0db0fd1 0x12b426249e18142 0x151c127856493c7 0x178c11f88e893cb) (w 0x222c0a282fb062a 0x53c49a83109117 0x27a60b5891893cf 0x12f24f5c7e90e79))) (q (q (w 0x2512279c4a909e6 0xa7c14d8959034a 0x5940b38298928b 0x27be03b811493db) (w 0xa14144827b0c31 0x178c12581348c33 0x27ce0c3828c93e3 0x168c2a9834909cd)) (q (w 0xa940c3828493eb 0x27e615a86f093ef 0x13a24fdc5a70599 0xb942ea49fd838e) (w 0x20be2d3882e93ff 0x28060c382a10509 0x1742501c50712b9 0x14f42cd85b105c6))))) (q (q (q (q (w 0x281e23b8818940b 0xbac40c4a0985d6 0x21be0a4886e9417 0x109a506c2f10631) (w 0x10b2507c423009e 0x25bc2f04a1181f2 0x4e4446496f8bba 0x284e2b8829a911b)) (q (w 0xc36086830d0221 0x215a50ac2710af1 0x285e1a784ad035a 0x28662f7815f093d) (w 0x1272215c42f0855 0xb745004a1b87e2 0x287e06d8130943b 0x1512510c1870515))) (q (q (w 0x12b42644a23843e 0x289e1e785e2944b 0xdb2514c5b10bad 0x51c24e4a2b80f2) (w 0x28be10e8544945b 0x104a417c409105d 0x1b40894a3188c2 0x28862cf8a209467)) (q (w 0xa7251ac0830225 0x4c3674a378ffa 0x28e63d58011001a 0x25fa4a0c2fd1281) (w 0x169c212842706a2 0x61c13c828692ff 0x20ee131883a9477 0x139a51ec3fd0839)))) (q (q (q (w 0x11041bf4a3f8b46 0x168c2764a418742 0xbe017819289db 0x1e2a0c9c3ef07b1) (w 0xbb21ecc5ed02a2 0x22923c5c0cb01a6 0x4c38148a588c2 0x290e389800d0022)) (q (w 0x163c2c485e90bc1 0xfb41f880108b13 0x3943fe829a948b 0xaf615e81fc8ffb) (w 0x291e2e985cf043a 0xfae3ee800d07d5 0x171c01082ed1481 0x238a524c2830b92))) (q (q (w 0xb1c2e44a4b8b4a 0x14fe29f84ca949b 0x51418b88fb1075 0x5f2527c5950b1a) (w 0x17fc31c80e91312 0x1732528c6510c9a 0xf5c2ac4a538412 0x294c141424b8496)) (q (w 0xfc20e4559858e 0xd0a529c0e9053a 0x9ec3594a558776 0x296619c841e94af) (w 0x24ea52dc5271329 0x149c48c4a5d84ba 0x25864b089ec94bf 0x1862530c5970515))))))))) (q (q (q (q (q (q (q (q (w 0x13240d581ad05ae 0x1c7230cc4ad03ba 0x3943924a638546 0x59437d8961053a) (w 0x298e531896182ce 0x1862532c2f113d9 0x1cac3948083030e 0x13e427f87210e32)) (q (w 0x167439784f10a0a 0xc4a30cc73114c6 0x24ec127871d05be 0x18644f682f114c6) (w 0x1494175883494c7 0x16740b48163097a 0xbac4fb46198c32 0x1ca4531871914cf))) (q (q (w 0x1c7230cc9610c32 0x267a30cc6190bd6 0x12b4166496181ca 0x298e2a385e2859b) (w 0x179c534c58f0859 0x29b62c7842694d7 0x5a40b383fd0af1 0x1782538c72314df)) (q (w 0x13f426e4a738b46 0x1c9e247872694eb 0x228414388fd14ad 0x7640f081ad0356) (w 0x295e38e82a10e5e 0x29de38e81450621 0x1ccc39484ff14b5 0x99c2a24a5b8c32)))) (q (q (q (w 0x13142648a57065e 0x296c2cf84ad030e 0x1c7430c850b0e62 0x53c09a4a578e42) (w 0x27b452e82f10dbe 0x13ac4ae804d0092 0x141452d84ad0a0e 0xd2c2d3871d0e62)) (q (w 0x295e52b87190e42 0x257252ec5a312b9 0x42c1b0808300da 0x168c0a582a3021e) (w 0xa7406d80e50df6 0x1c740b381650a0e 0x296c2568a570e4a 0x28ea1b0c7210e62))) (q (q (w 0x2576150859f059e 0x299438e82dd14ed 0x1c744ae883b0542 0x53c36f4a3b8e5e) (w 0x2694127805d0622 0x1cac27e871d1276 0x26409a493b86c2 0x269402e86df029e)) (q (w 0x267c49d80db1142 0x1cac27e871d0e5e 0x1b7e51d871906c2 0x15406d88630e39) (w 0x1c6427e899f134a 0x1cbe1b0872b1476 0x1cbc37d8a650dbd 0x1a3c33b82f28dbf))))) (q (q (q (q (w 0x137426f83c30682 0x5a4003816513da 0x1bec4b081ef03d2 0x13f438e86df0546) (w 0xd843958a3b0e32 0x16ac1ff85788dbf 0x1c8c1a086870c9e 0x1cb40038167082a)) (q (w 0x186439989950a62 0x5a426f84dd0786 0x1cac36f872909ea 0x153a003c16506c2) (w 0x1cb40f485ab10e2 0x1ccc4ca85270a62 0x137c26e83c30c32 0x1b7c39484f502d2))) (q (q (w 0x29c40b283610e56 0x158a003c0070e4a 0xd3c27543418a8e 0xea42614361835a) (w 0x17b420b872687ff 0x93c2a8831709be 0x5a40b2856b0ac6 0xddc241873103d2)) (q (w 0x19cc33e86b9065a 0x52c20984bd0cde 0xb0c2e085bf05e6 0x59c53782830e3a) (w 0x7a40b481630006 0xff4003871b03de 0x1c72001c2f10e46 0x20c0a0810b054e)))) (q (q (q (w 0xc39885050e32 0x59414e80db13da 0x1bea001c72102ce 0x1c8c001816981a2) (w 0x1c6a001c0070e36 0x150a30cc00701a2 0x166c33ec3b5043e 0x1b7e2e985d50252)) (q (w 0x10da393c43511ad 0x1cb6087810b0106 0xb2c330866d05e5 0x7bc0f481e513da) (w 0x1c6c0b182830006 0x127a001c167000e 0x20c08641e5829a 0x7be19c837083d3))) (q (q (w 0xdc2336c2a713dd 0x20ba397c33300f2 0x3d4212473381de 0xd2c39787330d66) (w 0x1c92359c0030e4a 0x1c82397c00301e6 0x1ace28187290d66 0x1c74394c155062d)) (q (w 0x20be17882c3049e 0x1c6c438c0d10e45 0x1bea46bc6fb000e 0x20bc4f6487190e2) (w 0x27b44828282905f 0x1c38d816302ce 0x20bc0df490582aa 0x241415387190a0a)))))) (q (q (q (q (q (w 0x1cc40b181650506 0x1c740b380070e36 0x1c8c003871b02d2 0x1c84219887082c7) (w 0x1c38d80030e4a 0x1c840a081e88007 0xc30c86fb0e5e 0x1acc39540078e46)) (q (w 0x1c6400184f109fa 0xc3438e4165800e 0x269402a80030e5e 0x235c003871902c6) (w 0xc0b288d68007 0x1e1da8a228007 0x28120b1c561136d 0x10cc39941658bd6))) (q (q (w 0x5a627a890c82cf 0xba2186c4f51211 0x145452042e989ea 0x1ace1528a208c33) (w 0x269a37dc4f51251 0x14544a8471988ca 0x1c7627f88608e37 0x1b0a390c1431381)) (q (w 0x5142da46c38b46 0x1ace13d86b28b6b 0x2242391c4f7127d 0x1194241472588ca) (w 0x1cae2908a4e8907 0xdfa2dac2e50b69 0x12fa397c45908be 0x4a2398c4a902e6)))) (q (q (q (w 0x21da33ec5d50cfa 0x89c15880bd0896 0x220c14e81bf0506 0x1cce001819f04e2) (w 0x1ccc0df82030505 0x145c00c819f04e2 0x67c27b81c10e46 0xc4ee47338952)) (q (w 0x21862f48872905f 0x21c620280df0839 0x21de15882b30531 0x89c448c89d09b9) (w 0x17ac539489d8456 0x1f3c32f48d78b62 0x24162f589fe8cbf 0x1202486c0df0835))) (q (q (w 0x24fe327893b8d5e 0x10b2294c5290975 0x4d24a8c5a5080e 0x117420949618282) (w 0xbb4417899586fe 0x9dc14e499f8006 0x104a4d3c0e7134b 0x15424dbc465112a)) (q (w 0x185406a49c18462 0x1cb24eec0030be6 0x8040bf49ed854a 0x2816077810e93df) (w 0x1e72510c0e5146d 0x15542f34a238f02 0x21ee43d88f49477 0x168c277851f11c1))))) (q (q (q (q (w 0x29061f2879c91c3 0x4400680130029 0x3a44ee46f58dea 0x10b2527c0e501ce) (w 0xfb42504a578b4a 0x15a4102871a94b7 0x86c15e471b8ac6 0x20f40918125048e)) (q (w 0xec075421b8262 0x1092075c29b0532 0x238a023c043008e 0xd0a123c5a70696) (w 0xe5c24942bd8d1e 0xc496483d892a 0x17ce00185f291c7 0x17da004c0030011))) (q (q (w 0xc20045f78006 0xbb600182ec8803 0x17fa2fcc0030bf1 0xc32845ff8006) (w 0x194e00186528ca3 0x17f2326c0030c99 0xc32445fd8006 0x144600185108c93)) (q (w 0x2522421c0031085 0xc4df492d8006 0x266e001899a9293 0x271a4ccc0031331) (w 0xc0f849bf8006 0x45e001811683e3 0x25124d9c0031365 0xc52449458006)))) (q (q (q (w 0x1e2e001878a938f 0x6a2001c00314a1 0xb32524c5ff0c8e 0x17fc32842cd8a0e) (w 0x29963c5837e94a3 0x18f2537c5f30c09 0x1ce2538c17d0bfe 0x1f14009800d0022)) (q (w 0x29e6176837e94ef 0x20c41278817121d 0x205e38a82890aca 0x29ee14e857509b9) (w 0x149416f859d102d 0x151c38a84f90b16 0xb7c2ce82b70bd6 0x178c46b870f1322))) (q (q (w 0x1c3240bc2fb0bd6 0x160c29285270996 0x14c44214a7d8b2a 0x17242e685ad0b56) (w 0x87c10e81288a63 0x192c353846694ff 0xa0c0108a7088cf 0x29c615188f28d4f)) (q (w 0x1a52540c0bd13b9 0xb02541c47f08fa 0xa6a542c58d0b2a 0x1f72543c27101ca) (w 0x2440904a8989fe 0x43c33c807f0186 0x1c4c47989db022a 0x276e1c281f501a2))))))) (q (q (q (q (q (q (w 0x115c23085d50fc1 0xd5c2634a8b8a3a 0x147c27484e7038e 0x13b2546c5210a3a) (w 0x131426181c706ae 0x147428f8a8d0af6 0x17f433d41c78a42 0x7420889b50462)) (q (w 0x714260856b0aca 0xb1c1628919110a 0x26d60b9852710a2 0xa6a546c5270981) (w 0x2a3e02a827111a2 0x148428f81d313f9 0x13a402884e683a7 0x27f6290851f00a3))) (q (q (w 0x2a4634a86890685 0x174241cc57b1071 0x2a4e28e85230b3a 0xa6254ac19f0385) (w 0x1f7254bc271033e 0x16042164a9989f2 0x147c29185e69537 0x2a7e17d857b153b)) (q (w 0x276c550c2850ec1 0x133c28783650f56 0x6fc0b584c50996 0x1f7427d85210a3a) (w 0x67c3a443658e92 0x1f3c1278a9f06ca 0xd96187830b060e 0xbec287c51f0bc5)))) (q (q (q (w 0x210a1b2c36513b7 0xa8c1454a9f8a5e 0x6fc0b581730ec2 0xa1c3b04aa3849e) (w 0x67c0df816b02e6 0xa1e27b857b0b16 0x179a552c19f1441 0x1d24183824f050e)) (q (w 0xd94291851f05f6 0x1d82143c9db0616 0x178a1b2c7ab01a2 0x2a9e17d851f0616) (w 0x274c2bd82e50ba1 0x147c17d851d0bd6 0x17b42874aa98a46 0x149c2b583e50f8a))) (q (q (w 0x1bd41278aa90fc2 0xe141c7838b04d6 0xbec54c82870fba 0x2ab629389d49557) (w 0x1f8447385eb1525 0x11843d54a9383f2 0xe2c53b848f155f 0x42a558c38f070a)) (q (w 0x7e409a80a100d6 0xb141414ab38716 0x5c41c817d0ec2 0x2acc07680f10cf2) (w 0x179c421863904ea 0x1524558847d1506 0x208c296852f0a96 0x147c0d985130ad6))))) (q (q (q (q (w 0x17b453b83e50a46 0xe3c1c586f50a1e 0x148c37c4ab1870a 0x2ac43dc4ab38a3e) (w 0x2abc24b4ab19566 0xf945588a430272 0xc1c18785ed14ee 0x9ac37a824f0a1e)) (q (w 0x1f741c2838f0716 0xbec54c8aa7050e 0x2aa43f042879556 0x168c2ef4287850e) (w 0x12402681348a1f 0x1bd617682bc8093 0xbec28f85230a1d 0x1e6a54cc2870faa))) (q (q (w 0xa1c3ea8aa78a16 0x2aae51e87aa9553 0x197c0b581731541 0x2a861c58385071e) (w 0xd2c20788b90f71 0x115c277892b0672 0x3443b088dd1072 0x2a840df81970f56)) (q (w 0x147c12785070cbe 0xc3c18583070a42 0x290c27882870faa 0x1d241c2838b071e) (w 0x24ae554879b1532 0x6ba54cc5270ac9 0x15dc45c4aa193fa 0x3945554aa9853a)))) (q (q (q (w 0x27ec3dc84e70672 0x1e6c2d1851f0a42 0x290c14387d51256 0x24ae1c2838b071e) (w 0x131c261857b03a5 0x29da0e9c5210a3a 0x57c18783051516 0x74c1928413022a)) (q (w 0x1eac1538083038e 0xe3c14387d51256 0x1e6a0e3c3850716 0x15ec26241d393f6) (w 0x5ac0b984e90f9e 0x147c0e181c5032e 0x130a187c5210a3a 0x7d4017c4c5005e))) (q (q (w 0x240a545c5210a3a 0x1f54481c51f0a42 0x15ec5504aaf850e 0x1ee2550c7cf098a) (w 0x1eac4fd81c707fa 0x14143cd87cf0e92 0x148414387d51512 0x168c4e941c78a3e)) (q (w 0x218e06d88629513 0x2ac60cb8271053a 0xa9c3cd80831206 0x240e14387d51256) (w 0x6fc442816b1541 0x1d2428e81f9032e 0xa5c55548858a42 0x1ee42768339151e)))))) (q (q (q (q (q (w 0x147c29084e90b4e 0x17444da87e0951f 0xa0c1618a8f0616 0x197c1388aa302e6) (w 0x13a43fc857b1516 0x9b40ae830f110a 0x1f740e389030e92 0x147c29181f5049e)) (q (w 0xe3c1c5838503f2 0x1f54290851d0a26 0x71e13f892b050e 0x1e6a136c4f11369) (w 0x9b43e783858a0e 0x1f742d189d30fc2 0xbec289851f049e 0x1d240e382870faa))) (q (q (w 0xe3e073841a84db 0x1f540e38aa704d9 0x233420e41c7850e 0x9ac12187ab07fa) (w 0x139c4fe8339035e 0x14840a581f909d2 0xa1c3ea851f0716 0x2582136c92b05f6)) (q (w 0x43a3fcc04f0096 0x2216479831f01da 0x13941a5826d0f71 0x9b614387d5155e) (w 0x3cc0d7826b13c1 0x7e4557826d06a6 0x24ac0a582fb0716 0x284057810a84db)))) (q (q (q (w 0xbec1c581f9026a 0x3cc49582a30296 0xd7c44240af9256 0xa8c13680af06a6) (w 0x2be495814b0716 0x2be05781c70ec1 0x2bc49582fb0ff1 0x42c1828284815f)) (q (w 0x13c43a481bf02d6 0x7340d7804d008a 0x168c27784e7032e 0x147c0e387610546) (w 0x24ac127852103f2 0x1ddc05782870faa 0x1f3c41b84c4815f 0x148428e81fb03f2))) (q (q (w 0x3944b688b8838f 0x9b6041810a839b 0x17e2143c2f11539 0x167c0e3430581a6) (w 0x105c14f41c78f9e 0x840bd438b82d2 0x81c10684bc89cb 0x2336079810a910b)) (q (w 0x1e6a143c5a5050d 0x16942ee49038106 0x15aa495c51f0a46 0x17dc30e4961890e) (w 0x25b6537805e8c3b 0x23be19f80e911dd 0x19324dac0f10215 0x17124f0c17b0c72))))) (q (q (q (q (w 0x2a924fec5ab08ba 0x1092537c19f0716 0x152c4214a8b81e6 0x149c0b984f2951f) (w 0x534079810e953b 0x2a8e02583549543 0x12ee25f89c50975 0x1ab2139c2730505)) (q (w 0xca425f49c588ba 0xcfc0b44aa582ea 0x6742fc41698342 0x3943f441a18c9a) (w 0x24ac2f68776954f 0x1ddc2f689da9257 0xa7c0cf87d493b7 0x16ac22085c49557))) (q (q (w 0x276e4ed87c4955f 0x2aae2d180e51555 0x1ee2559c0fd0fd1 0x148c34f8ab30df2) (w 0x116c49e4ab38a3e 0x1eaa55ac493092a 0xbec1894ab39566 0x2a4c2f582ab05ca)) (q (w 0xbb2189c0af0fc2 0x2aca06fc0df01c6 0x1c4c3bb831305f6 0x8243284ab793b6) (w 0x24f426e856b046a 0x17fc176857504ea 0x15c0df89a7053a 0x39454a819f00b6)))) (q (q (q (w 0x168c3dc87d508fa 0x148c17885e70b4a 0x141438985130a3e 0x2adc3ee89db0e92) (w 0xbec55585e69573 0x179a555c51f0a46 0x1ee42d28abb85f6 0x2ae43bb8aab157b)) (q (w 0x1d24389851f0a46 0x16b416285c69573 0xc4e1898776957f 0x9d42e484631085) (w 0x3940cf829d0ae2 0xbc42f385a30faa 0x11fc23e8aab03e2 0x1ddc289851f0a46))) (q (q (w 0x1ddc55b8313157a 0x276c55c825304b2 0x1c4c28f85230e92 0x2a9c3d543138fba) (w 0x167c2654aab8e26 0x1f1255bc7cf106e 0x2aac3dc892b9256 0x2b0610285629573)) (q (w 0x148c2d285eb0bbd 0x2aac3dc4ac38a3e 0x1ddc17d8ac29557 0x1dda555c7e11556) (w 0x2ae45598ac385f6 0x158a555caab0e26 0x11a2559c3970742 0x1d82348c6910d52)))))))) (q (q (q (q (q (q (q (w 0x1ddc38980d11526 0xe401b8aa88d53 0x1aa43d54a9381ca 0x13fc0e383648d53) (w 0x144c49f41c789e2 0x149c1928ab686cb 0x7e42208aaf0d5a 0xc4c290851d03f6)) (q (w 0x14763ee86a91556 0x26dc2fb857114a5 0x1aa424083650d5e 0x2aac1fe88b90782) (w 0x147438980cf0192 0x15aa1b2c7610f72 0x23d441b451d872e 0xd943d548378586))) (q (q (w 0xbc42f685e286cb 0x1f1428f8777150e 0x24ac1b287130f72 0xa2441b828a86cb) (w 0x162c2bd81fb03f2 0x17c415085230bce 0x12143ee851f0bc6 0xc4c35485bb06ca)) (q (w 0x24f429685628f8b 0xbcc33786770c9e 0xa7445c822d09b2 0x1f142b8856f0b5a) (w 0xbc42f385a30faa 0x1aa4289851f0a46 0x39423e847f0fba 0x20de3898aab06ca)))) (q (q (q (w 0x20dc5098ac30f89 0x17c23e2c71301ca 0x16942ee85e705f6 0x147c29187c50f72) (w 0x1aa41b284850b76 0x7c406389c68f8b 0x8b423f851311aa 0x394138829d034e)) (q (w 0x168c3ea85a50f72 0x148c55582f10bce 0x1c4c3e287610a3e 0x20de1b287dd0d52) (w 0x193c32484630ab1 0x20dc2d682f30cde 0x11fc23e829d045a 0x16943dc827101ca))) (q (q (w 0x147c29182f10bce 0x1c4c1b28aab0a26 0xd963e287610d52 0xd943bb8a871579) (w 0x147c29187c50ec2 0xc4c38981c70e26 0xff44db41c78fba 0x17bc23b89fe8627)) (q (w 0xd8c1ac84c686cb 0xa8c2f6884c86b3 0x193e23b849e86c7 0x65c14b8a5911c1) (w 0x7d629081fb03ea 0xc420fdc4631265 0x2bc17d814b05ba 0x1d843bb81c70546))))) (q (q (q (q (w 0x67c0fa87d48d53 0x17ac172831683eb 0x3a42fc4713815e 0x15a41f2896c8f8b) (w 0x20de4ed81c701f6 0x71c07d846101ad 0x26ac2e4492b93b6 0xbb430a892b091e)) (q (w 0x269c51b80e90be6 0xc3a495c9db0a26 0x6dc0da87d5070a 0x5c43e7892b033e) (w 0x1aa4138828310a2 0x6fc0b88836861f 0x94c11a80e90386 0x7d40f889a7146e))) (q (q (w 0x7120fac6a90a26 0x4ec0b8825d00b2 0x1924328862b0bfe 0xa6407480e70332) (w 0xb1416381f50536 0x71c07d8513061e 0x271a1c2c6a904e2 0x15b411a87cf83e2)) (q (w 0xa7420b84df09c2 0x2a5c0cf88ef134e 0x179c2ac85a30faa 0x148c1c2847f0912) (w 0x1aa413885130a3e 0x1334329438593b6 0xdfc16282c703ea 0x20f4187845b07ba)))) (q (q (q (w 0x9c42898493092a 0x1f3a0fac9db0d52 0x13842b6823511aa 0x269c14e841709be) (w 0x1f5454b819f11de 0x7d423f85e70b46 0x52c38987e1070a 0x148c3ee877705f6)) (q (w 0x9c40e385130a3e 0x7d64ed86a90e92 0x24ac3f085eb1099 0x75a187c1c7015e) (w 0x2bc18781971206 0x7d40e38777054e 0x9c4141802102d6 0x554188430f8d52))) (q (q (w 0xa9c3ee830f0586 0x71c057877705f6 0x69c477430f83ea 0x18e4298817c870b) (w 0x144c421864d08c6 0x18fc30c44cd93b6 0x23d42e385c902fa 0x8b411a84dc82fb)) (q (w 0x5f42b685ad099a 0x1f7423e847f0366 0x1f542f185eb0fc2 0x147c29185e70b46) (w 0xc4416182830042 0xbec057830f0296 0x7d40e38777054e 0x144e354827113b6)))))) (q (q (q (q (q (w 0x82410089610ab1 0xa640d284cc8a63 0x14c40be85130b5a 0x1f843ea82830042) (w 0x17ac2d182c30fba 0x52c2f185e70622 0x11f43bb82fb054e 0x7d40d9830f08fe)) (q (w 0x147c29186a904e2 0x5f64ed81c7015e 0x7d644181b50505 0x2607580090c3d) (w 0x1132075c4610b91 0x65c0cf87d50b4e 0x42a187c5210a3e 0xa1c3ff444d80ee))) (q (q (w 0x8342b544cd81b6 0x148e2198a348a27 0xd2c2ba84df0fa9 0xc3c21282990672) (w 0x5f43dc81c70866 0x5f43dc82870f36 0x10cc0f442878e92 0x71c0a0879b061f)) (q (w 0xa1e143817d0f72 0x148e0aa85230f35 0x1ee40e380f3050d 0x14143ee417d82fa) (w 0x14c60be8749050f 0x1cb2143c28702f9 0x276c242861f82aa 0x71c1438749054e)))) (q (q (q (w 0x74c3ea42878eee 0x13c4290851f09fa 0xa9c29141d382fa 0xa1c0e381d30e92) (w 0xce451f42878eee 0x77c02681b1083a 0x2bc29081f90a3e 0xa1c06d817d09e2)) (q (w 0x71c3bb82a707fa 0x71c29889030a62 0x2bc15289c88363 0x19e403b817d09e2) (w 0x1d2414380f501de 0x71c0d887b903a6 0x6c426687b8815f 0x1eac0578761050e))) (q (q (w 0x5f601f81c2815f 0x15a20d8c3430072 0x2a020e3c3c7077a 0xff43f48419007a) (w 0x640ba81c483a7 0xa1e07482ec83f3 0x104a266c5e9125d 0xcfc20e451f905e)) (q (w 0x15aa290c0df05da 0x1ab2291c4830a5a 0x1a0c1bf832d0882 0xc9c1e584128a63) (w 0x1a0c19689948797 0x15d42a784dc8cf3 0x14840cf86d3053a 0x11142bc46a981ca))))) (q (q (q (q (w 0x1d261bd84688e27 0xbb420e805702f9 0x1174350417d81be 0x1d862ce8a088d43) (w 0xdfc3bbc3270825 0x269c28b8a788f37 0x1bd23d5c19f0e46 0x1ee606480cf0782)) (q (w 0x16c42eb89930ef1 0x167440987cf8b3a 0x29140ca47d585d6 0x12842f1811d07ea) (w 0x5442f6884f0262 0x202447f47dd815e 0x192a3f0c7c905ba 0xfc0e048378782))) (q (q (w 0x38c02b841d107b 0x17142d682c890a3 0x19bc17948ff8b9a 0x17dc11a82751207) (w 0x5a45378723053a 0x32406780e5033e 0x240e32489029257 0x9d40e1816f044e)) (q (w 0x294c02b8851053e 0x22e449587b9033a 0x1ee607287e907fa 0xa342ce85c50fbd) (w 0x5ac20882dd04de 0x111c34e87750af2 0x1ee428a851b0a32 0x23ec0fe492b87fa)))) (q (q (q (w 0x69432881ff1112 0x178c11f85471212 0x9d417d85ed062e 0x1d042bc815b04de) (w 0xdfc2ff847d0892 0x12a4290833f0796 0xff445c83c10e8e 0x24ce05780e50fd2)) (q (w 0x56c2f784770cf9 0x235e17d88d692c3 0x1d2c2a3824f1531 0x26562f685e3062e) (w 0x1d2c4d5c46111a5 0x4dc17889950e82 0xfc2b88105053e 0xf0437a8a531526))) (q (q (w 0x235c3a683fd1172 0x33c06489330e8a 0x1cdc16e80e50fd2 0x30415d492b9256) (w 0x24ee2fb893a9267 0x26561bc83770901 0x5f417689ef10a1 0x1ad424049b78c7e)) (q (w 0x24ac06780c9136e 0x39420e83c104fe 0x271e553844107fa 0x145c2b186a90de9) (w 0x1cbc243865703da 0x26dc30c89c70912 0x9fc49580cf0192 0xff4072841d0782))))))) (q (q (q (q (q (q (w 0xde429841ed954e 0x1862354c4810c33 0x10741e0848106fa 0x3944db86b5154e) (w 0x9fc49580cf0192 0xd042f349c787fa 0x81c10181c48683 0x125a4e4c5ad0592)) (q (w 0x27bc0d849db8206 0x17cc31d833f10a2 0x26dc34786610cce 0x2a544f781c08c77) (w 0x1bd431e8667833e 0x9bc4e149ff8bfe 0xab44ff8a5310a2 0x167c1bf839513b6))) (q (q (w 0x10741e087710eea 0x33c06480e5136e 0x7b4209827f1256 0x271c553847d07fa) (w 0x25843e941ed81f6 0x268c42849c38f7e 0x110424049a394a6 0x26dc35a841d0782)) (q (w 0xff413f80cf0192 0xcb41bc8480938f 0x1ad4341841d0782 0xff4209827f136e) (w 0x271e06780c9138e 0x276e0e089ef0385 0x15ac12986b70a21 0x1cbc230893693ff)))) (q (q (q (w 0x8544ec4a0988ae 0xadc18b85e30b6a 0x51417d859d0bd6 0x28d605782dd0fa6) (w 0x137452cc23505e5 0xa7c14e857504ea 0x17dc37a866f033e 0xb7451a859f1346)) (q (w 0x40c4e449a3883a 0x268c24b85c50b9a 0xcb431d8395073a 0x9fc4db8683083a) (w 0x7b44e38a090826 0x39420e83c1136e 0xff455380cf0192 0x4b20f6c92b04fe))) (q (q (w 0x168c501412d8236 0xcc19f8745095a 0x1d0c39d882f0c77 0xf0449d49a38672) (w 0xde439d863b1277 0xce43f487431346 0x33c49583fd083a 0x18ee0f680e50192)) (q (w 0x10741e08747127d 0x282c3a649a38882 0x104c22b89a308ca 0x1d0c2cf87410c76) (w 0xff407287e91256 0x7b439b463b83da 0xcb424484129347 0x19fc2fc8039020a))))) (q (q (q (q (w 0xc5a4e3c3fd1506 0x5942da85e313b2 0x51417d82dd0bd6 0x78c17945b5815e) (w 0x17fc33786690592 0x16b45098a530bee 0x1d3418985cd0ae2 0x117c209839d0b6a)) (q (w 0x10744d1863b138e 0x33c06480e50fd2 0x24ac0f687470e86 0x25820f6c3fd04fe) (w 0x1d7c3dc463b85ca 0x1d7c35447b981a2 0x26dc45c83c10d6a 0xff406480d10f72))) (q (q (w 0x242354c1ed154e 0x10ec1f683f5001a 0x127c10f853b0b66 0x166c2e984a10252) (w 0x17bc23b836505ca 0x186210fc0af02b6 0x33c354436586f6 0x1866172881286f7)) (q (w 0xc9c45a46a98b36 0x264447f87648f73 0x104c3a784b905f6 0x80408285a30912) (w 0x5f402b88510eba 0x17e433080df0a42 0xff4541864b06fe 0x324067847d08fe)))) (q (q (q (w 0xff43dc8aa70ebe 0x17ac155831482fb 0x1ee617d814505ca 0x1ee43b289ff0ec5) (w 0x104c1ca839d0e9e 0x5f44db837f0e5e 0xff43af80cf0192 0x3ec553847d08fe)) (q (w 0x5f6068837b03da 0x1c5a0f6c1ed1136 0xdee37f870b0ec2 0x23120f2c5e903c9) (w 0x1d862d1855505fe 0x24220f2c83303c9 0x205c38b47b9846a 0x206c3e448178dfe))) (q (q (w 0x22d617d87dc90a3 0x2372462c7050e16 0x242615188ff85ba 0x23fe151885f11fd) (w 0x5443ee843b093d 0x1dea21dc5ed05f6 0x10d443741e583ca 0x24ae12e83e88fbb)) (q (w 0x215a428c36310a1 0x1f0442bc507095a 0xce447f83630f2a 0x1d4a47fc3fd0832) (w 0x22d647f8759116a 0x1f3e3bd82eb0f9d 0x1f443ce88570fad 0x23fe0aa890890af)))))) (q (q (q (w 0x4ec29c86c50c5d 0x23fc40b462f8ac6 0x197600c865c8d8b 0x23fe00c80210389) (w 0x1b9404a806500a5 0x4640cb86d5123a 0x8447f821b0382 0x5340e980170032)) (q (w 0x36c22b876f0e02 0x1fa41fe84190672 0x14642bc4065815e 0x12b447049098a36) (w 0x49453f87710236 0x1dcc2928141129a 0x1674175819f0bae 0xce4380877b0b62))) (w 0x24760cb83fd0832 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17614299400529598587940015374877212676),(3,16913375373),(4,25994192743172843956649988),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(20,8560262142083443769477),(21,8412530502476195242009),(23,604186074354943536044875022504),(35,118761685328007),(36,104464813129863),(40,9076870068535266394247),(50,31903581507149661454455674137391472664),(82,135255903985854),(87,235),(96,155037179535383),(98,14429888659),(108,118210453012592),(111,1842020078028251140),(117,563017030140862524),(128,549493036850782258),(139,218254736023556),(143,137453719216275),(150,855786744276238478),(151,7600779218981177393286),(177,1639378441399312433),(178,139103590424749),(179,1040449724912705683),(180,463926292795170823),(189,10773132750418941878276),(190,6198574430962116272153),(191,10773348927599370608644),(201,1071970524258156689),(202,131401304367238),(208,262460819450183666109136388100),(212,10847144907794660253702),(216,98531291680769657035685929),(227,508963938873499696),(230,47833453936665),(233,3468379745757710974980),(242,8302025730650704674912),(244,7969898756287098986646),(246,756661917842055193),(247,8560262138234817019975),(248,477416199211565100),(250,2287666510258040610857),(252,468429889805295621),(253,563003284902903825),(264,1153059506068365489),(267,108313439240333),(268,623995532908949338447685451972),(269,8634067106385357906070),(271,9335083949321121964184),(276,106115221594276),(279,3355828239),(285,9445872482560236757152),(288,105014636109975),(289,113260906021007),(291,1040451924943102153),(293,16040902799),(310,7416419872882147139734),(313,32989308690468),(322,103366442524836),(323,1842020077893992452),(327,9445804949457486725286),(347,1139544861982597308),(350,1837524728295251974),(358,9076870067985376272585),(362,128655545508014),(363,1139539361270243502),(364,139103925936302),(372,56631627014151),(374,224851335888900),(375,9298023808193998979227),(386,1787975784867184646),(390,60480052568102),(391,7933005268139679883414),(393,563017029469773901),(398,108311694327940),(399,109411205955716),(400,116008275722372),(401,124804368744580),(411,112163609419908),(416,75566940379744647374504016),(418,17247993968),(422,70730204196258027646017668),(425,963883583378350214),(426,1035941177416278150),(428,8707894637619850805385),(432,74357498236005667703169159),(433,1013416031178588313),(434,123314344760847997891944452),(435,8597191663976221098188),(445,684615319524114456),(447,1837526928123871308),(449,112709740839044),(450,57181517570055),(451,113809252466820),(453,3800484194979173351462),(454,120406322233476),(455,51682885648403),(456,224307217989731),(485,3837377684775725842509),(492,123709488111800),(501,119860593524848),(507,1837536825943212090),(511,73753035317191154398240964),(512,32039670540121858879045636),(530,118761685827734),(533,123709488177287),(541,8302025742748017164438),(547,58830852235300),(549,468430992672219143),(550,6789163015433339715717),(563,32040076413534074370113612),(565,4612172464368527114300),(577,68725181653069),(594,77380587521266241387438240),(597,222108194734179),(605,722988418740655753939327975428),(611,1062977070777794724),(614,139104731537598),(626,1315079681447624741),(630,1071984270166769830),(633,508966138433806372),(647,1153058959534121150),(648,4612172457768168833068),(649,4169432579004164341805),(654,4169450606598961078320),(655,247615816287243020933561106436),(656,123616465476733266517180420),(657,4612194982365590298672),(660,4169432590551519699012),(661,140750441906352),(664,1010191112280866795431804895236),(666,33853944789819434383802372),(667,13429788193594314162220),(668,13429788191944442740780),(671,73752924623204367514050724),(673,130307430383788),(674,138554371571884),(678,1648379043718676558),(679,1648379043718479918),(680,1648378493358686254),(684,563000534513369133),(708,139103322136766),(727,463924093772251215),(730,1139536612759609512),(746,1153060608667254972),(748,1098984424098644121),(753,17181819070),(754,9335097462319832473764),(761,213856219611140),(762,104464343285907),(763,216055242866692),(764,218254266122244),(765,104466155307158),(766,1751958533056086060),(767,222652312633348),(768,37783101295547713162223684),(769,3837377660034230853670),(772,3350793),(775,1098981675520925747),(779,3252501),(780,139104597278913),(781,3350805),(782,3172948079714691497988),(783,67707741974178675966550166),(784,3186971),(785,3219739),(787,3350811),(791,168798831569548517970490989007546198720528),(792,3318049),(793,3350817),(795,3219749),(796,3252517),(797,139103523578049),(799,3350821),(801,3252519),(802,3285287),(804,1769972931565568044),(805,1751958535203831884),(806,1783483730447679532),(807,1153060607929024672),(808,1819512527466643500),(809,1842030525603495980),(811,22542136057863),(813,3285297),(814,57177356419077),(815,1026940575633997924),(817,3219773),(819,722988418814451728636589441028),(821,3350845),(822,7969862727490080022661),(827,3350847),(828,8275532635339926829492671884132356),(830,9445872501804106219680),(831,3252549),(832,3318085),(834,3187015),(836,3252551),(837,3285319),(838,3318087),(840,37480611550193828399530060),(841,1824016129241759820),(842,1783483732595425356),(843,218259904036963),(844,216060880781411),(845,76473192198282221259759776),(846,58830852235332),(847,563003286044188704),(848,68725584339004),(849,981902380337037398),(851,247606143699950350403966746630),(852,139103590645953),(854,50583642480708),(857,1031423831812808851),(859,68725651152941),(860,3285359),(861,80273342496875),(862,756685010740740136),(864,1026900988382969956),(865,9298285040065083605182),(866,564567155955470666310349127704),(867,4132561619851005173821),(870,109960961769604),(871,80273342496852),(874,105562915258500),(875,1134987379439861884),(876,80273342496880),(877,17181819073),(879,9445872513898734125216),(883,604183958513249628683049336892),(888,67076786634811),(890,3763487110841554223108),(892,137454927143102),(893,59380540940324),(897,684627416702812184),(905,441403896880578610),(908,68726255427661),(909,2515298598550983041090666382344268),(910,563012082607079492),(911,1035908187637710950),(912,7674710322558450933896),(913,60480052568105),(914,563007134804648013),(915,8301940157860812161177),(916,9445602264933595480217),(917,9445755388970327834793),(918,67707741933638032379027606),(919,15053020599040051159118),(920,3837386693623106936873),(921,463926290513469476),(924,1008886589873487968),(932,12839492374438441771084),(936,810728206269186100),(944,140754468790447),(947,3984965149812410720297),(955,454914145604223053),(958,3837377668281373466665),(959,125356406022196),(960,125357748265065),(961,138553766936681),(962,15301681236),(963,15435898981),(964,4169432557562009690129),(965,224855832567814),(966,454896551270432809),(967,7564070390513779482760),(973,1010191112317746775529590767694),(981,2089338280268098726602633526689796),(988,3837386693622771343398),(994,1787976882365546500),(999,66498004443748618734469200),(1002,9335043392728239767632),(1006,1013420427345838225),(1008,76169447934719186311282784),(1010,101167217877125),(1011,846777897163497605),(1012,51682885672982),(1013,563009333223923780),(1014,128655814025388),(1015,8302025743848535761056),(1016,8634089648575770771606),(1017,118761685926086),(1018,468430990793293846),(1019,37783101318059662709923844),(1020,109414158901383),(1021,17181819091),(1022,51682885484569),(1023,4161183766),(1024,118761685926038),(1025,118761685926041),(1026,103364831633548),(1027,84122774044756),(1028,138549270642784),(1029,101716973527080),(1030,7969862735735947444360),(1031,495453140528439366),(1032,7969862727489610236040),(1033,1139544860908855484),(1034,3911137635074820390988),(1035,869278299288141848),(1036,1139544861244620988),(1037,139102986444981),(1038,1013430876934512800),(1039,123709823844545),(1040,119307280056404),(1041,508967237945262128),(1042,119307280056406),(1043,56631627472937),(1044,140754267586753),(1045,128105990357032),(1046,74357498236005668642955430),(1047,3689691126247949647876),(1048,101716972601368),(1049,119309897769056),(1050,1153060609204256956),(1051,14352044323139375169607),(1052,135802304004277),(1053,1053948428160475305),(1054,3837242545447534395399),(1055,42041906573270440252408935167459459104),(1056,101715093651496),(1057,32039854985043497118449708),(1058,1098981675520925843),(1059,968384434159108228),(1060,846777897163530409),(1061,9445872513898734166197),(1062,1153027619828400281),(1063,123708011364494),(1064,66498041337265356341739616),(1065,1153060609606779061),(1066,8560262140434176327816),(1067,891803993201492068),(1068,125354526973976),(1069,53332421550148),(1070,88520954478676),(1071,10805780576),(1072,139104731644129),(1073,869295893421031447),(1074,1153045214162190489),(1075,1153060609606820021),(1076,120407261888654),(1077,84122774044758),(1078,9445872482560236716185),(1079,972888030699503761),(1080,47833453633555),(1081,140754468913390),(1082,4026966052),(1083,4094124070),(1084,8389484636),(1085,37783101313563761207377956),(1086,16980336855),(1087,76473561146694288360972484),(1088,76473634987712128386293907),(1089,4161183782),(1090,468429893160902701),(1091,51682885673030),(1092,16845750444),(1093,140753193410744),(1094,508960090515251217),(1095,114905475416096),(1096,495453140528119846),(1097,184665178586136593),(1098,563017029805252677),(1099,8634116660276118233255),(1100,990895284665188492),(1101,810740297608003609),(1102,468430989384081446),(1103,119860593524928),(1104,1053948428361834670),(1105,105565801324718),(1106,563003285440069692),(1107,14765744338),(1108,73753035317191154129543332),(1109,900799097895395409),(1110,990895282853126277),(1111,1098981675319459891),(1112,73751411787505791117041689),(1113,906206264896267624863181963310),(1114,20097799774798276797944835354889326143625866420276),(1115,7121298997547969544253),(1116,47834259308569),(1117,135255903920318),(1118,7895855029175781105673),(1119,33539064479766),(1120,7121298999747529801873),(1121,1747442840008957956),(1122,8117436670733236043800),(1123,12818104342),(1124,3557081110),(1125,47833453740054),(1126,968375085693083784),(1127,16510730427),(1128,828750302635163671),(1129,563017031214735452),(1130,563017031214342189),(1131,16980435137),(1132,262470492037476330044412821548),(1133,4058752127208035762198),(1134,68916889132204192324452512),(1135,990895283725664401),(1136,8523413684433733386406),(1137,262474420308376188456381071364),(1138,70730462351588719811010720),(1139,869298644079460476),(1140,128655814009006),(1141,4612194982366664065072),(1142,101167216959525),(1143,468430991934144519),(1144,1153045214363582624),(1145,7969898764533436194949),(1146,563017031214735420),(1147,563003285440167968),(1148,9076843046387409543207),(1149,1126004373065261234),(1150,846777897163235461),(1151,57177826205701),(1152,124806919266468),(1153,477416199010238508),(1154,139104060408001),(1155,15301681193),(1156,7181320242),(1157,990895283188793477),(1158,423386199231766547),(1159,684626311486185496),(1160,1134986279256465449),(1161,79170474745897),(1162,6494006103054195196039),(1163,37480832969667857997201452),(1164,4612172464368527310884),(1165,1139539361538744494),(1166,2453343338772462507253384451507369862664224773),(1167,105562780344361),(1168,32040223973969267557703684),(1169,508960090381459488),(1170,13422633001),(1171,1153056760241963180),(1172,486445941273698340),(1173,831929862096319354614502006825),(1174,33853833920188962826453008),(1175,140754468913342),(1176,1076422440597127216),(1177,698235057715145910666859528215),(1178,1053948428160475281),(1179,120958426775659),(1180,16912310332),(1181,29017724957488105341894660),(1182,15053052129185513554001),(1183,3911142141423495266380),(1184,137451571470517),(1185,1747430194417139756),(1186,262474420455950132248823513092),(1187,968378384227901575),(1188,2515281262251981704483687859535876),(1189,1108003719926571031),(1190,486445941138989061),(1191,3837386691975785865248),(1192,120410953269398),(1193,68726725247067),(1194,120409141018764),(1195,4160929811),(1196,4160954387),(1197,1040450275608436886),(1198,1031430430090764457),(1199,103912238317660),(1201,855771900198133895),(1202,508960089911697440),(1203,130307430523052),(1204,75566940379744647105871920),(1205,4501496501875354673202),(1206,885524789128048197636),(1207,1153058960070983886),(1208,16980304065),(1209,6409548480758195788527804875112474),(1210,12886220816),(1211,468430992672604201),(1212,7969916788280344584325),(1213,972895731106570441),(1214,508960090381475872),(1215,1040450275608019076),(1216,7674638256168252801157),(1217,13429788193594314162225),(1218,15089670863666976956420),(1219,468429892825489444),(1220,27490542338055),(1221,27491079413798),(1222,7674750854956036792453),(1223,62129588469840),(1224,139104731275454),(1225,1067415241476603984),(1226,192420978090061),(1227,4169450606599095320655),(1228,378344154771636230),(1229,378330957209452548),(1230,756673463385301032),(1231,20771337617170998147547140217255280644),(1232,37783101295547713162223652),(1234,2550317075),(1235,5838782483),(1236,1139542110049312935),(1237,4612235519711112863829),(1238,3288719382),(1239,66800715545551981398753420),(1240,56628204453895),(1241,2150190451166439119284305637031940),(1242,828750302635163783),(1244,12818202662),(1245,174830603722798),(1246,486445941273698372),(1247,307042983687456031321362907180),(1248,1648378493358686247),(1249,8412584595702053372000),(1250,68725584339012),(1253,609123927916993239555825434662),(1254,9445746394416597770400),(1255,1044961020786016365),(1256,125355600715816),(1257,1139545961628442814),(1258,4169450606599229276177),(1259,508960090381090833),(1260,1076457629264707728),(1261,722988418703555085364703068164),(1262,234200375970807812),(1263,83019436843093),(1264,262460819671553603842240454660),(1265,9003074085041173471396),(1266,1076457625304793192),(1267,70729281746455554384396433),(1268,6087988553658181394524),(1269,756656420283547670),(1270,67707741920127233496916118),(1271,10773348927599706152964),(1272,1153025969956847766),(1273,9003042535651170205865),(1274,1044962122311262409),(1275,1031427680908943513),(1276,53881573187643),(1277,8781695141208057897161),(1278,68726725238869),(1280,1031430430157873321),(1282,7969961814928219381907),(1283,139104597319868),(1284,15053358369012103946318),(1286,9445602261634255159359),(1287,1108004270019068039),(1288,1108003719927611527),(1289,8254898198),(1290,67076786634805),(1291,8560329707622726180999),(1292,9335065932173967630489),(1293,8302025743848334500000),(1294,125907034874025),(1295,104464343318551),(1296,51682885287961),(1297,15302459497),(1298,9003056070092773687460),(1299,140751515803838),(1300,1139544861982818492),(1301,65289669010057028514816133),(1302,123709823844560),(1303,138554371571901),(1304,563003285440184388),(1305,65289410679057909309161607),(1307,51682885287958),(1308,119860593524820),(1309,1126035162276544687),(1310,47834460635158),(1311,1071984270166999238),(1312,109957673000977),(1313,981897982155882520),(1314,8634089656273023344775),(1315,633901773896676369865131942062),(1316,30829305680793252013326340),(1317,120411020517574),(1318,563017029805056045),(1319,47832245657604),(1320,32038674249289996760563716),(1321,47834259144711),(1322,1468229559052197894),(1323,118211594469526),(1324,174829798416442),(1325,9445746396615621025952),(1326,8560329705973257404550),(1327,4612194982366664163364),(1328,1098994319904645284),(1329,17181425775),(1330,32039855016569795229687814),(1331,1139536611954204825),(1332,1130538760830238870),(1333,9076870059187202670742),(1334,1130538760897486998),(1336,65289410719601851297374341),(1337,140754267463870),(1338,495452590436589606),(1339,1008926177124515936),(1340,32039854985043494433767428),(1341,495453140527923222),(1342,485326600881513494463178973208),(1343,130306893258912),(1344,234200376306352132),(1345,14610298741271156154444),(1346,1022421581635739802),(1347,47832916992025),(1348,1139541563112169662),(1349,118761685827737),(1350,4612194982366663966756),(1351,2292187139941694766760776815820844),(1352,32040297760945562395926534),(1353,47830433603591),(1354,468430989316923400),(1355,56629010014249),(1357,1108020212937572502),(1358,4612194981816908029993),(1359,2535581007852476998544657566089262),(1360,1013428677844074649),(1361,1035941177416278159),(1362,3837377684775725506565),(1363,51682885672985),(1364,391851653038546966),(1366,37783101295547713161920529),(1367,68726725271643),(1368,7121271966602812784693),(1369,508967238012477517),(1370,123315045795675641727402016),(1373,137455464202433),(1375,68726724976693),(1376,4169459613797343174701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2060716,get4 s2060716 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2060716 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x712128c2510c99 0x2ac4b6416382c6 0x82c4d1c1c512c3 0x254029420b8406) (w 0x70c1188566936f 0xf9c05549c784a6 0x17e0e1856500be 0x2ae12c82530c99)) (q (w 0x1a5229cc3a10a71 0x9424e4c46508ba 0x11dc3b7425184ae 0x8944b681c084af) (w 0x27fe2fc864d04a2 0x1d22139c2c504e5 0x29c130474986ee 0x158a505c3e71407))) (q (q (w 0x70a495ca0b1256 0x27fc0df496192c2 0x170c3a448e391c6 0x1d9c398877d0dea) (w 0x1e2c35580d30822 0x29c2b182608e63 0x28d60cc864c9417 0x147e1bb87490a3d)) (q (w 0x111622282b507ed 0x11dc3b781e50e01 0x6fa0f2c76f0ef6 0x1aac28f4a6f8332) (w 0x21402f451f85da 0xe8c1cb896080bf 0x8bc11a805f1533 0x17e430682ed0d4a)))) (q (q (q (w 0x17a555c5f70c0e 0xae454c857909a6 0x242455580030126 0x184c30682ed0d4a) (w 0x67c2fb86070bf2 0x214495405f8dea 0xe8c1cb8a0a8c0f 0xae42bc84d30c0e)) (q (w 0x22740dd80030126 0x1a94484853900be 0x184c30682ed0d92 0x4f437a819f0cb2) (w 0x24a02fc5f90c5a 0x134c2b142338466 0x29c15c82610af2 0x258444e81bb0006))) (q (q (w 0x20bc1ca839d073e 0x5b409e805f0826 0x196431682711212 0x1bd454b8233033e) (w 0x17e430983fd0a3e 0x80c43b89fe80bf 0x17c0df82830377 0x242428f86f5033e)) (q (w 0x280a02fc3fd04e2 0x158c119c9a30372 0xe8e15a85790962 0x21416581eb10ee) (w 0xc9c1e183c50416 0x104c37a8a55027a 0x5cc39887330506 0x1a3c1fe827100be))))) (q (q (q (q (w 0x1964316860d05da 0x258202fc5f90cca 0x15e404285ad146a 0x29542558377078a) (w 0x1a3c2ff89090dea 0x134e2fc860d05da 0x267c209839d0b99 0x1932309c5f91392)) (q (w 0x16b4441892b844e 0x12ac2698579036a 0x5b414086130676 0x17e41fe82711212) (w 0x238c26946138bfe 0xa0c16282c713fe 0x9c4484813d0c26 0x134e2fc862d07fa))) (q (q (w 0x4f41e289ff1345 0x1bd452a8085058a 0x1ccc38c82830ab2 0x17c26981730e62) (w 0x17e4347860d0c5a 0x9c448480d305da 0x3a407381ed07fa 0xf162d1882880bf)) (q (w 0xa4c14a82370c99 0xae42bc423784ea 0x24dc3af42938532 0xf162f683c489a7) (w 0x74a309c5710b89 0xff420c805f03da 0x17b425047318fd2 0x19445a88c4926f)))) (q (q (q (w 0x23fc12780db03da 0x640e0819f032e 0x8c20984570042 0x1fa420c805f0e62) (w 0x1aa43ef405f87fa 0x215a032c7750f9a 0x220c29c81970ace 0x15e41fb82b903ce)) (q (w 0xeec1e184ab04e2 0x1b242ff83390b5e 0x1aa620c803d017a 0xfdc22282b903e9) (w 0x1aa425582710af2 0x17fc032872f0b5e 0x116405e80d30f16 0xff420c803d08ae))) (q (q (w 0xe5424741f58fd2 0x104c05e80d3105e 0xff420c803d03ea 0x19e20fac05f0fd2) (w 0x34c3c583bb072a 0x11842098879091e 0x1fa420c803d03ea 0xc6a0fac05f07fa)) (q (w 0xb7440b82a302aa 0x7041a28763123a 0x6401081c5049e 0x18bc24a444583a6) (w 0x97454883bb0786 0x10640cf844504b2 0x6401081c50382 0x7b41fe81d30002)))))) (q (q (q (q (q (w 0x1940fa845f08b2 0x19602f846108ae 0xff4209802303a5 0x1d8c4258778888b) (w 0x7b422244ab868a 0x4ea032c06503ea 0x12542b481f584ba 0xeec1e1820d0a6e)) (q (w 0x104439787670efa 0x18b43c586c908be 0xf406980cb0bf2 0x111c1fe84190fd2) (w 0x11e41f5453782e6 0x4dc3f1867d08e2 0x295416183b90922 0x9c439982830dea))) (q (q (w 0x1e2c34784af068a 0x1fa401e80d30196 0x17c29b81730832 0x124603283fd03da) (w 0x29544b681630df5 0x14dc248848f07ca 0x1a3c06580d302e6 0x17c032878b0d92)) (q (w 0xff420c803d03da 0xb1435041638fd2 0xeec52a88e306fe 0x1c6448c848f0a66) (w 0x32c347816308c2 0x106401e80d30f16 0xff40b987e9088e 0x58e032805f03da)))) (q (q (q (w 0xa5c248c0c112e5 0x1afc36486210cd6 0x8141128983137e 0x198c24886488a6f) (w 0xa5c09d862b0c46 0x14dc12e8561092a 0x89410285750ada 0x7e4552894d0382)) (q (w 0x74c34e80190042 0x7b422c845f0822 0x1fa40b1806500be 0x12461518284844b) (w 0x894209832903a5 0xff40b1806503da 0x194230844480cb 0x17e0b1805f03da))) (q (q (w 0x20f2032c5e90f8d 0xd40e041638072 0x58c20e803b03a7 0x89610f870c82c7) (w 0x1472222c39d0ad5 0x71c22086910742 0x24f4222837e8a3b 0x17ac2f4876e888b)) (q (w 0x188e02a81c28a6f 0x1202112c2250e15 0x1bd228fc6b50a3e 0xd92315c29d033e) (w 0x18be1fe82711212 0x32c3c583650a3d 0x17c1fe82711212 0xff41388a5301a6))))) (q (q (q (q (w 0x147e20b862a86cb 0x1f8c3bc88d70fad 0xa0c44181b50ace 0x7ac15a82b90aa2) (w 0x9c41c8857907ee 0x7d42b542b58da6 0x138411a854f12ca 0x147c15a819f152e)) (q (w 0x1cbc2098395073a 0xd9423f847d1506 0x17cc2fc86d30c52 0x17c0f680cb0f16) (w 0x9c4529890901a6 0x6e430341f587fa 0xf9c10580851346 0x6e62f986550c16))) (q (q (w 0x168c2e984770f81 0xad62d885e10af6 0x158c1f4825d0ac9 0x6644e080930372) (w 0x17dc30881730e66 0x17cc314813d064e 0x5cc0dd86028127 0x15e425880928373)) (q (w 0x1b4c352837f0892 0x9c448481b9064e 0xe8c165409387fa 0xf241e3820b010a) (w 0x6e40cc8093077a 0x9c44848327027a 0x182c3c5817307fa 0x17cc33086550c52)))) (q (q (q (w 0x110423440938196 0x24c20941b9930e 0x1aac0b983fd0372 0x1cbc3bb40938f16) (w 0x17e4049847f1506 0x5cc14180cb0f16 0x34c4848a5303ea 0x17c0f683fd04e2)) (q (w 0x6e614085cc8127 0x6ee2e6839d1241 0x11942208461127d 0xae60cf84e083eb) (w 0x664441822712c1 0x9c40b680850006 0xa0a001c5f30c16 0x15e42d680030b82))) (q (q (w 0xf1c09e82b90722 0x27241e083bd0792 0x1e2c484846108ca 0x32c2f986290bf2) (w 0x34c1fe827114a6 0x1e2c069862e8007 0xb2e1fe827114a6 0xb141288a6f0ca1)) (q (w 0x15642e6813b0502 0x12041ca839d092e 0xd9635a827106fe 0xb2c1b283770659) (w 0x1a0c31480030826 0x1e2c2f985ff0bf2 0x24c02f81ed0196 0x9c4529890901a6))))))) (q (q (q (q (q (q (w 0x89c441400387fa 0x17fc32881990c06 0xa0c06582c5058e 0x2424529800302e6) (w 0xff4049827101a6 0x1dbc40d87588007 0x1a0431e40938f92 0xec4ed832d0597)) (q (w 0x41e0841d006a 0x6000892106cb 0x1d4a1d1c0231241 0x21821f3ca19086a) (w 0xfa616b85a30aaa 0x1dca1fbc0e712ad 0x167440d881907d2 0x740e043e9815e))) (q (q (w 0x11a64d382ed004a 0x213c18a823d11cd 0x17b442882a305f6 0xf0420e80db0ef6) (w 0x1f240a687df127e 0x1bd211ec7650e2e 0x239418a451f8046 0x153e05782a302be)) (q (w 0x6742b3c03913b5 0x6742b3841c8b83 0x159e31b85f701d2 0x11a4342819f0685) (w 0xcb431f867b0b82 0xdf61bc837d0a62 0x151c2ba89b90bc5 0x14c60cf82b909be)))) (q (q (q (w 0xd9420e80bd105d 0x12021b2c3770782 0xff42b386af06fa 0x269c1be893a8c07) (w 0x1d72303c19f067e 0x24bc15a85a305d6 0x180c1fb82f1056b 0x8c30385370046)) (q (w 0x180c527841c8c07 0xff41b2802307fa 0x2bc3f643658046 0x7f605781fc8c07) (w 0xb5216cc0af05b1 0x2bc10c42d5815e 0x181e05788a08433 0x1a6a305c0af11d1))) (q (q (w 0x2bc3f84611815e 0x18be057891a8c57 0x249a16bc0af05ad 0x2bc0064663815e) (w 0x19e60578934801b 0x4a008c0af0021 0x2bc4724013815e 0xd36057834c8d0b)) (q (w 0x222a34dc0af13cd 0x2bc52346a5815e 0x1afe057883a8d53 0x86a398c0af1489) (w 0x2bc44b421b815e 0x944100892c815f 0x6c413a8639135a 0x147c52981630b82))))) (q (q (q (q (w 0x8c1fe85670d0e 0x9d431c80aa84a3 0x1a1c52985c10362 0x8c1fe85670a3e) (w 0xad417d81e48acf 0xc2dd817d0a6e 0x271c17942b58366 0x1ad413a80190cee)) (q (w 0xa744ee83a1072e 0x105c49f8481053e 0x14c44d388ef0782 0x134c25582b5033e) (w 0x16c420984570882 0x16ec1fe853706ca 0x6cc0be805f0006 0xa4e13a8292856b))) (q (q (w 0x5f4001802313b9 0x159c12843658366 0xff41b280e9083a 0x17c15a847f0006) (w 0x52c30842518366 0x1c443e687750546 0x9460d9817d04a2 0xd963a788d70eb9)) (q (w 0x19dc1d0c9bb0af1 0xd0c343868f0d32 0x269c1fb841d0332 0x94400280e7017e) (w 0x11fc00183fd06ca 0x9460d9805f056a 0x5f44d388ef13b9 0x6cc011819f0006)))) (q (q (q (w 0x197406a425184a2 0x1f541b244ab934e 0x1854255819f1382 0x134c349864b0da2) (w 0x104c22b848708be 0x5f400183fd04a2 0xad423e847f0b76 0x2772128c1b300be)) (q (w 0x141c10c42b58cba 0x167c19283930f3e 0xe841fb44d3895a 0x11a41768199017e) (w 0x41d0c6770046 0x11fc1bf8a830d2e 0x134c3ec446988fa 0x1072269c7650fa6))) (q (q (w 0x294c52783a1057a 0x134c18985710ada 0x11fc128800307fa 0x134e01181b300be) (w 0x11a22b3c8790fbd 0xc02f83fd09a6 0x94420885670366 0x5fe104817e88d3)) (q (w 0x12ac3f189c10e35 0x1cbc349861b0da2 0x1f7c209848708be 0x11fc23e84691462) (w 0x17c0be800307fa 0x276a104c2510366 0x6c420e803b006a 0x1072234c16313de)))))) (q (q (q (q (q (w 0xf0449f44ab8686 0x10722e0c41d09a7 0xff4074800106fa 0x60d9800300be) (w 0x17221bec17f037d 0xe4433b82f30562 0x66449f84490af2 0x277405f89a707ee)) (q (w 0x293c20e83c10002 0x5f4001805f07fa 0x8c20882090366 0x239a000c41110f2) (w 0xbec2f183150aaa 0x202415180bf8bda 0x1c5c3bd87d90f92 0xc00086118eca))) (q (q (w 0x82412881b302fa 0x1a2c23483a08003 0x1ac435a86370d32 0x11a601184810d5e) (w 0x11a230dc0ed0dad 0xff4000837706f2 0x8240d9800300be 0xc6411f86068003)) (q (w 0x17b4151815f0a9e 0x24fc232861088d3 0xc02f817d0882 0x104c10482510366) (w 0x13aa308c3fd0002 0x141c24e810d06ba 0x20cc0a684ad0b46 0x1dc43b787730ed2)))) (q (q (q (w 0xd8c3e346378e02 0x24cc32946878e2a 0x170c2bc83910c4e 0x189e12c85630b7a) (w 0x18dc31386870ec5 0x65c0cc8295052e 0x293c47f865d049e 0x115c104817d0006)) (q (w 0x41e384130882 0xf0420e80db077a 0xff40d9805f0c22 0xc3088377047a) (w 0x115c104825102fa 0xff400084130882 0x1bc2000c1b300be 0x167c2ec42098b5a))) (q (q (w 0x1f343ba826f047b 0x4388875f1212 0x6cc001817d07fa 0x52c0a8870a8003) (w 0xa5623485e284a3 0x5f415a43778d0a 0x269c47781b30006 0x1a92000c001033e)) (q (w 0x343a842b58bda 0x246447685cc8c23 0x221416446278a4e 0x1a1e05e85c08c6f) (w 0x25aa345c0350385 0x17f44a1468f8b7a 0x1a6616e83148d2f 0x1abe0d9893f00bd))))) (q (q (q (q (w 0xb74142816b088d 0x12c415885ca8de3 0x112433b83a105e6 0x6640cf8a91057a) (w 0x1c9400289a707ee 0xf041fe80010826 0x70a15ec1b300be 0x9d414f816f1256)) (q (w 0x294c0ce81630072 0xaf406a89dd0c2e 0x104c1948a4f083a 0x6cc0be800307fa) (w 0xff434342bd8002 0x110423080010e4a 0x8da1d0c1b300be 0x14cc347820913fe))) (q (q (w 0x21da11bc5f90962 0xb2404281eb0466 0x18342b185c70416 0x15b42fc86650cb2) (w 0x107409e8237097a 0xf041de83c9078e 0x58c2fc862d1392 0x1184392805f07fa)) (q (w 0xe840d9817d0006 0x7ae0008329057a 0x89c14c85710b8d 0xf240cc813d12c2) (w 0x19340428637077a 0x183431686651392 0x1184392805f0bf2 0xe840d9817d0006)))) (q (q (q (w 0x12e40b78329057a 0x40f584b50412 0x3a42e0408587fa 0x439283fd010a) (w 0x17c15e844108c2 0x1c9435740858366 0x4f405341eb8002 0x19444968631014f)) (q (w 0x18a40538260827b 0x30431286210cb6 0x107414b813d0576 0x7ac1e083bd0792) (w 0x7c0fc865d0332 0x170c2ba89dd0032 0x58c2de85330a4e 0x5f400184c1097e))) (q (q (w 0x6cc02f844108c2 0xff404282bd0742 0x20dc30a401f8002 0x8452780d5083a) (w 0xaf422083a1003e 0x5f4001805f07fa 0x7e00087250366 0x1d7c3ba82a30de1)) (q (w 0xc0be801f0e22 0x12aa00fc0010366 0x21600280e70f56 0x5bc0d882270ca1) (w 0x5a420e8275053e 0x3a4529819d02c6 0x1a4c34480850bf2 0x21623f847d1506)))))))) (q (q (q (q (q (q (q (w 0xa8c18a85370fc1 0xd943b240a785ba 0xdec12880a70183 0xfdc0cf82f103ca) (w 0x29641c540a7934e 0x12a4391819f0526 0x1f2405f87d881ab 0x2fc29b823a817f)) (q (w 0x30440b82510546 0x2fe1fe80d503ca 0x19bc05f413d8ce2 0xf040d882270c92) (w 0x107413a829f02de 0x294c0ce816302d2 0x4f434485f901d2 0xc9c1948085014e))) (q (q (w 0x7c00083fd0826 0x6cc0be805f0006 0x1534129883e810b 0x167417585b10aa2) (w 0x304362877b0f9e 0x1a4c33b86d101aa 0x121c244845f0e5e 0x5f400183fd08fe)) (q (w 0x110422b801f095e 0x40d9805f010a 0x425786c4814f 0x7c042845702fa) (w 0x1d9205fc1b30006 0x5f440b80bf07ce 0x21422b80a70126 0x2fe0d98003003e)))) (q (q (q (w 0x5a41e58aa50f55 0x41fe84a9104e 0x1d3c1f4877a8003 0x7c0018093017e) (w 0x110400080a708ae 0x60d9805f010a 0x175c1da8a7f0a85 0xbac2d8859d0252)) (q (w 0x53421a864e80bf 0x24e0a0805e810b 0xa8c2f5814b0475 0x1d7c0be87110eea) (w 0x43ef81b30006 0x7b437e4001803e 0x14841bf40038002 0x33c20980c9064e))) (q (q (w 0x5143bc401f87fa 0x2fe0a28974814f 0x26842e6820702f5 0x18e438a80c18a4e) (w 0x28c419483270d2a 0x12f206ac27f0e2e 0x17240bd8569122e 0x18dc0f18227046a)) (q (w 0x15d413a82f30916 0x18e433b866b0ae2 0xdfc529829f020a 0x2a4401f80390d2a) (w 0x104c00f88b9064e 0x11f406a80e5019e 0x9fc00083fd08fe 0x17b417d869881ab))))) (q (q (q (q (w 0x58e0a3813d8542 0x5a618a826311cd 0xc6418a82cf0d7d 0x5f617d85ed02f7) (w 0x20c4380870b04a2 0x7960b187c88363 0x251432882910f71 0x198431b85cb0a66)) (q (w 0x15e42f985ff04ea 0x7ae07284a9067e 0x5ec0f6c5ed0f8d 0x41414f813705e2) (w 0x7ac37a8a93007e 0x39413f82a103ca 0xff406488b9019e 0x7943bd417b8ef2))) (q (q (w 0x11240bd88d303cb 0x22e419383c1127e 0xff406a81b10826 0x30206ac0030002) (w 0x294c532417b8c72 0x28c413883270363 0x7ae1fe87170dfe 0x15d413a86370b91)) (q (w 0x2a443358a530ae2 0x1c9451e837f003e 0x7ac07280d10eca 0x35423e847f07fa) (w 0x2abc1de848083d7 0x1ad438a85270ac6 0x178c52985470f16 0x1bfc17d85ed04e2)))) (q (q (q (w 0x7e61fe87170e16 0x24fc22488d30ec5 0x34419383c10eca 0xff40fc84131172) (w 0x1c020f5c1eb01aa 0x82e3a781f981a2 0x1d2a06ac0d503d6 0xca41938a8302f6)) (q (w 0x41fe874d1462 0x16b4329417b84fe 0x17342e482230a66 0x61414282c30c0e) (w 0x27b407680f10db2 0x28c4193837f0296 0x1f8c24283fd082a 0x8a20f5c0011016))) (q (q (w 0x3b407886d7030a 0x18e4060814b13da 0x104c19483271506 0x9fc1fe841503d6) (w 0x5ec23e847f090a 0x5ee06a80011016 0x1d0434285ed0529 0x1f1c17d829483d7)) (q (w 0x17b40b4422983da 0x189c3e4836305f6 0x3ec12881eb0452 0x354000880b02f6) (w 0x5ee1388a5282d3 0x32c54182298bf2 0x28c43b18329064e 0x8ce35283fd068a)))))) (q (q (q (q (q (w 0x149c4d081b90181 0x6e60bd878a8183 0xdfc31c80c10eca 0x104c19483271506) (w 0x5a400083fd0466 0x6c20b4c47d08fe 0x21043a682710e4a 0x41fe8169054e)) (q (w 0x5a623e847f01aa 0x1a920d8c2b50e81 0xef44cb423383da 0x8de2938aaf127e) (w 0x8dc3e487270f3d 0x6c41198413064e 0x5a4128800107fa 0x1d2a0d8c0d501f6))) (q (q (w 0xa9c3a68725046e 0x3540b481b10002 0x18e4060877881ab 0x28c419483271506) (w 0x3063bd800107fa 0x30439282370ef1 0x7aa060c0d50ef6 0x356000874102be)) (q (w 0x5a62f6815f06ed 0xc6418d82db0c05 0x7ae30183148363 0x6c413182670c0e) (w 0x98650e87d08363 0x144214ac9651241 0x148c2b186b70456 0xaee01189210fee)))) (q (q (q (w 0xb0c1458a7d0b99 0x1c3450081870b3e 0xa5424582ba857b 0x11f423f827f059f) (w 0x9841fe8a310046 0x28743e942618006 0x986060800304c2 0x5140be8a1d0f7d)) (q (w 0xa8415e417d8542 0xca62d68696857b 0x984060817d0005 0x16b41ce8a9e82fb) (w 0x182c2e485cd0446 0x95432842618586 0x111431682c50276 0x1e2c2fc85ff0d4e))) (q (q (w 0xa54138817b0ab2 0x34c065871506c7 0xff438b86ff1462 0xb3c3b143778002) (w 0x33c06887651462 0xff423f847d06ee 0x13242bd866286ef 0x98c0ea81cf04ce)) (q (w 0x1a9c16183170e56 0x5ec17d86a50ab2 0x17b437f800104e2 0x104c192870b02b6) (w 0xff438b80030e1a 0x5f41bb86ff0196 0x44308438b8182 0x273c2b243a18026))))) (q (q (q (q (w 0x73e12781d5039e 0x98616186a104c1 0xc5418d82670c05 0xc5c2a381ce8637) (w 0x98418d82fb0bc6 0x22e419283c10ec6 0x1d6c2f6815b0826 0xe2c06887650eb2)) (q (w 0x5f400180c106ee 0xb3c3a5417d87fa 0x202c06a847f08fa 0x4209802304fe) (w 0x148c49040d587fa 0x11f41b141cf8046 0x32c209802308fe 0x20ba130c00107fa))) (q (q (w 0xb0c18b824f0a46 0x5ec2ac86a705f6 0x9843a085ed04e2 0x1cd406581550e96) (w 0x1d34209802301aa 0x3ec060800107fa 0x1dc36c40d582fa 0x9144f681d701e2)) (q (w 0x17842f385ed0612 0x181c2c585910c06 0x280435f828b05b6 0x1acc4ae81870b3e) (w 0x91615384150fa2 0xff420982bb0fa5 0x1644292834084c3 0xa2c26583010b16)))) (q (q (q (w 0x61c2cf8a011202 0x4dc24581b104c2 0x104c1928023052a 0x9fc1fe847f08fa) (w 0xc9437341b1854e 0x280448082c30826 0x1efc3e481870b3e 0xa9c0b483fd0362)) (q (w 0x6542f34169848a 0x4cc16080f10b16 0x1afc444811b0262 0xc44131826b04ce) (w 0x6c617d8155054e 0x28c40d882c30375 0x1f8c1fe847f08fa 0xa9c3b180d30466))) (q (q (w 0x3040be80d502d2 0x8ce15d87648377 0x18cc122c2550275 0x16b41ce837f1086) (w 0x73c2e485cd0d6e 0xff42098023052a 0x1a9c100844484c3 0x9c40bd82830f16)) (q (w 0x806065800107fa 0xff420981b10586 0x8c14a848b0466 0xff423f847d0826) (w 0x3040be80d502d2 0xad421b41698376 0x36c087810b0106 0xe7449f83c1083a))))))) (q (q (q (q (q (q (w 0x104c2e485cd0892 0x6c416182a7082a 0xad43e441bb87fa 0x5a40aa82a70376) (w 0x1b9a06ac17d01aa 0x167c14289010586 0x14944af828c82d3 0x5f626484c70b2a)) (q (w 0x1dec20983251056 0x167c0008737030e 0x3543b883fd0416 0x61c0b441bb8182) (w 0x287c4d641699016 0x7f4054811b05fa 0x18c111822f0276 0xe541cf864d092e))) (q (q (w 0xdfc3168605058a 0x1e2c2fc85f30d4e 0xff4138817b0ab2 0x504065802301f6) (w 0x1dc419281690e9e 0x91432642338e6e 0xb1411482458c5a 0x1de414a81cf04c2)) (q (w 0x1d3c065823303fe 0x28c4192802302d2 0x1cdc1fe847f08fa 0x3ec3b8877b0002) (w 0x8c4ca882e839f 0x5ec3c586b50196 0xc940b4874f07fa 0x1cdc1fe81cf0826)))) (q (q (q (w 0x3043b8877b0002 0x183a060c1bb01aa 0xd94529859d05be 0x104c20e801f0a3e) (w 0x35606483fd01ca 0x354150801f06c9 0x35600185bb102e 0x3540bd878b0f35)) (q (w 0x30423f847d07fa 0x5a62f586a481ab 0x5a20ddc63b0eb1 0xc0dd81698542) (w 0x18ec38541bb895e 0x35425781bb01a2 0x1afc18840d58182 0x93c41141bb8c06))) (q (q (w 0xc5c38a83e10e1e 0x51454185a30a8e 0x17e44c885e305ca 0x34c065817b05f6) (w 0x17ac2dd83fd102e 0xc5c29289e4839f 0xbec0a285d10bc6 0x1d6c2cd876305ca)) (q (w 0xc0e780d102d2 0x30406a85eb0b62 0x1d6c10f8758839f 0x28044e1421f81a2) (w 0x16ec112821f05be 0xc0608415039e 0x210411d40d581aa 0xcfc1bf878b0e6a))))) (q (q (q (q (w 0x104c3a2880f064e 0x26442f185a30a8e 0x41fe814b05f6 0x73e23e847f0bd6) (w 0x213418d82d30d7d 0xa9c2f5821f8296 0x30406a81cf044b 0x3400986bc839f)) (q (w 0x11b41f687310453 0x10d450c84a50946 0x43a0815f0e76 0x180c35f83188467) (w 0xc6c17182d304c3 0x89411942bb8bd6 0x3042f580d5039e 0x8ce405823a839f))) (q (q (w 0x2a0c49e839d0ac5 0x5ec2fc82ed0e96 0x8c11987350196 0xbec2f185470826) (w 0x17ac00083fd0296 0x30406a822508fa 0xb9423b88128467 0x43a187410b36)) (q (w 0x3040e78233044a 0x7c41540d581aa 0x15454983710a3e 0x22e43b48339064a) (w 0x73e06483fd0826 0x142c415801f0ee5 0x4e4372808106e2 0xce43b481cf020a)))) (q (q (q (w 0x39420988b9064a 0x121423f847d0872 0x1c040008737082a 0x219c3b7401f87fa) (w 0x16c4105801f0a6e 0x1de200fc0c101aa 0x4dc0a486e513ae 0x8fc4d481d6839f)) (q (w 0xb5c2c582ff0bce 0x1dc0c282850516 0x27b407680f10daa 0x16c420a859d039e) (w 0x6240ee41cf890a 0x3c414e86d5032e 0x20c08580db01da 0xc9c3b8882b0ed2))) (q (q (w 0x5ec3c5841306fe 0x73c3a7814104e2 0x73e000873707fa 0x91443b84d513f1) (w 0x4ec10182550aa2 0x125c10084450ac6 0x18a436985f9068a 0xc9c06980cb0be6)) (q (w 0x1e2c1bf839d072a 0x75e1fe841302f6 0x14f415782ff03f9 0x151c41a82450bc6) (w 0xa542b182c30406 0x75c3bc8201088a 0xe541ce87710b36 0x1e2c2fc837f064e)))))) (q (q (q (q (q (w 0x5ec20980d30196 0x11fc23e81cf1082 0x3042dd800107fa 0x73e00f80fb01aa) (w 0x173a0ebc5b10dbd 0x229c2bd889f0752 0xbfc2c4892f144e 0x12840eb82d90b62)) (q (w 0x7c3b7825710be 0x3540e780c10a6e 0x3061fe81b8803f 0xa0a06ac0870061) (w 0x10d439d41b98ae2 0x8062848a24839f 0x1c9a0f4c43503d1 0x3443ac420b82ae))) (q (q (w 0x6e42e442338e16 0x95e25484be8477 0xbf42f1824b0269 0xa2e33181fd0b46) (w 0x1d8a14ac2ff13e1 0x1c32167c71501a2 0x150a169c75b01a2 0x4a42eb80890116)) (q (w 0x4240f7841c85af 0xbfc51d410981b6 0xbf40fe41ef8b46 0x17a4042430185fe) (w 0xa2a042c7410e76 0x504396428b852a 0x41454989488613 0xd8e0728341819e)))) (q (q (q (w 0xd8c38043658e2e 0x110422b83651036 0x11fc22f848908c2 0xb743bd4363803e) (w 0x3b407886d70fce 0x1d340a082a513da 0x27dc0494365882a 0x24e40d82eb0e6e)) (q (w 0x115c000836306ca 0xd8e00f8461090a 0x290a1b2c3fd1171 0x13141978593114e) (w 0x167c0c3850d098e 0x8dc2b1870d0a4a 0xff445c87050e2a 0xef41dc800308ae))) (q (q (w 0x110449f83c1078e 0xc0f2801f08ca 0x324290855083cb 0x147435c822b019e) (w 0xe5c35886b50ac6 0x14941e086910902 0xdec2eb806506ca 0x115c1fe82eb10a6)) (q (w 0x16ec1b1801f0882 0xd8c0f2859d0b62 0x1e7c152872680cb 0x17a0f2c74d0f92) (w 0x11940f2808514ce 0x110422b8001127e 0x1941b18141003e 0x7964f68740810b))))) (q (q (q (q (w 0x43439880790d79 0x47439d8435093a 0x115c000821b0232 0x86e1e08a3d01b6) (w 0x1ac3668119025d 0x1c9c085807700fa 0x10540f2821b054a 0x36c1dc81410002)) (q (w 0x7c04283c1147a 0x802032c06506c6 0x28f203ec59f030e 0x7d400f408581b6) (w 0x7961b283c1025f 0x1104244845f0681 0x7d61b283c101ca 0x7940fa81470eb1))) (q (q (w 0x75a10dc01f0dfe 0x1d3c2f4845705ca 0x1d940fa87590436 0x19400f86ff03ca) (w 0xb44170826083af 0x17020fac5ed0636 0x119422083fd01b6 0x1d4a10dc01f08c2)) (q (w 0x1d640ab873503d2 0x86c000801f08c2 0x2ca10dc06503ae 0x8943a742378132) (w 0x1d940eb80010e6a 0x24fa032c0650436 0x1c2a0ebc4650882 0x86e00f846103ca)))) (q (q (q (w 0x46404e844d0e71 0xbec09881350c16 0xf0420e81b101b6 0x1d041fe82a7025e) (w 0x118410d81410002 0x7c230876f003e 0x11fc060872e813b 0x7f2097c065003e)) (q (w 0x1e2c35a41b18236 0x1aaa10dc4410902 0x5ec10d87490182 0x274097821b87fa) (w 0x7d204ec065003e 0x32c353412f828e 0x170c102852704c3 0xf6c2a385630ad2))) (q (q (w 0xbec38a84a10bc6 0x438085ed02b6 0x9c41fe817b08ae 0x17b40e7849e85a3) (w 0x55c22b80010e6e 0x7c03281e505a2 0xa9c0fa41cf813a 0xb860f481f58ed2)) (q (w 0x24fc1e0841d01b6 0x11941fe84850882 0x1940f282d102ae 0x86c0e7809d003e) (w 0x19404e8485003e 0x19640b8700803f 0xc9438a86270579 0x19441884611462))))))))) (q (q (q (q (q (q (q (q (w 0x41fe86ff0e02 0xf9438a409d8006 0x73e34f848f0276 0x1b7438a83e5091d) (w 0x17ac172831704d6 0x17e431681cf0e2e 0x1c040a2800301a6 0x7962c188fa839f)) (q (w 0xb9418b85d30d7e 0x118438b85b10bd6 0xbec0a281cf08ae 0x2740bd87e901ce) (w 0x2a9c00183fd0e02 0x4dc396409d803e 0x73e24284150926 0x1d2a10dc471113d))) (q (q (w 0x124c247813b07ca 0x104c01185f90c5a 0x1d2a15ec0fb07fa 0x15ec4e985470aca) (w 0xc5c4098525049e 0x1d342f582e5120a 0x52c15e845708c2 0x1fa407380e905f6)) (q (w 0x7c04e80010e6e 0x1fa406d81ce857b 0x1e7a168c2a7039f 0x36c112814b04da) (w 0xb4423082a70fd2 0x89600f809d057a 0x18b43bc83e50275 0x34c249848f0bf2)))) (q (q (q (w 0x73c07380e91082 0x27407d80010fd2 0x73e11282bd003e 0xa0a049c0010125) (w 0x6a443b82930966 0x96c12a82450a72 0x19042b485630276 0x16bc1e184950c5a)) (q (w 0x1cbc49e85f90bee 0x406080d30d92 0x9c40bd846108b2 0xff420c87e901ce) (w 0x1dec049874f0ef2 0x73c00f845708c2 0x24e112809d01f6 0xdba04ec3a906dd))) (q (q (w 0x4641d4838300de 0x1c53f81230a8a 0x1c2a0e7c50d098e 0x896049801f154e) (w 0x1dbc15389df0c3d 0x8940008741082a 0xc5a112c093003e 0x956305811b0d7e)) (q (w 0x94417d8131052a 0x1c043f485ed01b6 0x894049801f154e 0x11d400840038006) (w 0x19e410980a10252 0x46c08e831703fa 0x4c42f183d70c16 0x17b417d884f052a))))) (q (q (q (q (w 0x55c0fa40938e6e 0x36c17080928143 0x55c00f80010fd2 0x8a2001c2250006) (w 0x152c2b4401f8022 0x55e11681a88127 0x6ea0d4c9a707ee 0x7d609281bb8236)) (q (w 0xc441d9826b0121 0x6ec30181f50242 0x143435f81e08123 0x26d20ddc18712ba) (w 0x33c17641f580d6 0xb5414642138192 0x1f342cf89f2844b 0x171416184110d3a))) (q (q (w 0x1d1c3af85150b8e 0x146c2bc826f0002 0x8a6001851907fa 0x5ac0c384470f99) (w 0x1674175828c84a3 0x15e413782290fbe 0x94428c83fd0a36 0xc00087470ebe)) (q (w 0x146c1fe8a148003 0x600080030a32 0xc2001c32506dd 0x9462638229800e) (w 0x4ca12dc20d0d2d 0x60c2f2426d8496 0x1f9c42480908527 0x22244a042bd85ba)))) (q (q (q (w 0xbac14242d183fa 0xd0601f86f485c3 0xd8e2a581a509b9 0x1d421b2c52d153d) (w 0x11d4009437781da 0xb943a7437b88de 0x15ac1df85648717 0x104c192817c872b)) (q (w 0xe5e2ab85e682fb 0x21821d9c24905b1 0x186a1dac5530b46 0x92c2f343c381e2) (w 0xccc26343c9826a 0x8a41e5c50d0312 0xd02114c1890666 0x10743f4829d0782))) (q (q (w 0x65c14e434187fa 0xfa6127856887cf 0x275a20cc22d03e1 0xbf42fd44458272) (w 0x95612a813285fb 0xc6e0aa860b0635 0xc6c17c82630631 0xcec53c431b82aa)) (q (w 0x69c528433f867e 0x11261f28568888f 0x4a2226c50d142d 0x98c12a445f8586) (w 0x51417283170496 0xbec4c885a30bc6 0x86e23c821a84ab 0x224a240c1650c05)))))) (q (q (q (q (q (w 0x19e418b449d8272 0xc5410a8602894b 0xb940aa886d106a 0x12ae036810a842b) (w 0x12c619981910991 0x5960b28603125d 0x168c38a84ff0e1a 0x2742259c0010e1e)) (q (w 0x249439d44d5920e 0x147635f81de8a37 0x135428fc5a302c9 0x148e2aa8a888a43) (w 0x14ce3e384ff0f7d 0x13a210fc2a7043d 0x87c29045378aaa 0x14e628287d68a43))) (q (q (w 0x14e43a282a70635 0xc6e00084b30a42 0x12ce37e85050e29 0x14863b185050e69) (w 0x80229cc5390e89 0x1472100c3330312 0x17ac18d451d815e 0xa9c041851c8637)) (q (w 0x1c5410f874a8a3b 0x427e84f9068a 0x148a10fc31b0b76 0xb8e31782e30c06) (w 0x6cc29c851f0fa1 0x427e85050a06 0x3400886cc8637 0xc6c44d43458026)))) (q (q (q (w 0x135210fc255043e 0x147e0008169095e 0x13e42408a730a71 0x5a43a587430b62) (w 0xc6c10f80010a3e 0x1f4427c87ca82d3 0x5a62f58168843f 0x14da18dc5050ef1)) (q (w 0x2be2d181fd015e 0x227c28fc32f10fd 0x2bc13e85990816 0x80436a829313ea) (w 0x166c22685a3095a 0x13fc27c87710ee6 0x1cdc3b485b10ef2 0x5a400084f10636))) (q (q (w 0x80623885d282d3 0x1312149c4f71251 0x2d2017c02f041e 0x15c082431b87de) (w 0x7f42a085d48817 0x152454742d985b2 0xfcc04583b68a47 0xede29d832f08f2)) (q (w 0x91a0b6c16d0505 0x169c1664247885e 0x14de2f68828859b 0x12c2105c2a50415) (w 0x13f454a42a58b3e 0x6ee15081ba8963 0x8a2168c2d505a1 0x142c28e422980f6))))) (q (q (q (q (w 0x14ee2f6854e8a3b 0x8522a1c2a10579 0x14541b242158bd6 0xaf615182bc86cb) (w 0x148a12ac5eb04a9 0x69444e45158a2e 0x95612a85b48a47 0x1cca002c0050351)) (q (w 0x51404841a982e6 0x41e08381088123 0x73a084c401133d 0xbac42241cf8452) (w 0x5142a1454d8b3a 0xaf60aa82bc8a87 0x153e1f883ed0019 0x4c20c9c5530325))) (q (q (w 0xbfc1cb4551823a 0x1c6038810c872f 0x22418dc09b0635 0x13e427e874a8b13) (w 0x16d628287c68b33 0x17063a385050fb5 0x1d7210fc787043d 0x1f1a2e5c76309f2)) (q (w 0xb022e7c7c109f2 0xcb435645d784fa 0xdde07883768bcb 0x17e638a80830f39) (w 0x17ee3ce84f90f31 0x107a04dc09b0269 0x1836074829d007e 0x266a071c0e30815)))) (q (q (q (w 0x47c009440b833a 0x5a44c8876a823f 0x1d542d18a8705e2 0x100c20d460f82d2) (w 0x17cc30a80d68c23 0xe3e202838e8c2b 0x183e0b4860f0e0d 0x4230dc0950169)) (q (w 0x2622310c3a5079e 0xa9c0fa462581d2 0x189e138878c83eb 0x18a6138819f0539) (w 0x39424e462f81ca 0xf9e1f384ea8c67 0x2aa231bc2f90bc5 0x18da31dc19f01ca))) (q (q (w 0xbc453145578aae 0x18de07281cd11b6 0xc32311c24f0c45 0x1ca2320c293036a) (w 0xbac1c5464985f6 0xe2e1c7861485d7 0x1072143c38f050d 0x37e06f82ed080a)) (q (w 0x231a327c5070985 0x39c3e24653832e 0x196e2f586da8cb3 0xf9e19c841707cd) (w 0x191a20bc58d09dd 0x74260466b8d1a 0x13e438a401d8036 0x13e43b944c18e1e))))))) (q (q (q (q (q (q (w 0x13fc3b8466f8ef2 0x101448646718ef2 0x1a161c98a908cef 0x11ea343c0bd0c29) (w 0xe9c24c868988a6 0x126605d81290242 0x29d2346c42f0845 0x108a28bc5190a2e)) (q (w 0x6640d045198b02 0x149c28085648343 0x7962be81e48d1f 0x16162c2858b11f5) (w 0x1a462bd85870431 0x1a662368147093d 0x14da34ec57b0a6d 0x5a43ab46a58b4a))) (q (q (w 0x5a436746ab8eaa 0x1ac621789cc8d5f 0x1ace35181691471 0x169c211859309dd) (w 0x1ae62d288608d6b 0x1b1618f83210845 0x1a3228cc57b0a31 0x169c211468d8b4a)) (q (w 0x6408246c9885e 0x13362d284cc8033 0x137a0b6c2c702d9 0xba408280370072) (w 0x162c2cb842285d3 0x173419485c48b17 0x146c19784d48653 0x1dac000876c8da3)))) (q (q (q (w 0x16b42d583648da7 0x56c305831486cb 0x1b9e0b487a28dbf 0x5bc1498205037d) (w 0xa4e21884a2840b 0x286a378c0010d9d 0x34c004471b88ea 0x29aa004c2710196)) (q (w 0x4d42d283d507ae 0xc1606583048e47 0x254a149c5ed0525 0xd2c364472588b6) (w 0x1c22f85c68d93 0x10c454547298a4a 0x1fcc21786cc8e57 0x1d16190831f0e67))) (q (q (w 0x1712399c73314ed 0x13ac38f47498a5a 0xc7c19184f109f2 0x32406785fe8e3f) (w 0xda40ac80b88eef 0x197a1b3c42f06ce 0xda627884ff0432 0x13fc1b4859f0cbd)) (q (w 0x11844be81088efb 0x95435e86d70cae 0x34406487510376 0x154367843d12ca) (w 0x227c35d81050032 0x108c1c1838d070e 0xc8418f842d01b6 0x3ec24284af0b4a))))) (q (q (q (q (w 0x46c33c83668377 0xb7410c81250256 0x11ec06887510b3e 0x108c18e8323087a) (w 0x5409b80fb090a 0xe1c44f89710272 0x10b40dd8383071a 0x1b3c2d28321063e)) (q (w 0x544358a42802b 0xe0c1c68387082a 0x1694190831f085a 0xe341c383830e66) (w 0x1af200ac321063e 0x1d44142802b0542 0x17340b582810586 0x149c36784611342))) (q (q (w 0x1d1453b89710dae 0xe1c44f84150e06 0x1b0427f8383071a 0x10cc3664015802a) (w 0xc8418f8423002a 0x141437840158b4a 0xe0c1c380150d46 0x5dc0dc412b871a)) (q (w 0x73a0dcc8d5058e 0x504396847b0392 0x36c0728a43086a 0x1c7c0cb8271053a) (w 0xc7432f86910002 0x4ac35e8345063e 0x5435986a30d9e 0x6ee1c38383071a)))) (q (q (q (w 0xc8c00085a106d1 0x1acc36786a3063a 0xe1c1c1838d002a 0x6ee13f81bb095e) (w 0x1a8c0dd84f10001 0xe0c1c3838d002a 0x34438141bb8d9e 0x427883710106)) (q (w 0x54351831f063a 0xe0c1c3838d068a 0x6ec367812b0d7a 0x1abc3be86f08257) (w 0x54351831d0646 0x1d441c18387071a 0x8ac19440158256 0x16fc2b1856b0d6e))) (q (q (w 0x6ee0af881c8257 0xdba0e4c5e90d31 0xffc10c41cf87e6 0x2a1c4cd422b86d6) (w 0x1a430d431d87ee 0xc8e2318496863f 0xca605d83d10165 0xb140d0434582b2)) (q (w 0x5b406380cd06cf 0xda6138829d10ea 0xbbe09182ef0251 0xdae2308483092d) (w 0xd361a683470019 0x39451088f9083d 0x3e407b86c48707 0xd2c4b7438792fe)))))) (q (q (q (q (q (w 0x9d40d0438d868e 0x1d5c000875487a3 0x21cc2f5874e87ff 0x168635585a5079e) (w 0xe822dfc9710e9d 0x16862d083a708e2 0x186e3ac8457111d 0x2b404c860b0241)) (q (w 0x1b8c3a782fb0266 0x186c09b86ff0272 0x16841d3847b08a6 0xd2c2e540ad8eb2) (w 0x2b43a984331496 0x186e2d083a708f6 0x180c00a860b0bad 0x60c0c481ab0a3a))) (q (q (w 0x9ac15381e103be 0x131a226c44d0102 0x60c1928121145e 0x92433184130112) (w 0x11342f886c30bba 0x172c3bf81530b46 0x1d4c3b183f90a42 0x2b430d875707fa)) (q (w 0x11ec1c4845108a6 0x13c42d083a708ae 0x11bc1d040ad8eaa 0x2b41d3815387da) (w 0x91c1d040ad8ea6 0xf2c3ad444d87da 0x158c15585250a4e 0x182c2a380b10622)))) (q (q (q (w 0xbec0f785e70266 0x3e400a815907b6 0x114c228876501ee 0x113c2118433085a) (w 0xe241fc85a70696 0x1d5c22685a108f6 0x2b43b187550002 0x11ea058c74f074e)) (q (w 0x2c43a943f98712 0x3cc21988008163 0xe9c1a6844f0b43 0x179a227c4331516) (w 0x169417d826d84da 0xe8422884530baf 0x111409b86e307de 0x115c1ed84970e9e))) (q (q (w 0x1d8c22786ff074e 0x54c3ac40b18162 0x2c63a983a70162 0xffa0a9c7fb0fe5) (w 0x54a056c0ad0162 0x26c2058c3cf079a 0x3dc3a841538896 0x17ac2d281648743)) (q (w 0xf36079886e82cb 0xdb2001c0030825 0x16fc355436d80da 0x113e03989808897) (w 0x114625180ad093d 0x100606784010825 0x1b8c07c82fb12c5 0x114224fc1370272))))) (q (q (q (q (w 0x22144f044518bda 0xe8607c83a08b7f 0x99433c860b1131 0x186e2db896e8bbb) (w 0x1784354824910e5 0xa9c30f42498b62 0xb41d783368c3f 0xcde079880c805b)) (q (w 0x4b21d7c3f3063d 0x4b60a1867905ea 0x634262821d0519 0x5436c421d8b3e) (w 0x167c0c6853e8cbf 0x1c1c0b487088a7f 0x1cf40b4873e8d33 0x1724158825a8d53))) (q (q (w 0x106c116856f0b8a 0x96e07287fd1442 0x1abe01c80371195 0xd0e1a1866b02ad) (w 0x19ae0a582a30621 0x1ade2c685b9015d 0x644144827b0029 0xc7200ac2850b3e)) (q (w 0x73414f8019007e 0x55c14e431d81ca 0xd5421446bb8536 0x10a608d813286ab) (w 0x155a29cc5990a71 0x166c28f45578bda 0x7d60a581f48a3f 0xb62149c15f0525)))) (q (q (q (w 0x169c1c342d988f2 0x11361f8844c870f 0x8121a1c03f0685 0x5642ee420589ee) (w 0xba627a82e889ef 0xdca095c98f0255 0x4ba2eec083086a 0x14143f1412f854e)) (q (w 0xce404246c38e9a 0x4341ae87ee8d8b 0xd3c32f837b0d8a 0x14e40af84350692) (w 0x29721aec12f0002 0x135425684f1001e 0x6ea007c0010a72 0x1b41b9873108de))) (q (q (w 0x13c41ae800f0cbe 0x3e0978001086a 0x864348857d0a6d 0x1e4199837507e2) (w 0x135429c84ad001e 0x42788169025e 0x13e43ec400f886a 0x28542d483c486bb)) (q (w 0x130437f80c10722 0xb3c27c84ff07fa 0xdec09240c18002 0x139c0d583d70c16) (w 0x4cc2d1815b09d6 0x197c14f82f10232 0x12b437a8033007e 0x22e42e583c10672)))))))) (q (q (q (q (q (q (w 0x33c06480e5154e 0x13c41fe80c101a2 0x13fc16984f902b6 0x1d92060c001059e) (w 0x302092c71701a2 0xb3c27f82d30452 0x58c00781690002 0x4240198a5c8183)) (q (w 0x2a9c18983390782 0x14e425684f1147a 0x15c406480cf01ca 0x5a436184d5095e) (w 0x3c25980010b82 0x3241a080c10002 0x12cc2cc80e5019e 0x3e00080c1001e))) (q (q (w 0x3063bc85050e6d 0x1e0038a7f05dd 0x20b1c21705dd 0x197a060c00f0182) (w 0x47e2be811f01e2 0x32c069817b1275 0xff400085cb042f 0x47c4f142cf8fd2)) (q (w 0x1dfa08fc2290306 0x58c167811f042e 0x11041f683f5000e 0x104c2ee885508ae) (w 0x28f43f483250672 0x1c9c0f480db020e 0x427883fd090a 0x20c21a8169001e)))) (q (q (q (w 0x1f8a003c0c10416 0x534003410786ba 0x8741378340800f 0x39406780c9023f) (w 0x1f4262832f0a8a 0x1c5c278859f030e 0x41c25687e309f2 0x49400081690f06)) (q (w 0x7e20a6c169020f 0x13020b1c00f000e 0x19c400041e981a2 0x47c2a2420b801e) (w 0x131419780cf0192 0x1d3c2cf818700fa 0x427884cf095a 0x3c10581630182))) (q (q (w 0xf040eb400f82d2 0x427883fd02fa 0x61c2cf87e9147a 0x4242800f0b96) (w 0x58c0608007029a 0x29fa007c0e50416 0x104c2a28457028e 0x1f42628325065e)) (q (w 0x1bfc256859f030e 0x427883fd0982 0x58c060800702d2 0xb0c457411f8416) (w 0x24e4484859f030e 0x82c08f800f0ebe 0xff40b480c102c6 0x104c43c83a2801f))))) (q (q (q (q (w 0x27f436386ac8183 0x47e1bc845d0d42 0x27f408f84b70d59 0x13a208fc00108ba) (w 0x168c2c688890472 0x3440508704829b 0x288c2fd807d0ea6 0x1f6000800f0a36)) (q (w 0x1d4c138817b04c1 0xafc05781ff05ce 0x51c09181290586 0x249428d84f107fa) (w 0x17ec51184ad095e 0xb41d68001001e 0x21a203ec00f00fa 0x12e1a980110096))) (q (q (w 0x1d4c137859f0449 0x65c050c8830532 0x60c025855309d2 0x18ac178830105fe) (w 0xce451e80db028e 0x17ec03e85a3095a 0x1054278851b1446 0x197a025c001001e)) (q (w 0x47408c8123801a 0x4c417880a082c7 0xbf4057818302c6 0x288c256851b09e2) (w 0x61c11240a18bf6 0x9bc13887530b3e 0x2820beca230a36 0x5f414e814701b6)))) (q (q (q (w 0x65c0d681ab0aa6 0x1f402584eb147e 0x288c2fd84ad0b46 0x3c00084f10a36) (w 0x41407082128097 0x1dac025876c80fb 0x5f64c581be8143 0x75e28383330991)) (q (w 0x20b2105c2b3117d 0x85e2d384ad0a0e 0xd0210ec08b075d 0x5a43d3422589a2) (w 0x14b446c42618f6a 0x17242e2820b041a 0x8b411a84e08567 0xb3e0a08550857f))) (q (q (w 0x2222169c3e70839 0x1e408642ef8aaa 0x13f40cf87f48683 0xd7638d834c86a7) (w 0xde608e846f08a9 0x3cc1d1c43312b5 0xf3621983cc875f 0x3ec3cf81070d85)) (q (w 0x13441a141078002 0x39c4d383f7147a 0xa9c3bd43438002 0x21fac1070e2e) (w 0x105418444418f06 0x12c1fa81070e2e 0xf0c114879e8613 0x41c38b84410612)))))) (q (q (q (q (w 0x73a083c0010d86 0x47413641cf865e 0x16dc2f0426d8b6e 0xf0e01a86ae8613) (w 0xfd63de81070f5d 0x276197809d0985 0x28ca220c58114c1 0x1b5a22ac0f50866)) (q (w 0xa8c5388455140a 0x1ebc08387bd0866 0x12ce0a0879f0ef6 0xc8a260c4f51379) (w 0x11fc23e837f127a 0x141c0174323956a 0x46c0f28a850bae 0x16942dc85e1060e))) (q (q (w 0x1d5c025875483cb 0x13462258764860f 0x28b2273c64b1185 0x11843ac844d085e) (w 0x15aa226c3ff08ae 0x94c325868f077e 0x16b416486970cc2 0x246446985cd02de)) (q (w 0x1c644fe8753089a 0x1d7429385010ebe 0x1a3a226c75509a2 0x13722a2c5270c82) (w 0x24f20cdc54b0336 0x144226ec5270e4a 0x16b44d5454b88c6 0x17b436d44e789ce)))) (q (q (q (w 0x1c9427388428b03 0x149c3af854b0a4e 0x139c2c0875889cf 0x5bc0ba85470a92) (w 0x1304279819b0a8a 0x113425485270a02 0xfe20bac74f09a2 0x1554126419b8702)) (q (w 0xe062d885f0849b 0x118c24783990b89 0x2d405684f68733 0x252c26f40b58166) (w 0x15dc1fd8573053a 0xcb4165817e87f3 0x70c0df86ad0036 0x94c0cc81c7102a))) (q (q (w 0x17242e2820d03e2 0x118400081750ebe 0x2aa165c44b0eca 0x8c0e3832d0cfe) (w 0x16ac2d684130182 0xf3415540ab8ade 0x4dc1e6c2fb0622 0x9742b086e3092e)) (q (w 0x1d942308735049e 0x79433c444d8896 0x1b8c17d814f079a 0x1d6c226856907ca) (w 0x171429285c90586 0x11843af81750156 0x14843a9844b0eca 0xf2c7350ec6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,574467049787519313400702869586),(2,1324114371378741267),(3,1013420427345322069),(4,3173222820734786797574),(6,119860593524869),(7,123708547719253),(8,119860593524871),(9,119860593524883),(10,8449455563656137850993),(12,17593863946245),(14,486445941138726917),(15,981897982156013608),(20,8560262142083443769477),(21,8412530502476195242009),(22,13423386765),(23,604186074354943536044875063464),(35,118761685328007),(36,104464813129863),(37,15100207189),(40,9076870068535266394247),(47,1139536064815734944),(50,83571205636120),(56,7969714099905612619909),(62,1842018978986401800),(66,83018967064646),(72,7121289990348446441604),(73,4169432591649823129647),(77,932349587208978577),(78,604184865318429934631098302600),(80,15101247680),(82,135255903985854),(83,1319024),(85,170161622633079184749961544961402218315817),(86,121510062096436),(87,8560329705972452130985),(88,1153040266292764879),(90,477899262729650648031670894644),(95,1318928),(96,309515236361441714717917298764),(98,14429888659),(106,882795696649994373),(108,118210453012592),(111,15089828503946579197956),(113,391835709717291015),(117,563017030140862524),(128,549493036850782258),(131,138546787311701),(132,2535563673971069091792498601279492),(139,218254736023556),(143,563011532180086869),(145,981897982155833478),(146,1135006072345428053),(149,309522188459730804174412554292),(150,869292044929081486),(151,123708011520153),(158,1013416031178530976),(166,9261337509272361509036),(169,468430992672440327),(171,10847144917140509089798),(177,113263389139078),(178,139103590604993),(179,1040449724912705683),(180,16979255381),(182,562979093835259945),(186,810710062112079913),(189,47834259169287),(190,3837147973154230288420),(191,10773389486384832880644),(201,1040445326866563217),(202,131401304367238),(205,138553499295951),(208,32038674240281149647765508),(212,56631627259945),(216,11678351515),(220,563012082606710829),(221,1013430876934512793),(227,508963938873499696),(228,139103322202328),(230,47833453936665),(231,70126147069782688925884552),(233,3837107435809445961735),(235,73752998423703006441930885),(242,35726917337482311942562947566018330676),(244,1035911484226052149),(245,9445602263833815384224),(246,141300197097568),(247,16779108527),(248,477416199211565100),(250,106114214731911),(252,105563317510197),(253,563003284902903825),(254,12483674284),(256,9445872513900344991932),(258,463926289976598566),(260,68726054076475),(261,4094124054),(264,1153059506068365489),(265,224855832338438),(266,1139544859096842393),(267,1040457422434017446),(268,76171329691790631067287748),(269,139103053660352),(270,923348435268149383),(271,15436906601),(274,2129868435642554380353053873291268),(276,1135033013669011589),(277,5111771404985539376775385736331460),(279,3355828239),(281,1008905282778824789),(283,6494042131851214160008),(285,563000534983155748),(286,1031430429688086681),(288,105014636109975),(289,113260906021007),(290,980482667179396270340092207128),(291,1040455223679312073),(292,1153060609338540252),(293,16040902799),(294,8523251542751781896334),(296,76170886956403917052772485),(298,139103590424757),(299,468430992873914404),(301,37782842996089736481112089),(304,139103657705574),(310,1108011966868734112),(313,68723436593188),(322,103366442524836),(323,1842023930479697924),(325,140749032390806),(327,9445804949457486725286),(329,1013428127618572441),(330,140749233717398),(338,8560320698774204096645),(345,2535603291982109964018031383707670),(346,15101075640),(347,1139544861982597308),(348,495453140528185385),(349,1139516820946231456),(350,106115020169369),(351,468430990793498671),(357,245023577202181219721458007288277098725417),(358,1071983720276877513),(359,120409275179158),(360,12148129964),(361,4990047236500343779694527425953814),(362,12685058222),(363,626473226745166383066574487697),(364,1153060606586601646),(368,139100570427556),(369,139103724642493),(372,3800484196624749502471),(373,16980090932),(374,224851335888900),(375,138004750196908),(382,12550668438),(384,1564844),(386,218258762801158),(387,123709420896308),(388,140753998930110),(390,60480052568102),(391,7933005268139679883414),(393,563017029469773901),(397,7637857358011517993096),(398,391859351230611481),(399,7674750846158937096327),(400,116008275722372),(401,123315045795675641727344672),(404,7637744768020833730696),(411,7969961819877632319624),(415,262474421489161483201370275844),(416,7969898751338826875013),(417,391859902060232723),(418,7637821338010592051336),(422,981902929958609095),(425,56629546786838),(426,4990042280206309504228332823298182),(428,8707894637619850805385),(430,68010121106634758944252064),(432,74357498236005667703169159),(433,508963939410526255),(434,4612240023311276949550),(435,2535563662182861605787519361892356),(436,37782842811414110789640214),(437,563003285440143392),(438,65289669010057028514816135),(443,810732055700734004),(444,137454054760658),(445,123709890871443),(446,5922733506630612869701197491388420),(447,1837526928123871308),(448,141304090329280),(449,74357498236005660521848857),(450,57181517570055),(451,127008090284164),(453,3468379745206075965444),(454,9445859000900493320391),(455,6308945939),(456,224307217989731),(458,508966138500735024),(459,137455463948463),(460,563017030140936269),(464,968372886065676340),(465,1040449724912705686),(471,127008023060633),(473,139104261497021),(474,139103724904655),(475,1139536613565079697),(481,5838544903),(482,137454457462977),(484,9224480048819698139286),(485,1062975419631083653),(488,32038415985864117714042884),(492,123709488111800),(499,609136625549358371544742027314),(500,797199263834374224),(501,119860593524848),(506,16913186940),(507,5838979091),(508,9076766415366501589030),(511,117659824619572),(512,262471096758649569837196713990),(517,3099287214106433699844),(523,9261373541367915528358),(524,477416199211548711),(530,118761685827734),(532,104466155307150),(533,123709488177287),(541,8302025742748017164438),(544,116010826244260),(546,508960090381033489),(547,262474420308385197304903254020),(548,4169459613798484017169),(549,16980017204),(551,7674638261117061832837),(552,8302007716803763241012),(554,7933005276386017091719),(559,120957017620541),(563,32040076413534074370113612),(564,8818557083264948281497),(565,4612172464368527114300),(576,139103590424767),(577,68725181653069),(584,869298094323564697),(588,623987370962314245401757188232),(590,436871705521209361),(591,532372554204945829879240466457),(594,77378373754336014845083793),(597,7416419867933875028103),(600,56628070391816),(601,138550613057660),(605,722988418740655753939327975428),(611,1062977070777794724),(614,139103322169534),(617,3911142141423495249991),(618,15302197353),(622,123315045795675641995862097),(626,1315079681447624741),(630,1071984270166769830),(635,990898032773046412),(647,1153058959534121150),(648,4612172457768168833068),(649,4169432579004164341805),(650,34156250045217882449068076),(651,58830784634918),(652,134704671678662),(653,13423149161),(654,69822882543159460287029401),(655,9335097462319832735945),(656,98967321649204),(657,57181517258799),(660,4169432590551519699012),(661,140750441906352),(664,1152978686124277801),(665,125359358812256),(666,33853944789819434383802372),(667,137455464095937),(668,15436415081),(669,1013416031648391321),(671,8449626711987857039533),(673,12953493673),(678,139100570427539),(679,1013429776953188485),(680,120409275236502),(683,123708951240879),(684,563000534513369133),(691,16912310364),(706,135802438254779),(708,7637857365159350247560),(709,118761685827763),(720,118211594494105),(727,463924093772251215),(730,123152349528105),(735,144297005587189137069596036043523271991300),(741,126455917649972),(743,126458870440032),(746,1153060608667254972),(748,1098984424098644121),(753,17181819070),(754,97926681151980904263548932),(761,213856219611140),(762,104464343285907),(763,216055242866692),(764,92917927378968),(765,15436677225),(766,1751958533056086060),(767,222652312633348),(768,37783101295547713162223684),(769,12953575596),(771,106115557138606),(772,3350793),(773,12953559214),(774,51682885386247),(775,1139537711398584407),(776,51683154124822),(777,68726725247027),(778,378315564046663684),(779,3252501),(780,139104597278913),(781,1153056759973896398),(782,3172948079714691497988),(783,8265105221456351142038),(784,1076480171736342663),(785,797212457570738214),(786,47832111587335),(787,55529364168745),(788,56628405936150),(791,463918593932075033),(792,3318049),(793,436896995362414609),(795,9445201396731224834073),(796,3252517),(797,463918595072925721),(799,3350821),(801,3252519),(802,3285287),(804,1153027620096835737),(805,1751958535203831884),(806,1783483730447679532),(807,73753182900152593737654468),(808,1819512527466643500),(809,12819161110),(811,22542136057863),(812,218258896773124),(813,16980492481),(814,57177356419077),(815,9798992004),(817,140753998561452),(819,722988418814451728636589441028),(821,7121298999747328475289),(822,7969862727490080022661),(823,15436611689),(824,15302393961),(827,51682885181459),(828,106115355779217),(830,9445872501804106219680),(832,3318085),(834,61961359424410016878747654),(835,378315564382208004),(836,1135030266232406171),(837,3837138962656239214599),(838,1013428127752855750),(839,4612194985665198686249),(841,1824016129241759820),(842,1783483732595425356),(843,3910984495093021786156),(844,139102583455768),(845,7121298999747664085137),(846,137455396987073),(847,563003286044188704),(848,68725584339004),(849,981902380337037398),(850,137454054727873),(851,247606143699950350403966746630),(852,139102583586856),(853,139102583685172),(856,9445746393866841956512),(857,1139530566855147724),(858,8781690629361354981542),(859,1130531065322373289),(860,139104194666711),(861,10847144909993683369990),(862,756685010740740136),(863,106115355779241),(864,1026900988382969956),(868,1040455223410835657),(872,112713163669609),(873,14362869864),(874,105562915258500),(879,9445746381771073061038),(883,139103254085719),(890,3763487110841554223108),(892,137454927143102),(893,59380540940324),(905,441403896880578610),(909,1013428677173125280),(910,563012082607079492),(912,7674710322558450933896),(913,968387732090126486),(916,9298226487218318319738),(917,123709488152729),(918,67707741933638032379027606),(919,15053020599040051159118),(924,1008886589873487968),(930,1013428123457339524),(932,563017031214661709),(936,810728206269186100),(944,140754468790447),(947,3984965149812410720297),(955,222656809082886),(959,125356406022196),(960,125357748265065),(962,15301681236),(964,4169432557562009690129),(965,224855832567814),(967,7564070390513779482760),(1006,1013420427345838225),(1010,101167217877125),(1012,51682885672982),(1013,563009333223923780),(1015,8302025743848535761056),(1019,37783101318059662709923844),(1020,109414158901383),(1022,51682885484569),(1023,4161183766),(1025,118761685926041),(1026,103364831633548),(1027,84122774044756),(1031,495453140528439366),(1032,7969862727489610236040),(1034,3911137635074820390988),(1037,139102986444981),(1039,123709823844545),(1040,119307280056404),(1042,119307280056406),(1047,3689691126247949647876),(1048,101716972601368),(1052,135802304004277),(1056,101715093651496),(1059,968384434159108228),(1062,1153027619828400281),(1063,123708011364494),(1066,8560262140434176327816),(1068,125354526973976),(1069,53332421550148),(1070,88520954478676),(1073,869295893421031447),(1074,1153045214162190489),(1077,84122774044758),(1079,972888030699503761),(1080,47833453633555),(1081,140754468913390),(1082,4026966052),(1083,4094124070),(1084,8389484636),(1085,37783101313563761207377956),(1086,16980336855),(1088,76473634987712128386293907),(1089,4161183782),(1090,468429893160902701),(1091,51682885673030),(1092,16845750444),(1094,508960090515251217),(1096,495453140528119846),(1098,563017029805252677),(1105,105565801324718),(1106,563003285440069692),(1108,73753035317191154129543332),(1109,900799097895395409),(1110,990895282853126277),(1112,73751411787505791117041689),(1113,906206264896267624863181963310),(1115,7121298997547969544253),(1116,47834259308569),(1117,135255903920318),(1118,7895855029175781105673),(1120,7121298999747529801873),(1124,3557081110),(1126,968375085693083784),(1127,16510730427),(1128,828750302635163671),(1129,563017031214735452),(1134,68916889132204192324452512),(1135,990895283725664401),(1136,8523413684433733386406),(1141,4612194982366664065072),(1144,1153045214363582624),(1145,7969898764533436194949),(1146,563017031214735420),(1147,563003285440167968),(1149,1126004373065261234),(1150,846777897163235461),(1151,57177826205701),(1153,477416199010238508),(1155,15301681193),(1157,990895283188793477),(1159,684626311486185496),(1160,1134986279256465449),(1161,79170474745897),(1162,6494006103054195196039),(1164,4612172464368527310884),(1167,105562780344361),(1168,32040223973969267557703684),(1169,508960090381459488),(1175,140754468913342),(1176,1076422440597127216),(1179,1013430876397641888),(1182,15053052129185513554001),(1185,1747430194417139756),(1187,968378384227901575),(1190,486445941138989061),(1191,3837386691975785865248),(1192,120410953269398),(1194,120409141018764),(1196,4160954387),(1202,508960089911697440),(1203,130307430523052),(1204,75566940379744647105871920),(1206,885524789128048197636),(1207,1153058960070983886),(1208,16980304065),(1211,468430992672604201),(1212,7969916788280344584325),(1213,972895731106570441),(1215,1040450275608019076),(1218,15089670863666976956420),(1219,468429892825489444),(1222,7674750854956036792453),(1224,139104731275454),(1225,1067415241476603984),(1228,378344154771636230),(1229,378330957209452548),(1230,756673463385301032),(1232,37783101295547713162223652),(1234,2550317075),(1235,5838782483),(1239,66800715545551981398753420),(1241,2150190451166439119284305637031940),(1243,7305658333200229924999),(1244,12818202662),(1250,68725584339012),(1253,609123927916993239555825434662),(1254,9445746394416597770400),(1258,4169450606599229276177),(1260,1076457629264707728),(1261,722988418703555085364703068164),(1262,234200375970807812),(1268,6087988553658181394524),(1269,756656420283547670),(1274,1044962122311262409),(1277,8781695141208057897161),(1278,68726725238869),(1282,7969961814928219381907),(1283,139104597319868),(1284,15053358369012103946318),(1286,9445602261634255159359),(1287,1108004270019068039),(1288,1108003719927611527),(1289,8254898198),(1296,51682885287961),(1297,15302459497),(1299,140751515803838),(1300,1139544861982818492),(1301,65289669010057028514816133),(1304,563003285440184388),(1307,51682885287958),(1310,47834460635158),(1312,109957673000977),(1316,30829305680793252013326340),(1317,120411020517574),(1318,563017029805056045),(1319,47832245657604),(1321,47834259144711),(1323,118211594469526),(1325,9445746396615621025952),(1327,4612194982366664163364),(1332,1130538760830238870),(1334,1130538760897486998),(1341,495453140527923222),(1344,234200376306352132),(1345,14610298741271156154444),(1347,47832916992025),(1349,118761685827737),(1350,4612194982366663966756),(1352,32040297760945562395926534),(1353,47830433603591),(1355,56629010014249),(1357,1108020212937572502),(1358,4612194981816908029993),(1360,1013428677844074649),(1361,1035941177416278159),(1366,37783101295547713161920529),(1368,7121271966602812784693),(1369,508967238012477517),(1373,137455464202433),(1375,68726724976693),(1376,4169459613797343174701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2060716 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c0cf82170eb9 0x20bc2ae868a879b 0x9dc209802303ca 0xb2c14c829f0aee) (w 0x14843af80ab0b8a 0xf34225876508c2 0x1d8c0ba875b0ea6 0x4ac2e640ab8e6a)) (q (w 0x1184241852d0b8a 0x17142b780c083cb 0x1a042f242cb93fa 0x5fc31a863d0c96) (w 0x15840e181bf0036 0x2ac24783dd0596 0x1d9423083cd03ca 0x1d6c3af87530896))) (q (q (w 0x1cd43b1852102ea 0x1d5429083ff0e9e 0xeec247401b8eb2 0x1d943aa888708c2) (w 0x1d6423f84150d56 0x123412f85688157 0x4e4179825b03ce 0x55c00c84f909b2)) (q (w 0x1954323867505da 0xe64325869306fe 0x8b401f856f0806 0x1ff41c7841f0836) (w 0x6c0d9875f146e 0x1d6437f80e50156 0x55e20a86ab0eca 0x8b42b183650af1)))) (q (q (q (w 0x21c427c84d909ae 0x101400289a704ee 0x6432383c31336 0x121c349831d020a) (w 0x1d7c23084630912 0x394055801b0366 0x105435587650dfe 0x5d63ac815708fa)) (q (w 0x4ac32284f90d75 0xd9417985cd0ce6 0x284c529829d045a 0xacc2b8856f0b5a) (w 0x2ac00d81b30ebe 0x1aac3b286ff01ca 0x1d640ab847d082a 0xf0c03040ab82ea))) (q (q (w 0x24f408280190c12 0x5d422280ab0916 0x6cc3af815708fa 0x1d6437f80e50036) (w 0x293c3f440ab8ec6 0x6cc420810a82af 0x5d6055801b0106 0x6c1ff82290efd)) (q (w 0x5d41bb84150d56 0x2ae055874f0296 0x1d4a0bac5f50ea1 0x3cc18740ab8156) (w 0x118400d8493026e 0x1d543ac844b0eca 0x5fe3a980ab0eae 0x79605589710ead))))) (q (q (q (q (w 0x113c0bac3a102e9 0xf6c37182fb04d6 0x123c09b8139093e 0x7943b284610d3e) (w 0x1d5c00d87590eaa 0x1d3c0bf86ff0156 0x15dc1a5800282ff 0xdc53d829d0eba)) (q (w 0x42428680e1020a 0x149c2ad855f0eb6 0x1b8c3a9808107b6 0x324067801b088a) (w 0x11840bf88f7077a 0x7943b2836b0ebe 0x1d5c3ac874f0eaa 0x2612001c6ff0156))) (q (q (w 0x13fc4d084dd110a 0x17142e682cb0ada 0x23dc1de80cf0006 0x6c0d9875f06d6) (w 0x1d9423086ff02fe 0x1d643a7875503ca 0xa740cb82168007 0x3f43a985cb0efe)) (q (w 0x17142e686130256 0x1d540f2876508c2 0x1bfc3a780ab0eae 0x1d640bf80030916) (w 0x2ac0ba8756806f 0x8840d881268257 0x2b405a80990c16 0x1cc0c4844f010e)))) (q (q (q (w 0x1494293875b0256 0x4dc24f82fb006e 0x1114371826b0006 0x1d9423086ff0036) (w 0x2ac3ab875503ca 0xe3b187590e9e 0x10942f8858f0719 0x10cc07988111006)) (q (w 0x169400d844b0106 0xe00180ab0eae 0x6e07982fb0e45 0xaaa001c0030ea5) (w 0xc5c18a85b90d7e 0xa01bc2fb0a6e 0x10bc3a94073860e 0x2b61c4861a8157))) (q (q (w 0x114400180ab00e5 0xe001874f02b6 0x2a8a039c42f06b9 0x6640be40ab87aa) (w 0x7244e686b2816b 0x4ae23b8a5a824f 0xa0bac3c50f69 0x11b440d817d81a2)) (q (w 0x10d4384812b0d46 0x1282093c7a1024e 0x49e093847307e2 0xa095c6070005) (w 0xe6c44a417f85be 0x7961a888e08363 0x79e16d8269062d 0xe2a110c5a30611)))))) (q (q (q (q (q (w 0x13dc11b425b8c1a 0x9f447d42378c16 0xace13b83d084bf 0xfaa165c0ed0cbd) (w 0x3443d642db939a 0xbce215865e85bf 0x1eea183c1690f59 0xcfa184c30712e2)) (q (w 0x15bc2018399019a 0x39420d8677083e 0xd760b98368863b 0xd963dd804b0f59) (w 0x173425c839d0a69 0x34c20985590476 0x9c423080eb0ade 0x179a11dc7e30f5a))) (q (q (w 0x74c14e4369882e 0x34c32881a10bfe 0x140c0b980b50196 0xa040e041d384e2) (w 0x197c0b387d7033e 0xd04086805500da 0x1b600087bb0f3a 0x65c0cf82170fad)) (q (w 0x1eec03680db053a 0x1f44138879d0002 0x1f6c16282c703a6 0x674182864c80db) (w 0x9c43ff829d045a 0xb3c4fa83ea8683 0x12b41a080db05f6 0x1b41a0c4f10a72)))) (q (q (q (w 0xb7c38a81550f3a 0x1eb40e987d10366 0x1f8c11d82c5058e 0xd04000406d8fb6) (w 0x1f4403684330f76 0x1f6c3ce81b303a6 0xb1c16282df0e2a 0x1b63d687e30476)) (q (w 0xa7451e82250001 0xd0621980db0f76 0x45408580cb01a6 0x1b43a582a70bf2) (w 0x1c540aa82710f3a 0x1d2a036c7ad05be 0x36c01a830f037a 0x68c441829d044e))) (q (q (w 0x5ec33d87bb0bfa 0x1e74207882f065a 0x34c06582710fb6 0xff42d087ba8347) (w 0x1e740d1841307f6 0x4541a0810a8347 0x74c3a582a70bf2 0x32c06982810346)) (q (w 0x1eb4230806d0726 0x8ec16282c702aa 0x9c43ed879d0fc6 0x197a036c2df0e2a) (w 0x10cc0b3834b06da 0xa74116844682cf 0x1b20d1c2710ffe 0x2b41f5406d8612))))) (q (q (q (q (w 0xa4c2d281ed07e2 0x6f61a583470f8e 0x6f43dd80070f59 0x292c3dd40078f8e) (w 0x1c5421a87ad001e 0xa4c1f882da837b 0x57c00787bb03da 0x1c5400381bd086a)) (q (w 0xb7c03687ad0f8e 0x115432f40078f3a 0x128a007c8f3140a 0xfaa036c3f10bda) (w 0x1b42f688f10d62 0x1b60a8879d06ca 0x1e74036842f06c9 0x104c011815680db))) (q (q (w 0xc1c3f1846107fa 0x6f652787ba82af 0x8f4256826f07cd 0xaf441c84d50a72) (w 0x13c40de8a3d05ba 0x8c00182a30002 0x1f8c23083fd0826 0x1f1c3dd8157060e)) (q (w 0xb2a0abc00700da 0x12440c2861f03ea 0x167c256822a837b 0xce42a184d50a72) (w 0x3942098a3d064a 0x13c40ab87150872 0x1e74230800107fa 0x1b43e380070006)))) (q (q (q (w 0x1eb43dd83070fc6 0x10cc0a5800e82af 0x87437b400f8546 0x74e1dc83df0022) (w 0x1c0f6c5430005 0x224301813483eb 0x1a404a812d0166 0x1d406a412d81f2)) (q (w 0x197c19981910477 0x1f5a096c0c5025a 0xa940eb84f10cce 0x12bc0c8828d0b2a) (w 0x100211ec0030b3e 0xf8c0e9882f0e5e 0x3620e9c7db0f3a 0x10fc34a40d991ee))) (q (q (w 0x3641f183df03a6 0x45c31e823d0cbe 0x195c03e80c90eee 0x4e402e849d019e) (w 0xac257812d0dee 0x29c06281f50e96 0x3c38a87ad05ba 0x1c00187db0f3a)) (q (w 0x55c20a806d0f8e 0x180c44482c0800f 0x27c09a400f83fa 0x43d1406d8cbe) (w 0x29e1a6842c813f 0x266206cc6e70f61 0x31c3534117873a 0xd2c199822a825b))))))) (q (q (q (q (q (q (w 0xcd40064157895a 0x7d6176832283a7 0xcaa015c02b0005 0x21ea0d8ca8d0362) (w 0x1a24090422b8a4e 0x9be23e8610847b 0xdc4276862106e5 0xa6401d8008857b)) (q (w 0x197a004c2710536 0xacc14f403b81ea 0x154c2f142b38536 0x2c038819485b7) (w 0x1c60798387026a 0xd9a16fc03b12fd 0x3bc4bf4307858e 0x34c18340ef85be))) (q (q (w 0xd240c942df8196 0x26417f81328327 0x48404482d0860f 0x153c0144309860e) (w 0x10c02682bc8053 0x13600881228087 0x48e23a837b08de 0x1db2026c0130099)) (q (w 0x21ca15ec76b02d2 0x290437b430f8aa6 0xcae41784008647 0xcd623884790099) (w 0x25521a0c3f10099 0x10442e64349828a 0x1b521b2c52708d6 0x28c21b3c0f701f2)))) (q (q (q (w 0x1694056436d87fa 0xdc616e8002815b 0xb7413c82f511f5 0xf7423f848e85eb) (w 0xdde4b886a886e7 0x222439e82f502f9 0x2ec13282690cf2 0xf9437081590116)) (q (w 0x85a17ac74b07b6 0x1b44467836f09c6 0x25a427884d50a72 0x9a433c86031112) (w 0x22c05d824f04ca 0x1112132c5a502b2 0xdee3708269933a 0xdea132c74d04ca))) (q (q (w 0x1d2c17a826507e6 0x17d2132c3770e9a 0x1af407bc2fb01ee 0x1b840ac806900ea) (w 0x1d343a5826504d2 0x51407b426586ee 0x5f616e817c84d3 0x1cea17ac1450251)) (q (w 0x21c17a426584ca 0x11840be84450dc2 0x3e435e873d0336 0xbec0a2872301ee) (w 0x7c1bb874d090a 0x21c09042f58e96 0x4cc0be86bd032a 0x179c39e80f701f2))))) (q (q (q (q (w 0xbec0a28551023a 0x169413282f50b6e 0x1c4219873a8267 0x3cc2d285e70792) (w 0x4cc37e815505f6 0x2411181f080e3 0x74c265818f03fa 0x8343a185250d7a)) (q (w 0x234c2e280030ff2 0x16a42ec842d01d6 0x15f42c6858f0b22 0xb3c17e846100e2) (w 0x6c07980f70e7a 0xddc3a6874705f6 0x5543a585a5082a 0x1cfa00dc1330dfa))) (q (q (w 0x1bd2038c01b13d6 0x120c1dd810909ea 0xdb4443848f0046 0x3a439e84610002) (w 0x1d34038838f0e8e 0x1c600d873f06ee 0xc4c2e284b70181 0x89414e40f787fa)) (q (w 0x28f401180f70ae2 0x1184000836d0686 0x11fc1bb874d0e7a 0x6c39f807108fa) (w 0x4a4046806c8267 0x11ec00f860b03fa 0x2a0c32683930446 0x15c42d686590ab2)))) (q (q (q (w 0xdb407b8023149e 0x46439e84610002 0x36c2a8813105fa 0x1c423f847d0266) (w 0xddc3a684850e8e 0x6c39f814505f6 0x1cfc025873c8037 0xc6416e82aa803f)) (q (w 0x289c091406d862e 0x56c2f684a3103e 0xfa4036407185f6 0x56c21784310a36) (w 0xbec2f18547003e 0x6c3a080710bda 0x1644107828c803f 0x14ac01b81fd0afa))) (q (q (w 0x10a439586a50b4a 0xf5c1e9873f0c16 0x1cf4091804b0aae 0x178c00f83db0942) (w 0x1d042f6815b05f6 0x2a2a00dc74b0036 0x20c4001401f868e 0x6e00d8736806f)) (q (w 0x1b64bd858f072d 0xa038c27b0005 0x17b405840f78546 0xb9c00140b18526) (w 0x4c60c580028233 0xa099c1810005 0xa2400141818fca 0x63e14680028317)))))) (q (q (q (q (q (w 0xa0e9c2850005 0x167c00142258b3a 0x9ee150800284cb 0xa0c2c1850005) (w 0x61c001427984f2 0x6360c68002830f 0xaaa0c8c1910005 0x9fc154428584fe)) (q (w 0xa3645180028513 0xa150c2d50005 0x31400142a391fa 0xaa64588002818b) (w 0xa155c8dd0005 0x95400142d59412 0xb7629d800284ab 0xa119c27f0465))) (q (q (w 0xb4400142e788d2 0x4f609e800285a3 0xa02fc05f0005 0xb8400142f59072) (w 0xbe13f802e85c3 0xa1a1c54d0005 0x9fc30742a5854a 0xdee248800286ef)) (q (w 0x4921c4c66b0005 0x14fc001412584fe 0x5600a800284ff 0xa1c5c4b30005) (w 0x6f4001438d8882 0x79e0f38002837b 0x75a001c3090005 0x17bc09341d7895a)))) (q (q (q (w 0xa2a093c1510f26 0x3443d0430981b6 0x54409e812f0e12 0x4f601a829c825f) (w 0x15f42c8820f031d 0x168c29b852b0516 0x21dc06d819f0f6a 0x49c1fa82c50416)) (q (w 0x17b4097873f02a2 0x1edc34b428b8586 0x1cfc0cc820d0516 0x49c1fa82df025e) (w 0x1edc097873f0f42 0x1ddc33482c88733 0xa7c16e870901c2 0x1e8410683991106))) (q (q (w 0x5d2145c28b0586 0x184c2d48299033e 0x49c1fa828b0b8a 0x10ea0bac12f0e7e) (w 0xb7c16e428b81b6 0x115c16187b70516 0x1e8409383f502ea 0xe521ccc12f0e7e)) (q (w 0xbb41bf87bb0a0a 0x1a5c3848203019e 0xa6c10582dd04ee 0x6740cc83990ffe) (w 0xb0c097873f0f6e 0x5d42e1846508ba 0x82e3d0812707ea 0x220c14f82dd0515))))) (q (q (q (q (w 0xb0c0ba84570416 0xa2c1eb812282eb 0x54417d81350bc6 0xdc416e80db0bda) (w 0x82420685c88247 0xbb40d083910b5a 0x32c0b68627033a 0x9c44418a9701a6)) (q (w 0xacc29787ba8417 0xdc416e8709019e 0x82c0918a130b8e 0x49c1fa87b702ea) (w 0x48e097873f0f42 0x10342bc82130721 0x24c4287417591ea 0x14140ba85a90b7a))) (q (q (w 0x67c14887b50f76 0x5d612782f1033a 0x84e28288f506f9 0x70c31a80570be5) (w 0x171c3dd85050426 0x5d414e857104ee 0xc5c384824f019e 0x49c1fa837105ba)) (q (w 0x4bc39f87a102a2 0x5d609182f10bda 0x1eec3bb852f0ca1 0x1ed428782e70e12) (w 0xa740ce819f045a 0x17342b885a90b5a 0xfd43db81750b92 0x4bc39f87a1024e)))) (q (q (q (w 0x5d609182f10bda 0x1e2c2e483910201 0x6840ce819f0b5a 0x32c0b68627053a) (w 0x1edc0ba827101a6 0x1cfc3d0812707ea 0xd7c0a64101825e 0x1fbc2ef828f0f26)) (q (w 0x15940ff83db0a8e 0x115c2e186970ad6 0xac409383f50f6e 0x1eec28285a3049e) (w 0xb0c097873f062e 0x17b40a8812305e2 0x3241df8108829b 0x81c2b585651232))) (q (q (w 0x53434b8505041a 0xb7c07b8709019e 0x88435187bb0726 0x67c11687b505b6) (w 0xfd43db8197033a 0x4bc39f87a1024e 0xc5c12783150562 0x48c17881010586)) (q (w 0x250a0a6c5ed02a2 0x6fc02b82070be6 0x33c3dd85050386 0x9c413b80f70e12) (w 0xc5c127814d053a 0x40416182b1062a 0x4bc39f87a102a2 0x40609182f10bda)))))))) (q (q (q (q (q (q (q (w 0xc240e181e71179 0xa5c097873f0a0a 0x1c2418b824f0202 0x48c178831501ee) (w 0xdc43dd85ed02a2 0xc64311810a829b 0x65430584a482eb 0x213c2f1829505fa)) (q (w 0x79e06d85ed0066 0x3ec0be82850629 0x1e84065814c83ff 0x81c069861c840f) (w 0x4040a681e703fe 0x4bc2f6812305e2 0x1ec4080c1510f42 0x179c1c085e28247))) (q (q (w 0xfb41a0412f8b46 0x74c22b89e8829b 0xb0c11541e78556 0xb420f3c52703ce) (w 0xbca0ffc2a111be 0x91c0564207818a 0x59a106c4a3029a 0x179a0b3c34b1456)) (q (w 0x154c28586b50482 0x164c2c7842513ea 0x84e1a585a70846 0xe00183070541) (w 0x41a115c0070ef1 0xe9c0dd410782d2 0x3cc21641bb8526 0x13c061865e8483)))) (q (q (q (w 0x71213bc36f0216 0x1184091405780ae 0xa2e175818a8247 0x8c611882351105) (w 0x149c3d983cb0121 0x1ef43dd89d50a4a 0x99c3d886ed0f26 0xc442f6824f04d6)) (q (w 0xaec17d860b062a 0x15642d681a28123 0x48c07580cb01a6 0x9c408587a101b6) (w 0x147404187b506e2 0x8d63d882c30f6e 0x10dc396866d10d5 0xc442f687bd046a))) (q (q (w 0x7cc0fb82630632 0x24617d82bb0122 0x404396822910d5 0x24427f87930f66) (w 0x19e2048c2bb0f76 0x1bb42ed858311f6 0x14941f28315005e 0x15542b285690c16)) (q (w 0x141c25684e90a8e 0x65c0cf87b50b46 0xbec08580db1192 0xbe127873f0a0a) (w 0x12b4275852506b1 0x5ac4ea85a30a0e 0x71437681970f6a 0x15403f81c30962))))) (q (q (q (q (w 0x1ec439f8505005e 0x2443c9824f0202 0x88c2d68902805f 0xb0c30580eb0416) (w 0x4043d8802f0622 0x9c40b682fb0f6e 0x15a2017c0910e7e 0x7ce28282530462)) (q (w 0xbe3d9802f0f41 0x15b409186810361 0x12f44a689190ca2 0x5cc29380b504e6) (w 0x1edc282816d005e 0xbe13880910e7e 0x67c46480db02e9 0x17ac18a82e30f6a))) (q (q (w 0x1eec282802f0f7a 0xbe048873f05f6 0x13c0c5827911c1 0x5600a8265095a) (w 0x1ed400a81e70f65 0x1540cb819f0216 0x83c3de81c5037e 0xdec2f5824f02d6)) (q (w 0x141417d83150622 0xbc1b8873f0f76 0x31c08b40158122 0x13d406884bd04ae) (w 0x94c049402f8952 0x2462c380a4809f 0x24e24a81fb1505 0x63a052c01903e9)))) (q (q (q (w 0x63a08bc1190262 0x101c1bc4123831a 0xbc400441758b6e 0xef456081c68013) (w 0xb41d6823c8363 0xff418980c0838f 0xecc2ea40c1820e 0x11dc2f486b9099a)) (q (w 0x11dc34e861883eb 0xa9c00d41f78b62 0x88e2d3830e8417 0x8a613d818503a5) (w 0x8d61758225140d 0x8f62e889670ba5 0x8ea12bc88912d1 0x243c224423b8666))) (q (q (w 0x97a147c7150dba 0x2be30180af0d6e 0x38606e80e10be5 0xada0e3c1c70251) (w 0x97e2cd852505ca 0x27540cf813d12d9 0x168c12782610962 0x120412f892f062e)) (q (w 0x49c17287b10bd6 0x32c06987bb0a0a 0x34434c815504e2 0x2449741278f42) (w 0x1ecc0d482610b46 0x1e8406885eb024e 0x49e0aa876c8013 0x49c3b680f70029)))))) (q (q (q (q (q (w 0x3dc0aa8114824f 0x6a60f0801a827b 0x3dc09e83710545 0x281432f413d904a) (w 0x78621880f702be 0x5fe112817f0315 0x78439c88251409 0x52c07b8127027a)) (q (w 0x15fc2ca818a827b 0x3dc22a879483c3 0x61e0c3801a84bf 0x49c09e814b04bd) (w 0x10c4023811284bf 0x4f407a825f02be 0xc42023c12701ee 0x3dc0a5837105f6))) (q (q (w 0xdc41bd40f5849e 0x3d40e2816b0227 0x8aa07ac01b00aa 0x3d600d80f50a0a) (w 0x1bac4898aad0f49 0x57e2198336827b 0x97e07a812701ee 0xc8a148c0f71199)) (q (w 0x57424b82939156 0x1e442308291026e 0x11c09380f504be 0xe2c1128214808f) (w 0xea023c0f7008e 0x16e4160810b0186 0xc4435f81d104f2 0x44c11481330c06)))) (q (q (q (w 0x11c07b837102aa 0xe341aa403b824e 0x2c088802700f2 0x11e1b68106804f) (w 0x6f203cc0f10955 0x62a061c03b082a 0x79a078c57d0b22 0x5ac07b84ff03da)) (q (w 0xd8436040f582aa 0x13540998229015e 0x4278821f1446 0x3d400340af8f4a) (w 0xdec0f082f5015e 0x62c132817f0716 0x27a01dc03b01ee 0xbd455d40af8a0a))) (q (q (w 0x2762078c0f701e2 0xbec1c4869b041e 0xdec16e80f70186 0xee078803b04f2) (w 0x29ea061c5050001 0xdc401d40f1833e 0x3d627c80008077 0x6a035c06b0035)) (q (w 0xe9c00640f783ba 0x4841a280bb08a6 0x21c181830b0252 0x2c621880b08223) (w 0x24da010c0210d0d 0x10cc00f411382a2 0x4860a1821c803f 0xa2a0a8c42f0419))))) (q (q (q (q (w 0x10c40dd417f844a 0x1b62d2806c8317 0x13a0b3c43302cd 0x47c083404f89f6) (w 0x6ee0a78236823f 0xa0abc50702ad 0x50c0ff40038286 0x74627f8a5e837b)) (q (w 0x1ca20eec4a905d1 0x99c00d41e78b76 0x4ce099801a83db 0x6a0ffc2630035) (w 0x142400d420d84d6 0x856286801a841f 0x6a10ec50b0035 0x75400d422984f6))) (q (q (w 0x206040801a83ab 0x6a041c0830035 0x19c00d407780ee 0x1be037801a80cf) (w 0x6a0c2c1850035 0x6b400d41ab8356 0x60e0c1801a835b 0x6a0c4c1890035)) (q (w 0x72c00d407b80f6 0x7660ec801a8397 0x6a0efc1df0035 0x6cc0d7401b83b6) (w 0x76e0d982ac835f 0xa2211bc1b30509 0x61c26441b38366 0x82c426425f84ca)))) (q (q (q (w 0x99e07e835c84c7 0x9ae47f840b0385 0x45e2c8857d022d 0x4be17f8555025d) (w 0x109a13dc39705a1 0x802142c42d06ae 0x902100c5b305ca 0xf2409a858f0156)) (q (w 0x50407985a50483 0x4340d980828513 0xccc128410d821e 0x10405b42518312) (w 0xbbc2f040418176 0x135c46440b78bc6 0x2ee2b980e51172 0xa2e20a837704c1))) (q (q (w 0xf22148c3351451 0x26e437c42958b1e 0xae44bb85470aea 0x6140e94297833e) (w 0xa9e20488468547 0x3a155c5b50385 0x1e52007c27704fa 0x82c43142778106)) (q (w 0x2afc481427d84ee 0x1e8a156c5270372 0x12b42758339147a 0x27a158c5a3041e) (w 0x2ac413e82b10a66 0x2bc01d820b04ee 0xf0420d40af8f8e 0x2bc2e74277883a))))))) (q (q (q (q (q (q (w 0x36204fc76f013e 0x3c43d340af92e2 0xac60cf889084fb 0x3400880130e89) (w 0x1daa006c47308da 0x62c026401183ee 0x7b40fe4013815a 0x178c18b85b90aaa)) (q (w 0x60c45440ad8bc2 0x16e4026855503fa 0x178411085e30afa 0xbec11041f7895a) (w 0x62e058818b009a 0x13215bc0b10025 0x1312110c2db0442 0xaee2cd853d0306))) (q (q (w 0x1ae03580770cbd 0x1ec203bc0010f25 0x80c289409f813e 0xa2617882888407) (w 0x1c1203bc5fb00ed 0xf0440742c181a2 0x1c8c2a8804c85bb 0x229416181c685bf)) (q (w 0x1c4a016c325005a 0x15b40a941c78886 0xba619e84da85cf 0x2e404580970099) (w 0x2ac52b40418082 0x16941e481350b1e 0x922055c0f9012f 0x7b40f5400d801a)))) (q (q (q (w 0x82c13182e502aa 0x65c0ec40b98bd6 0x52c079824083b3 0x1da40f5c5a505f6) (w 0x7b40ff82568483 0xb42124c311049e 0x51418881ed03fe 0x95e114837105f6)) (q (w 0x1da4131c9710f3d 0x8341b8831085db 0x111417d86e9017e 0x1e54115870508c2) (w 0x90417682c10452 0x8a41ec42418ed2 0x17b415b870501a2 0x1be2120c2410ed2))) (q (q (w 0x9043c842b78a8e 0x560aa80148483 0x1de3c8824100ed 0x7b40ff86030dbd) (w 0x90610585ed109a 0x50421980f30219 0xf220a0c077021b 0x5040fc42ed81b6)) (q (w 0x34438441418ed6 0x7240a6886485df 0x220c11380a8829b 0x4ec0d2822f00c6) (w 0x17cc316864d0c0a 0x16b42ac817b060a 0xdac241839f0ae2 0x8c49080cb0182))))) (q (q (q (q (w 0x3ec08f80470b5e 0x7e423083fd0eea 0x1dbc27c84f507ea 0x28436982bd0eda) (w 0x132060c1410ee6 0x26e0a482cf0136 0xa9a060c0c10ed5 0x3cc5458803004e)) (q (w 0x7e21985a5003e 0x147c05380f90cbd 0x63c2ca8597054a 0xbac1128215030e) (w 0xa12013c87d018a 0x97c152865f01f2 0x5062a0804c814f 0x17844b785890601))) (q (q (w 0x163c05341438286 0x16fa053c1430b1a 0x12a438e802506c6 0x169406280a6804b) (w 0xa42053c081042a 0x1bec1688525072e 0x8942d8816b0266 0x23c018414385d6)) (q (w 0xdbc423834d030a 0x7e01b801e8063 0x264c514403780ca 0x115c22c8815078e) (w 0x9e2d28026811f 0x1494446801d00c1 0x28a440a860900fa 0x422b845905aa)))) (q (q (q (w 0x1dbc4b282eb044a 0x754018401d8eea 0xc9404080318e42 0x125c20086e507b6) (w 0x50c0e9801d088a 0x7744a7887d018a 0x1dbc17585a512ca 0x9c3b884a90eea)) (q (w 0x89422b82d6803b 0xc940184061826e 0x18fc24784bb07b6 0x2043ba837f102a) (w 0xd9c3914031818a 0x17c06a82f10436 0x89442d83250552 0x17e09c86e5026e))) (q (q (w 0x123a03ec3270a51 0xc41ee854905ba 0x184067805f00fa 0x20443e814303a6) (w 0x12a400e81390dca 0xdc17580270ee2 0x1694000877b0b62 0x1c0200ec76f0ee6)) (q (w 0x29c3b8401f803e 0x9e23084450dca 0x234c2e685ad0049 0x7c01389a10a4e) (w 0x742dd84610be2 0x1de43b787730eea 0x7636980c100ee 0x162c03682a1031d)))))) (q (q (q (q (q (w 0x1cc02681850a32 0x51c38d8175040e 0x740608077085e 0x7e128865e803b) (w 0x1dac337801d0da5 0x82c041815e803b 0x5403b801d004b 0x82c00380f5004f)) (q (w 0x9441654031803a 0x9840a5810b00f2 0x20c10a8031004a 0xc600e820b00ee) (w 0xc410f8001004d 0x22da013c01d0416 0x5ac0c188750c06 0x92c46740318352))) (q (q (w 0x7b40ff81fd0852 0x169417d81450062 0x1ec134865e806f 0x85401b805f80de) (w 0x624121801a806f 0xdd42108847026a 0x854026832f06de 0x3e4199865e80c3)) (q (w 0x1841a3872306de 0x117c43a4061842a 0xeac1d384c702d6 0x1322036c3a50752) (w 0x2440c483330afa 0x3e41e7865f0bce 0x169403682df009a 0x10432f406d842a)))) (q (q (q (w 0x198a020c20d131a 0x1840f681ff0616 0x9a4136806d0082 0xdc2d282fb028a) (w 0x7402f8077003a 0x204194403780ee 0xbe404482d9009a 0x56418b860305ee)) (q (w 0x10617285eb041a 0x17e1b282811341 0x344030c7170e1a 0x1b610f800712e2) (w 0x8ca03cc0d10e1d 0x9c00e803700da 0x9c00082ee806f 0x9e01381e9006e))) (q (q (w 0xde3e080f50f61 0x12c080815b02a1 0x7403b80270bda 0x20bc2a482e8804f) (w 0x172429687f70ada 0x118445286a10b9a 0x1f610688c080db 0x6a2048c04b0201)) (q (w 0x95a053c20d0102 0xc2013c01d004e 0x854106808102b2 0x145429185648183) (w 0x33416385c31366 0x9c406382730506 0x69c27040d589f2 0x15240d883c1025a))))) (q (q (q (q (w 0x3d6138888d102a 0x224045860305bd 0x6ec094410182b2 0x65c46480db0202) (w 0x83404081590036 0x5ac14080f50dd6 0x115c22d846301aa 0x1ebc20a84af0f52)) (q (w 0x1c10a84f902ca 0x9c3d38077003a 0x1724173812c8037 0xb7a06ac2710ab2) (w 0x220c19c82f1039e 0x8c40d280db09c2 0x35416289b30346 0x2040ac80cd018e))) (q (q (w 0x6c22285590dd6 0x5943d780250e0e 0x1e8c10a84af0f52 0x9c3d384f904e2) (w 0x6e03b801d000e 0x1c1c02084450dd5 0x186405c820108ae 0x7400385eb0b36)) (q (w 0x25a2020c02700ee 0x222430581fd0b0a 0x7b40ff83e50c06 0x30401886eb049e) (w 0x854041820b02aa 0x7400387a709f2 0x292018c02700ee 0x13e41c28489018e)))) (q (q (q (w 0x7c406a40f581ca 0xa7411680f50ab2 0x1c1c18e80e5150e 0x1ea402087af0062) (w 0x1e9c27c8271095e 0x1e8400e8007004e 0x6e01387a30036 0x119a018c2410039)) (q (w 0x26ca020c1c71566 0x10406a8559058a 0x8b419d84d9018e 0x18dc05d829d019a) (w 0x5443d080e5150e 0x9c4018870702b6 0x1c3d384f90f52 0x17b424284af00ee))) (q (q (w 0x7400d80110f5e 0xab414d4011804e 0x8c55f864d0cb2 0x1ebc38e85270372) (w 0x1ea401280b90f42 0x1e94254836304e2 0x7400384f90022 0x6e01387a700ee)) (q (w 0xab455f89591365 0x24ba012c2710a4e 0x14ac0f6823d0af6 0x16c42f582fb05ca) (w 0x5dc0bc80250f5e 0x9c41b18153005e 0x443d284a90f52 0x1c27c801b0e0e))))))))) (q (q (q (q (q (q (q (q (w 0x4601387a7003a 0x92200dc4631245 0x95a012c5cd0586 0x125a008c01d0022) (w 0x764b28495011e 0x75a013c09f0e15 0x101c440865f0312 0x166c15d804d03fa)) (q (w 0x6b4256821d0a3e 0x132017c2170356 0x10cc525821310aa 0xc61a5821d0106) (w 0x106008876903f2 0x8bc09d82450151 0x25941f0839f00c6 0x181416280638ca2))) (q (q (w 0x1a9c2ff882f0c5a 0x8c06583050be6 0x9c40bd84130ab2 0x34423083fd0eea) (w 0xaf43b684ff0ef6 0x1043bc876f0da6 0x102402183208083 0xd2c36484250052)) (q (w 0x284014c42f048e 0x443b4821d0082 0x7b444485e68083 0x6ac305820b0622) (w 0x10e0aa85a309d2 0xbf203bc2630081 0xc440f681fd01e6 0x82c02185550c16)))) (q (q (q (w 0x60c0ec408f82aa 0xbc4301888303da 0x12b4105808f0153 0x92403e8292811f) (w 0x168c02185550c16 0x83c25681550416 0x10e105820f0152 0x17e3ce805f0f2d)) (q (w 0x1e7402f80430581 0x1e0404782c08087 0x1dc3ce804309e2 0x10e3ca80410022) (w 0xc402089710249 0x8ea02fc0110086 0x4d432f82430312 0x12b44fa814504d2))) (q (q (w 0xbc410b81ad043a 0x65c14e829901b6 0x18203bc271042e 0x16ec03b80d110b2) (w 0xc4020800700be 0xc411980110086 0x2642021c0110086 0x442d183f505f6)) (q (w 0x1aa02fc0430082 0x52c087811501da 0x42a030c20b086e 0x52c06586f5010a) (w 0x294c02383730046 0x20c003801507fa 0x82c04f846100c2 0x1814031401584e2))))) (q (q (q (q (w 0x17cc2ff882f0412 0x32c27f83910c5a 0x1c543c583050046 0xff40688a53008e) (w 0x15642b382ef0002 0x8cc13885bb08c2 0x133c021805f002a 0x62a00ac0410022)) (q (w 0x87401440438bda 0x24402182c1008f 0x560088041002a 0x4cc0e581e50cbd) (w 0xb8415181e104f2 0x2104175817f0686 0x7f42aa80508083 0x78413c81330cbe))) (q (q (w 0x5fc1a182e10546 0x17e42085a305d6 0x168c25689f5005d 0xcd40de402f843a) (w 0x8744fd89f50aaa 0x149419287ea80c3 0x61c13284c50992 0x1041c54063895a)) (q (w 0x17a020c011002a 0xe2c0208011002a 0x21f40264041802a 0x63a02fc3ef07e6) (w 0xc9425f806b82d6 0x1654253805f06de 0xd2c10e808100c2 0xbac0088769044a)))) (q (q (q (w 0x1ec32f405f802a 0xf9400e406180de 0xbac02f86e50272 0x1de403287710ce2) (w 0x89402084150eea 0x443b4802f002a 0x18a017c77b0ede 0x18e43324041841e)) (q (w 0x16b444284e50592 0x149c46984b50b9a 0x1dc433889a10c02 0x4423087790082) (w 0xbe3b7802f002a 0x17e01781070ed9 0x118436980410ce1 0xbc00a801100be))) (q (q (w 0x22e4269838280bf 0x12b4020845d08ca 0x41fe84f10a66 0x1ec406c80270f92) (w 0x442d1805f0f86 0x5412b802f002a 0x8941da800c804f 0x26da006c5a30bd2)) (q (w 0xd440d6806701f2 0x440238768805f 0x10601380a1004e 0x10411483d90121) (w 0x1e4400ac015004e 0x10600a876a804f 0x2e4020405f92e2 0x44018879080c7)))))) (q (q (q (q (q (w 0x1406b4031802a 0x92002c6170c86 0x96c54184890a5a 0xf9413880050126) (w 0x5c403810a800b 0x168c26782fb000a 0x55410580fb0f52 0x543c880830022)) (q (w 0x23240748998800b 0x24644c38a8d134e 0x1e940b581970a4e 0x83406080a703be) (w 0x87410580050dd6 0x543c880830022 0x65c46888c8800b 0x182c007865e802f))) (q (q (w 0x4541ad835703fa 0x7b40ff8189069e 0x5c0ef80f709d6 0x20c0028785095a) (w 0x1e840aa8791043a 0x82c03187af0062 0x1eb43d180110b46 0x7a002c041002a)) (q (w 0x170c3d2812d0066 0xf1c0d885630a4e 0x22340fd845b102a 0x1ea409c83e5088a) (w 0x1ebc20a82710f5a 0x1343058348801f 0x263405983f30132 0xbc0c9865f010e)))) (q (q (q (w 0x9a40308145041a 0x5c00786ea802f 0x9c10e826900c2 0x1c1c02f80410022) (w 0x3e00a87a3000a 0x51400b81950269 0x232444180db05e2 0x27ec10b8197035a)) (q (w 0x13c43c284ad0f22 0x540208011001e 0x17245268418801f 0x1834082856f0912) (w 0x8b45248a9302f6 0x1ebc06680c71192 0x1e841bb80e5150e 0x143838271001e))) (q (q (w 0x1e8c3d48011099e 0x20840a64005802a 0x3e2f484850f22 0x198a00bc015000a) (w 0x7d443e87610282 0xed400b828b0f42 0x442d184cf0bd2 0x2b200bc015000a)) (q (w 0xbec29b884d0422 0x217410585ed0b46 0x1424280110ed6 0x11c3c8401f802a) (w 0x9600a80050022 0x1e9416d820f03ed 0x8b43b582ad0bda 0x2a1c07282f11192))))) (q (q (q (q (w 0x7c38380250f42 0x442d180170f5e 0x543d680050f52 0x464b8876a800b) (w 0x1400a82570ed5 0xce453485e0800b 0x18a429882f101b6 0x1db200ac5a5152e)) (q (w 0x4340fc40098012 0x140b480090ed2 0x5a4004c00912e2 0xa544014017800a) (w 0x962f88014803f 0x272c0f882810169 0x2a5a013c46102da 0x52c00f402f8512))) (q (q (w 0xce414b401f8b4a 0x169421384250b1e 0xbc219801e8063 0x18a406d8a9705e2) (w 0x9c40138124803f 0xbc40cf85170b4a 0x5c012801f152e 0x29b200fc0050a0a)) (q (w 0x3cc0f583c90866 0x960a282fb0b4a 0x7e00f877300f2 0x1b401e82bf03e1) (w 0x2a7406180d30c3a 0x18a454b827102da 0x1edc06885050196 0x30c00f83f50f6a)))) (q (q (q (w 0x5e1158017000a 0x8ca00fc0af0edd 0x1f1c3b78037004a 0x17b40094017802e) (w 0x126c04b40138162 0xbc406d8031085e 0x5c54b8629002a 0xc200ac00509fa)) (q (w 0x2a82012c62901b6 0x4c013c4310366 0x5c002801500f2 0x56048876c8027) (w 0x4e00b804b0026 0x19f200bc3a30f29 0x17ac0aa8223066a 0xebc3b482e302ca))) (q (q (w 0xe8c3cf402f8026 0xbe009802f01e6 0xce16285ad01d5 0x240c30e82530d15) (w 0xde0d088831192 0x118443c80cb0066 0x141420a802f02da 0x14069827101f6)) (q (w 0x5e0798016805f 0x7e2017c013005e 0xbc092802f12e2 0xd4068896c8083) (w 0x94c0f981c307ca 0x68444188c91206 0xcc0b688790196 0x9c4282804108c2))))))) (q (q (q (q (q (q (w 0xbc119800501a6 0x10c013402f8456 0x140178013004f 0x8dc1ec81f88027) (w 0x4e01780050026 0x2600280c30011 0x9c4069816d006d 0x241fa80cb0066)) (q (w 0x4c3d887b701f6 0xbbc00285050186 0x5400980050186 0x8ac00280130186) (w 0x3c417882b68013 0x1da2009c19f053e 0x1dcc07980310866 0x2401d80050a0a))) (q (q (w 0x292c4bc804c805f 0xd2c21980ef0426 0x3cc1d187688067 0x2401d802f006b) (w 0xc7c03a865e805f 0xde16880890636 0x2fc1db804d072e 0xf6c1f287690dca)) (q (w 0x169400e80c510fa 0xac11285b10a0a 0xbac3ba8005082a 0xfbc01b401d8012) (w 0x16c41db804d072e 0x1b94062887d0ed2 0x169400e81370272 0x19420a802b02ca)))) (q (q (q (w 0x7c0048005005e 0x16941768012803b 0x141403581be803f 0x197c4238a10806f) (w 0x10e03a81108083 0x14ac188879f0082 0x164401b824f1222 0x514134801f0b1e)) (q (w 0x169417d817d033e 0x9943ec877b0a0a 0x105400e87c90056 0x24002802f00ca) (w 0x11e08184b0806f 0x85c2aa8049035d 0x5143cf8049859a 0x1dec20a802b05f6))) (q (q (w 0xdc00e87c90e2e 0x760028009005e 0xde4ee8a811349 0xa74258855d0c25) (w 0xdc01e803901e2 0x17c40cf85310cba 0x2407d803b0ee6 0x11842dd80050a0a)) (q (w 0x16b428a4037803a 0x2484469830d040a 0x3fc4b6403990f2 0xae425880bd007a) (w 0x27f42ad856101e2 0xfe4209865d0072 0xf842308505033e 0x12bc195403987ca))))) (q (q (q (q (w 0xac06786570192 0xf8443c80390e1e 0x10542498497077a 0x144201ec4610b4a) (w 0x94c12c80f10aba 0x1c04023c04701fa 0xf423085050ee6 0x14c080891480bf)) (q (w 0x211c07c8069012a 0x1a6c29580430cbe 0x314001811b0cf2 0xf7401c405386e2) (w 0x21dc10186968073 0xe402782fb1396 0x14142d2870f033e 0x11a01cc46110f2))) (q (q (w 0x1e62027c4610a0a 0x4e4379813700a6 0xf401c804f05f6 0x2400e803700be) (w 0xcc3724037800a 0xec24b83e50ed2 0xdc00e84610012 0xe606481088067)) (q (w 0x1c3425682650c9d 0x27f419285250a4e 0xf843828815138a 0x1c442498497077a) (w 0xdc0198461082a 0x422019c009003a 0x33c43c80c90cae 0x125c25783dd07c2)))) (q (q (q (w 0x105400480330056 0xce00e8461000a 0xdc004803b0069 0xa340c681d2806b) (w 0x76c015812f05a2 0xf620a80050e02 0x15541478947035d 0x1c1410b82cd0a8e)) (q (w 0xd401e82fb026e 0x141400480370066 0x94c34b404f800a 0x23ac2e6816f0b5a) (w 0x1c3429381d111a6 0x11842828879009e 0x14004801d006a 0x1c1402986dc809f))) (q (q (w 0x4dc17d804f07ca 0xdc0198035007a 0xec40b1404f8012 0x22b4265819b0006) (w 0xe1c1b8800b0322 0x16ec21e86e9005a 0x1240048265095a 0x7401e813705f6)) (q (w 0xcc09c8037006a 0x1420a804f0056 0xec3b7400b8012 0xce485818e805b) (w 0x197c020843d141d 0x64446987be806b 0xd4019818f08ae 0x15f42c785910b52)))))) (q (q (q (q (q (w 0x51417d801f018a 0x14142d2876f06e2 0x1400487c1005a 0x5c016c00b003a) (w 0x26bc02640178016 0x6041a481290616 0x154c0988145011a 0x178401a812b03fa)) (q (w 0x9e403881ef0df2 0x169400485910b2e 0x2a6c0c7403385f6 0x1e24082816b01b6) (w 0xd2c02986ef00ba 0x141417d83710b4a 0x1c2c0a28795000a 0xb4004876f0066))) (q (q (w 0x13ba019c00b002e 0x163c2d286f90ca6 0x151c1b440358b26 0x65c10b87bf0d1e) (w 0x169412e805d0556 0x14c37740378696 0x1c2c0048795006e 0xcc3b782fb026e)) (q (w 0x74005802d002e 0x163c346400b800a 0x36c1a980130672 0x46409140138062) (w 0x1cc346401784ca 0x2da00ec58f0b6e 0x84c026402d8c06 0xc6217871b048e)))) (q (q (q (w 0x81c026818104f5 0xb42019c1db02ea 0x178c11f865f022e 0x1a9417d852b0156) (w 0x1da42f68371018a 0xca01bc00b0012 0x54438d801d0bda 0x16940048037085e)) (q (w 0x76002800b005e 0x197c1a880f914ad 0x314352858f022e 0x16943b485ed005a) (w 0xc4004800b003a 0x2c0a3801d0016 0x292c198804c8017 0xd2c109816701de))) (q (q (w 0x2c3bc401d8866 0xe2003c00b000e 0x33c24b800b87ba 0xac25789650cae) (w 0x11c23080050186 0xac12a83f508c2 0x1ed43b681270e12 0x1c3d887b70012)) (q (w 0xbe00285050186 0x195c067800b11ed 0x1c400b400b92ca 0x15541a782d10cbe) (w 0xa942d184e909d6 0x70a00bc4ad0a0e 0x40c0e040318206 0x144429284c502d6))))) (q (q (q (q (w 0x65c018825304b2 0x2c3c98507002e 0x12b412a83f508c2 0x1c2401584af04ca) (w 0x1ec4017876d024e 0x30c3db85050012 0x30c00a8007000a 0x1a0a005c007000a)) (q (w 0xcb423f8277050e 0x86401183931242 0x12b408f8413064a 0x241c23087d704ca) (w 0x1f1c27884fd0a06 0x408383fd02d2 0x2c3ed87bb0096 0x60028009000e))) (q (q (w 0xfcc09e40078022 0x14645258157009a 0x741a5821301de 0x1ebc3d680250f4e) (w 0x1e8c01d87910866 0x1eb428280070ed6 0x1e42004c0050002 0xec40f3400b8002)) (q (w 0xa14216835f0986 0x16342c785a905be 0x9400f80db0afa 0x14142d287a70c52) (w 0x143d6814505f6 0x43b580070f5e 0x51417d80490016 0x2c000876b000a)))) (q (q (q (w 0x3744cc87668023 0xd74293801b0cae 0x1ea400887a504ce 0x1eb428280070f5e) (w 0x1e8c0048707000a 0x53c02940118002 0x18d44ed40158dd6 0x5e32e80e101fe)) (q (w 0x67c00b849d0029 0xbec25785050f4e 0x1c1c20a80110056 0x143d687a30012) (w 0x5600580010ed6 0x1144a8809d0099 0x154c2aa81af01f2 0xb3410b8507095a))) (q (q (w 0x99400580150696 0x2438380110056 0x105400080050f46 0x9401387a68013) (w 0x1eb428280090862 0x1e92005c0050002 0x109428380db06ba 0x4c3d3834b0052)) (q (w 0x243d48791085e 0x1eb4282800b0e0e 0x400387af000a 0xbc415887a6800f) (w 0x1ae4266800d0a8e 0x43d685050f5e 0x1e0038009000a 0xd4293891f1261)))))))) (q (q (q (q (q (w 0x36c3d286a512f2 0x1094283858f009a 0x1b241238213070e 0x4c3d3834b0052) (w 0x242828791085e 0x1400087ad000e 0x15a42a3865a800f 0x1414375891307ca)) (q (w 0x400287a30f5a 0x19e42c2892e8013 0xbec2f582e50a56 0x43d7876b0012) (w 0x39c02c86148013 0x9c431286290962 0x232401081be8017 0x12b428384e9032e))) (q (q (w 0x189400587a70b46 0x15a42a3879104e2 0x1e8400287ad0a0a 0x4f41f28001000e) (w 0x2428286eb1226 0x43d687a301f6 0x189430a400b800a 0x5c44b6400d84e2)) (q (w 0x67c25880e7037e 0x4613886250c52 0x1340d782390f1d 0x141c45d84e900a2) (w 0x15a43d28547095a 0x4e0c985a311d6 0x39c1c7840505a5 0x1e9400684ad0a0e)))) (q (q (q (w 0x56138817302e2 0x23fc20c83f70341 0x5b443a8273037e 0x1e9c2d1801504e2) (w 0x1eb428287a90022 0x1e4400387a1000a 0x5c400640118002 0x18a448180e704e6)) (q (w 0x36138816d152e 0x26c437808b0931 0xb0c0f887ff01b6 0x1e9c2d1801510ea) (w 0x441278253001a 0x5b42dd879100fe 0x2c0ae80a304e2 0x3ec004876b05f6))) (q (q (w 0x1ea43d680070f42 0x932005c001000a 0x19e434d860b0132 0x5b43b58903055e) (w 0x1bac0cb81990f5e 0xbc446487a70516 0x2a1c072862f0c66 0x9c40058707046e)) (q (w 0x1e8c3d080050f52 0xa005c0070002 0xec3b54003823a 0x460058001001b) (w 0xcfc2b884890e91 0x269c14e805b014a 0xe14258863b1442 0x1414072826f033e))))) (q (q (q (q (w 0x2940db89a6802b 0x5e07280e3020a 0xc23f86850099 0x6dc135838f10e2) (w 0x64c072826f033a 0x543d3800b0f22 0x18cc37587a90012 0x4438387ad0a0a)) (q (w 0x143d180070f42 0x154009401b8002 0x6c51081c30916 0x1dac0a782fb0f22) (w 0x1e9c28286330dd6 0x1c1c0048017002a 0x1c3d087a30022 0x1400087a90f5a))) (q (q (w 0x24f454880de802f 0x1e4400983dd07c2 0x71402b805500b6 0x9bc00a87a7002e) (w 0x1dac0a782fb01ca 0x18cc37587a90012 0x4438387ad0a0a 0x143d180070f42)) (q (w 0x9d448140098002 0x197a009c29f053a 0x1340458121100a 0xc443c881930086) (w 0x1e9c1b88003062e 0x94c12c8013033e 0xbec0a78009049e 0x1dac07286330dd6)))) (q (q (q (w 0x1e8c00580110e0e 0x1e8400287ad0f52 0x3c001c001000e 0x18bc14540098002) (w 0x1c1c00280070f42 0x1ebc11a80010012 0x2192004c0010006 0x151c2b483db1042)) (q (w 0x1dac2f682fb0bc6 0xc24285050e0e 0x2e00280010f5a 0x3ec11b82b50ed5) (w 0x1400080030016 0x36c3ee87908017 0xb0c43a81b51192 0x17b4489824f0c92))) (q (q (w 0x4002800b0ed6 0x2834543400f8006 0x17b40078707046e 0x93c489876b02c2) (w 0x1c3d080030016 0x1c1a005c0050002 0x360058001001a 0x44c01683ad04fd)) (q (w 0xf6c2d18221095a 0x1a3c2b4827d0f4a 0x2c28285e30a8e 0x343b585ed01ca) (w 0x1eb400387a10012 0xbc40018001000a 0x1f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,85),(1,224),(2,40),(3,215),(4,124),(5,53),(6,24),(7,516144),(12,17593863946245),(230,47833453936665),(345,3910988990995329368068),(440,12953559092),(763,216055242866692),(792,3318049),(808,1819512527466643500),(1022,51682885484569),(1113,906206264896267624863181963310),(1151,57177826205701),(1161,79170474745897),(1196,4160954387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2060716 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x14bc0cf86cb1165 0xf0401f85f703c6 0x1ff44ac82b3053e 0x1ea447f800f039a) (w 0x143d680090a0a 0x400387a101ca 0xdc418b4009801a 0x93c2f6800b05e2)) (q (w 0x1dac004891302c2 0x2e0018001000a 0x643288631027d 0x2c14d82b304ea) (w 0x24129825d04b2 0x12143d4800d01ca 0x1eb400387a10006 0x50002))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2060716 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1077 21),(R u57 Z2074 57),Z3327⟩,⟨Z186,(R u10 Z1305 10),(R (R Z2406 u15 15) u63 63),Z3639⟩,⟨Z570,Z1636,Z2660,(R Z3925 u32 32)⟩,⟨Z920,(R u101 Z1889 101),(R u121 Z2933 121),Z4084⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),Z1128,Z2205,Z3441⟩,⟨(R Z349 u69 69),Z1431,(R Z2485 u111 111),Z3692⟩,⟨(R u78 (R Z718 u74 74) 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),(R Z3993 u36 36)⟩,⟨Z946,(R u37 Z1913 37),(R (R Z2998 u106 106) u124 124),(R Z4114 u106 106)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1166 85),(R u37 Z2278 37),Z3500⟩,⟨(R u1 Z417 1),Z1496,(R (R Z2567 u58 58) u178 178),Z3811⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z1787 u33 33) u36 36),Z2799,Z4025⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1969 37),Z3168,Z4134⟩⟩,⟨⟨(R Z164 u36 36),(R Z1206 u32 32),Z2341,Z3598⟩,⟨(R u27 Z520 27),(R u78 Z1540 78),(R (R Z2619 u59 59) u179 179),Z3900⟩,⟨Z823,Z1853,Z2875,Z4045⟩,⟨Z1041,Z2025,(R u127 (R Z3260 u111 111) 127),Z4159⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1083 21),(R u121 Z2106 121),Z3359⟩,⟨(R u78 Z287 78),(R Z1337 u74 74),Z2439,Z3645⟩,⟨Z601,Z1648,Z2677,Z3930⟩,⟨Z925,(R u101 Z1895 101),(R u121 Z2937 121),Z4093⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1132 21),Z2220,Z3469⟩,⟨(R Z376 u136 136),(R (R Z1442 u91 91) u124 124),(R u57 Z2490 57),Z3746⟩,⟨(R u78 (R Z723 u74 74) 78),Z1732,Z2765,Z4001⟩,⟨Z959,(R u101 Z1934 101),Z3105,(R Z4118 u106 106)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1170 85),(R u37 Z2290 37),Z3517⟩,⟨(R u10 Z463 10),(R (R Z1521 u14 14) u32 32),Z2591,Z3817⟩,⟨(R u79 Z808 79),Z1797,Z2812,Z4029⟩,⟨Z1017,(R u37 Z1973 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4139⟩⟩,⟨⟨Z174,Z1222,(R Z2353 u14 14),Z3603⟩,⟨(R u27 Z532 27),Z1544,Z2642,(R Z3906 u36 36)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1864,(R (R Z2884 u64 64) u184 184),(R (R Z4067 u32 32) u36 36)⟩,⟨(R u21 Z1049 21),(R Z2033 u36 36),(R u127 Z3293 127),(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1104 85),(R u10 Z2135 10),Z3384⟩,⟨(R Z296 u69 69),(R u27 Z1352 27),(R (R Z2457 u44 44) u176 176),Z3661⟩,⟨(R Z615 u74 74),Z1653,(R (R Z2699 u120 120) u124 124),Z3934⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),(R (R Z4103 u36 36) u106 106)⟩⟩,⟨⟨(R Z87 u74 74),(R u21 Z1142 21),Z2256,Z3473⟩,⟨Z389,(R u21 Z1449 21),Z2547,Z3754⟩,⟨(R (R u79 Z773 79) u111 111),Z1751,Z2770,(R Z4009 u120 120)⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1939 101),(R u127 (R u121 Z3132 121) 127),Z4124⟩⟩,⟨⟨(R u65 Z130 65),Z1188,(R u101 Z2310 101),Z3524⟩,⟨(R u10 Z475 10),(R u78 Z1529 78),Z2604,Z3824⟩,⟨(R u79 Z813 79),Z1811,(R Z2832 u63 63),Z4037⟩,⟨Z1027,(R u101 Z1988 101),Z3206,(R Z4144 u120 120)⟩⟩,⟨⟨Z178,(R u57 (R u27 Z1239 27) 57),(R u78 Z2365 78),Z3609⟩,⟨(R u79 Z543 79),Z1553,Z2647,Z3910⟩,⟨Z897,Z1868,(R u57 Z2925 57),(R Z4071 u32 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2048,(R (R Z3316 u120 120) u124 124),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u85 Z1109 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3417⟩,⟨(R u79 Z334 79),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2472,Z3668⟩,⟨(R u79 (R u78 Z645 78) 79),Z1657,(R u37 (R u21 Z2719 21) 37),Z3981⟩,⟨(R u27 Z941 27),(R u37 Z1908 37),(R u121 Z2945 121),(R Z4107 u36 36)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),(R (R Z2272 u106 106) u124 124),Z3491⟩,⟨Z404,(R u21 Z1462 21),Z2560,Z3769⟩,⟨Z795,Z1765,Z2778,Z4021⟩,⟨Z995,Z1958,(R u127 (R u121 Z3144 121) 127),Z4128⟩⟩,⟨⟨Z153,Z1195,Z2330,Z3547⟩,⟨(R (R u10 Z484 10) u14 14),(R u78 Z1536 78),Z2613,Z3868⟩,⟨(R u78 Z817 78),Z1848,(R Z2855 u120 120),Z4041⟩,⟨Z1037,(R Z2009 u111 111),Z3210,Z4152⟩⟩,⟨⟨Z182,(R u121 Z1268 121),(R u78 Z2375 78),Z3613⟩,⟨(R u79 Z556 79),(R u127 Z1588 127),(R u60 Z2652 60),Z3916⟩,⟨Z903,(R u37 Z1875 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z4075 u32 32) u120 120)⟩,⟨(R u85 Z1068 85),(R Z2061 u120 120),Z3321,(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1078 21),(R u57 Z2076 57),Z3328⟩,⟨Z187,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2408 u15 15) u63 63),Z3641⟩,⟨(R u10 Z576 10),Z1645,(R u60 Z2662 60),Z3927⟩,⟨Z922,(R u101 Z1890 101),(R u121 Z2934 121),Z4086⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),Z1129,(R Z2217 u111 111),Z3443⟩,⟨Z353,Z1432,(R Z2486 u111 111),Z3694⟩,⟨(R u78 (R Z719 u74 74) 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),(R Z3995 u106 106)⟩,⟨(R u27 Z953 27),(R u37 Z1914 37),(R u127 (R u121 Z3036 121) 127),(R Z4115 u106 106)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1167 85),(R u37 Z2281 37),Z3501⟩,⟨(R u65 Z443 65),Z1500,Z2588,Z3813⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z1788 u33 33) u36 36),(R Z2802 u120 120),Z4026⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1970 37),Z3178,Z4135⟩⟩,⟨⟨(R Z165 u36 36),Z1213,Z2343,Z3599⟩,⟨Z521,Z1541,Z2639,Z3901⟩,⟨(R u21 (R u1 Z836 1) 21),Z1854,(R (R Z2880 u64 64) u184 184),(R Z4046 u120 120)⟩,⟨(R u21 Z1044 21),Z2026,(R u127 (R Z3261 u111 111) 127),(R Z4163 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1084 21),(R u121 Z2109 121),Z3372⟩,⟨(R u78 Z288 78),(R Z1338 u74 74),Z2444,Z3647⟩,⟨(R Z612 u74 74),Z1650,Z2683,Z3931⟩,⟨Z926,(R u101 Z1896 101),(R u121 Z2938 121),Z4094⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1133 21),(R Z2221 u111 111),Z3470⟩,⟨(R Z377 u136 136),(R (R Z1444 u91 91) u124 124),(R Z2511 u33 33),Z3749⟩,⟨(R u79 Z761 79),(R (R Z1734 u33 33) u36 36),Z2766,Z4003⟩,⟨Z969,(R u101 Z1935 101),(R u57 Z3111 57),(R Z4119 u106 106)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1171 85),(R u37 Z2291 37),Z3519⟩,⟨(R u10 Z469 10),(R (R Z1524 u14 14) u32 32),Z2592,Z3820⟩,⟨(R u79 Z809 79),Z1799,Z2813,(R Z4030 u120 120)⟩,⟨Z1019,(R Z1983 u167 167),(R (R Z3183 u58 58) u190 190),Z4141⟩⟩,⟨⟨Z175,Z1225,(R Z2354 u14 14),Z3604⟩,⟨(R Z534 u15 15),(R u78 Z1545 78),Z2644,(R Z3907 u106 106)⟩,⟨Z883,Z1865,(R (R Z2885 u64 64) u184 184),(R (R Z4068 u32 32) u106 106)⟩,⟨(R u21 Z1050 21),(R Z2034 u36 36),(R u127 Z3294 127),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1105 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3385⟩,⟨(R (R Z326 u5 5) u15 15),(R u27 Z1353 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩,⟨Z616,Z1654,Z2700,Z3935⟩,⟨(R Z930 u81 81),Z1905,(R u121 Z2942 121),(R Z4104 u36 36)⟩⟩,⟨⟨Z88,(R u21 Z1143 21),Z2258,Z3475⟩,⟨Z400,(R u21 Z1452 21),Z2548,Z3756⟩,⟨(R (R u79 Z774 79) u111 111),Z1754,Z2771,Z4013⟩,⟨Z989,(R u101 Z1940 101),(R u121 Z3137 121),Z4125⟩⟩,⟨⟨Z139,Z1189,(R u101 Z2311 101),Z3525⟩,⟨(R u10 Z479 10),Z1530,Z2606,Z3825⟩,⟨(R u78 Z814 78),Z1813,(R u127 Z2849 127),(R Z4038 u36 36)⟩,⟨Z1028,(R u101 Z1996 101),Z3207,Z4146⟩⟩,⟨⟨Z179,(R u57 Z1242 57),Z2369,Z3610⟩,⟨(R u79 Z545 79),(R (R (R Z1577 u15 15) u32 32) u63 63),Z2648,Z3911⟩,⟨Z898,Z1869,(R u57 Z2926 57),(R Z4072 u32 32)⟩,⟨(R u85 Z1060 85),Z2050,Z3317,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1110 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3420⟩,⟨(R u79 Z335 79),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2480,Z3670⟩,⟨(R u79 (R u78 Z647 78) 79),Z1658,(R u37 (R u21 Z2720 21) 37),Z3983⟩,⟨Z943,(R u37 Z1910 37),(R u121 Z2977 121),(R Z4109 u36 36)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1157 85),(R (R Z2273 u106 106) u124 124),Z3493⟩,⟨Z405,(R Z1470 u157 157),(R (R Z2562 u58 58) u178 178),Z3773⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1782,Z2796,(R Z4022 u36 36)⟩,⟨Z1001,(R u37 Z1959 37),Z3158,(R Z4129 u120 120)⟩⟩,⟨⟨Z155,Z1198,Z2332,Z3548⟩,⟨Z512,Z1537,(R (R Z2615 u59 59) u179 179),Z3872⟩,⟨(R u78 Z819 78),Z1849,Z2862,Z4042⟩,⟨Z1038,Z2011,(R u127 Z3239 127),(R Z4154 u120 120)⟩⟩,⟨⟨Z183,(R u121 Z1271 121),(R Z2376 u106 106),Z3632⟩,⟨Z565,(R u127 (R u79 Z1589 79) 127),Z2654,Z3920⟩,⟨Z904,(R u37 Z1879 37),(R u121 Z2930 121),(R Z4077 u32 32)⟩,⟨(R u85 Z1073 85),Z2064,Z3322,(R u85 Z1073 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1080 21),(R u57 Z2080 57),Z3351⟩,⟨(R (R Z272 u5 5) u14 14),(R Z1335 u74 74),Z2435,Z3642⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1646,(R u60 Z2665 60),(R Z3928 u36 36)⟩,⟨Z923,(R u101 Z1892 101),(R u121 Z2935 121),Z4088⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1130 21),(R Z2218 u111 111),Z3446⟩,⟨(R Z374 u136 136),Z1434,Z2487,Z3696⟩,⟨(R u78 (R Z720 u74 74) 78),Z1712,Z2753,Z3997⟩,⟨(R u27 Z954 27),(R u101 Z1932 101),(R u127 (R u121 Z3037 121) 127),(R Z4116 u106 106)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1168 85),(R u37 Z2284 37),Z3503⟩,⟨(R Z455 u74 74),Z1507,Z2589,Z3814⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R Z1789 u33 33) u36 36),(R Z2803 u120 120),Z4027⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1971 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4136⟩⟩,⟨⟨Z172,Z1216,Z2346,Z3601⟩,⟨(R u27 Z522 27),(R u78 Z1542 78),Z2640,(R Z3903 u32 32)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1858,(R (R Z2881 u64 64) u184 184),Z4048⟩,⟨(R u21 Z1045 21),Z2031,(R u127 (R Z3262 u111 111) 127),(R u21 Z1045 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1085 21),(R u10 Z2124 10),Z3375⟩,⟨(R u78 Z290 78),(R Z1339 u74 74),Z2450,Z3649⟩,⟨(R Z613 u74 74),Z1651,Z2689,Z3932⟩,⟨Z927,(R u101 Z1898 101),(R u121 Z2939 121),(R Z4096 u120 120)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1140 21),(R Z2222 u111 111),Z3471⟩,⟨Z383,(R (R Z1445 u91 91) u124 124),(R u121 Z2516 121),Z3750⟩,⟨(R u79 Z771 79),(R (R Z1735 u33 33) u36 36),Z2767,Z4005⟩,⟨Z972,(R u101 Z1936 101),(R u57 Z3112 57),(R (R Z4120 u106 106) u120 120)⟩⟩,⟨⟨(R u65 Z128 65),Z1180,(R Z2299 u173 173),Z3521⟩,⟨(R u10 Z473 10),(R (R Z1526 u14 14) u32 32),Z2593,Z3822⟩,⟨(R u79 Z810 79),Z1800,(R Z2827 u63 63),Z4032⟩,⟨Z1022,(R u101 Z1985 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4142⟩⟩,⟨⟨Z176,(R Z1231 u120 120),Z2358,Z3606⟩,⟨(R u79 Z539 79),(R u78 Z1546 78),Z2645,Z3908⟩,⟨Z894,Z1866,(R u57 Z2923 57),(R Z4069 u32 32)⟩,⟨(R u21 Z1052 21),Z2042,(R u127 Z3300 127),(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1106 85),Z2170,Z3412⟩,⟨(R u79 Z331 79),(R u27 Z1355 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨(R Z617 u74 74),Z1655,(R u37 (R u21 Z2710 21) 37),(R Z3936 u120 120)⟩,⟨(R Z932 u81 81),(R u37 Z1906 37),(R u121 Z2943 121),(R Z4105 u36 36)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1144 21),Z2267,Z3488⟩,⟨Z401,(R u21 Z1456 21),Z2551,Z3757⟩,⟨(R (R u79 Z775 79) u111 111),Z1757,Z2776,Z4017⟩,⟨Z990,(R u101 Z1941 101),(R u121 Z3138 121),Z4126⟩⟩,⟨⟨Z141,Z1192,(R Z2325 u111 111),Z3545⟩,⟨(R (R u10 Z480 10) u14 14),(R u78 Z1532 78),Z2607,Z3854⟩,⟨(R u78 Z815 78),Z1814,(R u127 Z2850 127),(R Z4039 u106 106)⟩,⟨Z1033,(R u101 Z1997 101),Z3208,Z4149⟩⟩,⟨⟨Z180,(R u57 (R u27 Z1248 27) 57),(R u78 Z2370 78),Z3611⟩,⟨Z547,(R u79 Z1582 79),(R u60 Z2649 60),Z3913⟩,⟨Z899,Z1870,(R u57 Z2927 57),(R Z4073 u32 32)⟩,⟨(R u85 Z1064 85),Z2055,Z3318,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1111 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3424⟩,⟨(R u79 Z343 79),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2483 u111 111),Z3689⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),(R Z3987 u32 32)⟩,⟨(R u27 Z944 27),(R u37 Z1911 37),(R u121 Z2979 121),(R (R Z4110 u36 36) u120 120)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1158 85),(R (R Z2275 u106 106) u124 124),Z3495⟩,⟨(R u10 (R u1 Z408 1) 10),(R u85 Z1475 85),(R (R Z2563 u58 58) u178 178),Z3774⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z1784,Z2797,(R Z4023 u106 106)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1960 37),Z3166,Z4131⟩⟩,⟨⟨Z158,Z1201,Z2335,Z3550⟩,⟨(R u27 Z515 27),(R u78 Z1538 78),(R (R Z2616 u59 59) u179 179),Z3895⟩,⟨Z820,Z1851,Z2863,Z4043⟩,⟨Z1039,Z2019,(R u127 (R Z3258 u111 111) 127),(R Z4155 u120 120)⟩⟩,⟨⟨Z184,(R u121 Z1280 121),Z2383,Z3633⟩,⟨(R u10 Z566 10),(R u127 (R u79 Z1595 79) 127),(R u60 Z2656 60),Z3922⟩,⟨Z906,(R u37 Z1885 37),(R u121 Z2931 121),(R Z4080 u36 36)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2067 57),Z3323,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1081 21),(R u121 Z2102 121),Z3352⟩,⟨(R u78 Z284 78),Z1336,Z2437,Z3644⟩,⟨Z599,Z1647,Z2676,(R Z3929 u106 106)⟩,⟨Z924,(R u101 Z1894 101),(R u121 Z2936 121),Z4090⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1131 21),(R Z2219 u111 111),Z3449⟩,⟨(R Z375 u136 136),Z1437,Z2488,Z3742⟩,⟨(R u78 Z721 78),Z1729,Z2764,Z3999⟩,⟨(R u27 Z956 27),(R u101 Z1933 101),(R u121 Z3039 121),(R Z4117 u106 106)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1169 85),(R u37 Z2285 37),Z3505⟩,⟨(R u10 Z462 10),Z1518,Z2590,Z3816⟩,⟨(R u79 (R u78 Z807 78) 79),Z1796,Z2806,Z4028⟩,⟨Z1016,(R u37 Z1972 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4137 u120 120)⟩⟩,⟨⟨Z173,Z1219,(R Z2351 u14 14),Z3602⟩,⟨(R u27 Z528 27),(R u78 Z1543 78),Z2641,Z3905⟩,⟨(R u21 (R u1 Z847 1) 21),Z1861,(R Z2882 u184 184),(R Z4066 u32 32)⟩,⟨(R u21 Z1046 21),(R Z2032 u36 36),(R u127 (R Z3263 u111 111) 127),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1103 85),(R u10 Z2126 10),Z3380⟩,⟨(R u78 Z291 78),(R Z1340 u74 74),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨(R Z614 u74 74),Z1652,(R (R Z2698 u120 120) u124 124),Z3933⟩,⟨Z928,(R u101 Z1901 101),(R u121 Z2940 121),Z4100⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1141 21),Z2254,Z3472⟩,⟨Z385,Z1447,Z2541,Z3752⟩,⟨(R (R u79 Z772 79) u111 111),Z1750,Z2768,Z4006⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1938 101),(R Z3129 u63 63),(R Z4122 u106 106)⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R u101 Z2307 101),Z3522⟩,⟨(R u10 Z474 10),Z1527,Z2594,Z3823⟩,⟨(R u79 Z811 79),Z1801,(R Z2830 u63 63),(R Z4035 u32 32)⟩,⟨Z1026,(R u101 Z1987 101),Z3205,Z4143⟩⟩,⟨⟨Z177,Z1235,(R u78 Z2359 78),Z3608⟩,⟨Z542,Z1548,Z2646,Z3909⟩,⟨Z896,Z1867,(R u57 Z2924 57),(R Z4070 u32 32)⟩,⟨(R u21 Z1053 21),Z2044,Z3306,(R u21 Z1053 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1108 85),Z2188,Z3415⟩,⟨Z333,(R u27 Z1358 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1656,(R u37 (R u21 Z2716 21) 37),Z3938⟩,⟨Z936,(R u37 Z1907 37),(R u121 Z2944 121),(R Z4106 u36 36)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1154 u151 151),(R (R Z2270 u106 106) u124 124),Z3489⟩,⟨Z403,(R u21 Z1461 21),Z2553,Z3767⟩,⟨Z777,(R Z1760 u106 106),Z2777,(R Z4019 u32 32)⟩,⟨Z992,Z1957,(R u127 (R u121 Z3143 121) 127),Z4127⟩⟩,⟨⟨Z149,Z1194,Z2329,Z3546⟩,⟨(R (R u10 Z481 10) u14 14),Z1533,Z2610,Z3866⟩,⟨(R u78 Z816 78),Z1846,(R u127 Z2852 127),Z4040⟩,⟨Z1036,(R u101 Z2000 101),Z3209,(R Z4150 u120 120)⟩⟩,⟨⟨Z181,(R u57 (R u27 Z1251 27) 57),(R u78 Z2371 78),Z3612⟩,⟨(R u79 Z551 79),(R u127 Z1583 127),Z2651,(R Z3914 u120 120)⟩,⟨Z901,(R u37 Z1873 37),(R u57 Z2928 57),(R Z4074 u32 32)⟩,⟨(R u85 Z1066 85),(R Z2058 u120 120),Z3319,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R u85 Z1112 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3427⟩,⟨(R u79 Z344 79),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2484 u111 111),Z3690⟩,⟨(R u78 Z651 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3990⟩,⟨(R u27 Z945 27),(R u37 Z1912 37),(R u121 Z2981 121),(R Z4112 u36 36)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1159 85),Z2276,Z3496⟩,⟨(R u10 (R u1 Z414 1) 10),(R u85 Z1481 85),(R (R Z2565 u58 58) u178 178),Z3810⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1785,Z2798,Z4024⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1961 37),Z3167,Z4133⟩⟩,⟨⟨(R Z163 u36 36),(R Z1203 u32 32),Z2340,Z3551⟩,⟨Z516,Z1539,(R (R Z2618 u59 59) u179 179),Z3898⟩,⟨Z822,Z1852,Z2871,Z4044⟩,⟨Z1040,Z2020,(R u127 Z3259 127),Z4158⟩⟩,⟨⟨Z185,Z1288,Z2387,Z3635⟩,⟨(R u10 Z567 10),(R u127 (R u79 Z1599 79) 127),(R u60 Z2658 60),Z3923⟩,⟨Z908,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z2932 121),(R Z4082 u106 106)⟩,⟨Z1076,(R u57 Z2070 57),Z3325,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
