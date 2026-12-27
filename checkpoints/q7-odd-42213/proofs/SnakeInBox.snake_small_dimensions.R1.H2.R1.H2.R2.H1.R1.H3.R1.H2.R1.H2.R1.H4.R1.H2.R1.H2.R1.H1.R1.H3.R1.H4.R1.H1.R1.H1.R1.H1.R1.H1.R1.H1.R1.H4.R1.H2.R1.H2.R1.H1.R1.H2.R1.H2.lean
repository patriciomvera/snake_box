import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2756141 : Store4 := (node (node (node (node (node (lf 57349) (lf 9298023808194401697964) (lf 1007723) (lf 14362173526)) (node (lf 99516339626131) (lf 12175328519692063703106) (lf 2039929) (lf 99516339626131)) (node (lf 127004935774343) (lf 990910679573217428) (lf 3277107) (lf 127004935774343)) (node (lf 12953460905) (lf 140202699612375) (lf 15435874339) (lf 12953460905))) (node (node (lf 11074183301) (lf 12953567420) (lf 139104127590573) (lf 139653278580836)) (node (lf 14429642899) (lf 15906480269) (lf 2072701) (lf 14429642899)) (node (lf 876603) (lf 9076798001593970114710) (lf 3178833) (lf 876603)) (node (lf 32988906012692) (lf 486445941139456068) (lf 12080144436) (lf 32988906012692))) (node (node (lf 1122313) (lf 5704818693) (lf 15906513073) (lf 1122313)) (node (lf 417827) (lf 16040714439) (lf 1148555360443678942) (lf 417827)) (node (lf 15906250925) (lf 1567303803656110156) (lf 3187075) (lf 15906250925)) (node (lf 1107989973884518550) (lf 495453140528185382) (lf 15436611686) (lf 1107989973884518550))) (node (node (lf 936845489248256136) (lf 6912794631) (lf 2023603) (lf 936845489248256136)) (node (lf 99517413499013) (lf 102157552558725185994768402) (lf 3260709) (lf 99517413499013)) (node (lf 12819226791) (lf 121510330736797) (lf 14362574934) (lf 12819226791)) (node (lf 106115557187741) (lf 7047258153) (lf 16644595832) (lf 106115557187741)))) (node (node (node (lf 1204357) (lf 8523341871) (lf 2056427) (lf 139652339056726)) (node (lf 117108525670533) (lf 5436448837) (lf 2056315) (lf 117108525670533)) (node (lf 1384489) (lf 1761367) (lf 3277117) (lf 1384489)) (node (lf 3959857203) (lf 123709958095064) (lf 17046683683) (lf 3959857203))) (node (node (lf 4764803079) (lf 565315) (lf 69826438291503) (lf 139653412798566)) (node (lf 1476558856) (lf 6376005711) (lf 68727664902204) (lf 1476558856)) (node (lf 1925293) (lf 136904298930389) (lf 3277149) (lf 1925293)) (node (lf 103366241173668) (lf 486445941139210276) (lf 125356405981236) (lf 103366241173668))) (node (node (lf 73733) (lf 97926681115943859833552900) (lf 130857454665904) (lf 73733)) (node (lf 55528357437477) (lf 184723389923404) (lf 1148553160883421374) (lf 55528357437477)) (node (lf 15906349229) (lf 139103322218715) (lf 1835152) (lf 15906349229)) (node (lf 4501284810151336230938) (lf 9076843046387410583718) (lf 16913006716) (lf 4501284810151336230938))) (node (node (lf 10134659219) (lf 127008023109831) (lf 1859763) (lf 10134659219)) (node (lf 810742502202318980) (lf 14698602707) (lf 3227943) (lf 810742502202318980)) (node (lf 16040583343) (lf 69825364451415) (lf 1278059) (lf 16040583343)) (node (lf 139100906021021) (lf 128108608659625) (lf 117661971955796) (lf 139100906021021)))) (node (node (node (lf 1597587) (lf 17114341567) (lf 13429720636300764741676) (lf 1925344)) (node (lf 1237015) (lf 7315497029) (lf 8523833403) (lf 1237015)) (node (lf 128104984289445) (lf 47834259308566) (lf 3342661) (lf 128104984289445)) (node (lf 12550840499) (lf 6913040483) (lf 116559507521576) (lf 12550840499))) (node (node (lf 9597689991) (lf 1614019) (lf 16040911055) (lf 17046683755)) (node (lf 990878240020267148) (lf 5302181903) (lf 139105000063164) (lf 990878240020267148)) (node (lf 3288703013) (lf 6376104027) (lf 3178861) (lf 3288703013)) (node (lf 103366241058964) (lf 1062975421309026468) (lf 138550545711156) (lf 103366241058964))) (node (node (lf 86321394720901) (lf 125908377182341) (lf 1007667) (lf 86321394720901)) (node (lf 88253503491431971867082756) (lf 14027432081) (lf 3227907) (lf 88253503491431971867082756)) (node (lf 4228259887) (lf 139103053766813) (lf 17046831230) (lf 4228259887)) (node (lf 12819325083) (lf 66527500755045) (lf 14362894422) (lf 12819325083))) (node (node (lf 1220629) (lf 7047012421) (lf 16712130775) (lf 1220629)) (node (lf 56628003282983) (lf 1744981) (lf 3195179) (lf 56628003282983)) (node (lf 106114751783081) (lf 6376054863) (lf 11274616867) (lf 106114751783081)) (node (lf 106115557073053) (lf 16712016101) (lf 14227955796) (lf 106115557073053)))) (node (node (node (lf 11074084997) (lf 1144019871287689390) (lf 15906676909) (lf 126459138850916)) (node (lf 712727) (lf 15906513101) (lf 17114816731) (lf 712727)) (node (lf 1044928033423917192) (lf 122609976533143) (lf 3244363) (lf 1044928033423917192)) (node (lf 1482805) (lf 1876069) (lf 11275165736) (lf 1482805))) (node (node (lf 11208351879) (lf 1613893) (lf 16040714415) (lf 139654889193596)) (node (lf 778263) (lf 14027448519) (lf 69827176546398) (lf 778263)) (node (lf 7315234853) (lf 9224371956933029675162) (lf 3244399) (lf 7315234853)) (node (lf 135252682358950) (lf 61029808136231) (lf 14228652116) (lf 135252682358950))) (node (node (lf 918828891648401540) (lf 5839118407) (lf 67076786634802) (lf 918828891648401540)) (node (lf 125905692598437) (lf 6107603027) (lf 3326211) (lf 125905692598437)) (node (lf 7449600047) (lf 139103322218701) (lf 1573020) (lf 7449600047)) (node (lf 68723570810925) (lf 66527500754985) (lf 15302418532) (lf 68723570810925))) (node (node (lf 3556941829) (lf 57179973926920) (lf 2089207) (lf 3556941829)) (node (lf 11745435815) (lf 46734747664404) (lf 3326251) (lf 11745435815)) (node (lf 106114751766697) (lf 140202833862875) (lf 14227767331) (lf 106114751766697)) (node (lf 139100905971885) (lf 1117020816129425576) (lf 139652204838996) (lf 139100905971885))))) (node (node (node (node (lf 548871) (lf 9298023808194401632412) (lf 1941739) (lf 15772336214)) (node (lf 117108525670547) (lf 1794255) (lf 136905708339416) (lf 117108525670547)) (node (lf 15503581351) (lf 972894631594852500) (lf 3309875) (lf 15503581351)) (node (lf 11879653521) (lf 140202699579599) (lf 1925155) (lf 11879653521))) (node (node (lf 13221666949) (lf 106115624304816) (lf 130307497500845) (lf 15435915366)) (node (lf 14429642887) (lf 8707854109071898083468) (lf 68727732019293) (lf 14429642887)) (node (lf 10994736881380318609442) (lf 123709622509781) (lf 3293521) (lf 10994736881380318609442)) (node (lf 29140413874196) (lf 486445941139456036) (lf 116560312827956) (lf 29140413874196))) (node (node (lf 2751537159) (lf 6778560517) (lf 130857723298000) (lf 2751537159)) (node (lf 811043) (lf 16040714383) (lf 1148555360443678910) (lf 811043)) (node (lf 12684992677) (lf 1567320846287716428) (lf 3219847) (lf 12684992677)) (node (lf 4228358203) (lf 131407143297191) (lf 1572971) (lf 4228358203))) (node (node (lf 936845489248239752) (lf 56630687948871) (lf 2056419) (lf 936845489248239752)) (node (lf 125906229502117) (lf 14430150867) (lf 3309861) (lf 125906229502117)) (node (lf 11745419407) (lf 139103053717661) (lf 1835164) (lf 11745419407)) (node (lf 139101174472891) (lf 8121032745) (lf 16912449603) (lf 139101174472891)))) (node (node (node (lf 1597573) (lf 12953575611) (lf 1941613) (lf 15302656100)) (node (lf 117110136348821) (lf 6241787981) (lf 8523849851) (lf 117110136348821)) (node (lf 468396903785332744) (lf 52232641372183) (lf 3350935) (lf 468396903785332744)) (node (lf 3557187603) (lf 123709958095056) (lf 98967321215016) (lf 3557187603))) (node (node (lf 2617434119) (lf 581699) (lf 13503516619794991923246) (lf 16643981419)) (node (lf 1269787) (lf 7449747535) (lf 68727664771132) (lf 1269787)) (node (lf 1532079) (lf 136354006221012) (lf 3318163) (lf 1532079)) (node (lf 103366241173652) (lf 1062977070778040516) (lf 126455917625396) (lf 103366241173652))) (node (node (lf 335881) (lf 125908377247941) (lf 129757943038128) (lf 335881)) (node (lf 29139809902597) (lf 15101206735) (lf 3162371) (lf 29139809902597)) (node (lf 15906218125) (lf 123709890977949) (lf 15436218470) (lf 15906218125)) (node (lf 12819341499) (lf 9076870068535266164902) (lf 17047224446) (lf 12819341499))) (node (node (lf 14161191059) (lf 127008023044231) (lf 1126035161941164210) (lf 14161191059)) (node (lf 1026915284316102788) (lf 14430134419) (lf 3309863) (lf 1026915284316102788)) (node (lf 16040452239) (lf 6376087639) (lf 16644276344) (lf 16040452239)) (node (lf 106115557138605) (lf 16712016103) (lf 15034122324) (lf 106115557138605)))) (node (node (node (lf 106662426886276) (lf 140200686117039) (lf 13429788191944845393964) (lf 16644833400)) (node (lf 188435) (lf 7315628109) (lf 17114833147) (lf 188435)) (node (lf 792726454291169416) (lf 51682885550102) (lf 3211591) (lf 792726454291169416)) (node (lf 12148170899) (lf 106993846205060452603936802) (lf 15033761832) (lf 12148170899))) (node (node (lf 10134560903) (lf 1630403) (lf 16040911023) (lf 17047576702)) (node (lf 990895282651873428) (lf 7449862223) (lf 139104999932092) (lf 990895282651873428)) (node (lf 4094042157) (lf 6376087635) (lf 3309933) (lf 4094042157)) (node (lf 12819161239) (lf 1062977070777794724) (lf 139650057355316) (lf 12819161239))) (node (node (lf 95118293082253) (lf 954875284410613892) (lf 811091) (lf 95118293082253)) (node (lf 88255274378863047984037892) (lf 15101206673) (lf 3252619) (lf 88255274378863047984037892)) (node (lf 7449485359) (lf 123709890928845) (lf 1277987) (lf 7449485359)) (node (lf 16845889723) (lf 7047274597) (lf 1835075) (lf 16845889723))) (node (node (lf 3556941843) (lf 4765294601) (lf 2040055) (lf 3556941843)) (node (lf 56627600613383) (lf 51132995510293) (lf 3244331) (lf 56627600613383)) (node (lf 11879702697) (lf 8523604055) (lf 12080021539) (lf 11879702697)) (node (lf 139101174472877) (lf 15638241449) (lf 15772319828) (lf 139101174472877)))) (node (node (node (lf 13221568645) (lf 106115691421873) (lf 16980484301) (lf 15301697636)) (node (lf 5838659591) (lf 14832738501) (lf 17114816699) (lf 5838659591)) (node (lf 1044931881915957384) (lf 9076798002144061571270) (lf 3260747) (lf 1044931881915957384)) (node (lf 33538661834773) (lf 59930162520101) (lf 138549740404776) (lf 33538661834773))) (node (node (lf 11208417415) (lf 5704884293) (lf 140203773452495) (lf 11208417415)) (node (lf 778303) (lf 14966989007) (lf 69827176546366) (lf 778303)) (node (lf 7315365933) (lf 1810525) (lf 3285391) (lf 7315365933)) (node (lf 135252682358934) (lf 495453140528414790) (lf 14362869846) (lf 135252682358934))) (node (node (lf 113809185431687) (lf 6912860231) (lf 2056439) (lf 113809185431687)) (node (lf 99517145063557) (lf 5704933395) (lf 3350935) (lf 99517145063557)) (node (lf 11879702695) (lf 123709890863261) (lf 1278019) (lf 11879702695)) (node (lf 1423171021246464044) (lf 7047274537) (lf 15436636262) (lf 1423171021246464044))) (node (node (lf 5704425477) (lf 57179973910536) (lf 16577781975) (lf 5704425477)) (node (lf 127005338443943) (lf 50583239688212) (lf 3178801) (lf 127005338443943)) (node (lf 11879686313) (lf 123710025162959) (lf 14362001443) (lf 11879686313)) (node (lf 139100905971869) (lf 893035) (lf 15034138710) (lf 139100905971869))))) (node (node (node (node (lf 9518817198302440767492) (lf 1564735) (lf 1958123) (lf 136353804124246)) (node (lf 117110136283283) (lf 1053962173398220994) (lf 16712122600) (lf 117110136283283)) (node (lf 15503515783) (lf 990909030104334484) (lf 3178813) (lf 15503515783)) (node (lf 12953460881) (lf 1013431976714764496) (lf 16643981347) (lf 12953460881))) (node (node (lf 13221798021) (lf 12953567408) (lf 1957999) (lf 136354877866086)) (node (lf 117657878806662) (lf 1695823) (lf 68726792364093) (lf 117657878806662)) (node (lf 1433773) (lf 136903762043093) (lf 3277139) (lf 1433773)) (node (lf 32988905898004) (lf 468429893160960036) (lf 117659824472116) (lf 32988905898004))) (node (node (lf 73735) (lf 55531042086981) (lf 130857723297968) (lf 73735)) (node (lf 1351717) (lf 8781650092566125265038) (lf 1148555360443547838) (lf 1351717)) (node (lf 11611185293) (lf 12839492372788973043788) (lf 11275468840) (lf 11611185293)) (node (lf 4094124083) (lf 9076870068535266394310) (lf 1925312) (lf 4094124083))) (node (node (lf 1204243) (lf 56630687883271) (lf 2056403) (lf 1204243)) (node (lf 125905692565637) (lf 14698586323) (lf 3326245) (lf 125905692565637)) (node (lf 16040452263) (lf 139103053652125) (lf 15302099044) (lf 16040452263)) (node (lf 103916399665309) (lf 15638257893) (lf 16913031292) (lf 103916399665309)))) (node (node (node (lf 1204359) (lf 140200686117051) (lf 68726792429645) (lf 15436873830)) (node (lf 117110136283269) (lf 7315529805) (lf 8389615707) (lf 117110136283269)) (node (lf 468400752277372936) (lf 51682885648454) (lf 3178821) (lf 468400752277372936)) (node (lf 11289668610479358230546) (lf 123709958062288) (lf 12886278184) (lf 11289668610479358230546))) (node (node (lf 4764917767) (lf 680003) (lf 13503584176538449985582) (lf 16644923512)) (node (lf 120407060603027) (lf 6375989319) (lf 563017030879117372) (lf 120407060603027)) (node (lf 128655344124076) (lf 136354476007638) (lf 3309923) (lf 128655344124076)) (node (lf 99517749035156) (lf 1062977070778040484) (lf 12080472116) (lf 99517749035156))) (node (node (lf 92918464454789) (lf 117111747289221) (lf 1007715) (lf 92918464454789)) (node (lf 55528894308389) (lf 15101206733) (lf 3187075) (lf 55528894308389)) (node (lf 8707709976289488437388) (lf 139103053766869) (lf 1925264) (lf 8707709976289488437388)) (node (lf 12685107355) (lf 9076870067985174806694) (lf 14227767363) (lf 12685107355))) (node (node (lf 14161207443) (lf 963883583311200390) (lf 17114800375) (lf 14161207443)) (node (lf 1026919682631049348) (lf 14698569875) (lf 3326247) (lf 1026919682631049348)) (node (lf 1450033) (lf 8523604059) (lf 16912711804) (lf 1450033)) (node (lf 106115557138589) (lf 15638257833) (lf 125358553464916) (lf 106115557138589)))) (node (node (node (lf 4630814725) (lf 17114325179) (lf 16980484325) (lf 16913268860)) (node (lf 5838659603) (lf 14027432133) (lf 16980599003) (lf 5838659603)) (node (lf 1044931881915957412) (lf 122610110881943) (lf 3162443) (lf 1044931881915957412)) (node (lf 1532083) (lf 15504023779) (lf 125355600674856) (lf 1532083))) (node (node (lf 11208302727) (lf 1728707) (lf 17114718415) (lf 138555109113976)) (node (lf 990895282651824268) (lf 7449731087) (lf 139104060407996) (lf 990895282651824268)) (node (lf 7315267629) (lf 8255168603) (lf 3342701) (lf 7315267629)) (node (lf 16577257623) (lf 1892455) (lf 1572931) (lf 16577257623))) (node (node (lf 112710479126669) (lf 1026932878448541828) (lf 811059) (lf 112710479126669)) (node (lf 88255274414894044026257412) (lf 1728595) (lf 3260675) (lf 88255274414894044026257412)) (node (lf 4228243495) (lf 139103322218709) (lf 11275567144) (lf 4228243495)) (node (lf 1548349) (lf 57731273498665) (lf 1835203) (lf 1548349))) (node (node (lf 5704425491) (lf 57179973926980) (lf 17114783975) (lf 5704425491)) (node (lf 10846892702916925472774) (lf 50583239802948) (lf 3260715) (lf 10846892702916925472774)) (node (lf 106114751783057) (lf 8523604047) (lf 1572899) (lf 106114751783057)) (node (lf 139101174472861) (lf 136904835899561) (lf 136353669906516) (lf 139101174472861)))) (node (node (node (lf 11074117765) (lf 106115624304816) (lf 16980484269) (lf 15772450916)) (node (lf 5838659603) (lf 15906480325) (lf 16846119099) (lf 5838659603)) (node (lf 1044931881915941000) (lf 9076798002144061571222) (lf 3293515) (lf 1044931881915941000)) (node (lf 33538661720085) (lf 55531981545509) (lf 139649252048936) (lf 33538661720085))) (node (node (lf 13355901063) (lf 6778626117) (lf 140203773452463) (lf 13355901063)) (node (lf 303139) (lf 16040730831) (lf 69827176415294) (lf 303139)) (node (lf 11879686309) (lf 68725718605909) (lf 3342703) (lf 11879686309)) (node (lf 135251876954262) (lf 495453140528414758) (lf 1835200) (lf 135251876954262))) (node (node (lf 113261375774854) (lf 6912925767) (lf 2023651) (lf 113261375774854)) (node (lf 125906229469349) (lf 6107619411) (lf 3178789) (lf 125906229469349)) (node (lf 12819243183) (lf 139103322218653) (lf 1597596) (lf 12819243183)) (node (lf 1423205656064114732) (lf 8121032805) (lf 1925187) (lf 1423205656064114732))) (node (node (lf 5704687637) (lf 745549) (lf 2023655) (lf 5704687637)) (node (lf 11342766215) (lf 121510330785941) (lf 3211569) (lf 11342766215)) (node (lf 106114751766673) (lf 140202833862871) (lf 1835043) (lf 106114751766673)) (node (lf 139100905906333) (lf 909419) (lf 125358687682646) (lf 139100905906333))))) (node (node (node (node (lf 1106053) (lf 8523341883) (lf 1925347) (lf 138552827412566)) (node (lf 99516339626117) (lf 1679437) (lf 16712122584) (lf 99516339626117)) (node (lf 1035923583082487942) (lf 990910679573102740) (lf 3244349) (lf 1035923583082487942)) (node (lf 1466419) (lf 1013431976714764496) (lf 16912449571) (lf 1466419))) (node (node (lf 1105927) (lf 12953551024) (lf 69826438291535) (lf 138553901154406)) (node (lf 1543675913) (lf 5436465223) (lf 68727664902236) (lf 1543675913)) (node (lf 1532077) (lf 136904298930391) (lf 3178845) (lf 1532077)) (node (lf 103915996881045) (lf 486444291670442020) (lf 15033860148) (lf 103915996881045))) (node (node (lf 2751537157) (lf 55531042021381) (lf 130857723101360) (lf 2751537157)) (node (lf 29140078370853) (lf 1712209) (lf 1148555359906676926) (lf 29140078370853)) (node (lf 15906218149) (lf 123709890978005) (lf 1573008) (lf 15906218149)) (node (lf 4228341811) (lf 9076870068535266394278) (lf 16644571256) (lf 4228341811))) (node (node (lf 3422740499) (lf 98531217821735768159698950) (lf 2056371) (lf 3422740499)) (node (lf 125906229436549) (lf 14295916691) (lf 3211559) (lf 125906229436549)) (node (lf 12819226767) (lf 1826911) (lf 15436316774) (lf 12819226767)) (node (lf 139100906021045) (lf 136904835916005) (lf 17047249022) (lf 139100906021045)))) (node (node (node (lf 1597575) (lf 12953575599) (lf 68726792429613) (lf 1835115)) (node (lf 810733704834072708) (lf 6241755205) (lf 8389615675) (lf 810733704834072708)) (node (lf 468400752277356552) (lf 51682885648406) (lf 3293509) (lf 468400752277356552)) (node (lf 1482931) (lf 123709823844560) (lf 13087604776) (lf 1482931))) (node (node (lf 4765048839) (lf 811075) (lf 17114718439) (lf 16912449643)) (node (lf 846763051944411276) (lf 7449731143) (lf 139105000063196) (lf 846763051944411276)) (node (lf 1417261) (lf 1794139) (lf 3342691) (lf 1417261)) (node (lf 846776247694688404) (lf 1044961022799544484) (lf 136351522422836) (lf 846776247694688404))) (node (node (lf 79174032212100) (lf 125907840311429) (lf 1007699) (lf 79174032212100)) (node (lf 55528088969221) (lf 123709085556881) (lf 3195139) (lf 55528088969221)) (node (lf 3288719399) (lf 121510733455517) (lf 16912613500) (lf 3288719399)) (node (lf 16845873339) (lf 1908841) (lf 14228676692) (lf 16845873339))) (node (node (lf 7748434236364146507923) (lf 1035941177349128326) (lf 16712130791) (lf 7748434236364146507923)) (node (lf 1368103) (lf 8043744303020015894674) (lf 3162411) (lf 1368103)) (node (lf 167129056133164) (lf 69825364418639) (lf 17046929534) (lf 167129056133164)) (node (lf 139101174472885) (lf 136904835915945) (lf 126458065109076) (lf 139101174472885)))) (node (node (node (lf 10000343173) (lf 17114325167) (lf 15906676941) (lf 17047486590)) (node (lf 188423) (lf 14832771277) (lf 16980598971) (lf 188423)) (node (lf 8560081976655523119240) (lf 119311441649815) (lf 3195211) (lf 8560081976655523119240)) (node (lf 1466515) (lf 1053968771944571074) (lf 126455112319016) (lf 1466515))) (node (node (lf 13355786375) (lf 1859779) (lf 17114718383) (lf 139654620758136)) (node (lf 516119) (lf 4058707078566841466894) (lf 2089087) (lf 516119)) (node (lf 4094009381) (lf 14967070875) (lf 3211631) (lf 4094009381)) (node (lf 104465551376534) (lf 56631493189671) (lf 1597632) (lf 104465551376534))) (node (node (lf 112711552966797) (lf 1630279) (lf 679987) (lf 112711552966797)) (node (lf 99517413531813) (lf 5839167571) (lf 3293443) (lf 99517413531813)) (node (lf 7449468967) (lf 123709890928797) (lf 12080873524) (lf 7449468967)) (node (lf 68723570860085) (lf 8121032807) (lf 15301640259) (lf 68723570860085))) (node (node (lf 46732801122323) (lf 57179302821896) (lf 17114783959) (lf 46732801122323)) (node (lf 10847144907794593103878) (lf 50583239802900) (lf 3309867) (lf 10847144907794593103878)) (node (lf 12953460911) (lf 123710025195735) (lf 1597475) (lf 12953460911)) (node (lf 103915996946589) (lf 16712016041) (lf 138552693194836) (lf 103915996946589)))) (node (node (node (lf 13221601413) (lf 106115624304816) (lf 15906480301) (lf 138553766936676)) (node (lf 5838659591) (lf 13758931085) (lf 9372081034554964132026) (lf 5838659591)) (node (lf 876589) (lf 9076770979996205891734) (lf 3342667) (lf 876589)) (node (lf 32988906012708) (lf 59930162274341) (lf 12886376500) (lf 32988906012708))) (node (node (lf 13356032135) (lf 6778691653) (lf 16040960209) (lf 13356032135)) (node (lf 319523) (lf 14966972615) (lf 69826371108926) (lf 319523)) (node (lf 12685025453) (lf 68725718556749) (lf 3252619) (lf 12685025453)) (node (lf 135252682260630) (lf 468430992672604198) (lf 15302393956) (lf 135252682260630))) (node (node (lf 936845489248256140) (lf 5839052807) (lf 2023635) (lf 936845489248256140)) (node (lf 125905424130181) (lf 5839151123) (lf 3227941) (lf 125905424130181)) (node (lf 16040468655) (lf 139103053717709) (lf 14228357204) (lf 16040468655)) (node (lf 106115557187765) (lf 66527500738601) (lf 1597547) (lf 106115557187765))) (node (node (lf 46732801122309) (lf 647235) (lf 2023639) (lf 46732801122309)) (node (lf 15503532199) (lf 990910679573217476) (lf 3162419) (lf 15503532199)) (node (lf 12953460909) (lf 140202833862863) (lf 15301640227) (lf 12953460909)) (node (lf 7084401006900703232156) (lf 876643) (lf 126458199326806) (lf 7084401006900703232156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6fa31dc25d0619 0x6ea0dbc1b708c2 0x122c25e41bf831e 0x18fe16b830e8c7b) (w 0x83610682130259 0x162320c44f0979 0x1f40d04059853e 0x118423483c6853f)) (q (w 0x117c23284c08c87 0x191622b830e88bf 0xeea323c493095d 0x124c25946498722) (w 0x193620a86468c97 0x12e2327c4530749 0x194e1868651889e 0x182a32ac4930961))) (q (q (w 0x5e4096465787a2 0x196e0c082268cb3 0x147232ec4150969 0x48c14084f70a56) (w 0x198623884868cbf 0x121a331c0fd0379 0x64c0d5466588e6 0xad43294667810a)) (q (w 0x60410f42b18562 0x48c26d84f8856b 0x194e171830089f3 0xe92334c4790375) (w 0x7ec259466b88aa 0x19be24b812c8cdb 0x4b2338c18f0355 0x17840094673827a)))) (q (q (q (w 0x19d620d84b48bc3 0x11f41e5436586ca 0x19e60fd81aa8cef 0x4b233dc0f9036d) (w 0x11b42424215842a 0x19fe20584b48cfb 0xce2340c2d705f1 0xd641c24683892a)) (q (w 0x1a1e22b82f88d0b 0x121a27bc4f70245 0x11fc0de446d88da 0x19e60c786788d13) (w 0x1a2e0b0815b0439 0x68224ec49d08d5 0x124c260468d88ae 0x1a4629f84d08d1f))) (q (q (w 0x4b2349c00509e6 0x14620f3c1e703f2 0x1a4614080050d22 0x6b234ac44d0745) (w 0x8fc17a4697831e 0x7a40fe812c8d33 0x1a6e06683a483d3 0xe8226cc4db09b1)) (q (w 0x11aa26dc2f508a6 0x654096469d832a 0x1a8616384488d3f 0x1a8e06683e10749) (w 0x16fa352c20b0441 0x105c1d546a7847e 0xae420f82848d53 0x1aae1198449088a))))) (q (q (q (q (w 0x110e22481410885 0x4b2356c3250905 0xae422446af8936 0x1ac61f0810a8573) (w 0x12359c0cd0096 0xbda268c4d309a2 0x9da269c1a308ae 0x8fc13b46b587c2)) (q (w 0x1276174849c8d6f 0x129a35ac04b0d69 0x1a7c0dd46b98522 0x1c417d469f8206) (w 0x1af60c781a88d77 0x4b235fc04b0219 0x1a4c09146c181f6 0x1b0e07186bc8d27))) (q (q (w 0x9da279c4f30245 0x146414046c58096 0x1b1e0ef812c8a33 0x7960fb81e50259) (w 0x12aa364c5c50ab2 0xeb2365c2f5089e 0x1a1c0d146cd882a 0x1b4601081aa8d9f)) (q (w 0x68a369c1430355 0x1f42ab46d580fa 0x108621083ac8daf 0x1236cc4510979) (w 0xc4a265c4cd0996 0x102435744cd8122 0x2f406086d48d5f 0x1b7624984c28db7)))) (q (q (q (w 0xeba358c0cd0d61 0x8cc13646df84a2 0x1b86029805e84db 0x1b8e173819708d5) (w 0x802372c0ff0b19 0x24418846e7839a 0x1b1e0f586c68dd3 0x68c375c4550745)) (q (w 0x112414c84448ddb 0x58e0b1805c8533 0x1bbe12e83730625 0x1bc618884530775) (w 0x1982379c3f10909 0x4f40d44661864e 0x1bd60a084b108ce 0x121a37bc1770449))) (q (q (w 0xfac24246f98652 0x29237dc46f07d7 0xc6a37ec009000e 0x1b4435e46ff86f6) (w 0xc6a380c18f0da3 0xbe2381c2e906ee 0x1782382c23f0c9e 0xdf426247078142)) (q (w 0x4b2384c47f0422 0x4b20f0c1e103e2 0x1a9c17c41f182fe 0x64407581a88e17) (w 0xfc0de4127824e 0x842f0470d807a 0x63c0d586bd00d2 0x109c214865e8e1f)))))) (q (q (q (q (q (w 0x1c4e1ca83c68e23 0x894113820f03c1 0x4b40f086a48e2b 0x1a9638a817f02ee) (w 0xe3238ac1770d8d 0xe3a38bc2cb06f6 0xdcc31c4719858e 0x119c0d5471b8c0e)) (q (w 0x82c10781f08e3b 0x6e20f8c221044e 0x974189471f8206 0x1c8e105812c8e43) (w 0x1c9623c82110371 0x12c2393c4250789 0x9741884729882a 0x19ce0ae86728e57))) (q (q (w 0x19ca396c0370791 0x89c0d581b10322 0x1cc621784c08e5f 0x12399c4690359) (w 0x11ec1e444d989b2 0x6f239ac39507ca 0x83c3634737820a 0x86239cc227044a)) (q (w 0x85c10a42198396 0x1cee07381ac842b 0x6f239ec1650371 0x5860c781bf02c2) (w 0x1cfe22d8497025a 0x6fa38fc47d0e3d 0x58410c474188fa 0x1b4c0d64219837e)))) (q (q (q (w 0x1d0e0e7846a8da7 0xefa3a2c2d300c5 0x1d2612e87478722 0x8660c782190355) (w 0x1d2e1088479037d 0x6e23a6c6af0985 0xd54180474f8076 0x4b410786f68ea3)) (q (w 0x4b237bc1f303c6 0x1c9a3a9c1f303c6 0x57c36e472784ae 0x119c261415f8ea6) (w 0x1d5e1ca83c48eab 0x1aba3acc48b0975 0x1d6e26484c5086e 0x1c5639c871503e1))) (q (q (w 0x12bc39cc4630761 0x119c20184b08ebb 0x7bc11081ab0e5e 0x131c22d84c88963) (w 0x132611f861e898f 0x7600e814501d5 0x58a00fc01f00b1 0x102424f40398072)) (q (w 0x516119826e80b3 0xbba0b1c237072d 0x8c41294237846a 0x956118825484a7) (w 0x1ab2137c473037d 0x11cc24242ef88e2 0x10261fd8412872f 0x3d2208c3fb0821))))) (q (q (q (q (w 0x2fc07b40f5817e 0x636060818c81ef 0x922170c22d05c1 0x8ac13342498452) (w 0x34605e80d084cf 0x10aa209c3fd0859 0xffc1c9442b87fa 0x34e05e80d28727)) (q (w 0x1d2206ac0bd01a9 0x264377442d87a6 0x1ab60fc86f4893f 0x1aaa34fc47d0d3d) (w 0xdbc15841298252 0x1aae1fe87108563 0x1226bc4d70009 0x135400244cf899e))) (q (q (w 0x13562778122800b 0x48a277c4f10245 0x14040c6412389ea 0x13d6281818c89e3) (w 0xa020c6c4ff0319 0x145c14044ff8a2a 0x140e28d82808a03 0xa0228ac51d0501)) (q (w 0x149417042818a3e 0x145e297839285c3 0x13521c9c52d0725 0x15040c644d58a82) (w 0x13fe2a084fe831b 0x13ba267c543099d 0x150c28044ef8a86 0x137e29f84de8a03)))) (q (q (q (w 0x1382274c53f09d1 0x14ec00244e18a76 0x48e29d8122800b 0x143a281c53b0a05) (w 0x14ac291450f8a56 0x135e29584d68a37 0x139228ac52b0a29 0x142c27644e58a16)) (q (w 0x8d611a801289db 0x4a118c2310025 0x177c009450b8aee 0x8ce11980128a3b) (w 0x4a28fc58f0025 0x173c00945238bb2 0x14ae2db80128a4b 0x4a296c5e50025))) (q (q (w 0x1744009452f8bce 0x14fe2ed80128a77 0x4a2a0c5d50025 0x4414240138aba) (w 0x2e00582848023 0x145a007c00f0509 0x30c1c942858186 0x145e34f81b68727)) (q (w 0x1bb20afc21b02bd 0x3341d4421b819a 0x334335819e8a87 0x62c0c486928abb) (w 0x6940d080cb0aef 0x3c00885e08b1f 0xf222dbc62d0016 0x174607f85cf88fa))))))) (q (q (q (q (q (q (w 0x112c24b817b03fd 0xfcc20a84b5095e 0x17660a484b28bab 0x126c36982030355) (w 0x854334420388ce 0x177e12e85aa8bb7 0xc4c16f825f09a1 0xf7431045e5861e)) (q (w 0xe1616583848bcf 0xf1a316c3dd0c3d 0xe54335c42f01fe 0x89234fc47907e6) (w 0x57e3a9815f0426 0x8840ba817d0e45 0x83c112417d844e 0x5f43a981750ddb))) (q (q (w 0x1bbe11c830482fb 0x6a20afc15f0441 0x4b409381910042 0x89c11086ad02ba) (w 0x7405a41278962 0xb6434841918362 0x3141d2469185b6 0xbd403884530362)) (q (w 0x1a1c0d046ad85f6 0x12cc0a0866e8d0f 0xc942434141896a 0x3cc349466f88e2) (w 0x124c262469381e2 0x49e0f781268deb 0x6ac010814701d5 0x12d425984670352)))) (q (q (q (w 0x1c4623b86f4828f 0x12ca2dbc3810b6d 0x442954723892e 0x9ea397c00b001e) (w 0x14ba3a4c04b047e 0x1d7e319800b001e 0x12f23b0c33b05ed 0xe8c2bf4763840e)) (q (w 0x18ba3b2c0bd0186 0x18be1fd84010952 0x12aa0edc50503b5 0x28c3834505891e) (w 0x5440a984ba8e0f 0x1d9e0c781ae82a3 0xfec27f85310811 0x5bc26a84fa8813))) (q (q (w 0x13ee27f852089ab 0x1d6a290c3ff0745 0x14c6108821f03d6 0x1da605180a10a59) (w 0x1dae05f80bd0215 0x916206824509b5 0x11623b5c04b0ed5 0xb41df439b8736)) (q (w 0x1db61c883a2805b 0x1dbe0f781ed0ad9 0x1122016c02b0059 0xe441d04771885e) (w 0x1dd6025810a8ee7 0x10223bbc1ef0d79 0x1d41a247798526 0x146428184d10a52))))) (q (q (q (q (w 0x10041fe84b8868b 0x14a63b781b08a07 0xc123bdc42f098d 0x12c13c477d85c6) (w 0x14861fd85208eff 0x1e0620781330951 0x8c21cdc4a30735 0x1a543c044a3804a)) (q (w 0x3c2914695881e 0x43a291c00b0022 0x11fc0df47818096 0x1e1610284bc8f07) (w 0x136a397c5c50e5d 0x10aa26dc289051a 0x6142a847878a72 0xfec1ff83a08f13))) (q (q (w 0x1e3624884ba8f17 0x19523c7c4350d1d 0x10423c8c1f9083a 0x10aa299c5150a66) (w 0x40c1e347938a7a 0x22c33847958866 0x5fc3ad479783da 0x14c623c82110a62)) (q (w 0x44005800f0a75 0x83c10f46038c06 0x1e4410a84c48f33 0xb6417a47918926) (w 0x1e76106875a8f37 0x5fc0bb820d0e99 0x1e7e12182768e9b 0x9523d0c4250971)))) (q (q (q (w 0x1e8e18083030536 0xf2a3d2c009010a 0x2c12a43cb8866 0x18cc008875e8f4f) (w 0xb8c19283008c67 0x5fc0bb812c864b 0x1ea612b83208ebf 0x1ab635681d50d95)) (q (w 0x58a365c1850a99 0x122c25c4163880e 0x1eae21b84c2880f 0x1eb620d835f0c8d) (w 0x1ebe04581e50355 0x1ec611e840d0741 0xeea3d9c29d04a9 0x104a3dac2ab054e))) (q (q (w 0x8fc35647b78a6e 0x1ee607c81b88d5b 0x342356c3dd0d59 0xfb433540d18272) (w 0xafc18c826c8cd7 0x74c02c4319807a 0x1eee23c86dc80b3 0x57a3dec415095d)) (q (w 0x7c23dfc21108f2 0x11f439b41f18dee 0x11d4217874c8def 0x1ade12e86b68e6f) (w 0x1462396c0350e59 0xf5c2cb474d84b2 0x1cce39983ae8f83 0x1f0e0d686d301d5)))))) (q (q (q (q (q (w 0x1f1620c80e30759 0x1cf23e3c3950759 0xb8c18f473d82d2 0x11cc3a7826e8f93) (w 0x1d54392474f831e 0x41a3aac103087a 0xf9c24247cb8076 0x26c26c446f88de)) (q (w 0x146414085e5012a 0xac615882b68f9b 0x1aba15bc4df0a31 0x85426384c50e7a) (w 0x1f3e11f83a48e7b 0x194a3e8c39107a6 0x82c33947d38646 0x1f5e0ad81068fab))) (q (q (w 0x12d23eac7d50d79 0x21c39d47d986aa 0x1f7605187c88fb7 0x1f7e198833305ed) (w 0xbe22eec5dd0e29 0x1f86114822d00fa 0x17763f085dd0b41 0x89c11081d10ce5)) (q (w 0x1f8e1ca846a8ce7 0x1f9617f80230601 0xe2a3f3c437098d 0x3740d847e985a6) (w 0x1cc623a87308fd7 0x1fb6116822b0621 0x1fbe21a837f098d 0x8ac3f8c3e304ed)))) (q (q (q (w 0x7d425a47f38452 0x1fde33981b08feb 0xc723f9c04b0fe5 0x120a18dc31b007a) (w 0xc7a18ec471064e 0xb341c7431f8076 0x1fe60c0844a8907 0x111a3fdc1ef0cb5)) (q (w 0xddc34147fd82ba 0x8a411582768d07 0xde424c83388fff 0xb4402a80629003) (w 0x200e0fd865c85a3 0x111215ec2bd0889 0x4241fc48058872 0x20262498708900f))) (q (q (w 0x7021d9c4190765 0x55c209480b88fe 0x203e1aa82fe901b 0x6f2408c3550c8d) (w 0xdfc3c7481381fe 0xbb4056806e8f1f 0x2b61eb83ba80df 0x156a176c0dd0d2d)) (q (w 0x44292481583da 0x14962f9800f0016 0x11122f9c1710cb1 0x12d40f4843302e6) (w 0x3ec0b9811a8cb3 0x206623e81b8902f 0xf1240dc2d70621 0x11f434e481d88ea))))) (q (q (q (q (w 0x207e01280e88d3b 0x1562410c3ab0286 0x55c07a482383f6 0x1742412c3bb077e) (w 0x1fc26c4827872a 0xba4341407f80ee 0x8543dd46838692 0x5240e5812c8f77)) (q (w 0x682414c4b3095e 0x76425545778aee 0x20b604c830e9057 0xfa4413482f85ae) (w 0x4940958200904f 0x20c616b872a8403 0xfbc2bf842d0b01 0x28c08d857b07ea))) (q (q (w 0x1bca1f7c0bf0066 0x1dac2b843f588e6 0xec08883ee8de7 0xfbe12e83be8223) (w 0x1214419c3cf0ed5 0x1f5408d483588e6 0x1d3c019803b0222 0x6ac0d480690a16)) (q (w 0x4460c785830e02 0x444363820f0f71 0x160c2ba88350ae2 0x15d2088c473031e) (w 0x11cc0b085830d8e 0x1f5411347018222 0x44413787010aea 0x2fc1f741118b06)))) (q (q (q (w 0x23428542278186 0x11fc3d283030fba 0xfbe051866284df 0x198e06180bd0f9d) (w 0x95c171832304dd 0xefc11c85790af6 0x16041d28663085a 0x2fc1f983ed0afe)) (q (w 0x15f41e780c3017a 0x1d92137c8330ae2 0x72c0d447018816 0x2042a94765831e) (w 0x4b409f86d08f4b 0x36c00b811d0eca 0x6fc07e87a50a16 0x63c2c181bd02c2))) (q (q (w 0x5c08c476584de 0x1f542ba401781b6 0xcc08c811b034e 0x160c0d980170a16) (w 0x15d23d2c06904de 0x21c2a947cf8302 0x1e940dc803b0a16 0x1d960c7876500d2)) (q (w 0x142c01987cf0235 0x9bc03481b5002e 0xf4411340178eca 0x161406e81b58afe) (w 0x160423f857b0222 0x19ea3b2c76508fa 0x1d940d486c7041e 0x15d400b818f0b06)))))))) (q (q (q (q (q (q (q (w 0x142c06d8114802f 0x5840dc80a102ba 0x11fc1f7826f01f2 0x1b1c0d54161831e) (w 0x15d400b818f0b06 0x15ec0da858084df 0x83c07c81611032 0x5c176857504de)) (q (w 0x5e0888585031e 0xe8a0b0c1030e25 0xf8c2b841b58816 0x4460888585002e) (w 0x1bca137c651061d 0x195200bc111002e 0x4428541118836 0x12121f7c00b001e))) (q (q (w 0x38c210450b87ee 0x195623a86dc8ca3 0x94a379c29104e9 0x3ec1e54713853a) (w 0xf1c160826c81f7 0x1d961eb82268797 0x15f23d2c3e30215 0x121e23984870652)) (q (w 0x160c1b0834f07dd 0x10c4396826c8f9f 0x209c0c083c70236 0x15fc2b8839501fe) (w 0xf5c1ee83e30b02 0x19cc08c472d879e 0x8e413b80410166 0x3fc413830504ae)))) (q (q (q (w 0xf2e1e585d08ce7 0x19cc2bf86ef0749 0x1cb406180bd0b06 0x8e418146738b0a) (w 0x30c05e857f074a 0x209c16083c68607 0x1f3c1968303072a 0x3fc1f6867306ae)) (q (w 0x1dac11385710b02 0x116416a83090e5a 0x75403885750186 0x16140d18553033e) (w 0x2f40608579090e 0x1602113c0170ae6 0x1614113847d0eca 0x1312113c579090e))) (q (q (w 0x84423c830f06ce 0x162422784890132 0x89e11385750916 0x15ca181c2570dd1) (w 0x89e11380170db6 0x68a196c1d50cfd 0x5c2b980bd0182 0x121e0ea821e889f)) (q (w 0xe3a339c4370ea5 0x160c0f846e98576 0x582113c2270b0e 0x89c2ba416188fa) (w 0x198e1f08662844f 0x89c2bd84710a15 0x15ec23884848e5b 0x198c2bf4765844e))))) (q (q (q (q (w 0x1cb42b8876507e2 0x15e441982ee8cc7 0x15ec39685710cc6 0x160c1f74571844e) (w 0x198e0ea819e87df 0x15e2396c02504a5 0x5c2b983630db6 0x10e414a83ee8ecb)) (q (w 0x3a40b984450896 0x7a41d683ab004a 0x1974231849503fa 0x5c2c184150f7a) (w 0x30433143ef8eca 0x198e00b8573017a 0xb8c1828239074d 0x113c038807d0af2))) (q (q (w 0x89c2bd80c3017a 0x12d420580170ae6 0x1d941f7857f0cc6 0x106c166844a874f) (w 0xe9e1d3855287df 0x15fe17183230ea1 0xd8c25a865d0e01 0x1b6c0ea85790aa6)) (q (w 0xf3c05e80c1033e 0xe9e00b8573074e 0x161a331c1f506c9 0xc8c18043a7874e) (w 0x15ec36d857906ae 0x5c2b98553044e 0x30c22c82d50afa 0x1c406083a70916)))) (q (q (q (w 0xf5c1de43a7889e 0x130c212842f0b02 0x162423b80c3017e 0x1614113857b074e) (w 0x121c0cf40bf8ae2 0x5c2b980bd0182 0x84405f849b0ebe 0x15d42c183a70b12)) (q (w 0x2f61178392802f 0xfaa05fc22f0509 0xf443a340c188ea 0x89e23a866a8187) (w 0x3ea142c3ed102d 0x124c10140fb87da 0xe4e1e8876c8407 0x1e421d3c3e10e91))) (q (q (w 0x11f43aa43eb88f2 0x121e0988694889f 0x19622a9c4790e79 0xcfc122457187da) (w 0x136e14584da848b 0x1dda227c217089d 0xe4434d457381ae 0x15e61ae88028aeb)) (q (w 0x22c0fd871d0cd9 0xf8c3e0457b86c6 0x16061e885748afb 0x42a2c1c2d70d31) (w 0x15622c2c0f30086 0xd44336458786ba 0x142c0a34351892a 0x7ec336865d08b6)))))) (q (q (q (q (q (w 0x1a9c35d8678828f 0x11aa285c39707e2 0x142c2dc458982c6 0x15640a3833b06c6) (w 0xa7614e84b4828f 0x16f4285c3290cc9 0x19ae21286a08cb3 0xc42336c29b0e59)) (q (w 0xb7e12e82df012a 0xe221fbc3f7072d 0x9741dd46798656 0x148a34ac3910777) (w 0x11e423545238c3a 0x7e425a461d8926 0x1ae417a469b883a 0x4c406a46a1867e))) (q (q (w 0x1b6e37483888d77 0x1ba623b837d0641 0xb82380c323101d 0xdcc13742e18666) (w 0xdac18743338132 0xf7413a471d8132 0xa7e0c4829e8e7b 0x163a355c0170d55)) (q (w 0x5c349458f802e 0x132e00b84ca8d27 0x133a002c0170009 0x5c34844cf802e) (w 0x136600b84d88d23 0x135a268c01709a1 0x5c27b44d7802e 0x13e600b84f889ef)))) (q (q (q (w 0x13ba279c01709e5 0x5c09144ef802e 0x179600b85e48247 0x135232fc0170cbd) (w 0x5c1a244d5802e 0x1d1e00b87cc868b 0x1fa2bbc0170aed 0xfa41e34017802e)) (q (w 0x3d203fc39501fe 0x150207ac4f309d2 0x1844008800b001e 0x1d4626c82808e93) (w 0x68a14ec29b0539 0x19cc36e4755819a 0x1b7603e855e8ce7 0x52e0a581490169))) (q (q (w 0xd023b2c6c10ced 0x13421a0c4ff0a4e 0x8ec3a84097812e 0x1e4623e88128ed7) (w 0x1a8a3e0c3731059 0x1fa351c1a308aa 0xdc136407f88fa 0x1f3e1f283c68f9b)) (q (w 0x12ec31e836d0d55 0x1f7603e80a88fab 0x1f2e0dc87cb0375 0x19da401c4750985) (w 0x122c253480f84ae 0x1e4e27c87929027 0xf340e082570999 0x207c1d544cd88fa))))) (q (q (q (q (w 0x1b2c2e24817875a 0x1b2e17187008b8b 0x1c061aa82e30fc9 0xe8e09b813b0745) (w 0xc7a416c367105d 0x1f417b431f807e 0x20d624584a89067 0x13ae41284d709d5)) (q (w 0x1a1a41bc0c50349 0x3340cf483980fa 0x20f611f82f89077 0x1532010c02101d1) (w 0x1014223861105a6 0xe82201c5c50806 0x67a068c3a501a2 0x8fc34344058312))) (q (q (w 0xcf43cd454d80fa 0xda418645c5847e 0xb22308c25d05ba 0x91c1d244fb89f6) (w 0x99406140cf819e 0x12c13d424781e6 0x25404d84d88d0f 0x123c0eb84a8812b)) (q (w 0x1e6e01e826c891f 0x1a8241fc25f09a1 0xd743fa46a185ae 0x113622683bc9083) (w 0x210e0aa81590779 0x1a8e066823f0d45 0x193a422c3f301d9 0xbc086464f847e)))) (q (q (q (w 0x13641328310908f 0x13c422c4265812a 0x101a090c4010242 0xdbc18684f1855e) (w 0x1ade02586b69093 0x13641888043108d 0xffc090484b812a 0x1e2c19883448243)) (q (w 0x8fc34c825f09b6 0xab403d82d7074e 0x13642e28280868b 0x8fc1a284db0f16) (w 0x1d403d82ad074e 0x136e0f78822868b 0x3da0e3c1c709e9 0x3de085810f029e))) (q (q (w 0xd6e1a5835b0e5d 0x20f227ac5310c2d 0xbc085469985ae 0x10e04d80430622) (w 0xc4427380a701ed 0xb5c0218345099e 0x1d9a1a2c07500f6 0x6340ed476789b6)) (q (w 0xe742568459038a 0xcc419a82f5073e 0x70c1cd84a8831b 0x13dc215878d038e) (w 0x716064848b02a2 0x25426c825f0621 0x9142e1807b0502 0x1d41a280c9031a))))))) (q (q (q (q (q (q (w 0xdc416b81990d32 0x31403887670b92 0x20bc35b8699068a 0x14dc0e283428193) (w 0x140428a884b0a4e 0xda41b7828109fe 0x1ec16b82f30f16 0x204a0c6c34500ea)) (q (w 0xb5c0c682f5073e 0x15ba0c6c245068a 0x6c40f681eb0aa6 0x3141b38403031e) (w 0x1c40628529031a 0x3240cc8699068a 0x6c2064c82f0d6e 0xe9403880c5102a))) (q (q (w 0x8a411785b505f2 0x2ba064c2d70192 0x7b40d8801d0fee 0x1c42aa84030732) (w 0x76064858d0d32 0x2a2057c35d0cf1 0x10a064c0990096 0x139442584d90d76)) (q (w 0x1406a8042831b 0x10e08f812109c2 0x10c140828b0d0d 0x1ec03a87ed031a) (w 0xcc417982d70332 0x2644178311055a 0x10e16b801d0192 0x6342e1823b0501)))) (q (q (q (w 0x1c7417a81990fda 0x1ec00e804305ae 0xc4415680c900ea 0x7641782d70132) (w 0x432021c3870c1d 0x15ba06ac10b0d76 0x7b4338411f8a62 0xd9c1b9811f0243)) (q (w 0x20bc064801d00e2 0xc4413980a8803b 0x26408fc2d705f2 0x71e00e858c838b) (w 0x71403881210aa9 0x18a200ec01d038e 0x4860de847d08f2 0x48e0ee81230a11))) (q (q (w 0xb1c15480430501 0xc2c04a877f0656 0x47c11483670612 0xa3c19d87df05e2) (w 0x120416b82f705f2 0xb5c38e4043905e 0xa0412f84d8823f 0x26418882ad023e)) (q (w 0x120405785b1048a 0xd9c16b830905e2 0x16b42d080750dae 0xbd208fc07d0b4e) (w 0x1c74140833f0476 0x1b5c05785b106e2 0x634178830906ce 0x16b416b8075023e))))) (q (q (q (q (w 0x169c240882f0b42 0x10e00e804300fa 0x1ec02380b90151 0x712021c82f0086) (w 0x10c2c5804780fa 0x9643a8401d803a 0x100c39f411f8482 0x71608283c8831b)) (q (w 0x6ec105820f0259 0xffc22c41c78806 0x139c07b41db8802 0xbce248876284e7) (w 0x12f209ac135021d 0x20720e1c4910386 0xc2e1f2842f072a 0x1eea05ec5150179))) (q (q (w 0x100c10a43358806 0xcfc19e8518842b 0xd162c385bc8687 0x1d721cdc1d70809) (w 0x19740ea839f906e 0x97c08f4405882a 0x27c00b411f8476 0x8ec08f82810622)) (q (w 0xdc41b5807705ae 0x11e410886f480ef 0xc4604f8310823f 0x200a1b5c18b09b1) (w 0x10bc3e74371885e 0x1312256c475072a 0xc42270c4790422 0x118c1d5431184be)))) (q (q (q (w 0xe541f283aa8a13 0x836201820c8a2b 0x145a096c4030259 0x100c0f445178806) (w 0x79620181e483d3 0x782293c4030d8d 0x100c38a41e18806 0x161e20187528a53)) (q (w 0x176a0f3c40303cd 0x100c00545a18806 0x49e20181268017 0x3a0a0c4030281) (w 0x100c008400f8806 0xfae20183ea8023 0x1e9a2edc4030f39 0x100c3d746b78806))) (q (q (w 0x57e201815e8d77 0x1cda363c4030ebd 0x100c0f847158806 0x1cde20187be83e3) (w 0x154a352c4030d49 0x100c0be45538806 0x1cfe201882882fb 0x15c22f9c4030be5)) (q (w 0x100c3b245718806 0x1b0620186c08ea3 0x1042201c4030ce5 0x13d42de44118276) (w 0x5543ac44f58b4e 0x1144254415582ae 0x132626482f88ce7 0x14fa021c1090085)))))) (q (q (q (q (q (w 0x14fe0058011001e 0x16ca3a9c1ed0cb5 0x5c40f0475f9066 0x1b5c10882250442) (w 0x886108822482e3 0x1b5e06e83f30e65 0x6b40f584610bb5 0x1d4c2b280dd0fd6)) (q (w 0x118600e807106ce 0x18843f581ed0add 0x742c1846100e2 0x72230c2d705ee) (w 0xb5c230875f02e2 0xeca00ec2d705ee 0x167a0b8c3f301b2 0x1c42da86d700ee))) (q (q (w 0x163416b82f50472 0x742c185bf0086 0x11e410a875a803b 0xb5c00e82f680ef) (w 0x161c2f986ec803b 0x20921d9c65b03c6 0x20340614461805a 0xe441d240c38c92)) (q (w 0x13d61b384f4874b 0x13d22c1c2150f71 0xd9c00e833b0cf2 0x7617883090902) (w 0x4b227ac1e90c95 0x722f9c17302f6 0x37435e401d808e 0x196e1c88824808f)))) (q (q (q (w 0x196a33cc0910c7d 0x3c00944e789ce 0x20ba32dc00b0022 0x5e4112401d803a) (w 0x82c09641798422 0x11a41f685d08417 0xdcc00e45d18f22 0x1b5e07f8818803b)) (q (w 0x82a00ec01d105d 0x211408d420b841e 0x9043b546ed8226 0x1d403d84d88e67) (w 0x10ae0ac842a8ea7 0x67a3afc43f0ced 0xb2c1c547638272 0xfcc20a85088ecb))) (q (q (w 0xa2c13a45098f7a 0x188c10286d68517 0xff420083bb0976 0xdcc25c46d787fe) (w 0x3fc1de86228ecf 0xef61ff83fd01de 0x209c30d823f0741 0xff41fd83bb0c46)) (q (w 0x10c00e859907fe 0x1dac18181208ed7 0x61c1fe86d70776 0xb5c2008459077a) (w 0x74021859907fe 0x10e38683c8803b 0x1caa090c373105d 0xef631383038132))))) (q (q (q (q (w 0x108236bc7cd0235 0x10cc1e3442181b2 0x1dae169838e8e1b 0xeb23c5c439088d) (w 0x94a3c6c41507e6 0x8c389479d8536 0x3b2389c3af075a 0x7d42cf47a7800e)) (q (w 0x5a439f47af8aae 0xb042f986d68e7f 0x1e442e881950c86 0x109433b45d181fe) (w 0x117622e83ae8daf 0x1b5a17cc39d05f1 0xb1c13a439d84ae 0x1e4620e812c8daf))) (q (q (w 0x4b227ac35d09e9 0x82c10f47b98e1a 0x12ca3ddc181083a 0x51c2cf47bf83d2) (w 0x1f3e03481bc828f 0x1f2a399c2290e65 0x57a345c1b90d16 0x20f4310415f8422)) (q (w 0xb5c3b0864a8fbf 0x19e40db47eb80fa 0xcd41b3858702ca 0x1fac0f9811f0422) (w 0x19e603e82d70fbe 0x12141f383030c51 0xb5c33c83e78e6e 0x49c2d944858242)))) (q (q (q (w 0xfdc16b83e702be 0x49e23984850242 0x57e0d2832d0435 0x1bd434787610e7d) (w 0x1f416b863f06ce 0x49c09085cb0926 0x11cc09381470132 0x94c0f9829c824f)) (q (w 0xeac1d68025103e 0x961ca841507ca 0x51e073829d04a5 0x86e2c983df0c15) (w 0xf1a196c43d0ca9 0xf7c2c543e7887a 0x7bc0a344858b52 0x105401283ad0756))) (q (q (w 0xf3c2be8595072a 0x15cc1058818804b 0xcb20a3c18f01fe 0x8362c381f3041a) (w 0x48431b882d023d 0xcc027411f824e 0xf8c1d98024809f 0x47c178801d07ba)) (q (w 0x1254218872e804b 0x4f414e8729088a 0xeb440b83ab0286 0x16fc2e08415072a) (w 0xf3c08483df07b2 0xa6c2b885d4823f 0xeac06f8253052a 0x170420a83950f1a))))))))) (q (q (q (q (q (q (q (q (w 0xf3c1ee83d70b7e 0x171c00e811f0b1a 0x47e01282f1024e 0x11d409686c107cd) (w 0x171c1ee801c8243 0x170209ec025024e 0x3741d6839507ae 0x16fc20a83e30b1a)) (q (w 0x171c00e83cf027a 0x9608f8127004a 0x111208fc3e30039 0x10dc19a412782b6) (w 0x1db209ec1e903fa 0x594093414387aa 0x5960c581a2824f 0x125c0c5c7950259))) (q (q (w 0x19fc1d041fd88c6 0xf943e3429b8676 0xcb621e8334853b 0xe862578463102d) (w 0x15d21f3c3230e01 0x11f43ca43d587aa 0x11161168690887b 0x17422b8c2dd0e39)) (q (w 0xf4c34a457387da 0x12d424b87908aeb 0x7a60f485b38966 0x174622d84670381) (w 0x209c2b982c10f35 0x32c0d1407f80fe 0xf8c1ee85948bab 0x18fe1f1859c8b2b)))) (q (q (q (w 0xa7232ac45b0e19 0x48233cc3951042 0x1832090c5f30252 0xf5c30c46578cae) (w 0x15ce04885728cff 0x1a460f387230259 0x1d4233fc3dd0cfd 0x4ac21982850f9a)) (q (w 0x57e066815e8257 0xf9420a86790cb9 0x1a561b187f4850b 0x1122106c20d0c95) (w 0x5d40a044338866 0x176432341418446 0x32c07b41758926 0x1766064858c81ef))) (q (q (w 0x164601280c90b21 0x502323c0c90b25 0xc3c0fa8641040a 0x2641b985450aaa) (w 0xd54064820d0b3a 0x3262ec85910c8e 0xf2a0aec15d0259 0x157a106c0ff08fa)) (q (w 0xcb21e5c35506ba 0x13d61aa84f502ea 0xdcc212880f0625 0x156427a85cb0666) (w 0x3fc01285b90132 0x95227ac5bd0192 0xfb427a4255852a 0x32606483b30192))))) (q (q (q (q (w 0x206214ac1890341 0x109410283cd08d2 0xc4c137864104ae 0xdcc1d9c47d061e) (w 0x15161b187be89eb 0x10fc08b87cd0ced 0xfb41c587650882 0x10fc3d3826c887f)) (q (w 0xfb41c5875f0eca 0x12243d084cc8717 0x12243c2846308ce 0x3c0088230887f) (w 0xc12220c2510496 0x2c35b8011046a 0x40c0f44489801e 0xd5404c83b30b23))) (q (q (w 0x16e42de83730ab2 0x29c3f643b3804a 0x8ac116830c8bb3 0x179415787868c8f) (w 0x13d235bc31304de 0x9ca27ac0ff0132 0x1adc04d8273899e 0x1ac4087814f06e6)) (q (w 0xf8c2b2804b019a 0x158c2ad83cb050a 0xa161da80250aaa 0x16442598373087d) (w 0x1e414281f506c6 0x3241d984f500e6 0x149419586da850b 0x2cc05a83370542)))) (q (q (q (w 0x7d41e58841015e 0xc2414285eb0abe 0xecc0648071004a 0x7c1058140815f) (w 0xc140fa80b50296 0x1a5400fc4b308ca 0x17d42b581f506c6 0x3240388025015e)) (q (w 0x143412440af8766 0x52e14482768283 0x2102142c0af0b3d 0x7e1b181f5003e) (w 0x9bc18781590c81 0x7c2ab426f8d6e 0x169c01285a300e2 0x1bec06480af050a))) (q (q (w 0x5d41968544815f 0x196a142c49306c6 0x1cc43c7841b06f2 0x158c24984751022) (w 0x7c2e542a18ade 0x2bc06482a100e2 0x106c1bc8488803f 0x2044398878f0c9a)) (q (w 0x1c400f849308ea 0x2bc06482a106c6 0x7c1428616803f 0xd9200fc0af0542) (w 0x1e3c1bc8525027a 0x17ac24984750e62 0x9400f85f90abe 0x27c2f2401f815e)))))) (q (q (q (q (q (w 0x1bac41d409f89a2 0x12bc305840b019a 0x1c437740af8f7a 0x145a064c15f0aba) (w 0x84420142858416 0xc3e06683928543 0x19e215fc2bf04d9 0xc32196c41507ca)) (q (w 0x4fc223433788a6 0x4f40ff43b3883a 0xaee15d83b283ff 0x11021d9c14f09a9) (w 0xf2e3de8509092a 0x164c305830f0c19 0x2ba187c5a70c26 0x150a057c0c908ca))) (q (q (w 0x119420583050472 0x75425984b50807 0x2be0af8071015e 0x119422a81b5095d) (w 0x3341aa80c91076 0x1f6420184b28193 0x57c03880c903aa 0x7d42b240c986aa)) (q (w 0x82c363822282bf 0x1f64259841d092e 0xd541f180c902be 0x15d4335877e836b) (w 0x162c1fc85ab0bbe 0x100e2d784850b52 0x10fe20a86950ac5 0x101618280710809)))) (q (q (q (w 0x861d880210609 0xb2c22384390b0d 0x1e2a1d8c1e30d8e 0x12160f185870d8e) (w 0x11e419a82bb0d1d 0x7340ff42bb886a 0xde439841ff9002 0x13d611c86c4866b)) (q (w 0x3aa202c25d080a 0x7bc0c787770da2 0x14362c385b28a13 0x158c0fa87bb0fe9) (w 0xd341af87488a2f 0x4b21afc3cb069b 0x125c21085f3100a 0x10861f9841508c6))) (q (q (w 0x19ec37e804f0dd9 0x6040be820b01f2 0xb940ff404f824a 0x5d61aa81750c96) (w 0x1224008813d011d 0x1eb432581750016 0x3ea047c5cb06aa 0x170412b81e908fa)) (q (w 0x26424f83130ab2 0x170209ec36701f7 0x4b407c838b093e 0x107409e8339039a) (w 0x125417284af0966 0x170209ec3550612 0x111c1f684250aea 0x12bc24b85f307de))))) (q (q (q (q (w 0x4f4397841b059a 0x192a09ec5bf06aa 0x5d61aa85cb0576 0x3ea0bec37f0ec9) (w 0x3ee0ba835506e6 0x158a0bac4210795 0x494105821f03ea 0x10220e6c50d02ee)) (q (w 0x20ec1c9823d0746 0xe441ee80cd07aa 0x7fe34d869083eb 0x7d211ec7370b79) (w 0x15d422b82dd084e 0xdac0fa42bb8c76 0xa4412183690502 0xc3c2c082470576))) (q (q (w 0x185c00f82a50c1a 0x164c10d80af069a 0x120425085d30c1e 0x2be3058199047a) (w 0x2bc2d385290b79 0x121412e86d6815f 0x165c11c8441079e 0x7bc19680210742)) (q (w 0x118c232849503e6 0x7d620a87bd0cba 0x69e3ae81a70609 0x2be2de843f015d) (w 0x27a10dc4db0f5d 0x18c204ec5e5013a 0x10ac25c409f8a06 0x90e10484be847b)))) (q (q (q (w 0x91e1fe85750c45 0x10b428081570f6d 0x1362123c2470aea 0x79a148c07900e6) (w 0x11e40c781f90b06 0xbf40b1861c8577 0xaec0d580470966 0x16fa15dc493031e)) (q (w 0x5cc21942fd87ba 0x3242cf430f83fe 0x7d42c6432d8b7e 0xce612e86c483eb) (w 0xd362c686a50aa9 0x57a1b5c6c70805 0x3260f1836b0192 0x12cc24b81b506d5))) (q (q (w 0xd54240832d0192 0x326057857d069a 0x7cc01083b10881 0x1194231865d082a) (w 0x861aa87bd092a 0x119401084050b3d 0xd541a680c90f7a 0x15620afc57d015e)) (q (w 0x6d634d857b0a12 0x78e057815f06aa 0x11940d3825d09e9 0x105432e87bd03ea) (w 0x2bc1aa815f03c6 0x84064415f8afa 0x86057815f0b82 0x5dc01081ef0f31))))))) (q (q (q (q (q (q (w 0xd540af85c10a1a 0x2542884021815e 0x3261b18562812b 0x57e01085bd0a2e) (w 0x143418487fb009d 0x13e0af83550042 0x23e07d813d011d 0x23c15d849f0b95)) (q (w 0x23e027815f0042 0x13aa07dc0490f3d 0x1ef209ec25d05be 0xd7a0afc35502ea) (w 0x10540c087f9057a 0x23c0af85bd07e6 0x13c2e040218042 0x51c00f40218042))) (q (q (w 0x13e01085bd015e 0x6d4047c01f0041 0x4aa057c04f06aa 0xfb40ff830f0596) (w 0xd5401083090d36 0x2be057808f009e 0xf9420a81270ca9 0x840f383950f7a)) (q (w 0x13c0478355015e 0x2bc02783550cba 0x16f406481cc8043 0xf14094812c809f) (w 0x118c24c849b087a 0x84421787151006 0x1a7c1f18598811f 0x113c293821e815f)))) (q (q (q (w 0x18c431182110e2a 0x18c43a585c28193 0x186c0668520824f 0x170c04783e50253) (w 0x1804318862308fe 0x30606086308257 0x147439d80870ad1 0x49c0c780a10146)) (q (w 0x1662093c6010c36 0x49c2d6812b044e 0x18ac30d8395015e 0x2be31886230182) (w 0x18c423f83ed011d 0x16642e186230c02 0xf7431541278256 0x2be05786230182))) (q (q (w 0x49c2d680c90b85 0x5e43e540af815e 0x1c242338553024a 0x11fc1be85c30422) (w 0x23439d40c1876a 0x1804060860e8193 0x11b2057c0af0c62 0x10c43ab40c1864e)) (q (w 0x4ae0a28320824f 0x100425d80bb013d 0x27e05784b707fa 0x2b61ff83fd0159) (w 0x3a20a3c68d05ed 0xaa419b40e98832 0xd241c4415f8f6a 0x5e601f81c082eb))))) (q (q (q (q (w 0x69e2d180250b49 0x1dca0dac37909c1 0x8e41cf41cd847e 0x105425a81d51072) (w 0x7be23b868e83c7 0x20720bac37702e9 0x8c20f9c43b04d2 0x131a0fac0a30142)) (q (w 0xc320ffc30b057e 0x1bd2113c407073a 0x12b215dc47706fa 0x1f4a01fc30b007e) (w 0x65436342bd8116 0xc3e352855e857f 0x842f543218b72 0x105414e432d804a))) (q (q (w 0xa2e147828a866f 0x7ba1a0c2930681 0x96c13a435f86fa 0xab432f43638f6a) (w 0xe2e03e86a286d7 0xe4e1bb83470711 0x1f7215ec3570579 0xddc18d439f8096)) (q (w 0x126c090881c8637 0x10bc1f684630932 0xec39241218e62 0x133a01dc18f0e96) (w 0x193c17a43a180e6 0x124022813c85eb 0x49e1348126827b 0xd3e1b0834f0015)))) (q (q (q (w 0xec623d82690dfd 0xd1e17183470601 0x16721e5c3530905 0xe542e743d5841a) (w 0x1006352856e87ff 0x172a201c3e30f01 0x1b9c05a44058802 0xa2412440b18162)) (q (w 0x4cc09881a48493 0x105c1f9844a8263 0x5ae0b5805c8813 0x16c41788661034d) (w 0x142c2d141a78b4e 0x155a0d3c5a7034e 0x2e431e44218d4a 0x84e10987aa8857))) (q (q (w 0x87a216c1e10445 0x1c9c18642bf857e 0x49a186c373080e 0x105c28a412788f6) (w 0xb0c0b5443b8882 0x12402284d082d7 0xc2c01f826c8587 0x1086210859e887f)) (q (w 0x7ba0c2c1850445 0x49a0f7c4350706 0x8f425e412787ca 0x9ec0148266847b) (w 0x11dc2ed402984ea 0x65c05081bc84cf 0x4dc1d4427588fe 0xe1e1ab8386826f)))))) (q (q (q (q (q (w 0xe82128c2510ef9 0xa9c0af43a180f2 0x72c09f815c82bf 0x19dc18c81c082bb) (w 0x11f41f680ff0c86 0x91e1da8246854f 0x173204bc093012d 0x70218cc5e30042)) (q (w 0x11f4081816102d2 0x63c0e581aa82d3 0x72c03687408397 0x1a43a0406b80d6) (w 0x11ac0e781d30ce2 0x63c1ca847d00d6 0x40c3e2812c80d3 0x1f3a035c069072a))) (q (q (w 0x1b623e806b031e 0x38c1d68149035d 0x1ac03687b90293 0x63c1ca847d00d2) (w 0x39c389873a80d3 0x4b411b874280d7 0x1c4c20c8283035e 0x1c07383ad04da)) (q (w 0x12cc3ce83aa80db 0x5a40f3841503fa 0x11f408285cf007a 0x5a61ca8651031e) (w 0x5a420a82310755 0x1a40c7839500d6 0x414036823282d3 0x11f41e383c502c2)))) (q (q (q (w 0x1b6034818f072a 0x1c4c0a44161885e 0x5260c7839501c6 0xe5423e81050085) (w 0x122c3b34043831e 0x10c29d852f0a5a 0x5a4036842500d2 0x63c1ca806b02c2)) (q (w 0x1104354800e8087 0x7040e9846b05ca 0x63c1e1826d007a 0xe5421e87c5025a) (w 0x1ae218847d0086 0x1b61d786df0461 0x1b407386bb0025 0x1a403583c9020a))) (q (q (w 0x10c1ca843d031e 0x39c036406b88fa 0xf1c1e281050466 0x11f40218069072a) (w 0x1e942f0404380d6 0x1cd4077804b072e 0x374073851f0466 0x10c034806d018a)) (q (w 0x12c3f8406b872a 0x11f413581c480db 0x93c218800a82c3 0xf8c3ba41698462) (w 0x39c1cb85e10a3e 0x12740b483af018a 0x3bc0818149025a 0x11f41e48827078a))))) (q (q (q (q (w 0x5840358069031e 0x62a0b4c3950086 0xebc127800b093a 0x11f40a4823301ce) (w 0x5840358069031e 0x10c0b48269072a 0x149c361404387ca 0x28c37b40698416)) (q (w 0x1b4c2d0821880d7 0x19b419b4149831e 0x16320b4c4150a2a 0xa3437941218242) (w 0x101a0c5c28b1026 0x1fa20acc63d02b2 0x12640da41c186ba 0x716174831a836b))) (q (q (w 0x1a20e5c323068d 0x11e40474069841e 0x74e1ed8338811f 0x7f2107c3fd0f25) (w 0x8fc17a41fd88b6 0x59603981648433 0x7fa04ec6470139 0x12c09e403f807e)) (q (w 0x7fe1eb8626827b 0x3a622e80e90a29 0x3c00582330615 0xcd2118c6330022) (w 0x65c03742338932 0x8de1ec862680df 0x118c357815b078d 0xf74291415b88ea)))) (q (q (q (w 0x110c16582cd0462 0x12dc1e7842f0466 0x94c00d811c8463 0x5c406c844b059a) (w 0x15f433f817b0832 0x170200dc3cf0462 0x14fc16684090302 0x165208ec57d0cfe)) (q (w 0xfe21782a7007e 0xde401f83d70239 0xc2403b821506fe 0x6e178801d0036) (w 0xfe0ed80bd08b1 0x89a03fc30900fd 0xf8c2cd40bd86e6 0xf8c021858a823b))) (q (q (w 0x8e4074830c82e3 0xe5400383cf0d02 0x66416b8025023a 0xa02074c01d02e2) (w 0x11641b4819b0c5e 0x5c29e80bf047a 0x21240b880e90fc2 0xed416b848b0d42)) (q (w 0x1fc08e8399004e 0x1fc31f801d004a 0x2f200bc01b003a 0x165431685e70202) (w 0xf3c16b8025002e 0x1cca00bc01b003a 0xcf440d803f00ce 0xb5c34082f704e2)))))))) (q (q (q (q (q (q (q (w 0x9e00e83dd0d42 0x14f414083690479 0xfc3a98026807f 0x21241ee861b0bae) (w 0x18b424586a105ae 0xed400e85e7004a 0x15cc40d403f8036 0xc242ca803f04be)) (q (w 0xb5c188403f803a 0x1fe106859880cf 0x122c3408229004d 0x5c2013c2d71092) (w 0x1fc013807d041a 0xe541da83cf0612 0xfc00b801d07c6 0xc241f183d500ce))) (q (q (w 0x5c00d801d079e 0x47200dc03f072a 0xfc1ca8309041a 0x6c00b801d079e) (w 0x1a942e04017804a 0x741eb801b8ace 0xcc42554017802e 0x107c1514027891a)) (q (w 0x284095403f80ae 0x6e2006c47f001a 0x5c2dd40578416 0xc72033c5c70b72) (w 0x842f7407f87e2 0xd743b540bd804a 0x3a633185c0817f 0x3a429f837b0381)))) (q (q (q (w 0x702074c0250bfe 0x942ff80e906ee 0x17bc19180be81d3 0xca43b540bf81d2) (w 0x2fc2ff80210c4a 0x2fe1ae80e90bde 0x152a074c37b0709 0xab427840bf817e)) (q (w 0xaac15484068203 0x4ae051880a823b 0x5c613c824904ed 0x66e1c482970719) (w 0x5220e0c3f70b35 0x24003876f014a 0x11cc03887c30356 0x187c34c81a7031e))) (q (q (w 0xc9c30381c10212 0xef2003c3290bee 0xb5c0d380070086 0xca42fb83270c0e) (w 0x2604c8830800f 0x17dc19386070c4e 0x1f4264846f0652 0x181c2fb82d7000e)) (q (w 0x1e33283270652 0x185400380170c69 0xb6416d8732800f 0x1a22052c2fb05ee) (w 0xf443b94149831e 0x20f41498444834f 0x14ea0d5c23f05f6 0x21c04082170e9e))))) (q (q (q (q (w 0x1a5c35e856103ca 0xfe406685a5018a 0x7060848399076a 0x19220d5c6010355) (w 0x76e1f0842704b6 0x76c1f081ab0399 0x18240e0867c8357 0xf841d280cf0356)) (q (w 0x9841c882f10656 0x1bec2ff823f0d6a 0x13ea067c2f10656 0x8620d5c33d067e) (w 0x6c40c880c50676 0xf8408481ed0732 0x158403e85a500e2 0x1c641d341918b76))) (q (q (w 0x17ec11f82fb0676 0x20d2067c191019e 0x1dea0c8c40f0746 0x52c13c41c18422) (w 0x14dc29c85010586 0x264189414b8826 0x836126830683b7 0x23a10cc3e30efd)) (q (w 0x54c1e0422787ca 0xb541814229829e 0x8f6024827a8463 0x1ae2124c5270841) (w 0xdfc301424d851e 0x33c2f4425386f2 0x9c63cb856c819f 0x16da13dc3230725)))) (q (q (q (w 0x10ec397428b8706 0x80e1018420851f 0xa4e30380070bed 0x1da151c1d70a09) (w 0xafc345407786fa 0xaa603e84d2854f 0xaae30480170bf1 0xab62b080170abd)) (q (w 0x6da15fc5290841 0x108201ac0350066 0x1e5c21041b78a62 0x4e609c81a485ab) (w 0xa4a16bc1d9106a 0x1c543eb427184e2 0x87e392821f056a 0x17ea05ec0bd0bfd))) (q (q (w 0xb3c1c74293865a 0x16fc1c585b8859f 0xba61c5856485b7 0x17e217ac38b0bd5) (w 0x2d2181c6210716 0xd3c3f241e583ca 0x10c41348676860f 0x14ac04187a2861b)) (q (w 0xabc1074083860e 0x2c1a7820c841f 0x8d60058234841b 0x16ea067c0cf0bf9) (w 0x8d2157c5bd064e 0x12543f14235801e 0xd5c2ac430785ca 0x50627f81408623)))))) (q (q (q (q (q (w 0xc6e0ec87630951 0x1082196c4710e05 0x110417f41ed83da 0x38c0f581a885ff) (w 0xcc6368842081c7 0xcd602480790151 0x115422982f90da9 0xaf421042f980fa)) (q (w 0xce60458420857b 0x130a1a3c2cd0d09 0x10821a7c4370ffa 0x22c0f241938326) (w 0x7960fb84208117 0x1082070c0e10841 0x6a421040d781ae 0x6b60d684208353))) (q (q (w 0x10820dfc1bf0841 0x7ac21041df83be 0x6be0d7842083d7 0x10820d8c1b10841) (w 0x2042104087810e 0x21604284208103 0x1082046c08d0841 0x63c21040db81b6)) (q (w 0x37606e8420831f 0x3b2073c0e70841 0x7ec21040ed8332 0x7e60fc842083ef) (w 0x10820fdc6bd0841 0x1d2c21043698d92 0xe263698420870b 0x10820f3c1e70841)))) (q (q (q (w 0x1cec210438d8e1e 0xe4e3c18420871f 0x10821d1c4b10841 0xfac21043a58eee) (w 0xebe35d84208753 0x8021dac7db0841 0xbb421042018332 0xef62bc842085db)) (q (w 0x10821a8c3510841 0x63421043c18d5a 0x11e0238420831b 0x2c200fc199003d) (w 0x199c21040b18332 0xee01d84208333 0x1082021c0430841 0x324210406980d2))) (q (q (w 0x5260a484208193 0x1082138c2710841 0x22c21040e381c6 0x17d437d85ee8117) (w 0x47408082788787 0xf5635282ac878b 0x17521edc6a50ac1 0x942ff43eb80f2)) (q (w 0xb8c17f43c38786 0xd2c3f442ff8646 0x122c3ea434b86f2 0x12641c084c086f3) (w 0x94003438188ee 0x9a40cd872e800f 0x6cc23183cd062e 0x10bc1198731098e))))) (q (q (q (q (w 0xb4c1c3402586fa 0x9a619185470ab2 0xd4c39782cf0a8d 0xc8c1d883770e5e) (w 0xa3c2df42cf85c6 0xa3e37d85c707ba 0x15aa134c2cf04d1 0x3143e842ad855a)) (q (w 0x4d60638134859f 0x16ea153c2b5054d 0x85426142b587b6 0xb9c1728234862f) (w 0x5e601e8178846b 0x6ba172c1870cd1 0x11b2070c1e501c2 0x31436741af8652))) (q (q (w 0x1f41d583ad0472 0xa6289802883cb 0xc9c19681c50289 0x53c226414588e2) (w 0xa0c0a2414f82a2 0x8ec15b41458df6 0xbec00a80d305b2 0x71603e82a905ee)) (q (w 0x4da014c5010051 0x7dc25a41378276 0x8ee25282fa83ef 0x19d2141c37d0751) (w 0xdbc15842a986b2 0xd32158c11d084e 0xf4c0e64047808e 0xfc428580ce839b)))) (q (q (q (w 0x33e1fb834d072e 0x17ea15bc3f70699 0x7c42dd42e7819e 0x6060c0834c8653) (w 0xe4a06ec0dd0699 0xf6400e432d8416 0xe1e20c844686df 0xae208cc1190699)) (q (w 0xc2c217843f0e2a 0x1c5411242b987ca 0x5fc0a642258422 0x103412681a6829b) (w 0xbb6176834c834f 0x94a185c0070631 0x2f41e1425386fa 0x836044820c8633))) (q (q (w 0x15a0fbc35d03ed 0xbac0064057831e 0xc5e23c8316801b 0x53a1aec3fb0a65) (w 0xf44061414f82a6 0x54e13182b08187 0xd320bdc17b0699 0xfcc1a640d781ae)) (q (w 0xac61f4834c84c7 0xd321c9c3ed0699 0x5cc1a641838306 0x136026834c82e7) (w 0xd3206dc0db0699 0x3fc1a640f981f2 0x36606c834c81ff 0xd3206fc0df0699))))))) (q (q (q (q (q (q (w 0x4541a640fd81fa 0x44e089834c822b 0xd3208dc11b0699 0x4240834117822e) (w 0x3ae08480ea820f 0x6fa084c3fd0295 0x4d441a414b80d2 0x2ec25c434d83b2)) (q (w 0x14ac35280128177 0x46e0c0811a8027 0x1532153c211054d 0x1f411f81cd0476) (w 0x42c24383b28477 0x99429e410f821e 0x97412380c305ba 0x184427d40c385be))) (q (q (w 0x1440c18744848f 0x3fc1c9811680a3 0xffc0ff42658306 0x6540de43978c5a) (w 0x41411b4195825a 0x36408b410581fa 0x656386819502f6 0x11f41ca803d006e)) (q (w 0x18b40ff839707c6 0xe540ca4037820a 0x6042a3403d88fa 0x1da406f811704ca) (w 0x1342a7403d807a 0x36408a404d8ed2 0x4a06fc181050a 0x172200cc01904ea)))) (q (q (q (w 0x9b401e804d01be 0x11f41ca83c70582 0x18b40ff839707c6 0xf607f8037806e) (w 0x136233808701c1 0x37e0bd81730259 0x112a070c32701d1 0xb3420b818104c6)) (q (w 0x18c018805e820b 0x7c01083188063 0x9a42e0401f8612 0x18e14484fa80bf) (w 0x183208bc1d70529 0x210c1b5417387ae 0x1aac25d8649080e 0x18320cac48b0722))) (q (q (w 0xa8211bc5bd044a 0xb940d0426988ee 0x8440ea807d04db 0x9b6108826c850b) (w 0xd843be824b100d 0xe0c07c87490532 0x10dc3f384990ba2 0x158c0f081770426)) (q (w 0xa142f5826d00e2 0x8440ea8477044a 0x104168854884db 0x1d2410685eb0fba) (w 0x1f9c24c8383062a 0x158c0f081770426 0x24405080a30a82 0x84423b848104da))))) (q (q (q (q (w 0xec10f4177857e 0xa9a106c211031e 0x5de112847702ee 0x7ac12480f900ad) (w 0x79c14b834e80af 0x124c20d8111095e 0x1cbc21b83808223 0x7bc23b811103ce)) (q (w 0x44009411184d2 0xd24005c00b001e 0xfbc396400f86b2 0x118c06f83ab0d9a) (w 0x105432e87bd039e 0x114c016401184c6 0x79e0f885b8839f 0x1de20f1c07d03c5))) (q (q (w 0xbec16c8363026e 0x1c2c1c8854d039a 0x1f40f185bf0d4e 0x4de1eb85b50942) (w 0x2a417b81cf0149 0x7ea052c3d70096 0x7120e7c12506d2 0x15641ad82a5014a)) (q (w 0x1f40a381d90476 0x2962e185b50676 0x3ec13c815f0185 0xf5c12e813d0f62) (w 0x110c0ad40c38722 0x1ce207dc42f0ee2 0x39621180e5049e 0x157c2b3823b0ac9)))) (q (q (q (w 0x131424c800a827b 0x56e23b837d0fde 0x10d42248387100d 0xb2c00541c58596) (w 0xe4c0c087710532 0x111a0f1c42f0466 0x1ba20f5c2cd083e 0x4c051817982f2)) (q (w 0x107c225880701ca 0x34232846700ee 0xb3423c837d0e12 0x6d410887ef0016) (w 0x111c20b880681cb 0x92436384370532 0x11e410681df00ae 0x8361e5800a83bf))) (q (q (w 0x83210fc6a50ad9 0x836191871704f6 0x115c16e83eb0e8d 0x106414e423b8c76) (w 0x35c0fd40d981b2 0x3f40518148849f 0x7e60fc824e8293 0x209205fc0bf0acd)) (q (w 0x3c25a424f845e 0x1a0a134c1ef083a 0x10dc005812d03a2 0xd7c0f782a904d2) (w 0x55c07a41d18576 0xa0c007813684d3 0x16e4240806703de 0x9ee06b81ce84db)))))) (q (q (q (q (q (w 0x29605287e90a8d 0x17041be807704f6 0x19c2e0826d0b92 0x9b624085bd0b72) (w 0x41409e427b82ee 0x87c108815b085a 0xdf413381250302 0x416136827b1012)) (q (w 0xdf408281b704d9 0x5cc00e410584f6 0xf542f58105056a 0x3a082c10504da) (w 0x574089412583de 0x9ac0b541138366 0xe601c83c70792 0x3ec0f982cd0015))) (q (q (w 0x8cc1be873108c6 0x94c0bd81ea81f7 0xf1c23184c1062e 0xe4c217847501fe) (w 0x4f608285bd002e 0x4f609e82250209 0x78c2dc416b8bd6 0x41609e810502d6)) (q (w 0x41209ec3b10015 0x5dc2fd416b87c6 0x89430683d9003a 0x3920b9c1050b7a) (w 0x12042e480e582fe 0xdf43ad417b820a 0x5dc2de417f88ee 0x6ce10885c882ef)))) (q (q (q (w 0x53620c80530299 0x7be00e81770569 0x4ee255813b094d 0x5fc263842f02f5) (w 0x4420bdc37d0e22 0x4940e8864d05b6 0x6cc0bd41119012 0x1702088c1050222)) (q (w 0x131c21780a5814a 0x41424080e506fa 0x131c217817f0222 0x7d40bc412586fa) (w 0x134006803f0026 0x10bc0bf87ef06b6 0x11940ad82cd098e 0x11dc1be84c508ce))) (q (q (w 0x7415a81250ab2 0xdf409281b703de 0x360f7801d056a 0x444108837d0149) (w 0xf9410882da807f 0xfe082803f01f6 0xfc20180c5039d 0xad40f78077020a)) (q (w 0x34108800d003a 0xfc092400d82d6 0x1360db8546807f 0x7142ac835b0fd1) (w 0x12040268077036e 0xfc1be800d02da 0x5cc00b82b5020a 0xfe1be81c0801b))))) (q (q (q (q (w 0x41401287a900d9 0xdf4217845f08ee 0x3ec1f2803f0d4e 0x340b98017056a) (w 0x1da012c5eb001b 0xd9c0cd404d81ca 0x97410c815f0476 0x77c02685e90656)) (q (w 0x1fbc0058287059a 0x17bc1ec8211036a 0x16e42e685f10902 0x1360068025020a) (w 0x7ac26681030d5d 0x2c1b3846308ce 0x8443f7877b1006 0x1c54119803f0bd2))) (q (q (w 0x16e4012804d085e 0x224128400d801a 0x341068176804b 0x136220877c807f) (w 0xa7a03bc1810441 0x31c0ee40898386 0x1aac121865e814b 0x68405281a281cb)) (q (w 0xf9420a81e4814b 0x3a400540fb872a 0x158a082c34702ea 0xdec17f41118d4a) (w 0x90411e412586ee 0x171c352856a82b7 0x514241800a82d7 0x432070c32701c2)))) (q (q (q (w 0x3140a6417389aa 0x115c0c286d50416 0x1f40a382f703aa 0xd540928104828f) (w 0x53c08641058646 0xadc0b540f181e2 0x18641c585ee824b 0x53e17a860a829b)) (q (w 0x19bc18786a505d1 0xc740a7417587e2 0x5ac0ba82ef07ea 0xd540704175824a) (w 0x1c4188832481c3 0x11ac02c812a82ef 0x20c3aa831f030e 0x5dc2ac835701d2))) (q (q (w 0x16fc16d82e301c2 0x16f40a2807f02c6 0x1bec1848175055e 0x166092816b08e2) (w 0xfd4060866f029d 0x16602c812502d6 0xe5407f82b1078d 0x20e219842c80ff)) (q (w 0x82a070c6a50b8d 0xf94041844b0832 0x12c12f82728107 0x1bc00940e987c2) (w 0x1b84018805c80df 0x2c4100813f00a6 0x1641734031816a 0x142c088405982d6)))))))))) (q (q (q (q (q (q (w 0x1760b5865902d6 0x5ac37d83f50299 0x2419040b1824a 0x16602e80590162) (w 0x5c202ec157077d 0x11413c402f805e 0xbc08540b184c2 0x13dc0ce850f09ae)) (q (w 0x1fcc1f182a30956 0x2f4313402f80b2 0x24412b87c8816b 0x1c411c80a900da) (w 0x12c191857f0d96 0x4f42b340bd88f6 0x72c329835706a6 0x17da088c32305c6))) (q (q (w 0x3e40dc412583ce 0x4f619486068257 0x3de27480f709a1 0x50428c883f04ed) (w 0x5062ec87fe827f 0x68204ac09502e1 0x29c04a41458ce6 0x90406586ce812b)) (q (w 0x32e05b842a814f 0xbe414d414d8152 0x49435385bf05f6 0x18a401f85fe82eb) (w 0x584234806a82ef 0x60408d81150032 0x16f400cc0ff0726 0x189a035c5fb0c1a)))) (q (q (q (w 0x6402f411b817e 0x7540ba41798236 0x494353807d1072 0x64007801102eb) (w 0x17241c980ff061a 0x1ac08d801902f2 0x2fc306400f827a 0x145205fc05903fe)) (q (w 0xcdc0cb81610946 0xbf41838395082a 0xc3423d83cf051e 0xf3c07f8019006e) (w 0xde00780bf00b2 0x10c409682350d39 0x11f403f843d03fa 0x105406c85150496))) (q (q (w 0xdc30385fd072a 0x2fc02c83dd079e 0x3ec3054037801e 0xf7401b85eb0c2a) (w 0xde00780bf00b2 0x12bc225849701bd 0xf9c08287b304aa 0xf3c19486cb06aa)) (q (w 0x1fe02c83cf007a 0xbf2008c1690021 0x16419480110032 0x2fc01b807f007a) (w 0x3e00783cf00b2 0x4631c803f0c0d 0x7c01bc21f0b91 0x1832007c059001e))))) (q (q (q (q (w 0x95c39a403d8236 0x8e4085806d01de 0x105419b8515018a 0x53a03fc04b07c6) (w 0x164007807f009e 0x13e02c8293007a 0x2f403f81f102e9 0x13c09e805907c6)) (q (w 0x185401ec00f007a 0x2fe1068606809f 0x141c04486d90149 0x1fcc04b80b70172) (w 0x17dc1cf807d014e 0xf402780bf00b2 0x2f4181403d801e 0xca402c803f00fe))) (q (q (w 0xf40bb8011009e 0x9ba01ec00f00b2 0x26438d804f866a 0x16418484b70fe6) (w 0x16401e800f003e 0x1acc07784cc80ff 0x187c1b3846308ce 0x6cc113877b06e2)) (q (w 0x1fc31c842f0b92 0xf4184801f016a 0x20d2007c059001e 0x43200fc1d9081e) (w 0xf6245815102aa 0x1df412881f500dd 0xf9419d8161009a 0x182c0178127072a)))) (q (q (q (w 0x1362f580710916 0x1be066839b021d 0x1e40398563009a 0x18342fd814d00fa) (w 0x12c1a6809f007a 0x164007806b07c6 0x1a9400c8566809b 0xe41ca80ec80d7)) (q (w 0x1d14132806100a6 0x151c169818300a2 0x1b94186847f0082 0x32c3ee40398726) (w 0x17c2dc85590072 0x3c15a806b0b82 0x5bc4234039809a 0x144427e80f702e2))) (q (q (w 0xf8c27c84ef09e6 0x17e02580590fe6 0x75c0c482070391 0x78405980ab00be) (w 0xcec1ca83e5087a 0xd34245802f0bda 0x1cc03c8071007a 0x53403e85ef0b72)) (q (w 0x1bc02c804b07c6 0x53403881110dba 0xf8c026800f056a 0x27c01c804b00b2) (w 0x2641b9804e805f 0xa8a01cc7c1045a 0xba01ec48f0682 0xfc2dd402f8072)))))) (w 0x6430440398b96 0x16401c8393011e 0x33 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(3,8322211925),(4,6912925781),(5,14631420108),(6,17114497145),(7,8322334773),(8,1134976383652405334),(9,9798992004),(11,123703179010133),(12,1040400788926930984),(13,1884262),(14,66527433515093),(15,572025878931218477),(16,139102516093015),(18,8449599695888791609477),(19,68725852823612),(20,17614380567315887108058750832987373634),(22,468430992672219143),(23,8523661365),(24,41875144512382976470648409374204198965),(26,12751806599),(27,2064508),(28,105561572974678),(29,140200685658164),(30,309517049676357134919712333877),(31,17114521721),(33,15504023604),(35,125906698272808),(40,8301741978034516303912),(43,1107991623889223720),(44,983093),(46,4095645615356193062959),(49,3911115112128344268866),(51,1117016417009041600),(52,125907034955828),(54,66525151658025),(59,17114341416),(64,86321663205428),(65,8523427200730643431581),(66,117107988783156),(67,86321663090740),(69,8117526754820881481780),(70,117107988668468),(74,2109618213084866745056321056448516),(75,218257487486980),(78,218259367059460),(79,876630),(83,382835108136255493),(86,66527634972742),(87,8456593494),(88,57181517512711),(93,69827176546367),(96,140204444491991),(97,38085775548871432930517058),(100,1031441424602669108),(103,136904298905686),(104,722988418740655753939327975428),(105,10773348923201055662084),(106,722988418703555085364703068164),(107,95118829191208),(109,90718635196456),(110,125905154768936),(112,16644284536),(113,1031430429486719028),(114,21103644623547587729727411729937678380),(115,125905155432500),(116,2069055869757162341594918371344388),(117,1026915284114505769),(120,4685941425711475925000),(122,32038674249289998237229062),(124,11745419304),(126,11208286248),(127,15503515688),(128,69827377619015),(131,1035923583015108649),(132,2555858464184223903071265800699922),(137,7047507506656709771304),(138,1044931881714614312),(139,68723436593172),(140,1044926384022028328),(142,69827377635407),(143,66526292647977),(144,1148544913472225320),(145,4575269945379467411500),(146,14228095060),(148,1026879545892315177),(149,1107989973884592168),(150,12483674284),(152,29140346839060),(154,4021858611570007154696),(155,76472675522775383324401717),(156,490925348289355796),(157,68727664771117),(158,14362312790),(159,1182081069603937716504928049825258682091372548),(160,57180443664405),(161,486445391383175204),(162,563009331076177940),(163,69218124323294834403745845),(164,118206560108584),(165,1108011415367761972),(166,69827377135624),(169,572025879065714767),(172,69827377741871),(173,57180309553157),(174,12819341489),(175,468430991934496847),(177,15436906723),(178,3557064723),(181,2031736),(184,97926828761958441661038596),(185,262474722539840100962331312136),(187,1035897191648772182),(190,140202833838287),(192,12953460776),(193,11879456808),(197,572025879132741702),(198,1139548705977974836),(199,1466420),(200,4686036001857030864941),(201,12013690932),(202,172884213733463819398723349341585698930732),(204,117110606028852),(211,4612235524109293625421),(212,103366039732276),(213,37782842991582288160604226),(214,97867541938228),(215,140204444491989),(216,103365100077108),(219,140202632290356),(223,135252682129460),(225,69825297096763),(227,1107991623152009366),(230,59380540940373),(233,56630687858729),(237,6308945990),(241,1148544913673560104),(244,139102986289309),(245,1071980420131061933),(246,106115556941876),(248,2072769),(250,118210721669252),(251,1139540463197593652),(252,139099831173160),(253,12617809972),(257,9408969986661927780404),(261,12953575596),(262,15101255893),(263,4095636590562067726380),(265,1148555360443310255),(266,17114325164),(268,66525822763049),(269,16980090932),(271,16913014908),(276,468430990793383983),(280,14160814167),(281,140203236532443),(283,17114595430),(290,563007134804648013),(291,314468810313127514384712171586),(292,106115557081140),(294,68727664648261),(295,88859885128351824950394886),(305,15638241320),(308,33551602465282556351012870),(312,1135024766794563636),(314,14429765779),(320,15053020595190753755202),(325,9408956492909435781240),(328,1842008535035191302),(329,139103255052409),(341,9371959417022582866041),(342,1117016417009041564),(346,1753174),(347,2039848),(348,1148544913942167745),(350,1013428127953821748),(351,1581108),(353,218257487446025),(359,90716622331989),(360,923334691171475592),(362,117110941655092),(363,572025875709927444),(367,6912925715),(368,14757823148216879308818),(374,125904013918248),(377,8523595835),(385,9371972926716181389353),(389,68177841807427),(391,14228660308),(397,563017027187785773),(400,1736788),(406,968380034300690484),(408,103366039478324),(409,8523726935),(410,3556950021),(412,117108525670452),(417,119688268305299409180672066),(418,16980353216),(421,1148541614735728785),(424,139102919041076),(430,32946918338680239438708780),(434,139101979771037),(439,544992185599828009),(440,140204511649982),(444,314474552710721136029979852844),(450,140200685781044),(452,97868145918004),(454,9150431820312004722740),(455,1031422181135917108),(462,1044962118283944007),(464,1769950940997263366),(465,139101174136884),(466,139101174267956),(467,55531042111529),(471,959364588843016244),(474,1031422181739896884),(477,495453140528414807),(478,1139536614906896436),(480,4612231009513811648564),(482,572025879132758024),(490,1013427578131193977),(506,2040037),(512,17047232638),(514,2080894),(520,1639370194458083389),(521,1648386740299874350),(560,88859885128367218314510359),(591,8523669591),(611,140203706269886),(613,1751936540138848260),(614,589329282504707858800415850583),(619,1823994134176776196),(620,1842008532686258180),(623,3252517),(626,3350821),(627,118478567708927282362253318),(628,3252519),(630,3350823),(633,1783483730447679532),(635,1819512527466643500),(637,3911115112128344326210),(647,3318085),(653,3318097),(696,745559),(699,2150098844208105591415719610859524),(706,468430988847120391),(708,9224480048822248685746),(711,2150098844208105591415721020260358),(738,68726255476821),(750,12952707139),(802,51682885394454),(811,1035953273654157417),(816,16711950551),(823,16711868629),(835,57179973910569),(841,2150190453584585897409895756611588),(850,1581213),(851,125357211164741),(857,55528894308390),(858,55530035380265),(863,57177826205734),(881,1126035161941188755),(888,4058752127208035762198),(892,136905708282069),(893,2040039),(894,14362534021),(898,468429892288282644),(899,1117010915222388856),(906,140203236270257),(911,127006345150639),(912,56631157776406),(917,56630687973398),(924,1130533264211607716),(926,544991085618315332),(931,262471701406067351385574752260),(934,119687567256963715040862274),(940,69827377872958),(958,990910129817288852),(960,57177826205732),(964,139650930188414),(984,563007134804754509),(992,8523538514),(1012,123709958094993),(1014,5839020054),(1015,140202833731774),(1017,8120721449),(1023,6979870728),(1033,69827377856604),(1036,127006345150630),(1037,47834460635158),(1045,563017029805056045),(1053,454896551270432809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756141,get4 s2756141 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756141 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x15443c482d30105 0x185c2b7820d0606 0xe415a803f0032 0x6602c802f02ee) (w 0x2c12c82870e8d 0x4841b3837f0626 0x8cc0f185c30b6a 0xcd420282370036)) (q (w 0x6401785710132 0x76c143874c809b 0x5f41b3800b013a 0x152c1ab834b0fd2) (w 0x18a430685ef0ace 0x3a2027c5710c46 0xd9c31081db019a 0xd5c16987e90106))) (q (q (w 0xaac2b787890aa2 0x1fcc18485cb0c2e 0x2640548073066a 0x4fa02fc0590096) (w 0x76c322883b04b2 0x2c1b381d5050e 0x8443f784c70446 0xf8c00e87f30e2a)) (q (w 0x2a403983350ae2 0x10bc02c804b0132 0x154018406b8466 0xd5c169817d0016) (w 0x16400685590a8e 0xae4094806a8063 0x17c11b82330062 0xcd40548071009e)))) (q (q (q (w 0xbc00784a10132 0x7402587f30612 0x6402c804d07c6 0x18540f885bc801f) (w 0xbe0f8821e8033 0xc602c8345026d 0x1724018820d0249 0x3c00c82b5005e)) (q (w 0xc60f880388033 0xe443d8820506f1 0x7540b280d3043a 0x13cc2bb84d709be) (w 0x11416b811709ee 0x1641eb814d0092 0x10a41048758809b 0xb22026c04d009f))) (q (q (w 0x984058818b023a 0xf5c27b851b09ae 0xf202ac059009e 0x75c179802706ea) (w 0x940fa877c804f 0x61c305833b0376 0xc6c00f882b0416 0x158c0138055025e)) (q (w 0x1f403c80730bd6 0x174c23f804d00e2 0x122c007809f0bf6 0x13200fc1810032) (w 0x8ac12740258302 0x13cc02284e9004a 0x45c16b804f029a 0x9604f805907ae))))) (q (q (q (q (w 0x9403e820d061d 0x64007801f056a 0x2c1978194803f 0x34c02d83910f62) (w 0x59416880610026 0x60c169805100ca 0x151c26f82c30ab2 0x53427980410092)) (q (w 0x45c16b85bd009e 0x16d42e1805907ae 0xb8c1ab8300804b 0x16e42ac85bd0646) (w 0x16ec012807100fa 0x6600c800f003e 0xad401f84010071 0x83430b401f80b2))) (q (q (w 0x6400f40258bf2 0x135c13081708033 0x8401b401f8a1e 0x5c2013c059024a) (w 0x138c265850f008a 0xac134403789ba 0x115c1dd83bf0e56 0xf5c06981a308aa)) (q (w 0xae02c825d015a 0x1641eb801d004d 0xeec13483be804f 0x6940d181d908aa) (w 0x40248277002a 0x45c12e80ad07ae 0x4e40a2400180b2 0x401b802b03b2)))) (q (q (q (w 0x7412e81170186 0x9c02c82df07ae 0x1740844001893e 0x1bc422982dd0566) (w 0x9741eb87210e56 0x139a00ac05905be 0x5404d80950742 0x97424f800100f2)) (q (w 0x602c83d7003a 0x3d429e82d70825 0x118408b815709da 0x1fb40a083bb077e) (w 0x9fc001822f0616 0x6412e80ad0002 0x602c800f07ae 0xe06381310f01))) (q (q (w 0x6609180b90385 0x163c0d084550059 0xc04f80f10032 0xf5c3f9804b0152) (w 0x66025814d00b2 0xd0a013c03100b1 0x4340a3822904b6 0x25c349855109e6)) (q (w 0x17e4053856f0126 0x45c30b820d0606 0xe401f80270022 0x12c05487f3056a) (w 0x6405783d70006 0xe000800f00b2 0x1162008c69302e5 0xee41db84b905c2)))))) (q (q (q (q (q (w 0x1427e816f021a 0x62403e82610742 0x3c404f80110922 0x1fcc025807900e6) (w 0x7a002c05907ae 0xf5c34984f70d66 0x1f402580590fe6 0x1b2008c07300f2)) (q (w 0xdb41ba821900c6 0x27c00882f3000a 0xf5c02580f10fe6 0x2ec25d400580b2) (w 0x144422881710772 0x50c0998291033e 0x4d43c085850216 0x1e403e8005018e))) (q (q (w 0x1641eb804b0fe6 0xad401f8024800b 0xc02c800500fa 0x91a001c001001e) (w 0x57c3f981d30512 0x97405683d70432 0x26400a400580b2 0xc02c87f3000a)) (q (w 0x71a000c00f0002 0xe23f80a1032e 0x492002c1f10ab1 0xa4c09e80170042) (w 0x15bc01f8560801f 0x5600685f88023 0x1cf200cc3d50b75 0xb5200fc101023a)))) (q (q (q (w 0x2140d640258002 0x1a1a013c0010326 0x4ec1ae828d049a 0xae1f1848b1026) (w 0x45408c815d0069 0x9c009826301fa 0x374023818f0192 0xaf42de402d8002)) (q (w 0xc600082d50b76 0xc06480a30025 0x15842ac80e3065a 0xc60188001031e) (w 0xd5c11c82310609 0xce42e085bd03a6 0xd6000804305aa 0xd400082bf0ab1))) (q (q (w 0xafa016c02d0062 0x104425540318002 0x40d44035894e 0xf600081ac806f) (w 0x6c2020c001037d 0x404240458002 0x136000808c8093 0x39a027c001031d)) (q (w 0x40fd40518002 0x166000824880ab 0xe2202dc0010709 0x41c6405d8002) (w 0x186000838e80bf 0xe8a031c0010405 0x41d240658002 0x1b600081b680d7))))) (q (q (q (q (w 0xcc2037c001075d 0x41da40738002 0x1f600083bc80f3 0xf0203fc00106a1) (w 0x40c640838002 0x22600080d4810b 0xaf2046c0010435 0x40cc408f8002)) (q (w 0xee000803a8127 0x342034c00100d1 0x402140958002 0x25e00082708087) (w 0x22a040c0010101 0x4071408b8002 0x26e00081ec8133 0x372043c001010d))) (q (q (w 0x40a5409d8002 0x29e00081f6814b 0x35a055c00101b5 0x402340ad8002) (w 0x2be00082ec808f 0x522058c00103f1 0x402b40b38002 0x15e04380128003)) (q (w 0xae13e833f0055 0x139426c80f30111 0xa0419e8034810f 0x1d404340358a6a) (w 0x542fa407580f6 0x18140068608802b 0xe601c85c680f7 0x13c03c80810025)))) (q (q (q (w 0x3e408a4087815e 0x156202cc18100b2 0x11fc0598001010e 0x1642de4087808e) (w 0x226023809d04c6 0x98c15b805900cd 0x21c023809d005a 0xdbc31b40478112)) (q (w 0x5402380430c52 0x1e42af4059805a 0x11fc02080a30026 0x17a403480990006) (w 0x21e027802d0b72 0x182044c47f0bf5 0x28c054801300e2 0xc052804b0122))) (q (q (w 0x276023804f0132 0x22604485bd0bf6 0x53203ec07d0009 0xf14015803500ea) (w 0x11c1ec83990096 0x170403e85c90916 0x11fc021809d0b6a 0x6604f802d0032)) (q (w 0x10438380790ad5 0x171c302806908fe 0x13c04380890032 0x47c01685ea8033) (w 0xae00c8613008e 0xac03386a50559 0x6601680190612 0x84c14584170e71))))))) (q (q (q (q (q (q (w 0x11c021810700da 0x8c02880690372 0x294051801300c2 0x13c04c800308fe) (w 0x4c03c80110c6e 0x26400180a50146 0x13c03d803908fe 0x15aa008c02d0032)) (q (w 0x29401d805f0136 0x16400684790b8e 0xfd401680190022 0x12402680128023) (w 0x134055803c8033 0x13405580448047 0xc009402b8026 0xe05980ad0156))) (q (q (w 0x158a015c0930055 0x16f42f58025804a 0x158c0408056805b 0x2cc0008003008a) (w 0x6aa001c5bd08fe 0x12c04183a7078a 0x183c2e9861507be 0x1c1201ac0110c16)) (q (w 0x1ac03280c500e2 0xc30583df006a 0x17ec00885bd005a 0xb3c02a40038c26) (w 0x1bec306860b0136 0xc2de866f0bd6 0xe2fd85630022 0x862e380210b91)))) (q (q (q (w 0x16f201ac05d01d5 0xe743ac4025804a 0x6f410280911036 0x195c07f847d1032) (w 0x1c00e83cf07c6 0x13c00180250bd6 0x2430640078022 0xc00386130df6)) (q (w 0x16fa001c0250bd6 0x1622003c0110062 0x28413a808501fe 0x2c4039801305d6) (w 0x44027847f0166 0x16e40478558803b 0x72012c0310006 0x7601785c9011a))) (q (q (w 0xb142e081670e3d 0x2c0e6837b0872 0x1fc1b281e90816 0x140468345014e) (w 0x1ad41638257009e 0x742e486a7074e 0xbc0088003000e 0xe4404a4005804a)) (q (w 0x137c0d5815b0052 0x1714041801f0686 0x91404f86a7003b 0x16d40128007000a) (w 0x7c27d40298022 0x1a9c00fc5c5074e 0x91404f85b50052 0x440128007000a))))) (q (q (q (q (w 0x27c11f801c8053 0x17740038005048a 0x7a00ec0250052 0xa42ee801d047e) (w 0x1c0128005048a 0xad400383dd013e 0x142b580e1000b 0x181200ec0030cc2)) (q (w 0xc00e8005019e 0x3c04b8020800b 0x3e00b8309024a 0xdcc2b882f301c9) (w 0x8b43e04017800a 0x7e1fe8332803b 0x69c0a98191002d 0x7c00e848b0722))) (q (q (w 0x83a00bc005000e 0xccc0ed82f302b2 0x64200ec00506e6 0x5c3e0801d08a6) (w 0x1c1ee8007000a 0x5ac0028003001e 0x4401a803c801f 0x7615b800e802f)) (q (w 0x1c11f81d30009 0x11cc37c83210036 0xc00786fb003a 0x6000802a8007) (w 0x1600980630dc5 0x11e402782170255 0x11e400c8004800f 0x2b40898054800b)))) (q (q (q (w 0x6f40dc8033042a 0x8c037800501fa 0x160038479009e 0xdc00980330225) (w 0x1012003c04f004e 0x2b4003400f8006 0x3fc40c81bd042a 0x1e027802308f2)) (q (w 0x58c002803b0001 0x3c00a8479000e 0x171a000c0030022 0x4178800d00ee) (w 0x1afa000c2b7001e 0x40c09681eb02da 0x126c1b384cd01de 0xdc4263800b08c6))) (q (q (w 0x1fbc027842f0466 0x30c2e040058002 0x4400185bf0042 0xd5c029808a800f) (w 0x85410b85590a8e 0xad40188007000a 0x12c01f83e30ffe 0x5a002c001035e)) (q (w 0x1b400c837d0dfa 0x142e3805b0076 0xc84000804f035e 0xbc4000c02d001e) (w 0x1e00185ca800b 0x14003800d0b8d 0xc3308616800b 0x3042de4003800a)))))) (q (w 0x16ea001c0050006 0x1bec00185c10012 0x188001000a 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h36 h44 h58 h59 h64 h76 h81 h91 h92 h100 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u14 := (R u16 (R u15 (R u12 Z778 12) 15) 16)
  have u8 := (R u16 (R u15 (R u12 Z782 12) 15) 16)
  have u32 := (R u16 (R u15 (R u12 Z783 12) 15) 16)
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2756141 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1548,(R u37 (R u21 Z2720 21) 37),Z4127⟩,⟨Z491,(R u37 (R Z1888 u5 5) 37),Z3052,Z491⟩,⟨Z972,(R Z2166 u122 122),Z3559,Z972⟩,⟨(R u120 Z1226 120),Z2420,Z4003,(R u120 Z1226 120)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1655 u80 80) u92 92) u128 128),Z2797,Z4147⟩,⟨(R u91 Z554 91),(R u101 Z1941 101),Z3158,(R u91 Z554 91)⟩,⟨(R u21 Z1057 21),Z2222,Z3689,(R u21 Z1057 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2562 u58 58) u178 178),Z4036,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z141,(R u36 Z1727 36),(R u120 Z2901 120),Z141⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1996 101),(R Z3258 u128 128),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1106 85),(R (R Z2351 u14 14) u48 48),Z3866,(R u85 Z1106 85)⟩,⟨(R u91 Z1393 91),(R (R Z2619 u59 59) u179 179),(R Z4072 u32 32),(R u91 Z1393 91)⟩⟩,⟨⟨(R Z404 u80 80),(R u36 Z1775 36),(R u121 Z2938 121),(R Z404 u80 80)⟩,⟨Z926,Z2086,Z3493,Z926⟩,⟨(R u85 Z1166 85),Z2373,(R Z3951 u14 14),(R u85 Z1166 85)⟩,⟨Z1529,(R u36 Z2663 36),Z4098,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u15 Z1573 15),(R u101 (R u85 Z2746 85) 101),Z4132⟩,⟨Z503,(R u37 Z1906 37),Z3105,Z503⟩,⟨Z989,Z2170,Z3602,Z989⟩,⟨(R u57 Z1242 57),(R (R Z2484 u80 80) u128 128),Z4015,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 (R u1 Z1666 1) 37),Z2824,Z4153⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 Z1960 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1064 85),Z2261,Z3746,(R u85 Z1064 85)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z2567 u58 58) u178 178),Z4042,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1737,(R (R u120 Z2910 120) u128 128),(R u36 (R u12 Z156 12) 36)⟩,⟨Z896,(R (R (R Z2035 u8 8) u48 48) u56 56),(R Z3262 u128 128),Z896⟩,⟨(R u85 Z1111 85),Z2358,(R (R Z3909 u8 8) u48 48),(R u85 Z1111 85)⟩,⟨(R Z1470 u157 157),Z2644,(R Z4077 u32 32),(R Z1470 u157 157)⟩⟩,⟨⟨(R u65 Z434 65),Z1808,(R u121 Z2943 121),(R u65 Z434 65)⟩,⟨(R Z930 u81 81),(R u121 Z2102 121),Z3501,(R Z930 u81 81)⟩,⟨(R u85 Z1170 85),Z2394,(R Z3955 u14 14),(R u85 Z1170 85)⟩,⟨Z1536,Z2677,Z4114,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1586 91),(R Z2776 u56 56),(R Z4136 u48 48)⟩,⟨Z512,(R u37 Z1911 37),(R u57 Z3118 57),Z512⟩,⟨Z1028,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3641,Z1028⟩,⟨(R u121 Z1268 121),(R u57 Z2490 57),Z4023,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z115 65),(R u101 (R u65 Z1692 65) 101),(R u120 Z2838 120),Z4160⟩,⟨(R Z719 u80 80),(R u37 Z1971 37),(R (R Z3206 u122 122) u128 128),(R Z719 u80 80)⟩,⟨(R u21 Z1077 21),(R u37 Z2278 37),Z3810,(R u21 Z1077 21)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2592 u122 122),Z4048,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z284,Z1758,(R u57 Z2925 57),Z284⟩,⟨Z904,(R u120 Z2053 120),Z3321,Z904⟩,⟨(R u21 Z1131 21),Z2365,(R Z3917 u8 8),(R u21 Z1131 21)⟩,⟨(R u85 Z1487 85),Z2649,Z4084,(R u85 Z1487 85)⟩⟩,⟨⟨Z459,(R u36 Z1821 36),(R u121 Z3028 121),Z459⟩,⟨Z943,Z2117,Z3519,Z943⟩,⟨Z1213,(R u15 Z2400 15),Z3981,Z1213⟩,⟨Z1540,(R u120 Z2684 120),Z4118,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1603 u79 79),(R u120 Z2792 120),Z4141⟩,⟨(R u15 (R u12 Z519 12) 15),(R u101 Z1934 101),(R u121 Z3143 121),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1039 u92 92),Z2214,Z3665,(R Z1039 u92 92)⟩,⟨Z1288,Z2541,Z4028,Z1288⟩⟩,⟨⟨(R u65 Z126 65),Z1712,(R u120 Z2842 120),Z4167⟩,⟨(R u16 (R u15 Z731 15) 16),(R u101 Z1985 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u16 (R u15 Z731 15) 16)⟩,⟨(R u21 Z1083 21),Z2325,Z3821,(R u21 Z1083 21)⟩,⟨(R (R u91 Z1389 91) u92 92),Z2613,(R Z4068 u32 32),(R (R u91 Z1389 91) u92 92)⟩⟩,⟨⟨(R Z296 u69 69),(R u36 Z1770 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z296 u69 69)⟩,⟨Z922,(R u57 Z2070 57),Z3327,Z922⟩,⟨(R u21 Z1144 21),Z2369,(R (R Z3946 u14 14) u32 32),(R u21 Z1144 21)⟩,⟨Z1518,Z2656,Z4088,Z1518⟩⟩,⟨⟨(R u12 Z473 12),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 (R u91 Z3038 91) 121),(R u12 Z473 12)⟩,⟨(R u91 Z967 91),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3525,(R u91 Z967 91)⟩,⟨Z1219,Z2411,Z3995,Z1219⟩,⟨Z1544,(R Z2697 u100 100),Z4123,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1550,(R u101 (R u85 Z2736 85) 101),Z4128⟩,⟨Z492,(R u101 Z1895 101),(R (R Z3099 u122 122) u128 128),Z492⟩,⟨(R u91 Z980 91),(R Z2167 u122 122),Z3560,(R u91 Z980 91)⟩,⟨(R u120 Z1227 120),Z2425,Z4006,(R u120 Z1227 120)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1656 u80 80) u128 128),Z2798,Z4148⟩,⟨(R u91 Z558 91),Z1957,Z3166,(R u91 Z558 91)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2250,Z3694,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),Z4039,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z149 12),(R u36 Z1728 36),(R (R u120 Z2906 120) u128 128),(R u12 Z149 12)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2000 101),(R Z3259 u128 128),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1107 85),(R (R Z2353 u14 14) u48 48),Z3868,(R u85 Z1107 85)⟩,⟨(R u21 Z1449 21),Z2639,(R Z4073 u32 32),(R u21 Z1449 21)⟩⟩,⟨⟨(R Z405 u80 80),Z1782,(R u121 Z2939 121),(R Z405 u80 80)⟩,⟨Z927,(R u121 Z2093 121),Z3495,Z927⟩,⟨(R u85 Z1167 85),Z2374,(R (R Z3952 u14 14) u48 48),(R u85 Z1167 85)⟩,⟨Z1530,(R u36 Z2667 36),Z4099,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1580 91),Z2753,(R Z4133 u48 48)⟩,⟨Z504,(R u37 Z1907 37),(R u57 Z3106 57),Z504⟩,⟨(R (R Z1013 u28 28) u148 148),Z2188,Z3613,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),(R (R Z2485 u80 80) u128 128),Z4017,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1672 1) 37),(R Z2829 u56 56),Z4156⟩,⟨Z618,(R u37 Z1961 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z618⟩,⟨(R u85 Z1066 85),(R (R Z2273 u76 76) u100 100),Z3756,(R u85 Z1066 85)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z2588 u122 122),Z4043,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1755,(R (R u120 Z2911 120) u128 128),(R u36 (R u12 Z161 12) 36)⟩,⟨Z897,(R u120 Z2045 120),Z3317,Z897⟩,⟨(R u85 Z1112 85),Z2359,(R Z3911 u8 8),(R u85 Z1112 85)⟩,⟨(R u85 Z1475 85),Z2645,(R Z4078 u32 32),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z441 65),Z1811,(R (R u121 Z2945 121) u122 122),(R u65 Z441 65)⟩,⟨(R Z932 u81 81),(R u121 Z2106 121),Z3505,(R Z932 u81 81)⟩,⟨(R u85 Z1171 85),(R u15 Z2395 15),(R Z3958 u14 14),(R u85 Z1171 85)⟩,⟨Z1537,(R u120 Z2678 120),(R Z4115 u48 48),Z1537⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1588,(R Z2777 u56 56),(R Z4138 u48 48)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u37 Z1913 37),(R u121 Z3132 121),(R u15 (R u12 Z513 12) 15)⟩,⟨(R Z1036 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3644,(R Z1036 u92 92)⟩,⟨(R u121 Z1271 121),Z2511,(R Z4025 u48 48),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 (R u65 Z1698 65) 101),(R u120 Z2839 120),Z4161⟩,⟨(R Z720 u80 80),(R u37 Z1972 37),(R (R Z3207 u122 122) u128 128),(R Z720 u80 80)⟩,⟨(R u21 Z1078 21),(R u37 Z2287 37),Z3816,(R u21 Z1078 21)⟩,⟨(R u91 Z1384 91),(R Z2593 u122 122),Z4049,(R u91 Z1384 91)⟩⟩,⟨⟨Z287,(R Z1760 u100 100),(R u57 Z2926 57),Z287⟩,⟨Z906,(R u120 Z2057 120),Z3322,Z906⟩,⟨(R u21 Z1133 21),Z2366,(R Z3941 u14 14),(R u21 Z1133 21)⟩,⟨(R u85 Z1488 85),(R u36 Z2650 36),(R Z4085 u48 48),(R u85 Z1488 85)⟩⟩,⟨⟨(R u12 Z462 12),(R u36 Z1822 36),(R u121 (R u91 Z3029 91) 121),(R u12 Z462 12)⟩,⟨Z946,Z2135,Z3521,Z946⟩,⟨(R u120 Z1215 120),(R u15 Z2401 15),Z3983,(R u120 Z1215 120)⟩,⟨Z1541,(R u120 Z2686 120),Z4119,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1634,(R u120 Z2793 120),Z4142⟩,⟨(R u12 Z521 12),(R u101 Z1936 101),(R u121 Z3144 121),(R u12 Z521 12)⟩,⟨(R Z1040 u92 92),Z2217,Z3666,(R Z1040 u92 92)⟩,⟨Z1294,Z2548,Z4032,Z1294⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1723 36),Z2849,(R u65 Z128 65)⟩,⟨(R u16 (R u15 Z734 15) 16),(R u101 Z1986 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u16 (R u15 Z734 15) 16)⟩,⟨(R u21 Z1085 21),Z2329,Z3823,(R u21 Z1085 21)⟩,⟨(R (R u91 Z1390 91) u92 92),(R (R Z2615 u59 59) u179 179),(R Z4069 u32 32),(R (R u91 Z1390 91) u92 92)⟩⟩,⟨⟨Z333,(R u36 Z1771 36),(R u121 Z2935 121),Z333⟩,⟨Z923,(R u57 Z2074 57),Z3328,Z923⟩,⟨(R u85 Z1156 85),Z2370,(R Z3947 u14 14),(R u85 Z1156 85)⟩,⟨(R (R Z1521 u14 14) u32 32),(R u36 Z2657 36),Z4090,(R (R Z1521 u14 14) u32 32)⟩⟩,⟨⟨(R u12 Z474 12),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z3039 121),(R u12 Z474 12)⟩,⟨Z969,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3545,Z969⟩,⟨(R u120 Z1221 120),Z2413,Z3997,(R u120 Z1221 120)⟩,⟨Z1545,(R u37 (R u21 Z2710 21) 37),(R Z4124 u48 48),Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1553,(R u101 (R u85 Z2742 85) 101),Z4130⟩,⟨Z495,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3100 u92 92) u122 122) u128 128),Z495⟩,⟨(R u91 Z982 91),(R Z2168 u122 122),Z3598,(R u91 Z982 91)⟩,⟨(R u120 Z1228 120),(R Z2482 u128 128),Z4011,(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1657 u80 80) u92 92) u128 128),Z2806,Z4151⟩,⟨(R (R Z560 u76 76) u79 79),Z1958,Z3178,(R (R Z560 u76 76) u79 79)⟩,⟨(R u85 Z1060 85),Z2252,Z3703,(R u85 Z1060 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z4040,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1729,(R (R u120 Z2907 120) u128 128),(R u36 (R u12 Z150 12) 36)⟩,⟨Z883,Z2009,(R Z3260 u128 128),Z883⟩,⟨(R u85 Z1108 85),(R Z2354 u14 14),(R Z3900 u8 8),(R u85 Z1108 85)⟩,⟨(R u21 Z1452 21),Z2641,(R Z4074 u32 32),(R u21 Z1452 21)⟩⟩,⟨⟨Z406,Z1785,(R u121 Z2940 121),Z406⟩,⟨Z928,(R u121 Z2096 121),Z3496,Z928⟩,⟨(R u85 Z1168 85),Z2375,(R Z3953 u14 14),(R u85 Z1168 85)⟩,⟨Z1532,(R u120 Z2674 120),Z4100,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1583,Z2770,(R Z4134 u48 48)⟩,⟨Z505,(R u37 Z1908 37),(R u57 Z3111 57),Z505⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3632,(R (R Z1014 u28 28) u148 148)⟩,⟨(R Z1256 u27 27),(R (R Z2486 u80 80) u128 128),(R Z4019 u32 32),(R Z1256 u27 27)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1677 1) 37),(R Z2830 u56 56),Z4157⟩,⟨Z651,(R u37 Z1969 37),(R (R Z3183 u58 58) u190 190),Z651⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2274 u76 76) u100 100),Z3773,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2589 u122 122),Z4044,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z179,Z1756,(R u57 Z2923 57),Z179⟩,⟨Z898,(R u120 Z2051 120),Z3318,Z898⟩,⟨Z1128,Z2361,(R Z3913 u8 8),Z1128⟩,⟨(R u85 Z1481 85),Z2646,Z4081,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1813 u100 100),(R u121 Z3026 121),(R u65 Z447 65)⟩,⟨(R Z934 u81 81),(R u121 Z2109 121),Z3506,(R Z934 u81 81)⟩,⟨Z1182,(R u15 Z2398 15),(R Z3959 u14 14),Z1182⟩,⟨Z1538,(R u120 Z2680 120),Z4116,Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1592 91),(R u120 Z2790 120),(R Z4139 u48 48)⟩,⟨(R u12 Z516 12),(R u101 Z1932 101),(R u121 Z3137 121),(R u12 Z516 12)⟩,⟨(R Z1037 u92 92),Z2203,Z3661,(R Z1037 u92 92)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u121 Z2516 121),Z4026,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R u65 Z1703 65) 101),(R u120 Z2840 120),Z4165⟩,⟨(R Z723 u80 80),(R u37 Z1974 37),(R (R Z3210 u122 122) u128 128),(R Z723 u80 80)⟩,⟨(R u21 Z1080 21),(R u37 Z2290 37),Z3817,(R u21 Z1080 21)⟩,⟨(R u91 Z1387 91),Z2594,(R Z4065 u32 32),(R u91 Z1387 91)⟩⟩,⟨⟨Z288,(R Z1761 u100 100),(R u57 Z2927 57),Z288⟩,⟨Z908,Z2064,Z3323,Z908⟩,⟨(R u21 Z1140 21),Z2367,(R Z3943 u14 14),(R u21 Z1140 21)⟩,⟨Z1500,Z2651,(R Z4086 u48 48),Z1500⟩⟩,⟨⟨(R u12 Z463 12),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z3036 121),(R u12 Z463 12)⟩,⟨(R Z957 u27 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3522,(R Z957 u27 27)⟩,⟨Z1216,(R u15 Z2402 15),(R Z3987 u32 32),Z1216⟩,⟨Z1542,Z2688,Z4121,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1653 u80 80) u92 92),(R u120 Z2794 120),Z4143⟩,⟨(R u15 Z525 15),(R u101 Z1937 101),(R u121 Z3150 121),(R u15 Z525 15)⟩,⟨(R Z1041 u92 92),Z2219,Z3668,(R Z1041 u92 92)⟩,⟨Z1305,Z2551,Z4033,Z1305⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1724 36),Z2850,(R u65 Z129 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1987 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1103 85),Z2335,Z3825,(R u85 Z1103 85)⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z2616 u59 59) u179 179),(R (R Z4070 u32 32) u48 48),(R (R u91 Z1391 91) u92 92)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u36 Z1773 36),(R u121 Z2936 121),(R (R Z352 u69 69) u79 79)⟩,⟨Z924,(R u57 Z2076 57),Z3488,Z924⟩,⟨(R u85 Z1157 85),Z2371,(R Z3948 u14 14),(R u85 Z1157 85)⟩,⟨(R (R Z1524 u14 14) u32 32),(R u36 Z2661 36),Z4092,(R (R Z1524 u14 14) u32 32)⟩⟩,⟨⟨(R u12 Z475 12),(R u37 Z1875 37),(R u121 (R u91 Z3040 91) 121),(R u12 Z475 12)⟩,⟨(R u91 Z970 91),Z2150,Z3546,(R u91 Z970 91)⟩,⟨Z1222,Z2414,(R Z3999 u48 48),Z1222⟩,⟨Z1546,(R u37 (R u21 Z2716 21) 37),Z4125,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u15 Z1569 15),(R u101 (R u85 Z2745 85) 101),Z4131⟩,⟨Z502,Z1905,(R (R (R Z3101 u92 92) u122 122) u128 128),Z502⟩,⟨(R Z985 u81 81),(R Z2169 u122 122),Z3601,(R Z985 u81 81)⟩,⟨Z1235,(R Z2483 u80 80),Z4013,Z1235⟩⟩,⟨⟨Z88,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2823,Z4152⟩,⟨(R u12 Z567 12),(R u37 Z1959 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u12 Z567 12)⟩,⟨(R u85 Z1062 85),Z2255,Z3742,(R u85 Z1062 85)⟩,⟨Z1331,(R (R Z2566 u58 58) u178 178),(R Z4041 u48 48),Z1331⟩⟩,⟨⟨(R u12 Z155 12),Z1732,(R (R u120 Z2909 120) u128 128),(R u12 Z155 12)⟩,⟨Z894,Z2011,(R Z3261 u128 128),Z894⟩,⟨(R u85 Z1109 85),Z2356,(R (R Z3903 u8 8) u32 32),(R u85 Z1109 85)⟩,⟨(R u21 Z1458 21),Z2642,(R Z4076 u32 32),(R u21 Z1458 21)⟩⟩,⟨⟨(R u1 Z420 1),Z1791,(R u121 Z2941 121),(R u1 Z420 1)⟩,⟨Z929,(R u121 Z2100 121),Z3500,Z929⟩,⟨(R u85 Z1169 85),Z2382,(R Z3954 u14 14),(R u85 Z1169 85)⟩,⟨Z1533,Z2675,Z4102,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1584 91),Z2771,(R Z4135 u48 48)⟩,⟨(R Z506 u76 76),(R u37 Z1910 37),(R u57 Z3112 57),(R Z506 u76 76)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3639,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2487 u80 80) u128 128),Z4021,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1678 1) 37),(R u120 Z2837 120),Z4158⟩,⟨(R Z718 u80 80),(R u37 Z1970 37),(R (R Z3205 u122 122) u128 128),(R Z718 u80 80)⟩,⟨Z1076,Z2276,Z3774,Z1076⟩,⟨(R Z1339 u122 122),(R Z2591 u122 122),Z4047,(R Z1339 u122 122)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1757,(R u57 Z2924 57),(R (R Z189 u76 76) u100 100)⟩,⟨Z899,Z2052,Z3319,Z899⟩,⟨(R u21 Z1130 21),Z2362,(R Z3916 u8 8),(R u21 Z1130 21)⟩,⟨(R u85 Z1482 85),Z2647,Z4082,(R u85 Z1482 85)⟩⟩,⟨⟨Z455,(R Z1814 u100 100),(R u121 Z3027 121),Z455⟩,⟨Z936,Z2112,Z3517,Z936⟩,⟨(R (R (R Z1206 u8 8) u32 32) u56 56),Z2399,(R Z3960 u14 14),(R (R (R Z1206 u8 8) u32 32) u56 56)⟩,⟨Z1539,Z2682,Z4117,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1597 91),(R u120 Z2791 120),(R Z4140 u48 48)⟩,⟨(R u15 (R u12 Z517 12) 15),(R u101 Z1933 101),(R u121 Z3138 121),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1038,Z2205,Z3663,Z1038⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2537 u81 81),Z4027,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 (R u65 Z1704 65) 101),(R u120 Z2841 120),Z4166⟩,⟨(R u16 (R u15 Z730 15) 16),(R Z1983 u167 167),Z3211,(R u16 (R u15 Z730 15) 16)⟩,⟨(R u21 Z1081 21),(R u101 Z2317 101),Z3820,(R u21 Z1081 21)⟩,⟨(R (R u91 Z1388 91) u92 92),Z2610,(R Z4066 u32 32),(R (R u91 Z1388 91) u92 92)⟩⟩,⟨⟨Z293,Z1765,(R u57 Z2928 57),Z293⟩,⟨Z920,(R u57 Z2067 57),Z3325,Z920⟩,⟨(R u21 Z1142 21),Z2368,(R Z3944 u14 14),(R u21 Z1142 21)⟩,⟨Z1507,(R u36 Z2655 36),Z4087,Z1507⟩⟩,⟨⟨Z469,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z3037 121),Z469⟩,⟨(R Z962 u27 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3524,(R Z962 u27 27)⟩,⟨(R u120 Z1217 120),Z2409,Z3990,(R u120 Z1217 120)⟩,⟨Z1543,(R u120 Z2691 120),Z4122,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1654 u92 92) u128 128),(R u120 Z2795 120),Z4146⟩,⟨(R u15 Z530 15),(R u101 Z1938 101),Z3155,(R u15 Z530 15)⟩,⟨(R u21 Z1048 21),Z2220,Z3670,(R u21 Z1048 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2560,(R Z4035 u32 32),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1726 36),(R u120 Z2888 120),(R u65 Z130 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1995 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1104 85),Z2346,Z3854,(R u85 Z1104 85)⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R Z2618 u59 59) u179 179),(R Z4071 u32 32),(R (R u91 Z1392 91) u92 92)⟩⟩,⟨⟨(R Z403 u80 80),(R u36 Z1774 36),(R u121 Z2937 121),(R Z403 u80 80)⟩,⟨Z925,(R u57 Z2080 57),Z3491,Z925⟩,⟨(R u85 Z1159 85),Z2372,(R Z3950 u14 14),(R u85 Z1159 85)⟩,⟨Z1527,Z2662,Z4093,Z1527⟩⟩,⟨⟨Z479,(R u37 Z1878 37),(R u121 (R u91 Z3041 91) 121),Z479⟩,⟨(R u91 Z971 91),(R Z2164 u122 122),Z3553,(R u91 Z971 91)⟩,⟨(R u120 Z1223 120),Z2416,Z4001,(R u120 Z1223 120)⟩,⟨Z1547,(R u37 (R u21 Z2719 21) 37),Z4126,Z1547⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
