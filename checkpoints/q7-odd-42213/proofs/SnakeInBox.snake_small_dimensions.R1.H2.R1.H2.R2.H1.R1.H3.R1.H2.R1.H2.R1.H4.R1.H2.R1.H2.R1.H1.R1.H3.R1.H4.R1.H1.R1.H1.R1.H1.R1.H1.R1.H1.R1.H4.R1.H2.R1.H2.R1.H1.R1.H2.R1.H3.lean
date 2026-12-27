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
private def s1885740 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 53332555767885) (lf 141838207991812) (lf 141838207991812)) (node (lf 4362346525) (lf 135255904026855) (lf 4362346525) (lf 4362346525)) (node (lf 1548349) (lf 2039929) (lf 1548349) (lf 1548349)) (node (lf 6241755205) (lf 3318163) (lf 6241755205) (lf 6241755205))) (node (node (lf 1179785) (lf 139103053717709) (lf 1179785) (lf 1179785)) (node (lf 56627600613383) (lf 15638257833) (lf 56627600613383) (lf 56627600613383)) (node (lf 69823350956079) (lf 68727664902236) (lf 69823350956079) (lf 69823350956079)) (node (lf 14966989007) (lf 98966515908636) (lf 14966989007) (lf 14966989007))) (node (node (lf 3557007381) (lf 123710025195735) (lf 3557007381) (lf 3557007381)) (node (lf 3288719399) (lf 1648378493358686254) (lf 3288719399) (lf 3288719399)) (node (lf 6778560517) (lf 1148555359906676926) (lf 6778560517) (lf 6778560517)) (node (lf 5704933395) (lf 2080894) (lf 5704933395) (lf 5704933395))) (node (node (lf 1753239) (lf 6913040483) (lf 1753239) (lf 1753239)) (node (lf 1482805) (lf 811059) (lf 1482805) (lf 1482805)) (node (lf 15436726471) (lf 3195179) (lf 15436726471) (lf 15436726471)) (node (lf 51682885648454) (lf 136353804124246) (lf 51682885648454) (lf 51682885648454)))) (node (node (node (lf 1543577607) (lf 68725987057693) (lf 1543577607) (lf 1543577607)) (node (lf 6510092321) (lf 1908841) (lf 6510092321) (lf 6510092321)) (node (lf 68723839311925) (lf 16712007896) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906480325) (lf 3211631) (lf 15906480325) (lf 15906480325))) (node (node (lf 13691486349) (lf 69825498701915) (lf 13691486349) (lf 13691486349)) (node (lf 468396903785332744) (lf 1117020816129425576) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 17114341567) (lf 139105000063196) (lf 17114341567) (lf 17114341567)) (node (lf 1712209) (lf 136349911810076) (lf 1712209) (lf 1712209))) (node (node (lf 5704687637) (lf 140202699579599) (lf 5704687637) (lf 5704687637)) (node (lf 7449600047) (lf 139654017630414) (lf 7449600047) (lf 7449600047)) (node (lf 14228750533) (lf 3227907) (lf 14228750533) (lf 14228750533)) (node (lf 14698586323) (lf 136350717116456) (lf 14698586323) (lf 14698586323))) (node (node (lf 2147647496) (lf 486445941139456068) (lf 2147647496) (lf 2147647496)) (node (lf 29140413874196) (lf 2056403) (lf 29140413874196) (lf 29140413874196)) (node (lf 57179302821896) (lf 3350935) (lf 57179302821896) (lf 57179302821896)) (node (lf 9076798002144061571270) (lf 139653278580836) (lf 9076798002144061571270) (lf 9076798002144061571270)))) (node (node (node (lf 1122313) (lf 139103322218715) (lf 1122313) (lf 1122313)) (node (lf 123708011454609) (lf 8121032807) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723570810909) (lf 8389615675) (lf 68723570810909) (lf 68723570810909)) (node (lf 6376005711) (lf 3252619) (lf 6376005711) (lf 6376005711))) (node (node (lf 7674638256168252850312) (lf 6510338135) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 127555161366664) (lf 1639370194458083372) (lf 127555161366664) (lf 127555161366664)) (node (lf 35738289045536) (lf 2089087) (lf 35738289045536) (lf 35738289045536)) (node (lf 12396644407632502292496) (lf 1572928) (lf 12396644407632502292496) (lf 12396644407632502292496))) (node (node (lf 12080873621) (lf 53332622934048) (lf 12080873621) (lf 12080873621)) (node (lf 35737416572945) (lf 130857723298000) (lf 35737416572945) (lf 35737416572945)) (node (lf 5839118407) (lf 3326211) (lf 5839118407) (lf 5839118407)) (node (lf 50583239802900) (lf 125356405981236) (lf 50583239802900) (lf 50583239802900))) (node (node (lf 1318945) (lf 15839592677) (lf 1318945) (lf 1318945)) (node (lf 1482900) (lf 16712130775) (lf 1482900) (lf 1482900)) (node (lf 1695949) (lf 3195211) (lf 1695949) (lf 1695949)) (lf 136904298930389))) (node (node (node (lf 2751537157) (lf 139103322218709) (lf 2751537157) (lf 2751537157)) (node (lf 55528088969221) (lf 7047258153) (lf 55528088969221) (lf 55528088969221)) (node (lf 139100905971869) (lf 16980599003) (lf 139100905971869) (lf 139100905971869)) (node (lf 5302181903) (lf 116557896908816) (lf 5302181903) (lf 5302181903))) (node (node (lf 1946329107) (lf 69825364451415) (lf 1946329107) (lf 1946329107)) (node (lf 4094042157) (lf 16980484301) (lf 4094042157) (lf 4094042157)) (node (lf 1613893) (lf 69826371108926) (lf 1613893) (lf 1613893)) (node (lf 15101206673) (lf 1867876) (lf 15101206673) (lf 15101206673))) (node (node (lf 5838659603) (lf 1013431976714764448) (lf 5838659603) (lf 5838659603)) (node (lf 11879653521) (lf 1007715) (lf 11879653521) (lf 11879653521)) (node (lf 6912794631) (lf 3326245) (lf 6912794631) (lf 6912794631)) (node (lf 990910679573217428) (lf 136352327729216) (lf 990910679573217428) (lf 990910679573217428))) (node (node (lf 532513) (lf 1892455) (lf 532513) (lf 532513)) (node (lf 2015422) (lf 2089207) (lf 2015422) (lf 2015422)) (node (lf 1679437) (lf 3342667) (lf 1679437) (lf 1679437)) (lf 53332555817045)))) (node (node (node (node (lf 1409359877) (lf 68725987057749) (lf 1409359877) (lf 1409359877)) (node (lf 6509830173) (lf 135255501365446) (lf 6509830173) (lf 6509830173)) (node (lf 68723570860085) (lf 136905708339416) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315628109) (lf 3178861) (lf 7315628109) (lf 7315628109))) (node (node (lf 1376393) (lf 139103053717661) (lf 1376393) (lf 1376393)) (node (lf 1324083581899038726) (lf 16712016101) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 8523358271) (lf 68727664902204) (lf 8523358271) (lf 8523358271)) (node (lf 16040714439) (lf 116558702215196) (lf 16040714439) (lf 16040714439))) (node (node (lf 5704491029) (lf 123710025162959) (lf 5704491029) (lf 5704491029)) (node (lf 4228259887) (lf 1648386740299874350) (lf 4228259887) (lf 4228259887)) (node (lf 55531042086981) (lf 1148553160883421374) (lf 55531042086981) (lf 55531042086981)) (node (lf 6107619411) (lf 98967321215016) (lf 6107619411) (lf 6107619411))) (node (node (lf 2147663892) (lf 1876069) (lf 2147663892) (lf 2147663892)) (node (lf 33538661720085) (lf 679987) (lf 33538661720085) (lf 33538661720085)) (node (lf 15436792007) (lf 3244331) (lf 15436792007) (lf 15436792007)) (node (lf 51682885648406) (lf 139652339056726) (lf 51682885648406) (lf 51682885648406)))) (node (node (node (lf 4764803079) (lf 68725718556749) (lf 4764803079) (lf 4764803079)) (node (lf 106113677893777) (lf 66527500755045) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723839311917) (lf 2056315) (lf 68723839311917) (lf 68723839311917)) (node (lf 13758931085) (lf 3244399) (lf 13758931085) (lf 13758931085))) (node (node (lf 1687695) (lf 6510338139) (lf 1687695) (lf 1687695)) (node (lf 468400752277356552) (lf 1941613) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 17047224511) (lf 139104999932092) (lf 17047224511) (lf 17047224511)) (node (lf 6510223439) (lf 139648446742556) (lf 6510223439) (lf 6510223439))) (node (node (lf 46732801187861) (lf 1843297) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 16040960209) (lf 1450033) (lf 1450033)) (node (lf 15302492357) (lf 3252619) (lf 15302492357) (lf 15302492357)) (node (lf 14698602707) (lf 139649252048936) (lf 14698602707) (lf 14698602707))) (node (node (lf 1278107) (lf 486445941139456036) (lf 1278107) (lf 1278107)) (node (lf 32988905898004) (lf 16779231442) (lf 32988905898004) (lf 32988905898004)) (node (lf 57179973926920) (lf 3178821) (lf 57179973926920) (lf 57179973926920)) (node (lf 123709622509781) (lf 136354877866086) (lf 123709622509781) (lf 123709622509781)))) (node (node (node (lf 1140924423) (lf 123709890977949) (lf 1140924423) (lf 1140924423)) (node (lf 105563922071696) (lf 7047274537) (lf 105563922071696) (lf 105563922071696)) (node (lf 106115557138589) (lf 8523833435) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449747535) (lf 3187075) (lf 7449747535) (lf 7449747535))) (node (node (lf 7674638256168252833928) (lf 69825498701903) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 127555161366664) (lf 1639378441399271468) (lf 127555161366664) (lf 127555161366664)) (node (lf 35738154827808) (lf 69827176546398) (lf 35738154827808) (lf 35738154827808)) (node (lf 15101206735) (lf 1736788) (lf 15101206735) (lf 15101206735))) (node (node (lf 14228553877) (lf 53332622835744) (lf 14228553877) (lf 14228553877)) (node (lf 11215841098488869093392) (lf 130857723101360) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6912860231) (lf 3350935) (lf 6912860231) (lf 6912860231)) (node (lf 46734747664404) (lf 126455917625396) (lf 46734747664404) (lf 46734747664404))) (node (node (lf 270365) (lf 15571132612) (lf 270365) (lf 270365)) (node (lf 12617949332) (lf 2040055) (lf 12617949332) (lf 12617949332)) (node (lf 1794253) (lf 3244363) (lf 1794253) (lf 1794253)) (lf 6376104027))) (node (node (node (lf 73733) (lf 123709890928797) (lf 73733) (lf 73733)) (node (lf 55528894275589) (lf 8121032745) (lf 55528894275589) (lf 55528894275589)) (node (lf 1564735) (lf 17114816731) (lf 1564735) (lf 1564735)) (node (lf 7449862223) (lf 117657408552976) (lf 7449862223) (lf 7449862223))) (node (node (lf 3556941843) (lf 6376087639) (lf 3556941843) (lf 3556941843)) (node (lf 4094009381) (lf 138554371768524) (lf 4094009381) (lf 4094009381)) (node (lf 5704884293) (lf 1148555360443678942) (lf 5704884293) (lf 5704884293)) (node (lf 1728595) (lf 1884262) (lf 1728595) (lf 1728595))) (node (node (lf 188423) (lf 1013431976714698912) (lf 188423) (lf 188423)) (node (lf 12953460881) (lf 1007699) (lf 12953460881) (lf 12953460881)) (node (lf 56630687948871) (lf 3227943) (lf 56630687948871) (lf 56630687948871)) (node (lf 990909030104334484) (lf 139650862661696) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 794657) (lf 495453140528414790) (lf 794657) (lf 794657)) (node (lf 16510337174) (lf 16577781975) (lf 16510337174) (lf 16510337174)) (node (lf 5436448837) (lf 3178833) (lf 5436448837) (lf 5436448837)) (lf 68725987057755)))) (node (node (node (node (lf 2483200005) (lf 68725987057741) (lf 2483200005) (lf 2483200005)) (node (lf 4362346513) (lf 1108016365787996358) (lf 4362346513) (lf 4362346513)) (node (lf 35738221977645) (lf 16712122600) (lf 35738221977645) (lf 35738221977645)) (node (lf 14027432133) (lf 3309933) (lf 14027432133) (lf 14027432133))) (node (node (lf 112710479126669) (lf 1826911) (lf 112710479126669) (lf 112710479126669)) (node (lf 1384489) (lf 15638241449) (lf 1384489) (lf 1384489)) (node (lf 8523341883) (lf 68727664771132) (lf 8523341883) (lf 8523341883)) (node (lf 16040845519) (lf 125354795368476) (lf 16040845519) (lf 16040845519))) (node (node (lf 3556941829) (lf 140202833862871) (lf 3556941829) (lf 3556941829)) (node (lf 7449485359) (lf 17114718439) (lf 7449485359) (lf 7449485359)) (node (lf 11953940565911115702276) (lf 3162371) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 5839151123) (lf 125355600674856) (lf 5839151123) (lf 5839151123))) (node (node (lf 1476558856) (lf 55531981545509) (lf 1476558856) (lf 1476558856)) (node (lf 32988906012708) (lf 2056439) (lf 32988906012708) (lf 32988906012708)) (node (lf 5436399625) (lf 3309867) (lf 5436399625) (lf 5436399625)) (node (lf 47834259308566) (lf 136354475212896) (lf 47834259308566) (lf 47834259308566)))) (node (node (node (lf 2617434119) (lf 68725718556701) (lf 2617434119) (lf 2617434119)) (node (lf 123705863938193) (lf 7047274597) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723839311901) (lf 8523849851) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832738445) (lf 3285391) (lf 14832738445) (lf 14832738445))) (node (node (lf 7674638247921714299016) (lf 53332690001999) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11812544648) (lf 68726792429645) (lf 11812544648) (lf 11812544648)) (node (lf 1581121) (lf 1139548160517701820) (lf 1581121) (lf 1581121)) (node (lf 6510223437) (lf 1376296) (lf 6510223437) (lf 6510223437))) (node (node (lf 83418980840616371454885892) (lf 53332555735073) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416605737) (lf 16040960177) (lf 35737416605737) (lf 35737416605737)) (node (lf 15302557893) (lf 3260675) (lf 15302557893) (lf 15302557893)) (node (lf 51132995510293) (lf 116560312827956) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 103914654638235) (lf 468429893160960036) (lf 103914654638235) (lf 103914654638235)) (node (lf 1540277) (lf 17114800375) (lf 1540277) (lf 1540277)) (node (lf 57179973910536) (lf 3342661) (lf 57179973910536) (lf 57179973910536)) (node (lf 136903762043093) (lf 139653412798566) (lf 136903762043093) (lf 136903762043093)))) (node (node (node (lf 2751537159) (lf 139103053766869) (lf 2751537159) (lf 2751537159)) (node (lf 55528357437477) (lf 8121032805) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472885) (lf 8523833403) (lf 139101174472885) (lf 139101174472885)) (node (lf 6375989319) (lf 3219847) (lf 6375989319) (lf 6375989319))) (node (node (lf 1543675923) (lf 6510338127) (lf 1543675923) (lf 1543675923)) (node (lf 163831125229612) (lf 16980484325) (lf 163831125229612) (lf 163831125229612)) (node (lf 869299194305052832) (lf 69827176546366) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101206733) (lf 1753174) (lf 15101206733) (lf 15101206733))) (node (node (lf 1237015) (lf 53332488618016) (lf 1237015) (lf 1237015)) (node (lf 106114751733905) (lf 130857454665904) (lf 106114751733905) (lf 106114751733905)) (node (lf 6912925767) (lf 3277077) (lf 6912925767) (lf 6912925767)) (node (lf 50583239688212) (lf 136351522422836) (lf 50583239688212) (lf 50583239688212))) (node (node (lf 6509830173) (lf 15839568068) (lf 6509830173) (lf 6509830173)) (node (lf 12617949332) (lf 17114783975) (lf 12617949332) (lf 12617949332)) (node (lf 1794255) (lf 3260747) (lf 1794255) (lf 1794255)) (lf 9224371956933029675162))) (node (node (node (lf 139273) (lf 123709890863261) (lf 139273) (lf 139273)) (node (lf 10773132750418941878276) (lf 15638257893) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 69823350956091) (lf 2072701) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449731087) (lf 1277980) (lf 7449731087) (lf 7449731087))) (node (node (lf 5704425491) (lf 69825364418639) (lf 5704425491) (lf 5704425491)) (node (lf 7315234853) (lf 1957999) (lf 7315234853) (lf 7315234853)) (node (lf 6778626117) (lf 1148555360443678910) (lf 6778626117) (lf 6778626117)) (node (lf 5839167571) (lf 2031736) (lf 5839167571) (lf 5839167571))) (node (node (lf 712727) (lf 1013431976446263456) (lf 712727) (lf 712727)) (node (lf 3959857203) (lf 1007667) (lf 3959857203) (lf 3959857203)) (node (lf 56630687883271) (lf 3309863) (lf 56630687883271) (lf 56630687883271)) (node (lf 990910679573102740) (lf 117661971955796) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 6510092321) (lf 495453140528414758) (lf 6510092321) (lf 6510092321)) (node (lf 2015382) (lf 2023655) (lf 2015382) (lf 2015382)) (node (lf 6241787981) (lf 3211601) (lf 6241787981) (lf 6241787981)) (lf 53332555816989)))) (node (node (node (node (lf 4630683653) (lf 53332555702301) (lf 4630683653) (lf 4630683653)) (node (lf 6509830161) (lf 135255904018630) (lf 6509830161) (lf 6509830161)) (node (lf 35738221977629) (lf 16712122584) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832738501) (lf 3342701) (lf 14832738501) (lf 14832738501))) (node (node (lf 13691388045) (lf 53332690034775) (lf 13691388045) (lf 13691388045)) (node (lf 26940786663461) (lf 16712016041) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523341871) (lf 68726725247036) (lf 8523341871) (lf 8523341871)) (node (lf 16040714383) (lf 126454307012636) (lf 16040714383) (lf 16040714383))) (node (node (lf 5704425477) (lf 140202833862863) (lf 5704425477) (lf 5704425477)) (node (lf 7449468967) (lf 17114718415) (lf 7449468967) (lf 7449468967)) (node (lf 125908377247941) (lf 3187075) (lf 125908377247941) (lf 125908377247941)) (node (lf 14430150867) (lf 126455112319016) (lf 14430150867) (lf 14430150867))) (node (node (lf 2147663880) (lf 59930162274341) (lf 2147663880) (lf 2147663880)) (node (lf 32988906012692) (lf 2023635) (lf 32988906012692) (lf 32988906012692)) (node (lf 57179973926980) (lf 3211569) (lf 57179973926980) (lf 57179973926980)) (node (lf 51682885550102) (lf 136354743648356) (lf 51682885550102) (lf 51682885550102)))) (node (node (node (lf 4764917767) (lf 105181121517887267174711324) (lf 4764917767) (lf 4764917767)) (node (lf 123708011454621) (lf 57731273498665) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570810925) (lf 8389615707) (lf 68723570810925) (lf 68723570810925)) (node (lf 5436465223) (lf 3342703) (lf 5436465223) (lf 5436465223))) (node (node (lf 7674638256168252850316) (lf 69825498701911) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 15570698409) (lf 68726792429613) (lf 15570698409) (lf 15570698409)) (node (lf 35738289143840) (lf 139104060407996) (lf 35738289143840) (lf 35738289143840)) (node (lf 6510223377) (lf 1474612) (lf 6510223377) (lf 6510223377))) (node (node (lf 117110136348821) (lf 53332622934096) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605713) (lf 15906709713) (lf 35737416605713) (lf 35737416605713)) (node (lf 1630279) (lf 3293443) (lf 1630279) (lf 1630279)) (node (lf 50583239802948) (lf 117659824472116) (lf 50583239802948) (lf 50583239802948))) (node (node (lf 8117414157133615890572) (lf 486445941139210276) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12617949332) (lf 16712130791) (lf 12617949332) (lf 12617949332)) (node (lf 181425459019852) (lf 3162443) (lf 181425459019852) (lf 181425459019852)) (lf 136904298930391))) (node (node (node (lf 73735) (lf 123709890928845) (lf 73735) (lf 73735)) (node (lf 55528894308389) (lf 66527500738601) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472861) (lf 17114833147) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449731143) (lf 1179664) (lf 7449731143) (lf 7449731143))) (node (node (lf 1220629) (lf 8523620447) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 15906676941) (lf 3288703013) (lf 3288703013)) (node (lf 106115489988768) (lf 69827176415294) (lf 106115489988768) (lf 106115489988768)) (node (lf 14027432081) (lf 1835104) (lf 14027432081) (lf 14027432081))) (node (node (lf 188435) (lf 1013431976714764496) (lf 188435) (lf 188435)) (node (lf 12953460905) (lf 129757943038128) (lf 12953460905) (lf 12953460905)) (node (lf 5839052807) (lf 3178789) (lf 5839052807) (lf 5839052807)) (node (lf 990910679573217476) (lf 139650057355316) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 270353) (lf 129757943210180) (lf 270353) (lf 270353)) (node (lf 1556630) (lf 17114783959) (lf 1556630) (lf 1556630)) (node (lf 14631420108) (lf 3293515) (lf 14631420108) (lf 14631420108)) (lf 1810525))) (node (node (node (lf 335881) (lf 139103322218653) (lf 335881) (lf 335881)) (node (lf 56628003282983) (lf 16712016103) (lf 56628003282983) (lf 56628003282983)) (node (lf 4362592303) (lf 68726792364093) (lf 4362592303) (lf 4362592303)) (node (lf 4058707078566841466894) (lf 92369446043676) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 1946329093) (lf 8523604055) (lf 1946329093) (lf 1946329093)) (node (lf 7315365933) (lf 69826438291535) (lf 7315365933) (lf 7315365933)) (node (lf 6778691653) (lf 1148555360443547838) (lf 6778691653) (lf 6778691653)) (node (lf 6107603027) (lf 2064508) (lf 6107603027) (lf 6107603027))) (node (node (lf 5838659591) (lf 1013430876934635680) (lf 5838659591) (lf 5838659591)) (node (lf 3557187603) (lf 811091) (lf 3557187603) (lf 3557187603)) (node (lf 14362984647) (lf 3162411) (lf 14362984647) (lf 14362984647)) (node (lf 1761367) (lf 125358687682646) (lf 1761367) (lf 1761367))) (node (node (lf 2214830097) (lf 468430992672604198) (lf 2214830097) (lf 2214830097)) (node (lf 16510337174) (lf 2023639) (lf 16510337174) (lf 16510337174)) (node (lf 7315529805) (lf 3277149) (lf 7315529805) (lf 7315529805)) (lf 68725718605909)))))
set_option maxRecDepth 65536 in
private def p1885740 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcda1f7c15503c1 0xb6c19b43f1861a 0xfd611881e687e7 0x52a1fbc2f90675) (w 0xc6419481d7056a 0xc5c19443f98392 0xff6186832487f7 0xfd21ffc04101cd)) (q (w 0x98413d43f580ba 0x100e18b832a8803 0xdc2202c2b507f5 0xb7c1364407872a) (w 0x102e16d83328813 0xe041bb440d83c2 0x103e05a816f06ca 0xc1a208c2f1060d))) (q (q (w 0x674206441385e6 0x45419541998332 0x1036170826c833b 0xa1220ac1190655) (w 0x464077428585fa 0x105e155832e81df 0x7d220cc313066d 0xb8c0e941f58632)) (q (w 0xd961b280b48837 0x3f220ec3f303c5 0x1f4128441f85fe 0x5bc20383888843) (w 0xc5c19d44078582 0x108e1c883488677 0xdca1b1c00106c6 0x108e0b780010846)))) (q (q (q (w 0x782212c2d904d5 0x4fc0e74427845e 0xd461a983508853 0x73c1a9c2df04d1) (w 0x10b618c82ea8857 0x10be04b829904d9 0xc0a218c1af04a5 0x174033443383da)) (q (w 0x10de00f807b086b 0xc8a21ac01f0869 0xa6405444398556 0x10f604b801f0877) (w 0x21d0c0430741 0x7421a4c34b0692 0x22c09b42e385c6 0x3a221fc0db0697))) (q (q (w 0xa640b442e385c6 0x110e11b82508883 0xf42220c01f0881 0xd8c05a4445827e) (w 0x74416d832086c7 0x112616c8268888f 0x5ba225c01f02d1 0xb6c192437386e6)) (q (w 0x9c2227c1cf089b 0x1240744451856a 0xe8602483a088a7 0xd161a383450001) (w 0x18a1a3c04900d1 0x1540f3445580ba 0x116618b833c88af 0x19a21dc0970875))))) (q (q (q (q (w 0x114034445b803e 0x10e6084843888bb 0x39c22fc2dd0649 0x39c01b81da88c3) (w 0x1086118842088c7 0x942068c0d10265 0x62413844658462 0x48c19b446784e6)) (q (w 0xb841354469847e 0x8fc0f3446b81d2 0xa8c182446d82aa 0x10460f7841088df) (w 0xbbe177829f0609 0x9760d9824304b9 0x3e2238c15503cd 0xfc2239c2f90252))) (q (q (w 0xbec1434475847e 0xd461a88000850f 0x9f223bc2f50501 0xad413a427d84c2) (w 0x3de08d80f688f3 0x55423dc26104fd 0x3ee17c80fa88fb 0x8640ec447f8252)) (q (w 0xd04172834283b3 0xd0e17884328683 0x11f2182c2f30609 0x1742364433851a) (w 0x66611e819888db 0x21a7c34f0001 0xd7c05a4001869a 0x2d61b080b4869b)))) (q (q (q (w 0x5ba1afc36f02dd 0xdd40b7436186e2 0xdc61bb816e86df 0xd320b7c37902dd) (w 0xe4c1af434d8726 0x2d61ca80b486bf 0xd6a1b0c39506c1 0xe34000435b8722)) (q (w 0xdbe1c6836e8003 0xdc21a7c381069d 0xda41ac43718702 0xda60b983f886b3) (w 0x9d21bac09708d5 0xde619383778556 0x3921c0c09704dd 0xd8a1c6c097081a))) (q (q (w 0xa0a06fc0df01ba 0x48c097439185fa 0x7140ab83488727 0xfa21cac1e303ce) (w 0xb1414043e9852a 0x11ae111832e87f3 0xcd223ec13903b5 0x6fc2114481857a)) (q (w 0x10c0ea44838382 0x121e0218068890b 0x3d60ea803701e9 0xc1a20dc41b01cd) (w 0xd8a183c2f103da 0xcfa04fc09f0142 0x8a420c433f862e 0xfe01f80688833)))))) (q (q (q (q (q (w 0x942244c1f9039d 0x15c031448b8452 0x41aa448d807a 0x7f60fe848a8003) (w 0x3ca245c18b0051 0x4fc0b6448f809e 0x49609283368923 0x124e00a805b00cd)) (q (w 0x125606180c50669 0x125e06180c50671 0xaca24cc03700d1 0xdea24dc35f0706) (w 0x7c034437b86be 0x127e17b82ea893b 0x10aa250c1c7062e 0xc820a1c2ad0286))) (q (q (w 0x1126156817b0892 0x942000c0010099 0x3c13f44a380f6 0x314060827c801f) (w 0x640238068818b 0x129e130826a894b 0x66e0ca819b04f5 0x9a2007c00d001d)) (q (w 0x45407644a984c2 0x12b602a841e8957 0xc5419b44af80ce 0x60c134411d823a) (w 0x1ec256845a8963 0x12d60e381da8967 0xcca25bc01f02d5 0x12e611982530326)))) (q (q (q (w 0x12ee15780b90645 0x225ec26702d9 0x6bc0b64035806a 0xabc21284ba897f) (w 0x46608c848e855f 0x76a212c2b10641 0x10aa25dc1c7009e 0xcea260c17b02fe)) (q (w 0xe1415844c3858e 0x12cc1da44c586e2 0x123e089848e8967 0xce2263c1bf039d) (w 0x5040b443398246 0x123425283488993 0x8a41b8448d8926 0x6fc24443718466))) (q (q (w 0xc1e18383b28913 0x124e07a8101089d 0xcca027c04f0739 0x8841fd44a5861a) (w 0x7425f42218572 0x6560ca8252897f 0x9a2062c0c50261 0x52a265c13d055a)) (q (w 0x8d412944cd8312 0x66c12942358356 0x64c0c7827a8337 0xb0a0cdc19b099f) (w 0x47c06244d18712 0x47e09f8492818b 0xfe2067c0cf0265 0xbb414043f98542))))) (q (q (q (q (w 0x10c604384308927 0x9a2269c2b50651 0xa441e344d58556 0x1f4118825289af) (w 0x121609f848489b3 0xd4226dc2ed08dd 0xe5426ec05900be 0x67a1cac37302de)) (q (w 0x86419741998332 0x137e1a981d2833f 0x18a243c083090d 0x6e412d44e18082) (w 0xb1c123834089c7 0x139e14d816889cb 0xcaa274c117065d 0xae419444eb822e))) (q (q (w 0x1e403344ed83ee 0x13c603e813089df 0x13ce00880d90161 0x7be17881ef0605) (w 0x124a178c1b504bd 0x740334493858a 0x13de03c812e89eb 0x7d227cc24504ad)) (q (w 0xa9c18441f58482 0x96012803289f7 0x3fa27ec07d025d 0x31c16144ff8236) (w 0x140610c81d68587 0xc0a261c2470985 0x31c051430383e2 0x113a051c27b04fe)))) (q (q (q (w 0x72c0fa427f8406 0x1cc27041f58422 0x37e06f80e689c3 0x78a281c10f0649) (w 0x10720dec1bd00ba 0x11ba20ec23f0246 0x17420e446f85e6 0x1416155826a883b)) (q (w 0x1162205c40b03c5 0x1a222cc2c505ea 0x68c0af450780fe 0x11920afc3910502) (w 0x22c09a450980f6 0x105e0808416826b 0x83a0d0c1a104bd 0xb6c213450b82fa))) (q (q (w 0x124a25cc4b9031e 0xa2c23d429f853e 0xfe617a83f888f7 0xaba10ac21506d1) (w 0x82c0a142af816e 0xda60be84c08287 0x5ba224c17d0891 0x135a0fcc1f90402)) (q (w 0x26c07444938536 0x6260c4832e8983 0x792209c1f10825 0x1660aa81c500b2) (w 0x9ea26bc2a70609 0xbaa13dc26102aa 0x8c41f1450d85f2 0x2f415943e3846e))))))) (q (q (q (q (q (q (w 0x143e16f826d04d2 0x96a0d0c1a104b1 0x140210ec1b5043a 0x214067451183d6) (w 0xc4c11c8332819f 0x17411f840a8627 0x17411d81e28817 0x13be02e84ee8477)) (q (w 0x5f6129817d04a1 0x142c1bfc36f06fd 0xb041a4838a8a17 0xfbc213819702ae) (w 0xb60d3802c82af 0xb060d5815102cd 0x11520c4c1870311 0x89c1b9438b80f2))) (q (q (w 0x12c2304227845a 0xbf407e404b841a 0x3a4170842e845b 0x115604b82e2885f) (w 0x2aa289c29d0501 0x1dc0344515812e 0x146603b80668a2f 0x97a28dc04900c9)) (q (w 0xc34190425f8122 0x3fc0a784568a3b 0x115e00f84ee81ff 0x752288c1c70a21) (w 0x1404e451f81c6 0x15407b83f28a43 0x148e186832281ef 0xd76051834f06b9)))) (q (q (q (w 0x9b2292c0490835 0x39204cc0990282 0x4fc0e94527812e 0x47e101811e8a53) (w 0xcca06ec0dd01c9 0xd2072c233057e 0x4fc20d4007800e 0xabc1b140358092)) (q (w 0xd8e0ff84c6855f 0x8e40f0441b827e 0x2aa0f0c1550386 0x6c204ac095019a) (w 0x57423d40cd86f6 0x60412a40a18142 0x9520c0c1ad02da 0xdee0d6813d0962))) (q (q (w 0xc8a258c01f02d9 0x13a2188c3110206 0x64c20744c7843e 0x25c09f842e881f) (w 0x102609f8408885f 0x13741a8815d03c9 0x5bc11c811c82bb 0x8e618f80ea83cb)) (q (w 0xdca092c3150249 0x37218ac20b03fe 0xb1428940dd8206 0xf041dd82f585ea) (w 0xaf416a45138772 0x14b6030847e8a57 0x28a1bcc10106f1 0xb0c23d40a3801e))))) (q (q (q (q (w 0x98413642c38802 0x11ee01b838a8803 0xbe407ec06101f9 0x4c033452f83be) (w 0x138602e84e08027 0x14be11f852f0781 0x6f2298c4ab077d 0x1c41c941bd8a5e)) (q (w 0xf402383508a5f 0x14ce09f8268807b 0x11a229ac0f1075d 0xa9413845378616) (w 0x2342714539856a 0x14f629883b08a77 0xcfa132c26503a5 0x69618b833d034a))) (q (q (w 0xdd208ac115075d 0x9c219ec0eb082e 0xee219fc2b5053a 0xa241d6829708a2) (w 0xdd606b80ae852f 0xb5a20bc4730781 0xa3c25342d78572 0x5600a8066851f)) (q (w 0x9ea11dc1c30475 0x444025427b851a 0x129e17980fc8097 0x14fe042801d00d1) (w 0xf122a0c0430739 0xa0a2a1c29b052a 0x151617e8427029e 0xeea210c1f70841)))) (q (q (q (w 0xee22a3c3b90516 0xb1423b4549852a 0x25c19e44778782 0x152e11184e8867b) (w 0x5941ca81c3084d 0x57a213c01b0356 0x3fc142415f85fa 0xfcc199811b057a)) (q (w 0xbf4117854505b6 0x13040a0840c81ff 0x6140a542858136 0x3ac05b8132857b) (w 0x51c0bb40b7820a 0x10640908156820b 0x6ac1ca81c30626 0x17c00a4121845e))) (q (q (w 0x55e0418434802b 0x8bc0c0812104a5 0xc4e17e80fc8243 0xdc23e43f383be) (w 0x1402206c33d071a 0x3cc1d744358296 0x5dc0e482ea88fb 0x133626681da8983)) (q (w 0x13aa253c1df094d 0xa7c1dd45018446 0x76c09c8380853f 0xca21c0c2e90556) (w 0x149c17482e10a0a 0x103604b8219081a 0x4040cf83810655 0x86419e8037081a)))))) (q (q (q (q (q (w 0xa6c206c3b90703 0xa5e14b840c8a0b 0xeb2206c4e10739 0x4e42254297852e) (w 0xfb4293c15508f2 0xcfc24984050796 0x130c26045458432 0x130e110831705f2)) (q (w 0x130c1ed84570795 0x26614c809887b7 0x864202c4050781 0x1fe03f84f48a9b) (w 0xc5c11082f90981 0xca402884cc8a9f 0x3f417282e70a02 0x7427740fd8432))) (q (q (w 0xb1c12383f685cf 0x1a2123c3c1062e 0xba421a43f780e6 0x67e0cf832b0572) (w 0xec215cc2c905a5 0x14ac13e42e988e6 0xa3c09980a70196 0xfec19582ab0202)) (q (w 0x136412881a903ee 0xa2c18b823100fa 0xedc13c82a9075a 0xeea053c2e90602) (w 0x404097811b08b2 0x1f412881f70656 0xedc05383170462 0xf2a053c3b905d2)))) (q (q (q (w 0xf1a13ec43708da 0xedc13e843707e6 0x3dc1f740a7814e 0x19a07bc22f08e2) (w 0x81c12a427d80e6 0x20c1ce4207835a 0x10140fb8464851f 0xba403a83aa8553)) (q (w 0x1d615484050446 0xcdc08d82e501f1 0x1d411784d30616 0x944111828e8553) (w 0x1d411782a903ee 0x14dc2694075814e 0x29c03a8421080a 0x29e1258075876e))) (q (q (w 0x12e4213803f0729 0x7f60fe817d04a6 0xfa107c37f041d 0x6422e403f8032) (w 0x88e1a2836a8033 0x55416f80a303cd 0x35405640a387de 0xd6c072837281ab)) (q (w 0xfbc05182db0386 0xd8406384d08147 0x79a063c27b0866 0x81c113825302ca) (w 0xe600180390692 0x142a051c17d0145 0x138411d83f502b6 0x6f4129825102fa))))) (q (q (q (q (w 0x2940514165863a 0xba40b283d7014e 0x28c1f983ba8147 0x46c0d284c08147) (w 0x884201810109fa 0x9440fb82f9062e 0x71400040a58146 0x79c001800b0072)) (q (w 0x6033806303c6 0x2940b2841d07ad 0xec09040398146 0x94c213806908ba) (w 0xf4c05283ed02fa 0x8c41f980a30072 0x28e18e853c8073 0x296118805d08e1))) (q (q (w 0x40427e811b01f1 0x3b6076812185f2 0x100a0b2c0a30071 0x7f41f641218242) (w 0x402a822d074e 0x7dc07081bd0242 0x464052816504a2 0x3b41f140018072)) (q (w 0xe40ef80010146 0x14e42a3800180f6 0x3fc1f44039814e 0xe41fc80010512) (w 0x60538539014e 0xfba01cc1550895 0x296234823f05b6 0x1d41d68505075d)))) (q (q (q (w 0x28c24983ad0a4e 0xa5c1e140a78776 0x3b6053845700ea 0x3b426985370a89) (w 0x3b605380750432 0x29c1e380a50795 0x792052c0750986 0x504267809f06a2)) (q (w 0x9840508433012a 0x17c111409582f6 0x20401f8067028a 0x12dc0bd8095074a) (w 0x55400f80590072 0x2941ed83bb037a 0x3b408c80a7025a 0x153204ac49300ea))) (q (q (w 0x29c04a84d30a6e 0xdb203ac0750432 0xfc033814509ba 0x41db403f8102) (w 0x3840ef80fc8003 0x29625583ae812b 0x2561d88001012a 0x3ea053c54f0781)) (q (w 0x91c05340ed80c2 0x6c26440018002 0x25420e8000814f 0x55402c835c8003) (w 0x1d429c8000812b 0x1d611283ee8003 0x207dc05d04f9 0x129c1e4400187e6)))))))) (q (q (q (q (q (q (q (w 0x3f61db84370002 0xf22090c38107cd 0x4820a0c0010826 0x50420982930002) (w 0x104c1f5412181fa 0x48607e80010242 0x3f4090841307a9 0x55c1d440fd8002)) (q (w 0x46400083e50792 0xf6208cc4a701fa 0x3f400f84ab09de 0x46420980010792) (w 0x7ac0f440fd87e6 0x741a34119838e 0xcaa090c39b079e 0xc6412c81f500da))) (q (q (w 0x6f4090406d8422 0x1c4049841500da 0x95c0dc831904b2 0x1ac0fa41218422) (w 0x84412c8141811e 0x7414a8490828b 0x4840a2839b07be 0x6a418c84d30372)) (q (w 0x4860de821104ae 0x9640dc81450125 0x1b6036821104ae 0x84419482cf0611) (w 0x95c03683e10632 0x24e09081bd0422 0xe641ee805d09e9 0x1c412b81b9042a)))) (q (q (q (w 0x1b4049821104b2 0x15c02d835080db 0x13841d1405782de 0x111426f83d080b7) (w 0x1bc29d80268127 0x5cc029806b022e 0x7d418c8211033a 0x504120806d03d6)) (q (w 0xf340de83ce804f 0x14e0de800100b6 0x402dc1bd0765 0xed2036c3b500d7) (w 0x104c1de406f804e 0x14c037805b0243 0x9c108819d00de 0xc6410884eb0632))) (q (q (w 0xecc0008120804f 0x7ac02881d880a7 0x6840bb406f838e 0x86408b808f0312) (w 0xecc0f5851100de 0x304055406f876a 0x2ae04b801f0876 0x14c01384ab00dd)) (q (w 0x14e09f84a8804f 0x35c056801100c9 0xebc20f804900aa 0x9c096831d0a7a) (w 0x2b60de83b480df 0x1be03780c1804e 0x30606084110779 0x10e1d2804307ed))))) (q (q (q (q (w 0x1112090c3a103a9 0x4861d0812108aa 0x10e090801f0085 0x10c1cf84850789) (w 0x1bc013831d0a62 0xeba021c21f03ee 0x10c25583a1067a 0x1bc06080270a86)) (q (w 0xe9400f83f68243 0x9c25583a10242 0x74c15583528243 0x4fc2928101065e) (w 0x5062a183c3078a 0x30401383a10242 0x48603780430956 0x5041dc833d0125))) (q (q (w 0x12ac0608543004e 0x131c155806f0086 0x1241d740438242 0x10e01384ab0086) (w 0x404292813904e9 0x9c02182b5065e 0xeb2021c4ab075e 0x10c10f83a1093a)) (q (w 0x9e013806f0956 0x87c01380730739 0xbdc19d40278086 0x19c00180628087) (w 0xc6048803080df 0x8241d984bb0739 0x342049c1f70406 0x10e413b40c1810a)))) (q (q (q (w 0x34608480e705ba 0x97412c821302ed 0x71c17540e7843a 0x50618d84c08243) (w 0x516267815302cd 0xba0abc30b093d 0x11340e8402f8056 0x3c602780f082cb)) (q (w 0x6761d7804f01e5 0x5060ba81730281 0xeba0b9c049085d 0xdc024854101de) (w 0x424086819c81df 0x46c27b41758202 0x68c0948340833b 0x18a0b0c24502c2))) (q (q (w 0x7c28d41a1895a 0x69610d81d68347 0x9ca0e2c1b904bd 0x10240e741d7853a) (w 0x6c00b809483b3 0x6b41028254812b 0xbcc151830283cb 0x7b60f684fa83d3)) (q (w 0x34a0fac21705e1 0xd3c1b3805f0026 0x4bc0618365016a 0x7c24340138266) (w 0x2d601e853e80bf 0x5a20fec1b705ad 0x69c015420782b2 0x6c00b83488057)))))) (q (q (q (q (q (w 0x6e11b8338802f 0x4d20d3c50f03a5 0x924021413581b6 0x65c0b34043858e) (w 0x65e11981ab0666 0x84611981ab049d 0x11e0238483039d 0x128a05dc0bb04dd)) (q (w 0x8d41b941cf846e 0x85619f83be8427 0x139a10ec2cb04ad 0x2bc1d6421f803e) (w 0x4e418283bd043e 0x9cc14082cd029e 0x2be17e82710506 0x2ba0e5c1cb0859))) (q (q (w 0x4340b240af853a 0x1042834165841a 0x4fc22083ac841b 0xa1c28982a1029e) (w 0x13f2110c477058a 0x13b40e8422382ea 0xbac0e581bb02ee 0xecc07781bd076a)) (q (w 0xed417b84a10086 0x144a021c31700d6 0x74614a81cb8522 0x88619882210775) (w 0x80c00b81b102d9 0x14fc29481d50382 0xe241618159007a 0xdcc0b7836106fa)))) (q (q (q (w 0x50c20d8261028a 0x7dc29d403d827e 0x5940ea8397073a 0x80c1db82450a7e) (w 0x138c1cb414383aa 0x1c404281f7048a 0x9fc097844f076e 0x1241d780f30202)) (q (w 0x3ca0a1c143006e 0x1240e683af06f2 0x111a079c139006e 0x91429d41b186ee) (w 0x6c40fb8203076e 0x14fc0b28397073a 0xf41dc813901e6 0x50c19881d10442))) (q (q (w 0xf602183bf0236 0x7ac12280e70739 0x4bc1db80710102 0xf41d981750446) (w 0xf602183bf0236 0x6f41d981750339 0x10c1df803d076a 0x11c0ea403d8762)) (q (w 0x1c606484a4808f 0x76201cc2930071 0x7c04a40c9827e 0x39e0b08162812b) (w 0x33a079c2ab0a45 0x7cc19240cf8216 0x4441ff410b861e 0x58615181ee8287))))) (q (q (q (q (w 0x58e0c981910949 0x12a20b2c2990a29 0x126c13441918516 0x7fc10580cc8327) (w 0x6c603b848c833b 0x4f609e844902d9 0x96a0dec05d03cd 0x7428c407580ea)) (q (w 0x94c05c840e839b 0x125c20c812502fa 0x1f409883930036 0x82422f401b8246) (w 0xb8a03ec1430222 0x36c01840b98092 0x49624783ae8063 0x80c07a810104fd))) (q (q (w 0x44e08983ae81eb 0x9604580db0049 0xb8416f826508a5 0x8dc00d41318092) (w 0x50e08484608037 0x2da0bec1fb04a1 0x142040c0810082 0x13c1d7405181c2)) (q (w 0x2de08f83ae809f 0xeba051c0a3075d 0x3c41d740938126 0x3c607a83ae81c3) (w 0x118207ac01d0419 0x446088804103ee 0x101a08fc1c902ed 0x8fc09381bd02a2)))) (q (q (q (w 0x11d411d846d0816 0x7260058350824f 0xd341b880710831 0x8441c18385098a) (w 0x3e2038c31f0562 0x8e405c41d185fe 0x6b40b340b98092 0x2c1a2413b8276)) (q (w 0xda409d835702da 0x140e0849b013a 0x8440648429017e 0x9ba002c4890856) (w 0x7e424d83590a42 0x1354196400b8402 0x2ea04ec30b05b2 0xe0c0d340bb817e))) (q (q (w 0x2740cb835f0016 0x122418e81f70402 0x752005c0bb0202 0x1618e800b000a) (w 0x65a005c51f0191 0x9bc136849b05b2 0xb7c0cb8192813b 0x27407181d305b6)) (q (w 0x2ec002800b0402 0x752002c489063a 0x52423c400b863e 0x2ee10c819e813b) (w 0x58c15f823d0331 0x14e1468052817f 0x5b40b380030391 0x32626b83ac8007))))))) (q (q (q (q (q (q (w 0xeb209dc48105a5 0x35c1d640b38166 0x20406180de82c7 0x18c0998009025e) (w 0x26020810700d2 0x20607c803d0255 0x30e120824302ed 0xe5c0d4801d02d9)) (q (w 0x5d41d881c504ae 0xaac190852303ee 0x30c0a481eb04e2 0xb4206fc30d0272) (w 0x5c415b81850592 0xeec14883c101be 0x139206fc161077a 0x46408280e7007a))) (q (q (w 0x91423381490282 0x39e0b083bd05ee 0xbec14081f70439 0xefc1e080df0a3a) (w 0x30c13882ab08a2 0x37e233814903d6 0x37e06f82f501cd 0x87c0a782ff0231)) (q (w 0xeb409c81470186 0x5841de80df054a 0x67405a816e81cf 0x33205ac04706c6) (w 0x3bc29f81d3037e 0xc5205ac0b5077e 0x9c1df819d0362 0x56402380b50762)))) (q (q (q (w 0x5e42588169031e 0x7c07383b30292 0xa9414e83ad0776 0x92c09c80df0512) (w 0xfc408d81d0808f 0x2d611282450782 0x52c10b81eb04ae 0x37e02382bd029a)) (q (w 0x7d4080852f0761 0x37c1df80bb004e 0x7ac10b84f90782 0x11c0a6814b057a) (w 0x2ee26b83bc808f 0xeb2000c00101fa 0x5e409340df8072 0xed40a38001077e))) (q (q (w 0x37c14f4001808e 0x3b206fc1f109f6 0x4e406f83bd007a 0x11c1da80010782) (w 0x11c00083c10a5a 0xeec0aa821e8003 0xa9414e83bd075a 0xeea06fc1390546)) (q (w 0x87c0a781550722 0x4e41d6846f077a 0xdd402383b501be 0x52c02383b501be) (w 0x40a540e78002 0x9c207cc1e901db 0xefc0ba80df01e6 0xef2035c3b100d6))))) (q (q (q (q (w 0x11c1da806b01f2 0xc0a035c0ed01ce 0x50206fc2a305da 0xf4272817705f2) (w 0x1ac1e080df077a 0x16c00080e701da 0xe72000c047076a 0x4cc004810108d6)) (q (w 0x32c06b83b10112 0xae2004c001076e 0x240a582bd02e2 0x26c0c882ab029a) (w 0xee409c83bb0802 0x8a408e834c8013 0xf6159849b0706 0xf40bf818304a9))) (q (q (w 0xf604480c50336 0x28a004c009077d 0x2f41d68009007a 0x9840c884010966) (w 0xf041dc81390776 0xedc1da814d0942 0xeb2004c3bf0002 0x40408a82a1071a)) (q (w 0x4e406d818903fa 0x106424a8406807b 0xec409184f1066a 0x65c0bc8397007a) (w 0x4840a5830b097e 0x4e4004827905f6 0x53425083c10772 0xefc00083b7076a)))) (q (q (q (w 0x13cc0b440098a92 0x53c1cb821f075a 0xedc09c8283097e 0x12cc1d6403d8002) (w 0xbec01e82a1008f 0x152400083b7076a 0x20c008849880b7 0x1ae07080d50a6a)) (q (w 0x1f41ce808b005d 0x62c00083b700d6 0x5f2017c0d902e2 0xd9c1b0806b8216) (w 0x3140ba813301a6 0xbc1d8408b8112 0x100405e814d0116 0x51415e84a9055a))) (q (q (w 0x12fc1cb814b04c2 0xedc1dc83bb0272 0x16c25983ad0002 0x41db80090a92) (w 0xedc0f680468013 0x241de814d0002 0xbe2538009876a 0x8c411d806f0729)) (q (w 0xb04023c07b00ba 0x41db813902f2 0xeea02dc0090296 0xa241dc8477051a) (w 0xef407f854680df 0x16c144806f005e 0x2600083b70012 0x148c0ba83750761)))))) (q (q (q (q (q (w 0x11441df829b075a 0xa2400482710556 0xeec14980c8805f 0xbe01783bd05de) (w 0x80c28e82ab04e1 0x41db802f0766 0x241448451077e 0x2413181ca805f)) (q (w 0x136c1e0405b805e 0x2402d83bd005e 0xd0c01c83b4805f 0xa8c17783bb0272) (w 0x52426b83ad0012 0x16e00482a308ce 0x80c078804903a9 0x22427483b080df))) (q (q (w 0x3bc02f849d073a 0xad404e83ad030e 0x41db83bf0a72 0xecc03783b30012) (w 0x17e00083b70272 0xbc14e82fd0079 0xf602d83bd0012 0x11400b820706a1)) (q (w 0x5bc1b9847d0076 0x148c10281fb0202 0xdc18680e50a3a 0xec4094813480df) (w 0x22602f810102ea 0x5c126800f00cd 0x5bc1b9800306a2 0xc9c0a2820503f6)))) (q (q (q (w 0xe74044832305b2 0xe5c01d8041008a 0xaac03783c1097e 0xedc017803d0776) (w 0xdc29a81390002 0x88c17f84fe8007 0x116c08980550762 0xedc104824d073a)) (q (w 0x3e1d6805f0002 0xff419281570781 0x71c23e8101001e 0x140c212400f80be) (w 0xe1c0b781fb061e 0x3c01d804506a2 0xed40a98159035a 0xeb401c821f0962))) (q (q (w 0xeec0018271054a 0xedc09c8037007a 0x98c02d83bd0002 0xeb2001c02f0012) (w 0x9c40bf82a50962 0xf0428e82ab00e2 0x118408780890206 0x2425f839704c6)) (q (w 0x1f41ce8139005e 0x127202ac001076e 0x5b2037c4b1049a 0x2c40088069049a) (w 0x1bc1d682a501b2 0x2425f839700aa 0x41db8139005e 0x1be10480e080ab))))) (q (q (q (q (w 0xec41558175064d 0x1c6152837504e2 0xed4041804f001d 0xeb401c84b1093a) (w 0xeec02a806f00e2 0x17c0178139007a 0xc00083b70012 0x122c01682c88007)) (q (w 0x3e06d854b05a6 0x6a4007801b0761 0x8c25f84b1072e 0x1b41d684a10782) (w 0xefc10a8539056a 0x17c01781390006 0xef400083b70012 0x12cc1db400180b6))) (q (q (w 0x40ef85110007 0x3f41da4009875a 0x26004800108f2 0x3bc1d880790939) (w 0xefc1d680090766 0x364155813a8013 0xb7c1cb82690372 0x4fc294853f05b6)) (q (w 0x144409183b301de 0xee402183c10a92 0xeda007c00108f2 0x10c1e0800f0036) (w 0x2ec1df83b10012 0x1b405d400f8012 0x261df8009001e 0x83a007c2a706e9)))) (q (q (q (w 0xdec0cd82550452 0x21c07a81af0862 0x45c1a5401b84c2 0xa3c0d0402381ae) (w 0xe5c011839d0082 0xdd415083bb0036 0x3c1de806d0a92 0x423c83b90146)) (q (w 0x2401383b7025a 0x3f4259401b877e 0xedc1d6800108f2 0xefc00d83b3004e) (w 0x5cc052401b8012 0x4fc00280348047 0x28c00783bd0a92 0xee400d8023075a))) (q (q (w 0xedc096800108f2 0x105c1df8009004e 0x13c1d940058012 0x3e0dc80308013) (w 0x2aa00dc1b70049 0x404940238532 0x9e14582c2804b 0x4f2016c15b017d)) (q (w 0xa941d6402f852a 0xf615083ac8063 0x9ca021c0d90759 0xb74231404f8062) (w 0xaac193832303ee 0x12b40d1405584ea 0x30c29d802080b7 0x80c0b183b70166))))))))) (q (q (q (q (q (q (w 0x34422383b103ee 0x12c1ce82b70092 0xc400082770556 0xd2010c00500b6) (w 0x12409f80530016 0x99c0058524806b 0x4c429980490172 0x841dc80050a92)) (q (w 0xeec01a80048017 0xef401083b905de 0x86183800b8016 0x59406e800d055d) (w 0x7c04b843d0046 0x2a404f83ba801b 0x43c08180e3053a 0x341dc805504e6))) (q (q (w 0x7c24e845b0076 0xa6c00c81c70002 0xef4002800b0766 0x6540b5400d8042) (w 0x38c03580570356 0xa5403480670302 0x26c01083bd000a 0x5c03582128033)) (q (w 0x8e002803b01c6 0x15a01ac22b00ad 0x18c01a825103f6 0x8c11a8035800a) (w 0x9aa00cc0190136 0x3a407582e1063e 0x8c01b84b48047 0xecc000825503ee)))) (q (q (q (w 0xa540f280190016 0x1260028021077a 0xec00b805700cd 0x8c00bc373008a) (w 0xa540f2801903f6 0x6ac0028021077a 0xa1401a40198092 0x64128822b002e)) (q (w 0xa540f280490356 0x5e01083bd000a 0x3400b804f0771 0x772006c07b0002) (w 0x4028839d0222 0xecc00683b703d6 0x7ac0d280050016 0xecc0e3800d076e))) (q (q (w 0x145a005c0010016 0x7741cb8037003a 0x36000821b038a 0xe7400584e10769) (w 0x7dc0a1400d801a 0x1441ce81dd0082 0x341d88001000a 0x86c23d81dc802f)) (q (w 0x400683b1002e 0xed2006c00b076a 0xaea00bc00b0716 0xac16a82d30062) (w 0x6c0b181b9001e 0x1dc008801f072e 0x13840318065073a 0xc7400b83b100ba))))) (q (q (q (q (w 0x3e00583b5000a 0xb7c0a884cb0729 0x14ec11281e3037a 0x17411d81cd072e) (w 0xa5400583b5000a 0xe7402280178772 0x7c41de800f0082 0x1d41dd4019801a)) (q (w 0x9cc13a81d7059e 0x23c00c81db0376 0xdc00583b50002 0x660078041073a) (w 0x6ec1f781d70775 0x14084800100aa 0x89400b800b076a 0x1041ce804504b6))) (q (q (w 0xef400c83b1001e 0xe5a00bc00d03e2 0x37200dc08d05ce 0x4c14a8311097a) (w 0x21406780c10772 0x47c1cb8055003a 0x6a40d981b50372 0x3c01d80450002)) (q (w 0x1400c83b10212 0x2c1da81f1077a 0xec400d8017001a 0x3c020839d0032) (w 0x1032006c00b076a 0x2c1da800d0436 0x2c28483b4801b 0x8d2007c00d076e)))) (q (q (q (w 0x3c102804700f6 0xedc00583b5000a 0x2c056400d801a 0xef2005c00d0766) (w 0x3241de400d894e 0xed42088002801f 0xe1de800f001a 0x202006c0790761)) (q (w 0xa2007c00305fe 0x4dc019818d0226 0x2c007809104b6 0xe5c02181b90022) (w 0x2d4257801f003a 0x44c21f400f800a 0x1cc03b839d072e 0x3c006800f0016))) (q (q (w 0x434004847c801b 0xc9400580050202 0x110c1e0850d0616 0x71c0058005004a) (w 0x341db807b0766 0x940e784168013 0x14005800d076e 0xee2004c0090762)) (q (w 0x2c000804f016e 0x2400683b7000a 0x341db81df0966 0xa006c0ad0013) (w 0x240af400f852a 0x5741c74011807a 0x55406380270386 0x1fc026401380b2)))))) (q (q (q (w 0x5bc1aa84dd00ca 0x3dc0f080cd06de 0x2540b584cf0026 0x55402c84cb014e) (w 0xeec130800d0016 0xed4002800f0022 0xec2007c0030012 0xed4030847f09de)) (q (w 0xee4007801f0012 0x2418940118782 0x78404c84228027 0x9840508059005a) (w 0x7c01780130776 0x241da80050022 0x161dc800f0006 0x5424e800700cd))) (q (w 0x1e00f8079007e 0xec409280fb0739 0xe40b5817b000e 0x98c05783bb02aa) (w 0x341d9829b003e 0x40058005009e 0x18009076a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885740 : (runProg 5 (evenMask 217) (s1885740,get4 s1885740 0) p1885740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h12 h15 h28 h36 h44 h58 h59 h64 h76 h81 h91 h92 h100 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u79 := (R u15 Z724 15)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s1885740 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2340,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 Z789 12),(R (R Z2642 u83 83) u113 113),(R u12 Z789 12),(R u12 Z789 12)⟩,⟨Z1500,Z3052,Z1500,Z1500⟩,⟨(R u37 Z1910 37),Z3756,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100),Z2372,(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100),(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100)⟩,⟨Z946,(R u120 Z2680 120),Z946,Z946⟩,⟨Z1562,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1562,Z1562⟩,⟨(R u101 Z1986 101),Z3944,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R u12 Z471 12),Z2409,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u21 Z1130 21),(R (R Z2829 u53 53) u56 56),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u36 Z1728 36),(R Z3261 u128 128),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u57 Z2074 57),(R u81 Z4016 81),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79),(R u57 Z2490 57),(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79)⟩,⟨Z1288,(R u57 Z2927 57),Z1288,Z1288⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z3519,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨(R (R (R Z2191 u44 44) u59 59) u171 171),Z4130,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2345,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u12 Z796 12),Z2647,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨Z1513,(R (R (R Z3104 u92 92) u122 122) u128 128),Z1513,Z1513⟩,⟨(R u101 Z1937 101),Z3820,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z2385,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2697 u100 100),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u91 Z1586 91),(R (R Z3205 u122 122) u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2011,Z3958,Z2011,Z2011⟩⟩,⟨⟨(R u12 Z475 12),Z2425,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u21 Z1144 21),(R (R Z2858 u87 87) u117 117),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z3321,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨(R u121 Z2096 121),Z4031,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R Z2562 u58 58) u178 178),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2940 121),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u164 164),Z3613,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R u36 Z1842 36) u44 44) u164 164)⟩,⟨Z2217,Z4147,Z2217,Z2217⟩⟩⟩,⟨⟨⟨Z141,Z2358,Z141,Z141⟩,⟨Z823,(R u36 Z2655 36),Z823,Z823⟩,⟨Z1519,(R u57 Z3112 57),Z1519,Z1519⟩,⟨(R u37 Z1960 37),Z3854,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z404,(R u15 Z2389 15),Z404,Z404⟩,⟨(R (R Z1038 u82 82) u83 83),(R (R Z2776 u53 53) u56 56),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3211,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R Z2035 u56 56),(R u81 Z3988 81),(R Z2035 u56 56),(R Z2035 u56 56)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨Z1199,(R (R u120 Z2906 120) u128 128),Z1199,Z1199⟩,⟨(R u36 Z1770 36),Z3327,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R (R Z2140 u44 44) u58 58) u170 170),Z4042,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩⟩,⟨⟨Z777,(R (R (R Z2589 u82 82) u113 113) u122 122),Z777,Z777⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R u121 Z3028 121),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1889 101),Z3663,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2261⟩⟩,⟨⟨⟨(R u12 Z155 12),Z2367,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z899,(R u36 Z2663 36),Z899,Z899⟩,⟨Z1545,(R u121 Z3137 121),Z1545,Z1545⟩,⟨(R u37 Z1971 37),Z3907,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u12 Z460 12),Z2394,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u21 Z1078 21),(R u120 Z2793 120),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1712,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1712,Z1712⟩,⟨(R u120 Z2057 120),(R u81 Z4002 81),(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨(R u12 Z516 12),(R Z2484 u128 128),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u120 Z1227 120),(R u57 Z2923 57),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u36 Z1775 36),Z3496,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R Z2166 u122 122),Z4076,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩,⟨⟨(R u15 (R u12 Z783 12) 15),Z2594,(R u15 (R u12 Z783 12) 15),(R u15 (R u12 Z783 12) 15)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),(R u121 (R u91 Z3038 91) 121),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92)⟩,⟨Z1905,Z3670,Z1905,Z1905⟩,Z2330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2341,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u12 Z790 12),(R (R Z2644 u83 83) u113 113),(R u12 Z790 12),(R u12 Z790 12)⟩,⟨Z1507,(R (R Z3099 u122 122) u128 128),Z1507,Z1507⟩,⟨(R u37 Z1913 37),Z3810,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100),Z2374,(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100),(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100)⟩,⟨(R (R Z957 u17 17) u27 27),(R u120 Z2684 120),(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨(R u15 Z1563 15),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R u101 Z1996 101),Z3950,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u12 Z472 12),Z2413,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u21 Z1131 21),(R (R Z2830 u53 53) u56 56),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1729,(R Z3262 u128 128),Z1729,Z1729⟩,⟨(R u57 Z2076 57),Z4017,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2541,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z1305,(R u57 Z2928 57),Z1305,Z1305⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3521,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R (R (R Z2193 u44 44) u59 59) u171 171),Z4132,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z2193 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2346,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z817,Z2649,Z817,Z817⟩,⟨Z1515,Z3105,Z1515,Z1515⟩,⟨(R u101 Z1938 101),Z3821,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u87 87),(R u15 Z2386 15),(R (R (R (R Z352 u67 67) u69 69) u79 79) u87 87),(R (R (R (R Z352 u67 67) u69 69) u79 79) u87 87)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2753,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R Z3207 u122 122) u128 128),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨(R u36 Z2016 36),Z3960,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩,⟨⟨Z478,Z2435,Z478,Z478⟩,⟨Z1182,(R u120 Z2888 120),Z1182,Z1182⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z3322,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨(R u121 Z2102 121),Z4033,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93),(R (R Z2563 u58 58) u178 178),(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),Z3632,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩,⟨Z2250,Z4151,Z2250,Z2250⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z2359,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z824 u76 76) u79 79),(R u36 Z2657 36),(R (R Z824 u76 76) u79 79),(R (R Z824 u76 76) u79 79)⟩,⟨Z1538,(R u57 Z3117 57),Z1538,Z1538⟩,⟨(R u37 Z1961 37),Z3866,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z405,Z2390,Z405,Z405⟩,⟨(R (R Z1041 u82 82) u92 92),(R (R Z2777 u53 53) u56 56),(R (R Z1041 u82 82) u92 92),(R (R Z1041 u82 82) u92 92)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨(R u120 Z2045 120),(R u81 Z3996 81),(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R Z1205 u56 56),(R (R u120 Z2909 120) u128 128),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u36 Z1771 36),Z3328,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R (R Z2141 u44 44) u58 58) u170 170),Z4043,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R u15 (R u12 Z778 12) 15),(R (R (R Z2591 u82 82) u113 113) u122 122),(R u15 (R u12 Z778 12) 15),(R u15 (R u12 Z778 12) 15)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u121 (R u91 Z3029 91) 121),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u101 Z1891 101),Z3665,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u37 Z2278 37)⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z2368,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨Z903,(R u36 Z2667 36),Z903,Z903⟩,⟨Z1553,(R u121 Z3143 121),Z1553,Z1553⟩,⟨(R u37 Z1972 37),Z3908,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u12 Z462 12),(R u15 Z2395 15),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u21 Z1081 21),(R (R Z2804 u86 86) u117 117),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u36 Z1723 36),(R Z3258 u128 128),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2064,(R u81 Z4004 81),Z2064,Z2064⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z2485 u128 128),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u120 Z1228 120),(R u57 Z2924 57),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1782,Z3501,Z1782,Z1782⟩,⟨(R Z2168 u122 122),Z4078,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩,⟨⟨(R u15 (R u12 Z784 12) 15),(R (R Z2615 u59 59) u179 179),(R u15 (R u12 Z784 12) 15),(R u15 (R u12 Z784 12) 15)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),(R u121 Z3039 121),(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,⟨(R u37 Z1906 37),Z3689,(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2343,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u12 Z794 12),(R Z2645 u83 83),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨Z1511,(R (R (R Z3100 u92 92) u122 122) u128 128),Z1511,Z1511⟩,⟨(R u101 Z1932 101),Z3816,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z288,Z2382,Z288,Z288⟩,⟨Z989,(R u120 Z2686 120),Z989,Z989⟩,⟨(R u15 Z1569 15),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u101 Z1998 101),Z3953,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u12 Z473 12),Z2414,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u21 Z1133 21),(R u120 Z2837 120),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R Z1737 u33 33),Z3317,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u57 Z2080 57),Z4026,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2551,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2935 121),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u36 Z1825 36),Z3524,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2194 u44 44) u59 59) u171 171),Z4138,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z2194 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2348,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z818,(R u36 Z2650 36),Z818,Z818⟩,⟨Z1516,(R u57 Z3106 57),Z1516,Z1516⟩,⟨(R u101 Z1940 101),Z3823,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨Z402,Z2387,Z402,Z402⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),Z2770,(R (R (R Z1036 u82 82) u83 83) u92 92),(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨Z1606,(R Z3209 u122 122),Z1606,Z1606⟩,⟨(R u36 Z2022 36),(R u81 Z3982 81),(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩,⟨⟨Z484,Z2450,Z484,Z484⟩,⟨Z1193,(R u120 Z2889 120),Z1193,Z1193⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z3323,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨Z2135,Z4039,Z2135,Z2135⟩⟩,⟨⟨Z700,(R (R Z2565 u58 58) u178 178),Z700,Z700⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R u121 Z3026 121),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u164 164),Z3641,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u36 Z1844 36) u44 44) u164 164)⟩,⟨Z2252,Z4153,Z2252,Z2252⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z2361,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z896,(R u36 Z2661 36),Z896,Z896⟩,⟨Z1539,(R u57 Z3118 57),Z1539,Z1539⟩,⟨(R u37 Z1969 37),Z3868,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u1 Z408 1),(R u15 Z2391 15),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2790 120),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1656 u128 128),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 Z2051 120),(R u81 Z3998 81),(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨Z512,(R (R (R Z2461 u44 44) u64 64) u176 176),Z512,Z512⟩,⟨Z1225,(R (R u120 Z2910 120) u128 128),Z1225,Z1225⟩,⟨(R u36 Z1773 36),Z3417,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R Z2143 u44 44) u58 58) u170 170),Z4047,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R u15 Z781 15),(R (R (R Z2592 u82 82) u113 113) u122 122),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R u121 Z3036 121),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R u101 Z1895 101),Z3666,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2325⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z2370,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z904 u17 17),(R u120 Z2674 120),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1557,Z3158,Z1557,Z1557⟩,⟨(R u37 Z1974 37),(R u81 Z3942 81),(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R u12 Z463 12),Z2399,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u21 Z1083 21),Z2806,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u36 Z1724 36),(R Z3259 u128 128),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2067 57),(R u81 Z4012 81),(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z2486 u128 128),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u57 Z1242 57),(R u57 Z2925 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1785,Z3505,Z1785,Z1785⟩,⟨(R Z2169 u122 122),Z4114,(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩,⟨⟨(R u15 Z787 15),(R (R Z2616 u59 59) u179 179),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),(R u121 (R u91 Z3040 91) 121),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92)⟩,⟨(R u37 Z1907 37),Z3690,(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2344,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u12 Z795 12),(R (R Z2646 u83 83) u113 113),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨Z1512,(R (R (R Z3101 u92 92) u122 122) u128 128),Z1512,Z1512⟩,⟨(R u101 Z1936 101),Z3817,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z2383,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z990,(R u120 Z2691 120),Z990,Z990⟩,⟨(R u15 Z1573 15),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u101 Z2000 101),Z3954,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R u12 Z474 12),Z2416,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u21 Z1142 21),(R u120 Z2840 120),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1755,Z3318,Z1755,Z1755⟩,⟨(R u121 Z2093 121),Z4027,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2560,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2937 121),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u164 164),Z3546,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u36 Z1839 36) u44 44) u164 164)⟩,⟨(R (R (R Z2195 u44 44) u59 59) u171 171),Z4145,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z2195 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2354,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z819,Z2651,Z819,Z819⟩,⟨Z1518,(R u57 Z3111 57),Z1518,Z1518⟩,⟨(R u37 Z1959 37),Z3825,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z403,Z2388,Z403,Z403⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z2771,(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z3210 u122 122) u128 128),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨(R u36 Z2029 36),(R u81 Z3984 81),(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩,⟨⟨Z504,(R (R (R Z2456 u44 44) u64 64) u176 176),Z504,Z504⟩,⟨Z1196,(R u120 Z2897 120),Z1196,Z1196⟩,⟨Z1765,Z3325,Z1765,Z1765⟩,⟨(R (R (R Z2138 u44 44) u58 58) u170 170),Z4040,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩⟩,⟨⟨Z723,(R (R Z2567 u58 58) u178 178),Z723,Z723⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u121 Z3027 121),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3661,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,Z2255⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z2366,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨Z898,Z2662,Z898,Z898⟩,⟨Z1542,(R u121 Z3132 121),Z1542,Z1542⟩,⟨(R u37 Z1970 37),(R u81 Z3899 81),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z459,(R u15 Z2392 15),Z459,Z459⟩,⟨(R u21 Z1077 21),(R u120 Z2791 120),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R Z1658 u92 92) u128 128),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨(R u120 Z2053 120),(R u81 Z4000 81),(R u120 Z2053 120),(R u120 Z2053 120)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z2482 u128 128),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u120 Z1226 120),(R (R u120 Z2911 120) u128 128),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u36 Z1774 36),Z3488,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2164 u122 122),Z4049,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩,⟨⟨(R u15 (R u12 Z782 12) 15),(R (R Z2593 u82 82) u122 122),(R u15 (R u12 Z782 12) 15),(R u15 (R u12 Z782 12) 15)⟩,⟨(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),(R u121 Z3037 121),(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3668,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,Z2329⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z2371,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z943,(R u120 Z2678 120),Z943,Z943⟩,⟨(R u15 Z1561 15),Z3178,(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨(R Z1983 u167 167),Z3943,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨(R u12 Z470 12),(R u15 Z2401 15),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u21 Z1085 21),Z2823,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u36 Z1726 36),(R Z3260 u128 128),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2070 57),(R u81 Z4014 81),(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u12 Z521 12),(R Z2487 u128 128),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u57 Z1245 57),(R u57 Z2926 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3517,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨Z2170,Z4125,Z2170,Z2170⟩⟩,⟨⟨(R u12 Z788 12),(R (R Z2618 u59 59) u179 179),(R u12 Z788 12),(R u12 Z788 12)⟩,⟨(R u91 (R (R Z1393 u83 83) u89 89) 91),(R u121 (R u91 Z3041 91) 121),(R u91 (R (R Z1393 u83 83) u89 89) 91),(R u91 (R (R Z1393 u83 83) u89 89) 91)⟩,⟨(R u37 Z1908 37),Z3746,(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2335⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885740 ok1885740)
