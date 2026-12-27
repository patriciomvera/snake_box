import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318390276241) (lf 15101305051) (lf 3227955)) (node (lf 918828891648401540) (lf 68723839311925) (lf 60480052543558) (lf 109962437656616)) (node (lf 15101075617) (lf 1026932878649892996) (lf 9445818464107210014896) (lf 138554572243056)) (node (lf 8560081976655523119240) (lf 62128917192721) (lf 1148555360443678942) (lf 8560081976655523119240))) (node (node (lf 13221568645) (lf 12550840499) (lf 69825498701911) (lf 3178845)) (node (lf 945853788618670227) (lf 16980123837) (lf 128108608430249) (lf 105565330604086)) (node (lf 99517145063557) (lf 117661167575174) (lf 2056419) (lf 99517145063557)) (node (lf 4094009381) (lf 14698586323) (lf 3162371) (lf 4094009381))) (node (node (lf 13355901063) (lf 1499191) (lf 53332622835744) (lf 3187075)) (node (lf 963870385950048390) (lf 1432213955031810094) (lf 1639378441399468076) (lf 131954281152576)) (node (lf 10846928735012546469894) (lf 8560262138234951729288) (lf 1702429936701104186) (lf 10846928735012546469894)) (node (lf 401455) (lf 51682885648454) (lf 3293453) (lf 401455))) (node (node (lf 9731907717) (lf 106115288703145) (lf 59930162520101) (lf 1376296)) (node (lf 14832607387) (lf 55530236715013) (lf 8523735143) (lf 125358687682646)) (node (lf 22542605918217) (lf 909393) (lf 141304224768189) (lf 22542605918217)) (node (lf 35737416605737) (lf 14564384969) (lf 3260709) (lf 35737416605737)))) (node (node (node (lf 1106053) (lf 132503030833297) (lf 123709890928845) (lf 3309885)) (node (lf 2951695233922430500872) (lf 11658900736126696767532) (lf 131407143297191) (lf 131952670539816)) (node (lf 1351717) (lf 6912811079) (lf 9445818463007429755056) (lf 1351717)) (node (lf 385069) (lf 132506252353741) (lf 141304358904033) (lf 385069))) (node (node (lf 882795696314450053) (lf 12550824083) (lf 140202833862875) (lf 3162467)) (node (lf 151738241925124) (lf 16980091053) (lf 132506789159081) (lf 123157516910646)) (node (lf 125905692565637) (lf 44535120437257) (lf 1859763) (lf 125905692565637)) (node (lf 7315365933) (lf 1744981) (lf 3252619) (lf 7315365933))) (node (node (lf 40133315338247) (lf 828762948696850582) (lf 8302034753247350751392) (lf 1179664)) (node (lf 14563860617) (lf 4362575905) (lf 139104396091597) (lf 117661166649416)) (node (lf 96218610196615) (lf 1786060) (lf 17114816731) (lf 96218610196615)) (node (lf 909359) (lf 119311441649815) (lf 3293461) (lf 909359))) (node (node (lf 110512261111941) (lf 864792845495992488) (lf 59380406698020) (lf 1638472)) (node (lf 120958896783500) (lf 1459221260487139332) (lf 140203907735727) (lf 125359358771296)) (node (lf 22542538801160) (lf 909407) (lf 1153060609606779068) (lf 22542538801160)) (node (lf 35737416572945) (lf 15101272265) (lf 3227943) (lf 35737416572945)))) (node (node (node (lf 1089541) (lf 1466419) (lf 15101305037) (lf 3277119)) (node (lf 7674638256168252850312) (lf 12685107381) (lf 9076843046387410583718) (lf 105565196386356)) (node (lf 55528894308389) (lf 56629748359175) (lf 811091) (lf 55528894308389)) (node (lf 1433773) (lf 132505178546321) (lf 141304224686273) (lf 1433773))) (node (node (lf 2617434119) (lf 4094074917) (lf 139653010940122) (lf 3178861)) (node (lf 1252030384766599174) (lf 4362526767) (lf 1080992018976014504) (lf 138550679928886)) (node (lf 1368103) (lf 43985364631560) (lf 17114783959) (lf 1368103)) (node (lf 12684992677) (lf 50583239802948) (lf 3326211) (lf 12684992677))) (node (node (lf 40134926016521) (lf 1107986675685179542) (lf 9445746396616225063072) (lf 109960827043856)) (node (lf 101165808402568) (lf 869298094524989600) (lf 139104127590573) (lf 131954818023496)) (node (lf 127004935774343) (lf 14832738501) (lf 68727732019293) (lf 127004935774343)) (node (lf 11745419407) (lf 9076798002144061571222) (lf 3293463) (lf 11745419407))) (node (node (lf 7379454313395251101828) (lf 1007675) (lf 130307497435301) (lf 1867876)) (node (lf 158333969637392) (lf 125908377215173) (lf 139654084812974) (lf 139653010145376)) (node (lf 92919941079177) (lf 1712209) (lf 69827176546398) (lf 92919941079177)) (node (lf 91882494649641645491191824) (lf 14967070931) (lf 3195179) (lf 91882494649641645491191824)))) (node (node (node (lf 303109) (lf 3959873587) (lf 16980353237) (lf 3195205)) (node (lf 417811) (lf 12953559221) (lf 128108608659657) (lf 126455917625396)) (node (lf 10773348927599370608644) (lf 127008023060679) (lf 2056439) (lf 10773348927599370608644)) (node (lf 1417261) (lf 1728595) (lf 1157564759124345024) (lf 1417261))) (node (node (lf 11208302727) (lf 103366442524850) (lf 53332689952801) (lf 3309933)) (node (lf 12282159239) (lf 8523276335) (lf 68727060930605) (lf 117660629778496)) (node (lf 30239321546759) (lf 119310502109321) (lf 16577650871) (lf 30239321546759)) (node (lf 15906218125) (lf 120960574963908) (lf 3293449) (lf 15906218125))) (node (node (lf 9731907719) (lf 12416639157) (lf 15504023779) (lf 126453501706256)) (node (lf 972878685320429704) (lf 1153027619828400288) (lf 1957999) (lf 123159530176596)) (node (lf 819750800968704134) (lf 15906480269) (lf 68727664902236) (lf 819750800968704134)) (node (lf 35737416622121) (lf 123709622509781) (lf 3277089) (lf 35737416622121))) (node (node (lf 11611021453) (lf 35738222026805) (lf 1062975421309026468) (lf 2080894)) (node (lf 1581217) (lf 117111747289221) (lf 62129789829168) (lf 139653278580836)) (node (lf 97318121808009) (lf 6510223377) (lf 1153061709118619886) (lf 97318121808009)) (node (lf 106114751783057) (lf 191323345518685) (lf 3326251) (lf 106114751783057))))) (node (node (node (node (lf 155653) (lf 132503030833321) (lf 139103053766869) (lf 3178813)) (node (lf 11678113926) (lf 68723839311917) (lf 60480052543526) (lf 117659019165736)) (node (lf 12953329809) (lf 1026937276964839556) (lf 8892402629997261095088) (lf 139654083887216)) (node (lf 8560118005452542083208) (lf 123709085556937) (lf 141304359002353) (lf 8560118005452542083208))) (node (node (lf 11074117765) (lf 12148170899) (lf 8523620447) (lf 3293533)) (node (lf 5704687635) (lf 12685058221) (lf 132506789388489) (lf 109963377180726)) (node (lf 125906229469349) (lf 126457260597382) (lf 2056403) (lf 125906229469349)) (node (lf 3020201997) (lf 14295916691) (lf 3187075) (lf 3020201997))) (node (node (lf 13356032135) (lf 3691405351) (lf 53332488618016) (lf 3219847)) (node (lf 10805764233) (lf 1432213955031777326) (lf 139104396091621) (lf 138551351017536)) (node (lf 10847144907794660253702) (lf 8560262142083443769480) (lf 17114833147) (lf 10847144907794660253702)) (node (lf 7449485359) (lf 51682885648406) (lf 3178773) (lf 7449485359))) (node (node (lf 92918464454789) (lf 12953526453) (lf 55531981545509) (lf 1474612)) (node (lf 103364831690892) (lf 55531042021381) (lf 69826438291503) (lf 126458199326806)) (node (lf 26940786663433) (lf 778311) (lf 141304224653501) (lf 26940786663433)) (node (lf 26941055115281) (lf 123709622493385) (lf 3309861) (lf 26941055115281)))) (node (node (node (lf 1204357) (lf 132504104607913) (lf 139103322218709) (lf 3162431)) (node (lf 2951695242168969052172) (lf 106115557187765) (lf 9076870068535266394310) (lf 138549740404776)) (node (lf 29140078370853) (lf 4899528711) (lf 1007715) (lf 29140078370853)) (node (lf 483373) (lf 123709085556881) (lf 141304358904001) (lf 483373))) (node (node (lf 1543577607) (lf 1482805) (lf 140202833862871) (lf 3228003)) (node (lf 1237015) (lf 9298023808194401697964) (lf 1080992019110461640) (lf 125356540198966)) (node (lf 125906229436549) (lf 43985364631620) (lf 1728691) (lf 125906229436549)) (node (lf 11879686309) (lf 6241820755) (lf 3260675) (lf 11879686309))) (node (node (lf 40134925950983) (lf 1107986675685277862) (lf 9445746397716005191840) (lf 98965710602256)) (node (lf 14563942537) (lf 4362477601) (lf 139104396091565) (lf 123158724870216)) (node (lf 127005338443943) (lf 14027432133) (lf 17114816699) (lf 127005338443943)) (node (lf 11879702695) (lf 122609976533143) (lf 3326229) (lf 11879702695))) (node (node (lf 11342585993) (lf 499771) (lf 55531914428452) (lf 1736788)) (node (lf 120958896832652) (lf 117111747322053) (lf 140203773452463) (lf 126458870415456)) (node (lf 26391030841352) (lf 778255) (lf 1139548160517701820) (lf 26391030841352)) (node (lf 62126769446953) (lf 1008925627905638600) (lf 3260711) (lf 62126769446953)))) (node (node (node (lf 73733) (lf 3691421747) (lf 16980386013) (lf 3309887)) (node (lf 7674638256168252833928) (lf 139100906021045) (lf 9076870068535266164902) (lf 109963242962996)) (node (lf 55528088969221) (lf 6912925767) (lf 811059) (lf 55528088969221)) (node (lf 1532077) (lf 132506252353681) (lf 141304224555201) (lf 1532077))) (node (node (lf 4764917767) (lf 32988906012708) (lf 139652943790294) (lf 3195245)) (node (lf 1252047976952643590) (lf 8523358263) (lf 1941613) (lf 139650191573046)) (node (lf 30239724216359) (lf 43985364615176) (lf 17114783927) (lf 30239724216359)) (node (lf 11611185293) (lf 990910679573217476) (lf 3350935) (lf 11611185293))) (node (node (lf 9740061023700435124228) (lf 1107986125593821334) (lf 1859683) (lf 116557896908816)) (node (lf 118757994446984) (lf 1153027620096901296) (lf 130307497500845) (lf 138551887888456)) (node (lf 127005875364007) (lf 15906480325) (lf 68727732019261) (lf 127005875364007)) (node (lf 16040452263) (lf 9076770979996205891734) (lf 3178785) (lf 16040452263))) (node (node (lf 147337511018500) (lf 12685107355) (lf 1062977070778040516) (lf 1884262)) (node (lf 158336117121040) (lf 117111478853765) (lf 139654017630382) (lf 126459138850916)) (node (lf 128104447402149) (lf 6510223433) (lf 141304358985967) (lf 128104447402149)) (node (lf 106114751783081) (lf 14967070875) (lf 3244331) (lf 106114751783081)))) (node (node (node (lf 565253) (lf 3691405331) (lf 16980353229) (lf 3227973)) (node (lf 679955) (lf 139101174472885) (lf 128108608659625) (lf 131953475846196)) (node (lf 99517413531813) (lf 118210990497927) (lf 2023651) (lf 99517413531813)) (node (lf 3288703013) (lf 5839167571) (lf 1157564759124213952) (lf 3288703013))) (node (node (lf 13355786375) (lf 101167217918116) (lf 53332555735073) (lf 3342701)) (node (lf 14429642887) (lf 1432179869768663086) (lf 68726792429613) (lf 123158187999296)) (node (lf 56628540153895) (lf 8560262142083443769540) (lf 2056315) (lf 56628540153895)) (node (lf 8707709976289488437388) (lf 120960776315076) (lf 3178765) (lf 8707709976289488437388))) (node (node (lf 11342520455) (lf 106115288719529) (lf 15436906723) (lf 131951059927056)) (node (lf 118759605141640) (lf 9445602263833815416992) (lf 69826572574823) (lf 126458065109076)) (node (lf 1035923583082487942) (lf 8707854109071898083468) (lf 68727664902204) (lf 1035923583082487942)) (node (lf 26941189333009) (lf 14564384981) (lf 3293473) (lf 26941189333009))) (node (node (lf 13758505101) (lf 68723839311931) (lf 1062977070777794724) (lf 98967321215016)) (node (lf 1843361) (lf 125907840311429) (lf 62129789599792) (lf 131956831289446)) (node (lf 128104984289445) (lf 62128917192777) (lf 1153061709118619870) (lf 128104984289445)) (node (lf 132504104607919) (lf 191323345494100) (lf 3178801) (lf 132504104607919))))) (node (node (node (node (lf 155655) (lf 106114751766673) (lf 14832853205) (lf 3244349)) (node (lf 1187857) (lf 68723570810925) (lf 56631426072614) (lf 123156577386536)) (node (lf 15100813457) (lf 1630279) (lf 9445818464107209818288) (lf 139654889193596)) (node (lf 8560118009301034123400) (lf 132505178579145) (lf 141304359002337) (lf 8560118009301034123400))) (node (node (lf 13221601413) (lf 12550856883) (lf 8523604055) (lf 3342685)) (node (lf 5704687621) (lf 139100905971885) (lf 132506789388457) (lf 116560447045686)) (node (lf 125905424130181) (lf 1646665) (lf 2056371) (lf 125905424130181)) (node (lf 7315234853) (lf 14698602707) (lf 3195139) (lf 7315234853))) (node (node (lf 1122313) (lf 3691307031) (lf 123709890896033) (lf 3309947)) (node (lf 12416458903) (lf 1432213954629124142) (lf 132507057823949) (lf 139650862661696)) (node (lf 10847144912193109417990) (lf 8560262142083443753096) (lf 16980599003) (lf 10847144912193109417990)) (node (lf 385063) (lf 47834259308566) (lf 3227925) (lf 385063))) (node (node (lf 11342520453) (lf 12416622761) (lf 59930162274341) (lf 1490998)) (node (lf 120957017735308) (lf 1459212463588810756) (lf 140203907735783) (lf 131955757547606)) (node (lf 26940786647049) (lf 909383) (lf 1153060609606910172) (lf 26940786647049)) (node (lf 62125695672361) (lf 15101272277) (lf 3326245) (lf 62125695672361)))) (node (node (node (lf 1204359) (lf 132503030800529) (lf 15101305045) (lf 3211583)) (node (lf 6493974569610265067656) (lf 12953559227) (lf 9076870068535266394278) (lf 139649252048936)) (node (lf 55528357437477) (lf 56630687899719) (lf 1007699) (lf 55528357437477)) (node (lf 483375) (lf 132505178579089) (lf 141304358772929) (lf 483375))) (node (node (lf 2617319431) (lf 4094074931) (lf 140202699612375) (lf 3309923)) (node (lf 47832446984211) (lf 4362559543) (lf 1049465172316979368) (lf 126456051843126)) (node (lf 810742502202318980) (lf 360328107062231048) (lf 1126035161941164210) (lf 810742502202318980)) (node (lf 12685025453) (lf 5704933445) (lf 3293443) (lf 12685025453))) (node (node (lf 40133315338245) (lf 1107986675685277846) (lf 9445746397716005126304) (lf 100065222246416)) (node (lf 14564139169) (lf 35738221944865) (lf 132507057627309) (lf 125357748158536)) (node (lf 100616656707719) (lf 14832771277) (lf 1144052860663316666) (lf 100616656707719)) (node (lf 11879702671) (lf 9076798002144061571270) (lf 3211543) (lf 11879702671))) (node (node (lf 13490069641) (lf 8254890043) (lf 59380406452260) (lf 1753174)) (node (lf 1318945) (lf 125907840344261) (lf 139654084813030) (lf 131956428636256)) (node (lf 26391030824968) (lf 909327) (lf 1153060608667254972) (lf 26391030824968)) (node (lf 62125695639569) (lf 14967087323) (lf 3309863) (lf 62125695639569)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 139103053717709) (lf 3350935)) (node (lf 1204243) (lf 16980091067) (lf 9076870067985174806694) (lf 123157382692916)) (node (lf 55528894341157) (lf 6912794631) (lf 679987) (lf 55528894341157)) (node (lf 1532079) (lf 1080987069898653896) (lf 141303419248833) (lf 1532079))) (node (node (lf 4765048839) (lf 103916265447589) (lf 1843297) (lf 3244397)) (node (lf 12282159251) (lf 8523358255) (lf 68727060930661) (lf 109964048269376)) (node (lf 25841275035655) (lf 114912455614661) (lf 16577781975) (lf 25841275035655)) (node (lf 15906218149) (lf 120960776315090) (lf 3178761) (lf 15906218149))) (node (node (lf 9740205138888510980100) (lf 106115288719541) (lf 6913040483) (lf 117657408552976)) (node (lf 118759605141654) (lf 1153027620096901280) (lf 1080994217999302828) (lf 139651399532616)) (node (lf 127005338427527) (lf 13758931085) (lf 68727731888189) (lf 127005338427527)) (node (lf 16040452239) (lf 9076798002144061472918) (lf 3211553) (lf 16040452239))) (node (node (lf 9731940485) (lf 1126003273486450842) (lf 1062977070778040484) (lf 1966192)) (node (lf 158336117375009) (lf 125907571875973) (lf 1974385) (lf 131956697071716)) (node (lf 101716705222823) (lf 7583965257) (lf 141304358887647) (lf 101716705222823)) (node (lf 97318524493969) (lf 1810525) (lf 3260715) (lf 97318524493969)))) (node (node (node (lf 9463472261) (lf 11289668611578937106450) (lf 1826911) (lf 3293509)) (node (lf 3422740499) (lf 12953559213) (lf 132506789404873) (lf 138550545711156)) (node (lf 95119098552453) (lf 127007083520135) (lf 2023635) (lf 95119098552453)) (node (lf 4094042157) (lf 5839151123) (lf 1157564758318907584) (lf 4094042157))) (node (node (lf 11208351879) (lf 103366241173668) (lf 53332622934096) (lf 3285391)) (node (lf 14429905047) (lf 11732696719620588355630) (lf 1639371844329701420) (lf 125357211287616)) (node (lf 56627600613383) (lf 7969930299079227113608) (lf 8523849851) (lf 56627600613383)) (node (lf 1433647) (lf 1761367) (lf 3244301) (lf 1433647))) (node (node (lf 13490004103) (lf 12953526455) (lf 1876069) (lf 138548129792016)) (node (lf 12550627475) (lf 1613893) (lf 7584211047) (lf 131955623329876)) (node (lf 1035927981531652230) (lf 663623) (lf 68727664771132) (lf 1035927981531652230)) (node (lf 62125695688745) (lf 123709622509769) (lf 3178789) (lf 62125695688745))) (node (node (lf 13758472325) (lf 68723570860085) (lf 1892455) (lf 100066832859176)) (node (lf 12953329809) (lf 125908377182341) (lf 62129655382064) (lf 138553901154406)) (node (lf 6789194545579406164104) (lf 53331750363153) (lf 1153061709118554334) (lf 6789194545579406164104)) (node (lf 132503030849681) (lf 123709890978005) (lf 3260721) (lf 132503030849681))))) (node (node (node (node (lf 141838207991812) (lf 132504104607917) (lf 16980353243) (lf 3277117)) (node (lf 2951623176328392572936) (lf 11658630518499585720364) (lf 60480052314150) (lf 126455112319016)) (node (lf 15101075617) (lf 5839069255) (lf 9445818464106941382832) (lf 15101075617)) (node (lf 8560118009301034107016) (lf 114912724066449) (lf 141304359002305) (lf 8560118009301034107016))) (node (node (lf 13221798021) (lf 12282388627) (lf 123710025195735) (lf 3318163)) (node (lf 151736094441476) (lf 16980091061) (lf 128108474212521) (lf 117659958689846)) (node (lf 125906229502117) (lf 40136939708425) (lf 1859795) (lf 125906229502117)) (node (lf 4094009357) (lf 14430134419) (lf 3227907) (lf 4094009357))) (node (node (lf 22541129293831) (lf 30239925518358) (lf 9445746397716005191888) (lf 3342715)) (node (lf 12416376969) (lf 1581121) (lf 132507057823917) (lf 116561655005256)) (node (lf 100617059377319) (lf 1794253) (lf 16980598971) (lf 100617059377319)) (node (lf 7449468967) (lf 51682885550102) (lf 3277077) (lf 7449468967))) (node (node (lf 13490004101) (lf 12953526441) (lf 59380406698052) (lf 1572928)) (node (lf 120958896832666) (lf 1459221259681832964) (lf 132507192058031) (lf 139652339056726)) (node (lf 26391030841380) (lf 581647) (lf 1153060609606910140) (lf 26391030841380)) (node (lf 62126769446957) (lf 14564368585) (lf 3211559) (lf 62126769446957)))) (node (node (node (lf 9798992004) (lf 132504104607889) (lf 139103322218701) (lf 3244351)) (node (lf 7674566190327676371080) (lf 139101174472891) (lf 8781695141208057757862) (lf 100067638165556)) (node (lf 29139809902597) (lf 47833655336967) (lf 1007667) (lf 29139809902597)) (node (lf 163831125229612) (lf 132506252353737) (lf 141304224686305) (lf 163831125229612))) (node (node (lf 4764803079) (lf 3557187621) (lf 123160269373654) (lf 3342691)) (node (lf 47832446984199) (lf 8523358267) (lf 1080992019110232232) (lf 131953610063926)) (node (lf 1026915284316102788) (lf 40136872591368) (lf 17114783975) (lf 1026915284316102788)) (node (lf 15906250925) (lf 6241820741) (lf 3318163) (lf 15906250925))) (node (node (lf 40134925950981) (lf 9076626847213796245654) (lf 9445746397715736690848) (lf 105562780467216)) (node (lf 14564139145) (lf 35738154827808) (lf 139104127590605) (lf 126457259802696)) (node (lf 127005875314855) (lf 15906513101) (lf 2072701) (lf 127005875314855)) (node (lf 16040468655) (lf 8191327264458147414166) (lf 3277079) (lf 16040468655))) (node (node (lf 13490266249) (lf 483379) (lf 130307766132933) (lf 1835104)) (node (lf 53330676293649) (lf 112713432342661) (lf 131957436235950) (lf 138553498501216)) (node (lf 97318121824421) (lf 495447641426542606) (lf 2089087) (lf 97318121824421)) (node (lf 62126769446929) (lf 14832853147) (lf 3162411) (lf 62126769446929)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 14832804045) (lf 3178821)) (node (lf 188435) (lf 106115557138605) (lf 132506789404901) (lf 125356405981236)) (node (lf 10773348923201055662084) (lf 56630687883271) (lf 67076786634802) (lf 10773348923201055662084)) (node (lf 12483674284) (lf 1080978823225868432) (lf 1157564759124345056) (lf 12483674284))) (node (node (lf 10134560903) (lf 846777897163571364) (lf 53332690051105) (lf 3260781)) (node (lf 14429642899) (lf 8523309111) (lf 62129722662957) (lf 116561118134336)) (node (lf 56628003282983) (lf 128107668906181) (lf 16577781943) (lf 56628003282983)) (node (lf 15906349229) (lf 118761551708356) (lf 3211529) (lf 15906349229))) (node (node (lf 9740205152082650513412) (lf 101717107974313) (lf 194620404039779) (lf 125353990062096)) (node (lf 118759605059720) (lf 1153027620096835744) (lf 1135039063399170220) (lf 117661971955796)) (node (lf 127005875298439) (lf 15906611405) (lf 68726792364093) (lf 127005875298439)) (node (lf 1450033) (lf 9076798001593970114710) (lf 3244321) (lf 1450033))) (node (node (lf 95117487743109) (lf 1548349) (lf 1044961022799544484) (lf 2064508)) (node (lf 1319057) (lf 125908377247941) (lf 62129789829200) (lf 138553766936676)) (node (lf 128104984289447) (lf 7584096337) (lf 9445881521099734106334) (lf 128104984289447)) (node (lf 132503030849705) (lf 68725987057749) (lf 3309867) (lf 132503030849705)))) (node (node (node (lf 11074084997) (lf 12282405043) (lf 6510338135) (lf 3342661)) (node (lf 10403111059) (lf 139101174472877) (lf 132506789404841) (lf 139650057355316)) (node (lf 125905692598437) (lf 127008023044231) (lf 2023603) (lf 125905692598437)) (node (lf 7315267629) (lf 14430150867) (lf 1157563658807279808) (lf 7315267629))) (node (node (lf 11208417415) (lf 103366442524836) (lf 53332622934048) (lf 3252619)) (node (lf 118209782145171) (lf 1432213955031810102) (lf 1639378441600868396) (lf 126456722931776)) (node (lf 56628540137479) (lf 8560226109437932765320) (lf 8389615675) (lf 56628540137479)) (node (lf 3288719399) (lf 52232641372183) (lf 3260685) (lf 3288719399))) (node (node (lf 110512261111943) (lf 12416639145) (lf 59930162520133) (lf 139647641436176)) (node (lf 119859250946194) (lf 55531042054213) (lf 8523751535) (lf 139652204838996)) (node (lf 1384489) (lf 778321) (lf 68726725247036) (lf 1384489)) (node (lf 62126769446959) (lf 15101272279) (lf 3227941) (lf 62126769446959))) (node (node (lf 13758734477) (lf 35738221977645) (lf 61029808136231) (lf 105564391079976)) (node (lf 15100813457) (lf 954875284611965060) (lf 9445818464107210014928) (lf 139653412798566)) (node (lf 8560118009301034123428) (lf 62127843385361) (lf 1153061708850118878) (lf 8560118009301034123428)) (node (lf 106114751766697) (lf 139103322218715) (lf 3162419) (lf 106114751766697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf02383c30d0781 0x942384c313083e 0x932124c2490a3e 0x48411f4251843e) (w 0x1c361cd83c28e17 0x1c3e0d881b301c5 0x1c462ac850d0761 0x8e2389c3550101)) (q (w 0x144c123471584c6 0xc341e34717890a 0x17cc15c818e8e33 0x1c2d385a90e37) (w 0x147c294848c8e3b 0x1c861d083b48e3f 0x394075827301bd 0x1c9628a83c28e47))) (q (q (w 0x1c9e2b285230769 0xf42394c5430ac9 0x14f42ae472b8a62 0xf3c28e83d48e5b) (w 0xf5631e85ea879f 0x17ae13282630cfd 0x15a2397c4550901 0x1ca2398c5430b0e)) (q (w 0x1b0435e87338986 0x18da39ac6c30d8a 0x41c33746378c7a 0x1ce62a185688e6f) (w 0x15a239dc58d0895 0x1cf62c28543054a 0x1cfe36583e70db1 0x1cfc1f483e50d8d)))) (q (q (q (w 0x1cfe08386668d8f 0x1ada3a0c51108d5 0x1a823a1c6b507ce 0x19f23a2c67f04be) (w 0x1d163a2825d04ce 0x15c23a3c31907a5 0x14342b847498a7a 0xeca3a6c3c10e97)) (q (w 0xfa435d474f85d6 0xfa437847518d6a 0xfa433747538daa 0x150c2b347558cd2) (w 0x1d6618d83ce8eaf 0x1d6e35183e70d49 0x199a3aec5850e71 0x1d8606c875f81f2))) (q (q (w 0x2ca3b1c51f0471 0x7fc0cb40b38b9a 0x1d9e13386608ecb 0xbac1dd47698cce) (w 0x1db610582da8ed7 0x11423b7c3590ad5 0x130c2b64771871e 0x16be2d785d08ee7)) (q (w 0x17ac34882670cf5 0x17ae11182388ba3 0xdb61b3836d0e99 0x15a23a6c31b001d) (w 0x16cc2fc47758536 0xe7c1da45f9831e 0x1de6299824c8eef 0x15a23bdc51308d5))))) (q (q (q (q (w 0x151c0cb477d854e 0x1e0620c83b48eff 0x1e0e33d825f0d1d 0x1e0c13282590cf9) (w 0xd041a583428f07 0x106c264856c8f0b 0xbac20b83ba8f0f 0x1e2e15382388f13)) (q (w 0x11aa3c6c20b030d 0x3e435d478f88aa 0x3ec337479181f6 0x1e56259856c8f27) (w 0x34a3acc4270eb1 0x14ac127479781f6 0x14cc12747998a3a 0x17de2fb818e8f37))) (q (q (w 0xd223cec4130ef9 0x136c240479f86a2 0x3e406d47a188aa 0x2ec05b800e8f47) (w 0x1e2a3d3c66d0f4b 0x2d4007478b843e 0x82c0c247a98172 0xa8416d47ab8952)) (q (w 0x1b406947ad81f2 0x1ec617884768f5f 0x169a3d9c5430aed 0x1ed600385f30c7e) (w 0x11cc23b81b509ad 0xa4c15281968f6f 0x1eee10982328f73 0xf023dec50b08d1)))) (q (q (q (w 0xaa40cb47bf8842 0x4442354295852a 0x16c62d985b08f83 0x119a2d9c2230141) (w 0x14b23e1c3b10a22 0x4440b347c5844a 0x1f2611281968f8f 0x15623e5c39b0781)) (q (w 0x151429647cd8a7a 0x140426683488f9f 0x141c0d784fe8fa3 0x1f562a581968fa7) (w 0x156a3ebc281059d 0x7ac0b547d98972 0x1f761c084408fb7 0x110a3efc2df0761))) (q (q (w 0x169c00347e186e2 0x12d436845a78b52 0xb7c34b45a98d9a 0xb7c35147e38d26) (w 0x1f2412647e58d56 0xdec19847c982a6 0x1ed63da818e8fcf 0x63a3f4c37d0885)) (q (w 0x142c23345f38be6 0x1fb614581968fd7 0x1fbe1518291032d 0xec43f8c50d0ab9) (w 0x134e26984748fe7 0x8e23fac1eb0f8d 0xe0432847f78362 0x1d407547f986f6)))))) (q (q (q (q (q (w 0x168c2d080068ff7 0x168e05583c68b43 0x15e23fec41d087d 0x84c12347ff8a86) (w 0x200e17e84769003 0x1a32402c50f0ab9 0xe52341c6830842 0x246046809100f6)) (q (w 0xe7c1e8480781ee 0x12e4142855a9013 0x203602280d09017 0x36a139c2730555) (w 0x2ac1e242ab80de 0x20460f482ce901f 0x11323f6c2970fd9 0xeea409c3f501da))) (q (q (w 0xe7c1db481585ba 0x20662898468902f 0x206e283834f0a01 0x120240ec1d10105) (w 0x20861e2881f8a22 0x8da411c29905a9 0x6bc2b385250356 0x209e26d8570904b)) (q (w 0x65a414c07901d5 0xa340cb482b89d6 0x20b616c82d5035a 0x20be1d284270799) (w 0x14e405f83a707a5 0xa3414e81969063 0x20d622a84829067 0x8fa30cc6430c31)))) (q (q (q (w 0x144424248378212 0x20ee22c848c9073 0x20f606d801f0475 0x20fe16c81fb1059) (w 0x1142420c50b0901 0x100422548438706 0x2e40ad4845884e 0x211e125824d0396)) (q (w 0x156a424c06701b5 0xc1424a484b896a 0x12d4236484d89b2 0x21461bf8332909f) (w 0x8e2429c1cb05b1 0x54c12548558a4a 0x1154186848490af 0x216e26c848090b3))) (q (q (w 0x15c242ec8390789 0xfd4396485f89b2 0x218e299824a90c3 0x8fa432c2dd08d5) (w 0x20e41e04867803e 0x130c2b34869861a 0x1b7426d86da90d7 0x21be18683c490db)) (q (w 0x1242438c03b0921 0x14a411d48738a5e 0xb640e7857890eb 0x21e61a7845090ef) (w 0x12422d8c5b1000d 0x21ee22c84970a6a 0x1fb243ec0510665 0xdfc27e47ed83f6))))) (q (q (q (q (w 0x214e429824a90ff 0x8ea440c157049d 0x14dc42b48838256 0x1fde3fb823a90af) (w 0x302395c42b0e55 0x13e2442c00b0012 0x9dc41b488789b6 0x222626c8580906f)) (q (w 0x222e0f581e90cb5 0x3aa446c1cb0491 0x1154242488f8046 0x224e29982509123) (w 0x1c0244ac7d50af1 0xd0a44bc65d03da 0x194244cc38f093a 0x19d244dc6d103da))) (q (q (w 0x102c1da489d896a 0xa7c1478196913f 0x223644682d8853f 0x2262450c021076d) (w 0x13a43ea431d863a 0xb5244cc57f0af6 0x11e23f6c2d90fda 0xa6c16a48a38a42)) (q (w 0x15f428c857e914b 0x1b4c16f86f68afb 0x87c11180c08aff 0x8c0d9812e914f) (w 0x1c4e01287129153 0x224a01ec03d1039 0xf6c40b481d84aa 0x22b613187a29157)))) (q (q (q (w 0x1f22152c2a51049 0x10941b647c98a6e 0x16b62d6800686db 0x1a2d2c5a5000d) (w 0x17bc0c740078b56 0x17be2f8818e8b57 0x8720c7c5f5031d 0x17fc10e45f18c02)) (q (w 0x17d63158456843b 0x115a2ffc62f08ad 0x18a422b46018c5a 0x18a6323854088af) (w 0x182a2a0c6450a81 0x19042d5460b8c82 0x876320821c8b57 0x18ca22bc64108ad))) (q (q (w 0x190c2d2462b8c86 0x17be32185ee8b4b 0x177a2e2c63f0b89 0x18fc2f445df8c7e) (w 0x186e31f861a8bd3 0x17d22f8c63f0be1 0x18f42f045f58c7e 0x16fe31e85be8bc3)) (q (w 0x1a2fec63d0bf9 0x18f40c740078c7a 0x16e631385b8831f 0x17222e0c6270b81) (w 0x189c2ed45c98c4e 0x1876313861c8bb7 0x16b2311c6270c45 0x18542f245ad8c4e))))))) (q (q (q (q (q (q (w 0x172e30a85ca8bcb 0x11e230ac7c90491 0x11b2313c55f0966 0x1dec119462d8222) (w 0x17418e462f8222 0x18f6179800e8c67 0x8ec3fb801f025d 0xe3c17a8344803f)) (q (w 0x14dc248463f8946 0x13fa321c14f0c83 0xd2227fc4c50712 0x6dc2b446458852) (w 0xd4c291864789aa 0x102c39383b50776 0x48c111823a8ef7 0x7bc25a887e8f93))) (q (q (w 0xe3c2548342904b 0x22be2a1857a90ff 0x1a6634d84db0d31 0x22c637c82df0da9) (w 0x1592459c0b9001d 0xe8c00746478c8e 0x22de0888232916b 0x22da45cc2dd0771)) (q (w 0x3aa45dc84b0a1e 0x156245ec23f1152 0xcca45fc4690a16 0x42423548c186f6) (w 0x230e1d88511047e 0x15b42b481af0efd 0x4dc09e87b48eff 0x23161108238826f)))) (q (q (q (w 0x231e10281f9032d 0xb12464c13b1069 0x15a2162c5ef0c1a 0x7ac16748cb8a76) (w 0x233e22f8516919b 0x22ba468c1330be5 0xfd43ca48d38a62 0xafc0c682c291ab)) (q (w 0xb0e0c78606857f 0x181e10f82550471 0x1d3a1abc3570ad1 0x4e4123474f882a) (w 0x23662c388ae91af 0x1e2a46dc2550499 0x3b416b48dd84aa 0xfdc22148df83ae))) (q (q (w 0x14f442548e18cee 0x16ac301828691c7 0xfdc1bb844291cb 0x63e0c7861091cf) (w 0x23ae13588e98582 0x23b61aa80250601 0x1572477c0eb0772 0x16b42f148f18a7e)) (q (w 0x23d6298858091e7 0x1d5a47bc5910ce9 0xd7c21f48f98b0e 0x4240b448fb8886) (w 0x7c42d585fa91fb 0x240600d846c91ff 0x6c17285b10c3d 0x240608989009207))))) (q (q (q (q (w 0x17ca469c58311a5 0x17da137c26f0be2 0xa5c44c4905855a 0x241e2c5825505a6) (w 0x157a2f8c5f10a2d 0x9ec4784909833a 0x243623085169217 0x243e0e0826b11fd)) (q (w 0x11a2488c0330909 0xda4240491388aa 0x244248bc363122b 0x139428349118062) (w 0x24661b085708a0f 0x15a248dc24502d1 0x1b0248ec23d0a4a 0x1c0a48fc5830b0e))) (q (q (w 0x247e48f86c50b22 0x1c04361858b0e09 0xa6411f491f923e 0x248e272857c9243) (w 0x1274492c3190915 0x160c33a492789ca 0x24ae22a89109253 0x1102496c2ad0be5)) (q (w 0x243248cc4231232 0x1fac2ad490d8aa2 0x236e10f88da8fd7 0xcc2497c90d0fd5) (w 0x9c007493186e6 0x24d600c81689267 0x167a484c19f1211 0x24de2bd858109ca)))) (q (q (q (w 0xb5a46dc53911b5 0x7ec0cb49398b16 0x24f620e83ce9277 0x24f249fc10908d9) (w 0x11aa49ec0ab060a 0x7f40cb494188a6 0x250e20b834883fb 0x160c39c4945880a)) (q (w 0x7640f085f6928f 0x139c0a9848c9293 0x241c10388989297 0x15aa483c58b0a66) (w 0x162c44c494d8a8e 0x81c0fd8894929f 0xa6430341fb8b16 0x23241b28484912b))) (q (q (w 0xc024a8c13b08aa 0x254e1da83b706a2 0xb7419749558016 0xed43cf83b692af) (w 0x256625a84fc8f3f 0x24ea4adc3f5087d 0xdf4220493b840e 0x257e292823a92bb)) (q (w 0x1fca4b0c3f70d61 0x1f0a4b1c8c304ee 0xf3a4b2c3f7096a 0xc0c1a049678632) (w 0x8419d47858f0a 0xe9c007433b8686 0x25ae03d80ea92d3 0x25b626484150e51)))))) (q (q (q (q (q (w 0x8f24b7c7ef0471 0x11024b8c8a90a56 0x25ce1b9832b06c6 0x110248ac3091229) (w 0x187431c4917922e 0x91a4bac4bd05ce 0xd742404977827e 0x245e48b897986c2)) (q (w 0x249a4bdc42d0799 0x136424149278a62 0x157429d850b0b02 0x25fe140855a92fb) (w 0x12f24c0c3fd0691 0x2c24c1c5ab0c62 0x3a003c0070b9e 0x14cc3ff498580ba))) (q (q (w 0x26262c78564930f 0x15924c5c40b0775 0x24ec16c498d8986 0x258a4c7c2d5051e) (w 0x14dc440496385be 0x264605e80d49103 0x22362c6888d1059 0x7ee29784e503f5)) (q (w 0xf4c4c9c03b0645 0x21c601c8870932b 0xf0a4cbc0bd07a1 0x161c3ff49998156) (w 0x263e2c8898e9337 0x36a4cec37b0881 0xe0427e499f80c2 0x21de43b88329343)))) (q (q (q (w 0x12024d1c061001d 0x1ff24d2c4dd0612 0xdc06d47fd81da 0x185c17349a781aa) (w 0x1fdc09749a98b42 0x26b6268856a9357 0x1c1a4d7c20505a1 0x2ac12481311072)) (q (w 0x11d241cc30d0e32 0x230a4d8c4c7024e 0x116423a48c385be 0x26d61cc83c29367) (w 0x26de15084190e61 0xdba4dcc4df0ae1 0x137c183836f86da 0x26f61ec87769377))) (q (q (w 0x113a4dfc1cb02b5 0x9843b649c1871e 0x270e03280da8edb 0x8fc11c82231265) (w 0xed24e3c3b9138b 0xf7422349c987ca 0xbcc1dd49cb871e 0x273e1c9844c939b)) (q (w 0x27461328123047d 0x274e29784e50aed 0xf4a4eac07d0e45 0xa842b649d78a6a) (w 0x276e10587ac93b3 0x1d1a4eec06f01ad 0x98411f47478a6a 0xbc41db49df8246))))) (q (q (q (q (w 0x278e20c856a93c3 0x34a3cec5430f39 0xeda00ec0eb003a 0xeea4f2c3b506a2) (w 0x1041e849e78812 0xfc1e949e9879a 0x16c133818493d7 0xe7c1ed878093db)) (q (w 0x27c613188a493df 0x27ce28c852313d1 0x112243cc8790ad9 0xbb419e49f58706) (w 0x48c11d49f78706 0x27ee17883ba93f3 0x111a3acc7590691 0xe8c1da49fd8856))) (q (q (w 0x18fe033863e93ff 0x2ec18d89f70eb1 0x6e426b475980ba 0x280602280d293ef) (w 0xd3c1d985230ac9 0x19c19e4a038696 0x14d418c8492940b 0x1f6614187d8940f)) (q (w 0x28260f7837f09f5 0x27a2505c1b709ad 0x7ac27d49e9874a 0x283e1408232941b) (w 0x7a508c3a70e8d 0x1ec049401f80de 0xa9c3b9438d871a 0x150c153886a8ee7)))) (q (q (q (w 0x28562e286049427 0x12b250bc10908f5 0x17406944ad82be 0x286e19183cc9433) (w 0x1dda4fdc3e713f5 0xe941e8477787b6 0x287e2938472943b 0x362510c38f0689)) (q (w 0x3ec06a4a2380ba 0x15ac25984fc944b 0x28a629c8252944f 0x15924c7c25d131d) (w 0x28ae2a184c30b06 0x93a516c1310909 0x14e44044a2f829e 0x28c620e84489013))) (q (q (w 0x35a519c21f0475 0x95c11c401f803e 0x95c0918a32946b 0x28de39282469467) (w 0xf3c1e8831f12d1 0x25c3da49698a6a 0x28e61588247055a 0x28ee0918221046d)) (q (w 0x92a3b2c1f30ec9 0x14bc2454a3d8a6e 0x1f1629b87c4947f 0x2906272852f0925) (w 0x502521c0270259 0x29162408485038e 0x1922321c4590c85 0xa544a64a4781de)))))))) (q (q (q (q (q (q (q (w 0x2942d8494d832e 0xfdc3f94a498146 0x16ce1d185b29497 0x25ea526c3830691) (w 0x36a4bdc531074a 0x1b41f54a4f87ce 0xf3a528c0d101aa 0x190a529c0bd07be)) (q (w 0x235c08b46438936 0x17cc2d685df015e 0x6942af4a558bee 0x29660ea84ee94af) (w 0x296e1428a570465 0x20cc43b852510a5 0x14cc12e858d05aa 0x91c01a83c490a7))) (q (q (w 0xd2c2814877815e 0x9dc43083b894bb 0x10ac52948618472 0x20ee0a9883a94a7) (w 0x159a52fc74b0785 0x1ffa2b3c40f09aa 0x15aa530c4e50a5e 0xb3c1fa84b304ee)) (q (w 0xe04077844309fa 0x11644924a6383de 0x299608382d8924b 0x299e29e84210ae1) (w 0x28ea534c4bd0ab5 0x34251dc2610516 0x29b605c8a6b80b6 0x1dc2537c2250495)))) (q (q (q (w 0x97416a477187d2 0x1352539c2a114e3 0xaaa53ac3590372 0x1bc1f542ab87d2) (w 0x15aa53bc0d501a2 0x941aa83030986 0xb741d883f501d6 0x148c1dc43038752)) (q (w 0x29ee20c856894f3 0x1efa53ec06f01a5 0x29fe48c835d0a1a 0x266a41dc5371075) (w 0x213452f4a818a66 0x92c0558529078e 0x2352541c5370492 0x2dc50848d584ee))) (q (q (w 0x2a1601382fe9423 0x21e23a3c3e10e8d 0xe4c2274879881e 0x97441f4a87820a) (w 0x27de1ac89f69513 0x2842530c58314c1 0xfa43194a1187c2 0x280e1a68a028c67)) (q (w 0x284a31fc3e90c7d 0x9944fc4a138b06 0x29b612f8a6c93f3 0x1d62390c4030e41) (w 0x247c39a475987c2 0x2a2e12a87ec8e6b 0x214a3f6c58b0fd9 0x404446485381f2))))) (q (q (q (q (w 0x26ee21289ba911b 0x124a49bc52f126d 0x27e2247c48f0a36 0xe8c4aa44938446) (w 0x26ee1ba89ba92ab 0x1dca4fcc4550f81 0xd4c1a447738826 0x15b429185450772)) (q (w 0x2a3620c82a70efa 0x18bc3ef88d50c59 0x29d653a80ea951f 0x24443da4a918ada) (w 0x8cc0e0826b012e 0x4ec109824702ce 0x59c0ce82329527 0x4c09d82131526))) (q (q (w 0x44422a813b02d2 0x2a562c287b29527 0x91a4e7c589139d 0xd4c2b64a978276) (w 0x2a6e1a88a849533 0x115454ec30d0901 0xcac1cc88b8953f 0x14cc2964aa18782)) (q (w 0x103c1a44aa38a86 0xf8c223440f87fe 0xf7c5434aa5871e 0x4042284a878856) (w 0x16541c783e3081a 0x2aa61fa8442954f 0x2aae056821b048d 0x2ab62d085c3014d)))) (q (q (q (w 0xcc2557c26514ed 0x2ac618387cb06be 0x462559c19b0231 0x2dc06a4ab58bba) (w 0x26ae4d5823a956f 0xf9455cc10701b5 0x98c09089209577 0x2af618083b89243)) (q (w 0x2afe33684210cf1 0x2af2560c72d0cf1 0x2af6217834707da 0x3a561c99d0ce9) (w 0x98c11c822313da 0x52400749ed83e6 0x2b1613182390446 0x2afc563c4eb0b01))) (q (q (w 0x165a564c43f083a 0xd4c2b58abd158e 0x2b241fa83b90602 0x27b425582d101da) (w 0xf9c49081f3158a 0x149428f89df07b6 0x98c14c82390a56 0x46c11c8221032e)) (q (w 0x27b614c8263047e 0x8e4110876505a5 0x27b64f6829904c6 0x3e4131820b05a1) (w 0x10fa4f6c29913da 0x5240be4abd957e 0x1ef63de884a958b 0x65a425c9ed0cdd)))))) (q (q (q (q (q (w 0x3c02d8765158a 0x8ec14b828b0446 0xa5e4908263047e 0x212c14b81711159) (w 0x19c444e88be93db 0xed41fa81090cee 0x279409183010f56 0xedc007805b13da)) (q (w 0x8e4111884b0a56 0x227614b892104c6 0x2ec44e88f91579 0x1eac07680d709aa) (w 0xc041fa89a700b6 0x27941db83b5001e 0x98c11c852b0446 0x48c337884b1242))) (q (q (w 0xa644f682970236 0x14bc4158494852f 0xe041be86d0876f 0x212e1fb843c8f57) (w 0x227605680af1559 0x23e61c484110899 0x28d2490c50d1371 0xec1e749b9843e)) (q (w 0xc644174037806e 0x149c1dc482f8a6a 0x28d61f6843093db 0x1212492c4991249) (w 0xdec36444858622 0x8c06f80e8957b 0x6ac28140e98016 0x16842da4ac5836a)))) (q (q (q (w 0x23ce4798116958f 0x5062f985e90281 0xd22564c37b09f5 0x2b2e20d8407880e) (w 0x2b361b983070655 0x4ec12385130905 0x14e405f83d08a27 0xd4454c4acf874e)) (q (w 0x2b4629285649533 0x2b4e08383df08a1 0x2b560dc81b701d5 0x34a56bc25904a1) (w 0x93201bc0bb006e 0x147405e8ad984ba 0x2f44044adb8a56 0x8cc00c88f29013))) (q (q (w 0x231c03b808c91e7 0x6bc16b407780c2 0xd7c27b4add836e 0xf0256fc4df0ae2) (w 0x8ca570c425060e 0xf843d74ae3822a 0x2b9e04b8aac95cb 0x28ba574c2591105)) (q (w 0xf9c1dd4a2f8a6e 0xc82179c2f315d7 0x125c2464aed8076 0x2bc6088816c95df) (w 0x2bce24680430915 0x5aa57ac0bd049d 0x14bc2bc4af78276 0x94c18285a295f3))))) (q (q (q (q (w 0x125629b84950b47 0x290e23a8a4308e5 0xf0a57dc39d0a2d 0x14bc4cd4afd815a) (w 0x264612e89909337 0x34a57fc0bd01b1 0x9644d54b0181ee 0x1c1e249ab843e)) (q (w 0x2b8e13f8ae29607 0x21941dc4b058282 0x2c1e03780d090cb 0x2c260d081a908d1) (w 0x2c2e10a8217026d 0x2ca586c2df13f1 0x2b1c02a40b38b4a 0xc5c057885c958f))) (q (q (w 0x2c3e2ef85f290bb 0x34a588c0bd0491 0x1a4c9c3d31326 0x10c4f54b138146) (w 0x2c56021832293d7 0x244a58bc231059d 0x156a58cc4b50222 0xfdc4b14b1b8a7a)) (q (w 0x2c7e2108838963b 0x15c2590c2150465 0x16b2591c42309c2 0x7840b64b259256) (w 0xb8c2354b27821a 0xc5c44841138226 0x24841e04317827a 0x4e42d3492186ba)))) (q (q (q (w 0xddc2204b298be6 0x14fc13e855a9657 0x2cbe12b8250965b 0x13ec598c19f09ed) (w 0x179e2f785e69667 0x2cd61af83630655 0x50a59bc4b509ed 0x104c4ec45e78bce)) (q (w 0x142c2414b398b26 0x2cf626d88271677 0x169a59fc1c909f5 0x4fc42e4b41815e) (w 0x7140e484829687 0x121609e8484968b 0x13f24eec3e113b9 0x3e406a4b478352))) (q (q (w 0x1d0616f87409693 0x169a5a5c3e114f9 0xd7c27d4b4d814a 0xcc5734b4f86d2) (w 0xe6c38683c116a3 0x2d561b183c496a7 0xec25abc585115d 0xd943a44b599352)) (q (w 0x2d7621283c116b7 0x1ece272852f0f65 0xf025afc1c502cd 0x2d861cd844106ba) (w 0x5125b1c4bb0ab5 0x2d960b4816d037e 0x10045b3c4110691 0x2dae01a816896d3))))))) (q (q (q (q (q (q (w 0x1dca5b6c53b0ae1 0x1be437887030b1e 0x29a629f8a688ee7 0x19ba5b7c53f0ab5) (w 0x164c3374b718826 0x2dd628c849096e7 0x29a25bbc58d0d51 0xacc3334a6984f6)) (q (w 0x5a4559816a96f3 0x5c19389a89567 0x14dc29986fe96f7 0xb0c1444b7d849e) (w 0xd225bfc19d0587 0xa0c5b14b818a8a 0x93429b867296c7 0x1e725c1c259043e))) (q (q (w 0x964449479d8b0a 0x2e1e07d8770970b 0x2e2613182991179 0x1e6a3c5c2590f15) (w 0x16bc058479b84b2 0x29025c6c5ed1717 0x29a42f74b8f8932 0x974124462b8c56)) (q (w 0xa6c2c982da94d3 0x181c5bb86b29723 0x98c3c8829905aa 0x9744464b77858e) (w 0x2ddc34a869f0d1e 0x126422c8872911b 0x2dde3c586b290e7 0x2ddc3bec5830ef9)))) (q (q (q (w 0xcfa5c9c6750a86 0x1c0c03683910932 0x1be436a865f0dfe 0xe462a1877c867f) (w 0x1bd436888730df5 0x21ce5c786fc8efb 0x2e2633180f91711 0x17625c7c0f905a1)) (q (w 0x13dc07884c10c6e 0x18de28c824c8bb3 0x15b448e84b3127d 0x24d60098934923b) (w 0x24fe009801902d9 0x25c49f8b8b1291 0xabc15980070066 0xf0401980970cce))) (q (q (w 0x1e6a5c5c70d0736 0x14cc1294b95843e 0x1ac45ca8704972f 0x87c1898b7c972b) (w 0x1a8a5bec13104b2 0x3ec2c48771060e 0x2df435986a90d5e 0x6449f816903d6)) (q (w 0x2ac1fa8b530026 0x2df61cd83c10e1a 0x1dcc153858f1239 0x1bb23b9c6f10e06) (w 0x1dcc153875d128e 0x16243b886688ee7 0x29023b8c0fb0cea 0x1bac37686cb093a))))) (q (q (q (q (w 0x4ec33c83070ee2 0x24fc0b481eb0262 0xfd45a980130032 0x2df41cd83c1060a) (w 0x2dda3b8cb8b0cce 0x2ac5ca81eb1726 0x164c13187ac923b 0x237646e82450d52)) (q (w 0x2d6c14c86070d61 0x2374122839b0782 0x6449f816903ae 0x1dc43868b530026) (w 0xd9427b47718456 0x76c2f948dd86ba 0xf0400d8b5096ef 0x2d461cd870d0762))) (q (q (w 0x2c4a3b8c7710456 0x1dc43314b8b814a 0xf040198b129727 0x2c4e052870d0736) (w 0x1e4406a83070ea1 0x1dc412082690566 0x1c341cd83c10156 0xf040198b931716)) (q (w 0x18ba3a8c70d0736 0x1dc61d8862d11aa 0x2356355898f0de9 0x5b45cac08b158d) (w 0x2e6e0ce81a71733 0xd9c5cd82b70511 0x2e762d3860506ba 0x2e74547c2df151d)))) (q (q (q (w 0x84c2a781110466 0x187c18382e6973b 0x1c725cfc0a51492 0x232c28b471d8216) (w 0x6740b3813b0bfe 0x1c7411982770512 0x2e7c1d883f5056e 0x2c4c10980f5173a)) (q (w 0x29242d385d70c0a 0xcc2c980a50146 0x153c386839b0782 0x19bc5c98751058e) (w 0x232e0198b8a8ea3 0x19dc38dc2850e35 0x169c15b871d0466 0x2c4c10980ad014a))) (q (q (w 0xf0401987511726 0x2d923a8c39b0e1a 0x2e4e2e783d50e12 0x2c25cec5e916c9) (w 0x2d4c00980191726 0x25c1cd83c10066 0x6448d4b938e1a 0x2e4c5a9891b8026)) (q (w 0x1d463a88b938e1a 0x914144819d02cd 0x1c74119871b0566 0x2942d38605056e) (w 0x1d445898213015a 0x1c341cd83c10066 0x139422c8a3e8e37 0x14cc56c4751892e)))))) (q (q (q (q (q (w 0x2e7e15086a095b3 0x41c5d0c25d01a9 0x1b1437886b30ea6 0x7940ee85f28ea7) (w 0x78e0f18b769747 0x1b2a5bbc29510d5 0x128c23d4ba58826 0x2b1c0b44ba78986)) (q (w 0x169c2f981e3037e 0x2c8613e8b2083c7 0x5aa5d4c08703e1 0x78c0b34b95972a) (w 0x155c1fc4bab826e 0x18941d7862d0c5e 0x25c0034bad9492 0xe6c1e08033175f))) (q (q (w 0x4143d74bb18e1a 0x1a54349864b07d2 0x24fc1d881e916fa 0x1c6c1838bb10036) (w 0x1c341cd83c10156 0x13dc0f846939626 0x21e0b28461010e 0x2ac38d888d0ccd)) (q (w 0x7c63498b130e1a 0x28e2349c8d102cd 0xfe45ac47af8276 0x2d661368628911b) (w 0x1a4a5bec4130ced 0x8cc13f82791292 0x9c431446938426 0xc9e193816c8c53)))) (q (q (q (w 0x22362d886251119 0x2ec60ce826b03c5 0x2ea25d9c39b1119 0x117c27b8b9902c6) (w 0xa220b1c26d0a2e 0x3d41b38b9b04d6 0x444119869306ba 0x175c2d682131766)) (q (w 0x17ca136c5a70c0a 0x180428b82710562 0x84c349810b0f5e 0x14fc4688b948f5f) (w 0x18041b3851700e6 0x169c2de85ad06ba 0x14fc0e085f291a3 0xc4c30088d10a2e))) (q (q (w 0x169c1cd82130216 0x2eac4684bb38b5a 0x8cc13e828503c6 0x84c3d780f51766) (w 0x169c2eb85ad0736 0xd9c0f18b9891a3 0xd74039827d01ea 0x2eb4119869314b6)) (q (w 0xc1c13688d10222 0x169c2d685bd0bae 0x2bc0568213014a 0x19dc399867483c7) (w 0x16f6131866284db 0x2d4a138c2710a2d 0x1c341cd83c103c6 0x7c4386891b03e2))))) (q (q (q (q (w 0x7c6314851683c7 0x1c243008baf0426 0xf0401980970b5a 0xf0401980a51492) (w 0x1af2300c70d0736 0x18040f1462991aa 0xd7421e46018e36 0x1804468c3f70e67)) (q (w 0x18060f1839b0782 0x1a5c34e8a2b0d35 0xe443be46978d3e 0x11645ba83028723) (w 0x1c0c19f82a70932 0xe4437c86d50dfe 0x1c0443986f68607 0x3b418187050da6))) (q (q (w 0x4ec183835d0882 0x4c41828697123a 0x5a41e081e903d6 0x2d4c009801902da) (w 0xfd438d839b0e1a 0xc0e30081e307ee 0xa6413180f905b5 0x75c48f86970cce)) (q (w 0x2d4c009801902da 0xd942ec8440867f 0xcfc0f281ed06ba 0x4c00c816d0782) (w 0xc0c300839b16a6 0x1c6c0f183f707ea 0x7943008b5083cb 0x169c349800683cb)))) (q (q (q (w 0xe6c1e080330b5a 0x7b407843038e1a 0x6a425f844109f6 0x18b4317835d06ca) (w 0x175c524863b075e 0x29405183030b4e 0xe6c1e0870d0066 0x3e454443038222)) (q (w 0x7941818732867f 0x23441cd83c103c6 0x7960f1839b0782 0x78a181c263047d) (w 0x22ba0f1c1e51726 0x150c4c686af0a66 0x16142c186ec83cb 0x19c449481e48723))) (q (q (w 0x176619882e683cb 0x79620e83f503c9 0x11cc0d8851b1131 0x21ac26184a3174e) (w 0x13a45bb41b18a86 0xcc40eb83710a0a 0x1c018802b02d6 0xefe2618543077e)) (q (w 0xefc282c3070789 0xe6c2c181b10cd2 0x19c433a82dd083a 0x2941cd81e50762) (w 0xfa44e041b18146 0x78c0d8867683cb 0x23e45c089888363 0xefe209858f01f6))))))))) (q (q (q (q (q (q (q (q (w 0x130c1df8abf0de1 0x6c438286f90e06 0x6c60f1841d077a 0x19bc1dfc413170d) (w 0xbc5b546018cd2 0x19d416f86008d2f 0x107c1cd83910ee2 0x1c6e01581688c03)) (q (w 0x18060f186010ced 0x163c3b883bf1161 0xc438d477188ba 0x1bc234bc697078a) (w 0x1c143818771083e 0x78c1cd81b10c02 0x1aba0d8c1e3084a 0x1c0c37686c110a6))) (q (q (w 0x1c6e299857a8c03 0x78c3b8c1eb169d 0x14cc46c477d8362 0x161c2c986f090e7) (w 0x163437748b18cce 0x234645887050d86 0x14cc5cf84130e71 0x41c53948d591b2)) (q (w 0x199c33788d50d66 0x2476209844a91ab 0x1b0c35888530ddd 0x22c446a48538e0a) (w 0x1992429c41d10a6 0x199c46c88d58a66 0x214c33b841d157e 0x214e3be81e3077a)))) (q (q (q (w 0x19945b9825d0f59 0x1df43338b4f03ae 0x6c442981e30842 0xd8c58141b18cee) (w 0x1a5c05180a50efb 0x2b41e248538222 0x121c2ff81f0923f 0x2d6428b41f18426)) (q (w 0x4ec0b085ff0466 0xda4446833103e2 0x2924109836306be 0x78c212839b0146) (w 0xe6c1098877014a 0x9140f841618362 0x78c20f816083e3 0x4445d887c682c3))) (q (q (w 0x1cc0b18288911b 0xd7c1b583691736 0xb7c07a888d0266 0x16ec088839b0426) (w 0x168430185fb0ba6 0xe6c1fc83b10146 0x1a4c20f8a490c4a 0x8cc05185ad0b4e)) (q (w 0x29443b81610222 0x78c1cd81b10426 0x58e5a784bc82c3 0x2941cd86970ef9) (w 0x8be11781b18146 0x28c05280070a09 0x139457742898736 0xb9a1fcc52f08b2))))) (q (q (q (q (w 0x294524861f0512 0x15ec29786ac8513 0x12f42af45058e36 0x145c29f8ba30bf7) (w 0x187430d84570c72 0x5ac24382e70c2e 0xf1401580310662 0x2941b1835f06d2)) (q (w 0x1a5c118810b075e 0x58411782890736 0x2c41e2428983c6 0xe6c3be445786c6) (w 0xcba301c0a3014a 0x18d230bc30f0096 0x145c349c4bd0bea 0x764162853f16de))) (q (q (w 0xac018816b090e 0xda421283c5141a 0x1df61cd836306be 0x1a4e28b86930ab5) (w 0x1aa435d858b0e35 0x1c6c2c485048e37 0x141630086930a76 0x17d4300c60f057d)) (q (w 0x141427b85510a2e 0x2ac0188753090e 0xd7c1b48425078a 0x180c30b877d06c6) (w 0xfdc0d8810b0462 0x107411782890762 0x214c1cd816103c6 0x121a0d8c1e30736)))) (q (q (q (w 0x7045ca422f8276 0x42c0398a550266 0xa262d085bb0426 0x14fc14485550465) (w 0x3d411785ff0a2e 0xdac1b4832b0f5e 0xfdc1d7836306be 0x174c2d385ad1492)) (q (w 0x84c43b80a30b42 0x157a144c0a50736 0x8cc085816502c6 0x7040b341638426) (w 0xa142fb85058266 0x145c29f81630462 0xb9c198822f0bfe 0xec41b1835f06d2))) (q (q (w 0x16b430f863b0512 0x5840f180a31492 0xe6c1098877014a 0x7043e341638362) (w 0xa142d685f70266 0x44411980a304fa 0x84c052887702c6 0x5861cd81610362)) (q (w 0x19d20b1c3d516c9 0x1e2c33241b18b1e 0xa260b086770cc6 0x1ee429784eb1529) (w 0x15a4338898d0df6 0x263437645bb8a86 0x150c1c885bb0dd2 0x17fe24b84728b77)))))) (q (q (q (q (q (w 0x1bfc38184590986 0x8bc3b885bb0df2 0x16ee20e836306d2 0x98c307c10705a9) (w 0x1c6e0b086628d27 0x15f23a9c1eb09f9 0x16ea3bec22f09b2 0x78c14482dd16e2)) (q (w 0x1dc43b945bb8e36 0x16ec1cd83b107ea 0xacc33b871b03c6 0x11642ff45bb8512) (w 0xf1448d889c8bff 0x24d4556471b82c2 0x86610c82708ee3 0x9c60af841f03c5))) (q (q (w 0x2aca3b9cbaf16a9 0xd8c1e280310056 0x405385c70bc2 0x16bc22b45e1800a) (w 0x4c00c8b650bda 0xe6c2f087730006 0x115e0af81e302c2 0x57c0f183630e35)) (q (w 0x79222bc39b08ae 0x225433241e58b12 0x57c0b086630cce 0x57c0b087708b5f) (w 0x17b609d8aab10ba 0xb4222bc5af08ae 0xcc43aa45af83ae 0x1c6e06880d5008a)))) (q (q (q (w 0xe6c3b8cae716a9 0x1dce0af81e302c2 0xf14058862b0b99 0x7640f081eb06c6) (w 0x17843b98003127e 0x57c0b081e30736 0x22745aa400388ae 0xc0b0839b0b9b)) (q (w 0xf122f0c15f03c6 0x18ae49a8363048a 0x57c0f1839b0bc2 0x76416240038006) (w 0x3ce07982ce8bc3 0x16ea3b9c2b10bed 0x78c22b8003083e 0xac1e2400382be))) (q (q (w 0x20dc2af445782d6 0xa1a2ddc4b5117e 0x1a5c3b847af9612 0x5840f1855f08ca) (w 0xe6c1d882e302be 0x14fc3d747718006 0x118c23286090ab2 0x2ebc05386970b92)) (q (w 0x1dc41b183c5012e 0xb8c0af81e302c2 0x1ebe001839b0762 0x1cc07a818d1751) (w 0x16fc2fe85d7043a 0x170c2e385c5121a 0xac053869702d6 0xf1404b8baf0062))))) (q (q (q (q (w 0x12ec1b1835f06d6 0x17a4300421d896a 0x64089845516ca 0x1fac10e80010026) (w 0xc1fb81e30736 0x1ebc1d7815f02c2 0x87604b8b548227 0x18060af81e30736)) (q (w 0xc441bc02b02d5 0x3d41e2818d010e 0xdac1b48073050e 0x18242eb836306be) (w 0x17242e285bf0bfa 0x18040538aad0b8e 0x2404233846d021a 0x78c1cd81130aae))) (q (q (w 0x57c0b0800307ee 0x78c21287af075e 0x1544467408782be 0xd8c09a845681eb) (w 0x170c2e485ab1292 0x874089c0a7155a 0x242c3b882e30506 0x5840f1839b0762)) (q (w 0x8ea09ac15f0006 0x1a8a22bc21f04b2 0x22f4069825907d2 0x17da2a8c0ed0cc6) (w 0x22a2dfc94916be 0x5b402280550aa2 0x1545ce408b82be 0x22c0ec81e90be6)))) (q (q (q (w 0x16fc2dc85c100e6 0x156c13b827b0506 0xb8c22e84690a16 0x794357407385be) (w 0x198a045c6b30d46 0xb3c076808b1706 0x145c29f85550bc2 0x1cbc039810d08c6)) (q (w 0x19bc055809d01ea 0xdac1b483c5166e 0xe6c002836306be 0x57c0f1841d02c2) (w 0x21c09a83f504e2 0x1782039c00305be 0x17c42f9408b96de 0x764045827b0aaa))) (q (q (w 0x2c9c0b5846308ca 0x1c018802b0d2e 0xb8c0398363078a 0x4d400181610736) (w 0x1ce0af81e3010e 0x2c400981630b9d 0x2432045c697155a 0x63413d87eb04de)) (q (w 0x22c00c810d0226 0xd8c1b483c50e5e 0x5841cd8073043a 0x78c04381350006) (w 0x57c0f1842502be 0xe6c0568b548007 0x1ce0af81e30006 0x58434b862b1559))))))) (q (q (q (q (q (q (w 0xe6c039815f03c6 0x642e640738006 0x5840f1839b00e6 0x1d8a001c00302be) (w 0x234416a4073854e 0x1cdc331829904c6 0x584001841f0cce 0x78c212815f03c6)) (q (w 0xc33b408782be 0xd6456a84d48117 0x27607589470ad6 0xe0af80030511) (w 0x15941c7838309a9 0x16142a1873d088e 0xa9c2a1809c8163 0x3d61f4891c813b))) (q (q (w 0x1614339852f115d 0x17b4138866f0cf2 0x78c20e80030116 0x21c00182b302be) (w 0xa64080876c8007 0xb540f98832810f 0x1982045c58d05b2 0x84c43b41138006)) (q (w 0x58607c82d8826b 0x203a0b1c1351491 0x1bc43f80d7060a 0x124198418d87d2) (w 0xf14055871a8093 0xe6c133836306be 0x78e089841f01f2 0x79643a82770c4d)))) (q (q (q (w 0x8fa10ec02b0661 0x199a0f2c12303ca 0x14cc44c41e383c6 0x9c6130866284df) (w 0xb62144c8a50cc5 0xa3e16a828f0eca 0xb8e13380f90b0e 0x1dfc51d85470acd)) (q (w 0x1db40f982a50eca 0x22ba152c29b1722 0xe6c0b1436b8a3e 0xe0e4dc866482c7) (w 0x157a2a8c9111489 0xa042af45558976 0x16e634786b10acf 0x79635881e50d55))) (q (q (w 0x1aba2dfc50f0465 0x11742dd87e5031a 0xc33e86a903ca 0x7961cd83b105ba) (w 0xec400d822b0b99 0xac42d545c18736 0x107c2e081e48b8f 0x99408941e58cee)) (q (w 0x126c35641e583ca 0xd8c1b4847b0902 0x8cc08484650d56 0x12cc2ae850f0a16) (w 0x19f434785b90502 0x7941d882dd0006 0x23ca2dcc39b03c6 0xa0452d823308ca))))) (q (q (q (q (w 0x28c09a82130ace 0x198c2e0c39b0762 0x78c0f280030b72 0x17261f48a7c8b73) (w 0x17242bf845d03e1 0xd8c1b483c50156 0x1bbc001868b0736 0x1a74377816301f6)) (q (w 0xec420f85b90d62 0xaaa0b1c39b03ca 0x63437d41e581f6 0x4c444886eb0d9e) (w 0xf140558a2f0f36 0x44c10f841f06c6 0x9642dd839b0fbe 0x63438141f182c6))) (q (q (w 0x16ec0f886f10daa 0x96420f839b0fbe 0x28cc338811302c6 0x8e20c6c1630226) (w 0x16fc2ae41f184ee 0xa042e6c4650b73 0x178633d85cf8ace 0x117434a81e50fc5)) (q (w 0x7962f0825f0b9e 0x17622e7c18d0cc5 0xf142f1802b0c3a 0x8cc1b1835f022e) (w 0x1574301850f14b6 0x6340f285cf0502 0xc1cd83b10036 0x58c120841f03c6)))) (q (q (q (w 0x111419e41638cee 0x19a4058806f0556 0x117433782650eaa 0x7c33440b1860a) (w 0x19bc2c2875506d6 0xe6c05883c50156 0x107433c826508ba 0x44c16e841f02c6)) (q (w 0x2c61cd83b105be 0x636091836b0475 0x63443a856308f1 0x19c4132812313a2) (w 0xb7420e81130cf2 0x58c1cd80b10762 0x1e403d84d48163 0x3d20c6c0eb0ad6))) (q (q (w 0x1f8c07ac58501f6 0x3d434041e58d2a 0x1ecc37540f58d0a 0x1cbc05585c90dda) (w 0x10741b18369078a 0x8642f944458722 0x13dc0ef81e708be 0x117e1af8369169e)) (q (w 0x86628b82190a81 0xe442228ba50e71 0x118c119827708be 0xc3ef80f50432) (w 0x169c0b1854f083a 0xec400d81350b5a 0x84c3c9839b0146 0x19c420f81e30cca)))))) (q (q (q (q (q (w 0x2c41d8841d03ca 0x3d620f81630736 0x14a058c0b10cc5 0xc5a78ab103de) (w 0xe6c09a85a10b6a 0x104c13641e58146 0x7941c8866f0a9e 0x2c409a80a31352)) (q (w 0x107c33280f508ba 0x78c1d8801b02c6 0x1922058c6790736 0x78e1c080f581ee) (w 0x2d5a0f2c0ed0886 0x107420f866f0a66 0x2c633c80b102c6 0x1e6a0b1c41f0cdd))) (q (q (w 0xfa406b4219829a 0x177408b426d80de 0x172459a86688723 0xf140558661075e) (w 0x3ec001839b06c6 0x222058c0b102c6 0x6320b1c1a30336 0x8e411f85250246)) (q (w 0x3b453b418d854e 0x10d41de83a9087e 0x117e2658728888b 0x3dc22083810c9d) (w 0x2ac222446381da 0x1b4a222c2670e1a 0x3e41e08b07060e 0xe6c38680ab05c6)))) (q (q (q (w 0x44c22283f704ce 0xf02171c6670162 0x117a222c39b0e66 0xb2c27d445f8b06) (w 0x11141fb86768a83 0x298433944458162 0x11141cd87090cea 0x2d841b28540888b)) (q (w 0xe6c1e0844506ee 0x2aba171c0b105c6 0xef41d486850f26 0x86610f8218888b) (w 0x28fc520817110e9 0xc34339849f09ca 0x9b418286750cd2 0x3a0b8c0ab01a2))) (q (q (w 0x1ac03286570926 0x2144334449380b6 0x640b8884f0926 0x9b401983af15ce) (w 0x44c05580d1008a 0x99433041718f26 0x2ac001844502e2 0x2d44386839b0782)) (q (w 0x1f7c33841718cc6 0x22cc358426d8cd2 0x19bc3ce8676888b 0x198c05882e302e2) (w 0x124e171866e82e3 0x68c0cd808901e5 0xd9c18388f300ae 0x8cc1d7892f06ba))))) (q (q (q (q (w 0x17545c582130b82 0x25c05285a50b6e 0xcc001839b0502 0x199c133808a81e7) (w 0x124c001866101f6 0x12440a582948117 0x104c24d84590eba 0x298454841a38a5e)) (q (w 0x2b8c48281bd052a 0x84c33981a30ce2 0x19a418684130b0a 0x2942d683050cee) (w 0x19842e480a30066 0x1e4c055800301e6 0x124c1cd83c11196 0x5c4058808b0e1a))) (q (q (w 0x28ba045c67905c6 0x7140a140b1843e 0x14943b740f39556 0x8e40c6811b0102) (w 0x50e385823f01d6 0x22a0b8c09f001d 0x164c152418d884a 0x1dd20d1c66f0cee)) (q (w 0x21a0dec29b10aa 0xb7c42786750b2a 0x19bc15586710cd2 0x1cdc11f89df0212) (w 0x21e04584210532 0x28ec2538765030d 0x21c0d142a58246 0xc2e881130e6e)))) (q (q (q (w 0x198c333808b0842 0x8fc0bc82d0810f 0x1c3405580d10532 0xc2e8808701f2) (w 0x21e33186670226 0x28620d1c53715ad 0xacc04542e387d2 0x1aa415586a286cf)) (q (w 0x1bac15586ce8927 0x19a43aa88488a83 0x150405880b5001e 0x2c63c98a6d04ca) (w 0xcba2a0c2ab0cd1 0x158e18783c50056 0x1706045839b15c1 0x1e4c24983130161))) (q (q (w 0x44c132839b0782 0x2d82058c18d0b82 0x2c421a8a7701da 0x1c3405583bd0752) (w 0xd9c0898265031a 0x180a043c663010e 0x2c6043839b0ac6 0x1502089c6290ded)) (q (w 0x2c4210879304be 0x1e4c06840b18116 0x1084058866e8927 0x69411940b18116) (w 0x198405886648a83 0x165441f40b18006 0x173e32186728ac7 0x2ac1e2886f060a)))))))) (q (q (q (q (q (q (q (w 0x2c61d780b08ba3 0x19a42ecc9bb0ce9 0x199c15585630bc3 0x22c39682810f26) (w 0x11322f1c25f010e 0x19241b8837f0362 0x2df4022806b0662 0x174433b8493060e)) (q (w 0x1e4c155826d0cd2 0x10741cd80b10bc6 0x19bc12f808b0842 0x1984332808b0842) (w 0x2c4c04340b18006 0x69427e40b18162 0x17bc30682ba8363 0xaae2c889da84db))) (q (q (w 0x10d43c985c90cd1 0x63438680ab0b82 0x1e4c1338a768577 0x67404444938d76) (w 0x58c1194089834e 0x11042f980f10112 0xd741b682b9056e 0x124c2eb87cb0426)) (q (w 0x169c2d085b500ae 0x2ac05685c1014a 0xaec0c683670e1a 0x4d400183bd0752) (w 0x2c4043808b0736 0x1232001c0030cc2 0x27dc014405789e2 0x6c460408788f6)))) (q (q (q (w 0x6a447240898026 0x2c620e88888117 0x61209ac0ef0fd1 0x21420b1c1f70292) (w 0x163c4c6418d808a 0xaee26d8840834f 0x65a1b3c2a7047d 0x1fbc11f436d89a2)) (q (w 0xd3c21984468927 0x17063238565068e 0x172626282ed08f5 0x1e822e8c4d9091d) (w 0x72c0ae45e3861a 0x17b60eb84fa82bb 0x23aa2f8c27705a1 0x180612385fd838a))) (q (q (w 0x1ed2301c38908a1 0xc142e8413f827e 0x18261c084fa8ba3 0x28f4112882b0e3d) (w 0x18a658781168c4f 0x1dca315c1ef1341 0x9dc0754643855a 0x19f60f9877e8cf7)) (q (w 0xcc2345c3890691 0xa542b4468f86fa 0x1a76087871c8d2b 0x1bb62b684b30c59) (w 0x1f9a377c37d10f9 0x74c12446f180a2 0x1c6e275899a8e1b 0xa7a38ec1cf1075))))) (q (q (q (q (w 0x19f416b471b8e36 0x1cce26581968cfb 0x261a39cc1cb0a01 0x1ce239ec29509d2) (w 0x3bc02a473983a6 0x174609885d080ab 0x1d7626c8131091d 0xa523b6c4971365)) (q (w 0x15a23b7c98709d6 0x13ac4c3477196da 0x1dd627787fe8ee7 0xdb23cdc3790881) (w 0x106c2b2436d8a8e 0x1a74119479d899e 0x15a41b6856c8f5f 0x12c3f3436d852a))) (q (q (w 0x1ed6275883a8f67 0x106c1c3807b06b5 0x8ca1adc4cf05da 0xfcc06f47cb8216) (w 0x1f9e025816a8fc7 0x24923f4c3dd105d 0xf6c404480f8a6a 0x20ae10f8ae89013)) (q (w 0x2a1a2e4c4a30b91 0x163c1df482f8b12 0x20ee29b894a877f 0xa9241fc5330b01) (w 0x4042b142a584c2 0xa3e12d828e8ac7 0x1a4a39ec5830e79 0x149431b46938b1a)))) (q (q (q (w 0x50e15381428c6f 0x2482079c00501e5 0x118c3c8485186be 0x214e15385ea88c7) (w 0xce419b816309a9 0x65c1da83530602 0x240da812f0442 0x14ac1dc8471138e)) (q (w 0x106411c85250ad6 0x2dea0b1c2a7047e 0x40c03b4337805e 0xce607c846280ef) (w 0x15a42b685470e65 0xffc2e04463852a 0x149412943ff8a8a 0xd5c3ab44718a32))) (q (q (w 0xa4e14988c486af 0x3922a3c06101a5 0xd2c17f45c187e6 0x14a41264335866a) (w 0x14a412947338a36 0xf0c18280ab0922 0x215621085370f7e 0x142242eca2b0cf1)) (q (w 0x142616781d70fc2 0x255a0a2c02d0289 0xf8c4c547e1860a 0x10541a4487785e2) (w 0xe8c3c044038806 0x21fe20c89d8882b 0x1dfa444c71b0e61 0x19aa16bc2d703f2)))))) (q (q (q (q (q (w 0x29fc220477f8006 0x108426f8a5e911b 0x225634b80069123 0x1c9244ec15306d9) (w 0x16b2452c51516aa 0x12643d848bd821e 0x150c53d47b188b2 0x123c38f85a2918b)) (q (w 0x2154286857109b2 0x289a2d1c5370842 0x297a42ac277059a 0xd41e345d18ba2) (w 0x1a5201ac0af048e 0xd2c1a446958832 0x232e17b83488697 0x233e29185450772))) (q (q (w 0x149429d885f0929 0x7a40b644958a42 0x118e0a9846290bf 0x234624f814f0b45) (w 0xd22472c9bb0cd1 0xb5c38949058742 0x29e415080eb15aa 0x164c0808b390ad2)) (q (w 0x1252389c4190542 0x118e20c856908c6 0x84c088810b14a9 0x150c3b986949237) (w 0x247639e87868ee7 0x23a217c347085d 0x17ca490c0250042 0x122492c2330216)))) (q (q (q (w 0x170c054404986fe 0x64119492f8b42 0x2ebc4484947925e 0x252e1ce8afc9123) (w 0x12c1e380310fb5 0xe741e147db861e 0x1f6c4abc92f175e 0x261e0f5893f0842)) (q (w 0x114425983710ea5 0x29b400749898aca 0x26ce07d825f1386 0x26e643888cb0961) (w 0xc9429b80b901a6 0x1c8a4e0c3e50776 0x270445a49c3804a 0x3ec4e189b30a4e))) (q (q (w 0xeec1da83a30742 0x2706337840b07ca 0x1b1c44f83a31365 0xb8c4dc49b38006) (w 0x34c00780fb0a6e 0xe8c293898b01f6 0x1e5a171c89f0742 0xb8e4c582e30042)) (q (w 0x2e400782f30cd1 0x102c4d982e31373 0x2704363889f0746 0x34a171c66f0006) (w 0xf9403286c78f26 0x3c02d86c69367 0xf9444f83a31366 0x289416382e304d2))))) (q (q (q (q (w 0x8400746c787ca 0x227c1d1898b01a6 0x164c13449b387ca 0x12c4237872701aa) (w 0x26cc02d805d10e2 0x14744c5840b01a6 0x1cfc1f2889f0a4e 0x1122171c2e30d8e)) (q (w 0xd2c1e1841d0f26 0x227c4c583990742 0xb8c05583e50816 0x11be05788d685c7) (w 0x19ba34ec2b70d39 0x1c8434542e385c6 0x163c1f2840b08a2 0x1b1e13b862e8b1f))) (q (q (w 0xb8c2c7c0fb0b1d 0x1c9e40c88b685c7 0x1ba425988198222 0x18ba438c98d0aca) (w 0x2054317489f9172 0x1a5c00388a4902b 0x18bc28a82170036 0x251a003c111116e)) (q (w 0xb8c33748a58426 0x125246bc0030cd6 0x108420c8569113a 0x227610988b6892b) (w 0x59c49f802d1121 0x2782448c1eb02da 0x130c17884a3143e 0x270610b89029367)))) (q (q (q (w 0x199a4e1c213152d 0x14ac12549c7936e 0xdf433449d18a3a 0x4ec43449d98c92) (w 0x22e645c862c93b7 0x21961cc851110c9 0xb4a4efc29b0cc5 0x1c1a130c20b04c2)) (q (w 0x13a434a4a198a2a 0xeea34ac5430ffe 0x150c394864706a6 0x227c29188708c8f) (w 0x287e16e862c90e3 0x15b429184b31171 0x21c413b8a258ad2 0x289e21489d290e3))) (q (q (w 0x26ac4c580270475 0x26ae1f2821f04b2 0x2a723a7c3e70e9d 0x1c82517c7070a22) (w 0x280c1a4472187ca 0xf94083845107fe 0x40433e43ff8816 0x28ce3ce83488cfb)) (q (w 0x1c1a51fc2b70bed 0x2644818915922a 0x1d5c13b88b70a2a 0xc5c4fc89130966) (w 0x198422a80030222 0x9dc53d40998ce2 0x29063438757916e 0x19c42a187570cc1))))))) (q (q (q (q (q (q (w 0x241455147578426 0x116c52086ad0422 0x16b24b6c96d0a86 0x85c00d89490d2e) (w 0x22dc3178515042a 0x29844b64a418222 0x1aaa4b6c0990eae 0x1d5c4b686f30ee6)) (q (w 0x2a3433140998132 0x1c6204cc0990eaf 0x1a043418869048a 0x1a0e5498685077a) (w 0x24bc43f84b31201 0x252c01a86610cce 0x84c00183bd157e 0x24bc5bf893e8ee7))) (q (q (w 0x108415c826b1296 0x1baa43fc21308de 0x8ac341877311ae 0x1bae081898e8d07) (w 0x1bac07689d90881 0xef455f8665131e 0x100c43847738cce 0x1a0c3b984038d0a)) (q (w 0x2892341c6710132 0x1a3445b82770832 0x2c12342c2b30426 0x1c1c271892b0a2a) (w 0x1a0442c8a9f0e32 0x6c4ab44e3855e 0x108427189f9062e 0x199218bc0030cf2)))) (q (q (q (w 0x19cc003827708c6 0xc5c33c86610842 0x100c34180990d0a 0x217a003c7570ce2) (w 0xe8c4c2409980a2 0x1bb218bc3b501a6 0xc21f890307ea 0x118e4e386788807)) (q (w 0x1ca413b84b30e4d 0x138e2a181110ad2 0x25c20189030d8d 0xfd443283c30d2e) (w 0x100e0888003087e 0xc5e1f382f3062d 0x21941e180ab01da 0x108420184190222))) (q (q (w 0x118c3308757064a 0x118e3378671000e 0x198433c841909c5 0x1a1622a89168d07) (w 0x34a341c6830ead 0x1b420c84151372 0x3b4523866507ce 0x108419286610806)) (q (w 0x24fc4ab44038566 0x1a0c2018756882b 0x19bc3388463000e 0x252c15b87ae800f) (w 0x2632201c21308de 0x1e0038419119e 0x19c2231c2a10d79 0x198433182771032))))) (q (q (q (q (w 0x227c34f46838966 0xc82363c6f90d1a 0x12c4246848b02aa 0xa7c34381558e9e) (w 0x1a2433f8349104e 0x227c231467f877a 0x55414f446384ee 0x118c34883490d32)) (q (w 0x10842b884d90cfe 0x148c29d85450d8e 0x1ca42b285190a42 0x55613b83bd0d06) (w 0x1c0aa829b0ccd 0x1c9400d889482ab 0x44445b8515042e 0x55214dc4030c5e))) (q (q (w 0x40c16b41558832 0x22e4546869e853f 0x1be4259852305af 0x1064398856d0ad2) (w 0x195a231c6670cc2 0x108437a87dd053e 0x1f7414f864a8a33 0x12cc28c88b90d36)) (q (w 0x15a421085230ada 0x135454c83b88a33 0x15b428c80ed15ba 0x198454685690a46) (w 0x1064003815508c6 0x290434d41558cce 0x1c0a231c1eb0dea 0x138e37a869b09c6)))) (q (q (q (w 0x1ffc37c88190d3d 0xd4c26c83b90a3a 0x12cc0db84d509f2 0x1b1a0dbc4e304ee) (w 0x6dc39485650a46 0x1984546827708c6 0x6de20c800702aa 0x19c226ac4211119)) (q (w 0xa6e21087570536 0x6de0db82770cc2 0x148c2a182d70df1 0x10642b685690966) (w 0x138e26a82d78cc2 0xb5c27182c90535 0x5560aa81b70cc2 0x199a0dbc0070ce9))) (q (q (w 0x252c497429b8542 0x19e414d88c485af 0x14661cc899889c7 0x151617883e70765) (w 0x148c14f865b0f56 0x10fc22083f50ad2 0x554271829b0842 0x21fc2014007800e)) (q (w 0xa7c32844038842 0xfd42b485230a8a 0x1c4ce843f0fba 0xa6c271842102aa) (w 0x19940768a70800f 0xc2a786610806 0x3b44f88662853f 0x4ec59e429f853e)))))) (q (q (q (q (q (w 0xa6c14f84e28807 0x8ca003c667000e 0x252c1098035117a 0x2334330429b8c86) (w 0xa7e0db8277000e 0xa6e14d82130f95 0x13e426c88d50ffd 0x7ac33c87290966)) (q (w 0xa6e331829b0832 0x283426c857d0cf1 0x9dc14d841d0872 0x1304443429b951a) (w 0x19cc3d8866889c7 0x17e431d84e3130e 0x153c44881090216 0xacc157845d0006))) (q (q (w 0x7ac0aa829b056a 0x1c0db829f0cc2 0x278214dca8d0cc6 0x724162429f87ce) (w 0x15a42a1867889c7 0x19ca2a2c29b0832 0x136c1598665092a 0x151420c84210ee2)) (q (w 0x554003829b036e 0xf9c47640078cde 0x278c29187810772 0x106407c8a7501d6) (w 0x106404e41558542 0x1c2c88666836f 0x25c4075429b886a 0x146418b449591de)))) (q (q (q (w 0x18ba28cc3e7076a 0x23022a2c8b71382 0x278a2b2c04f05c2 0x199a325c41914ea) (w 0x105214dc29b02aa 0x4443e3816d005a 0x19fe2c18678882b 0x198c15385190929)) (q (w 0x188c4a482b3082a 0x153c21e83f507f6 0x3b415786610006 0x1c2c18679111a) (w 0x1efa20ac29b086a 0x10541ae83610e96 0x10d400385830cf2 0x444193862e882b))) (q (q (w 0x9dc34d84630da2 0x150c32581b70a32 0x27604e8662836f 0xb42a282770c95) (w 0xc3fa811102da 0xb62a1809d03d6 0x6dc55085190da1 0xf041ce85b0813b)) (q (w 0xb41b287db0aca 0xfec312809d141a 0x110421e80ed07ea 0x1e02016c0030a9e) (w 0xf04368839907ce 0xb41ae837306ee 0x10d400384150b3a 0xb614d82c70cc2))))) (q (q (q (q (w 0x2761de8583157d 0xb6338841f0059 0x6de1fa83071541 0x12ba14dc37b087a) (w 0xc9e23c847b08b2 0x5b416e84b30212 0x7b4028887d09fa 0xa6c47b4415864a)) (q (w 0x161c55f8435000e 0x199c21a8007077a 0xf9c20c83ba88c7 0x159636a849585e2) (w 0x118c2d8c4950cd1 0x149c23c4463805a 0x14442a883c68c47 0xcf22a8c707061a))) (q (q (w 0x24a40034625930a 0xdcc220464b886a 0x1a0c26a85648d07 0x3a26ac64b005a) (w 0x2afc26a456580b2 0x19a226ac3bd0c96 0x125420f84d5133a 0x12c2d04495805a)) (q (w 0xf041988017073a 0xfec1838acd0c42 0xc2a783fb887a 0x135633483730cc2) (w 0xb426a83e71365 0xdec1fd44d58cea 0x19a21fdc0030a9e 0x198426a83fb13f6)))) (q (q (q (w 0x290a1fdc419005a 0x14bc15482a7095e 0x12cc2c089e30a36 0x19d4506875309b2) (w 0x150c20e83250cc2 0xfec21c809d0b3a 0x118c163802d092a 0xb42d88435000e)) (q (w 0x1c13382aa800f 0x19ca04ec155005b 0x19920aac66511a2 0x251a147c0ed051e) (w 0x150c20c856904ee 0x84c01a894b0006 0x19fc3ab86790b06 0xaac04e8b788557))) (q (q (w 0xc41ce8b8c813b 0x21a438385510e32 0x199429986948063 0x27433c85830cf2) (w 0x234441c86be8557 0xfee0af87450d42 0x34433980ab0e31 0x1994035825f11a2)) (q (w 0x55221cc0ed148e 0x1c0af82ab0062 0x58c3314031813a 0x55644682aa813b) (w 0x10640b1c5190cd1 0x554231c0ed0557 0x55656180318062 0xc433a81e302c5)))))))))) (q (q (q (q (w 0x55421f83f50882 0x58e3d480d682ab 0x24ba0f1c0f70c99 0x9940a144958112) (w 0x19d228cc66309ab 0x3b415580310536 0x2de433c403182aa 0xfd4018802d1456)) (q (w 0x5564ce8675087e 0x2172016c02d0ccd 0xb4159829b8832 0x125433a402d8062) (w 0xd4016894b0006 0x106426a42ab8426 0xfd428c44958d36 0xaac24a837b087a))) (q (q (w 0x1c0aa80ed005a 0x5562c8828e805b 0x1cd2147c2970cc5 0x55420c84f507f6) (w 0xb4341845d0a9e 0xa6a0aac0070062 0x1c34181550872 0x3020aac02d0062)) (q (w 0x173c3324297813e 0xfd45508305061a 0x55433a837b087a 0xb60188007005a) (w 0xf9c03784a70689 0x11041b8866905e2 0xb40188463000e 0xb60568b40800f)))) (q (q (q (w 0x179a003c41f000d 0xc612382b1055a 0x21ac1fa82770a11 0xcac00b82e882ab) (w 0xe7448f429b8662 0x5c02985b70b4a 0xc345a1832b0662 0x14cc2c18694802f)) (q (w 0x1c2428889168557 0x106615085ae87f7 0x150c26181551455 0x10e6003866e82ab) (w 0x1c4c33344638b1e 0x280c5c044958872 0x3ec20584511312 0x1254330867507ca))) (q (q (w 0x1e8226ac4630872 0x26ec34645098626 0x28c438345198d12 0x197c2888371020a) (w 0x13745048a9d141a 0x1764381840b07ca 0x2832082c5850a32 0x1b4436a84db10a2)) (w 0x13542c281050d02 0x19cc24a843908c6 0x20b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(3,139102515896407),(11,31133049948873632766033936),(14,8117540273316546396293),(15,68916741616798397803937942),(22,1787976884513071108),(24,252559415088153366084869865478),(26,423386197420032007),(27,999917878961766535),(30,1368207),(36,508946894765039623),(42,653661659850430338636724617220),(43,628947897750361596845895303334),(57,139104798310581),(59,7121280977100065587333),(67,623994323909329218578687262853),(68,62128917127173),(69,4021678471983831351342),(72,594278926082371302174263197832),(76,328798509677707281),(78,139102516609076),(88,1148555360442638431),(89,387322213545590788),(116,8117549280517546090629),(121,10847144930335655264275),(122,1318928),(130,9335088446322739839063),(137,68914675234645383171276854),(154,436899746289295377),(155,31131979875570177766735876),(159,255033179546521786635035754500),(160,17531416839961858464342022),(161,76473413518673761124294816),(162,10847144912193109417993),(170,5192928284428313638700532328046624),(174,1035927981732978822),(176,140750441873584),(177,972878686863818884),(184,85222285688964),(198,617055276256231441),(199,175375997321260),(209,127005875413142),(211,9335178533710396661980),(216,508950741579571237),(219,7858736364898371633225),(222,9445872497404247736501),(241,100066363097104),(242,88518270132316),(248,101167217918013),(253,1148550411634352305),(254,1085469776657350801),(268,9408663735840825065607),(270,360328107061862407),(279,495452588557656105),(292,101167352037526),(296,1107986675685302422),(304,9445818439364976746665),(310,288262265613172780),(311,9445881516150320717996),(312,106115288604724),(313,9298023808193998979227),(324,9445872482560236585012),(327,1008923427472744500),(329,139100771778741),(330,16980091054),(331,963870386218524806),(333,11953940565911384170566),(335,125908377288905),(338,8449514115399096279176),(341,1148557009375371447),(349,572024780225306694),(351,174830805057590),(353,4575080794195117850668),(354,567485442510143532),(363,3468379745208156340228),(369,76473081499814375340114007),(377,120960574890117),(385,106115490029732),(395,990909029500059798),(398,72846304040972138493051015),(403,72544257071514820376068260),(410,954878033323925636),(411,450399000030494729),(412,88518270107712),(413,8560262142083443769477),(415,140753663172791),(421,14631444677),(427,9445881522749269713084),(429,1139536613565079697),(435,139100570427556),(437,1153061709319749811),(438,1153060608197492910),(439,4685968442364122497094),(449,103366241099830),(454,8892253978219376681096),(456,14315123785353289572356),(475,77077544414117043620905126),(479,139104395993289),(487,999917878962077846),(490,3285287),(508,1148550411634647206),(509,56631359103008),(511,5192925808548198156435245430907073),(513,4685981958111276490793),(515,16980353228),(519,16980386013),(522,594280436058770428981498159121),(524,1139516820946157617),(535,123160269340877),(540,139103255044183),(546,9297839136966555172918),(555,12282405028),(559,1148557009375428781),(561,139104395894871),(567,391843407506776071),(568,138000991568022),(578,463924642588205063),(583,1071984270166769830),(585,101167217885348),(586,139102515814464),(598,1049465172316979241),(617,8560320698774472466596),(625,567514579836780588),(639,77380144857964065217847501),(642,30239724216356),(643,77380661380308928101482672),(644,572019281996062807),(649,495452587550908438),(672,490925348289396781),(674,30528476322565931942617094),(675,972865490509766789),(682,563005484933021741),(689,132506252222648),(690,80274080735364),(691,563009333223759925),(702,140754603065566),(703,9298185943824139460677),(711,139104395993301),(720,213856219611140),(721,70126220757660545743331415),(722,216055242866692),(723,218254266122244),(724,8855464086055177527368),(725,213858904293420),(726,222652312633348),(727,869298094524858417),(729,959366236768223379),(732,563000534983155748),(733,6789217039384729919580),(734,12953526324),(735,67623992074276),(736,1004423677880828044),(738,3252501),(739,1751935993067790380),(740,1085493418036633764),(741,3350805),(742,37782953708079374922121269),(744,574473998380395573308752715798),(749,3318049),(751,3252517),(752,131954818146391),(753,4685981958111746515017),(754,3350821),(755,30829748429675369062522886),(756,3252519),(757,103366442524819),(758,97314363261008),(759,216057927548972),(760,869295894964731965),(761,217707194990636),(762,218259904036963),(763,222105241501740),(764,224854020571180),(765,110016861775407822307557420),(766,567488741514772519),(767,1085497268072390852),(768,38083524775852071021019158),(769,77380144799410672119685280),(771,106115490046133),(772,508967237542346769),(773,3187007),(775,1153045212618522808),(778,1040432681274671254),(779,391853304319385607),(780,3219781),(781,3252549),(782,3318085),(785,1062975420302393508),(786,65289669010057028514758788),(787,77077581330115492394139814),(788,30225285519868054475153412),(789,508966138030858257),(790,486444289657053225),(791,454900949786730537),(793,1085494518890438791),(795,138001058816150),(798,959377234770149510),(799,1085493419378811013),(800,8560329705973257527462),(801,222105711337516),(802,140202833862860),(803,633902378470248623924932444373),(829,120957017620541),(830,77380587521268439605280937),(833,53332622778400),(834,56631627620384),(837,132506252427473),(839,436889300727111688),(841,1148541612991152309),(843,391858250309730311),(846,38385424153325907069779974),(885,1139543209829392529),(887,436889300593090577),(888,4169401049959085973521),(899,463922444504809545),(901,846777897163497605),(902,1076461478293659798),(903,95118830076058),(904,563009333223923780),(906,106115490029746),(907,463909248217432086),(908,463922444504735766),(909,1148557008704118973),(910,8560329707621518287023),(911,1071984270166614182),(912,139103322202325),(913,990911775527551116),(917,9408852906269715611798),(918,69827377725500),(919,60480052568134),(921,124806919282838),(923,12953329760),(924,9445818463007429484711),(925,77077323035185857238147232),(926,1148557009375174839),(927,15100813376),(928,454910297179234340),(929,977386677893398592),(930,101709120978984),(931,1040449725517078678),(932,69827377872990),(934,968384434159108228),(936,1148550411634647238),(937,508966136890007593),(938,14563409992),(940,1031448024156020871),(941,977381180335259702),(942,1044962120431427623),(943,1318976),(944,972878684649226304),(945,135802304004277),(946,106115355779241),(947,12953526312),(948,12415664168),(949,990910679573176521),(950,1085497268072390820),(951,9445881522747994513591),(954,77380661434359820815483054),(955,14765711573),(956,1148519072331612310),(957,77380587588826834210062549),(958,77380661294669605875671081),(959,1736791),(961,101708449873960),(962,574473094970082794893887996036),(963,1153060609002676412),(964,118761551667401),(965,16980041909),(966,72846340790327503502999688),(967,56631627382820),(968,10805313600),(969,1319008),(970,1153060607593250925),(971,123709554868360),(972,950360688727212182),(973,53332622442513),(974,1153060609606852813),(975,119861264687314),(977,118760209318024),(978,14429642884),(979,10134519894),(980,12282159236),(981,1080973868241920017),(982,1153060605781278896),(985,4169401049959085973511),(986,9408884439714383716527),(987,76171182117838041390874820),(988,139100905971886),(989,32989040255012),(990,4612194984565687156772),(991,572010484829143110),(992,454917442998018089),(993,486444291267928132),(994,9224412492627606724791),(995,454892702644117542),(996,1031425481885687955),(997,270245118056177705),(998,69827377856604),(999,9335160511064878760114),(1000,77380144857964064479248557),(1001,9445818464106941382829),(1002,140204578291884),(1003,562985691106377760),(1004,563017031214440493),(1007,454914145604223049),(1008,109414628007944),(1009,122608030015634),(1010,8412616117598292582454),(1011,328789163828887559),(1012,1040455223679312073),(1013,563009333827764284),(1014,9408924951217289207968),(1015,12685058222),(1016,68725651431484),(1017,563000536661000252),(1018,4169419059958408093734),(1019,101167217918125),(1020,900799097895395409),(1021,990895282853126277),(1022,122606351818844),(1023,1153061709319946478),(1024,30240126844950),(1025,8560320698775009263749),(1026,68725651243059),(1027,72543814219039464590786696),(1028,122060220833975),(1029,563017031214342189),(1030,101165808402441),(1031,1071983720276877513),(1032,292766963879641105),(1033,9445746397715198877729),(1034,66498890031566697129222185),(1035,118761685950660),(1037,9445818464106941358256),(1038,1148524020133961878),(1039,60480052420678),(1040,495452589698629654),(1041,1153027619828441248),(1042,4612194980715517452305),(1043,572024230469492830),(1044,990895283725664401),(1045,125906363785349),(1046,1153027619828383904),(1047,1148550411231879313),(1048,972895730301067411),(1049,12953559214),(1050,60480052568102),(1051,216195324652478471),(1053,8892375605650314944687),(1054,7969822201691711471749),(1055,1148555359906676919),(1056,67627347927110),(1057,77379554481080115515695264),(1058,9445746396066469306528),(1059,74357424237336549335113896),(1060,972888032779960453),(1061,563003286044188752),(1062,9076838540034976899143),(1063,563012082606833700),(1065,139100570427539),(1066,626473225859204676597299257377),(1067,1040432681274720431),(1068,463926292795432998),(1069,131398552535110),(1072,527425932573054203882028130429),(1073,1148519072331612326),(1075,846777897163235461),(1076,463922444504735782),(1077,9445872513900143747260),(1078,8855473099851636269140),(1079,463918595878494230),(1081,1148557008100139191),(1082,124806919266468),(1083,1139536614907355337),(1084,77380587521266241387331744),(1085,8892371100950437871782),(1088,8523224525002509566087),(1089,1031425481885761669),(1090,117659959222405),(1091,572019282331623472),(1092,1148557008704340161),(1093,1080943079768596521),(1095,990895283188793477),(1097,1148519072331636886),(1099,9298239956233342033961),(1100,9445881518900375175340),(1101,8855337954475728314409),(1102,454896551404675113),(1104,972894631594369157),(1105,1130533264211607716),(1106,3099323250600973582342),(1107,963869838073323654),(1108,125355601207437),(1109,14430150852),(1110,118760209293448),(1111,1153061709319946462),(1112,1157564200911634496),(1113,100615448576132),(1114,117112149426308),(1115,454896551270432809),(1117,4612194980714644938793),(1119,563009333827960868),(1120,508960089106317320),(1121,56826302738913760392159305),(1123,106115355779217),(1124,495452590638030889),(1125,125908712857797),(1126,508942496047636512),(1129,1148557009375445207),(1132,1148557009710989505),(1133,968380035039142038),(1134,7584186439),(1135,1153027620095795233),(1136,1134960438116220960),(1137,572025879736918076),(1138,109959686529111),(1139,563012082338537504),(1140,567488741313462316),(1141,567488741514788908),(1142,125357748953229),(1143,68916889244808477935108256),(1144,68725651243067),(1145,247606143699950350403966746630),(1146,1148555359906676951),(1148,9445818456959444689056),(1149,6510313504),(1150,90712461066248),(1151,33852284393686771224117264),(1152,59380406231045),(1154,14295916748),(1155,9408924967160811806901),(1156,68725651152941),(1157,68725651284027),(1158,37782953708079925550268453),(1159,4132358936425484615696),(1160,56631425687559),(1161,59380540940324),(1162,463924643528065097),(1164,69827176439840),(1165,1764713253186938012756388855562244),(1166,9445881522748665733303),(1168,7674732831760427630725),(1169,1153061708514517214),(1170,119685870012375052243550249),(1171,9408924972110828986569),(1174,1783461190257983532),(1175,46180696375300),(1176,53331213467656),(1177,108312969494662),(1178,2751774725),(1179,77078319285472674971369664),(1180,9408924951217557602464),(1181,132504104681649),(1182,972895723387936791),(1183,3221561349),(1184,124801348304932),(1185,14832845013),(1186,1810645),(1189,51682885427219),(1190,1139540462862188716),(1191,9408947495606255362220),(1192,56631627276329),(1193,8412688192243150422148),(1194,1026939476592099475),(1195,3468379745208089231364),(1196,563012082606932016),(1197,121502545199136),(1198,436900845800652817),(1199,138001058799780),(1200,9297978721614351212598),(1201,55617265986633109827395657),(1202,4612194980717128228932),(1203,8523395679932774949014),(1204,8523395679932774531204),(1205,990904630581133457),(1207,101167217918126),(1209,53331213451296),(1210,33853944789817235360546820),(1211,463901001544548359),(1212,6913015889),(1213,1148538315999994054),(1214,631423777164367615204283351078),(1215,563017030878896181),(1216,123709890928844),(1217,4132561619849797025836),(1218,110510717608068),(1221,1139534415280120004),(1223,1139543209829392544),(1224,972895729965523104),(1225,609136020532996765652469678230),(1226,609136020532996765652469596297),(1227,9076798002144061571255),(1229,1148557009174192321),(1230,508960090515644448),(1231,972878685320388741),(1232,508966138030718993),(1233,80274080735366),(1234,62129319985225),(1235,118759605141639),(1236,3689673111849440165892),(1237,76472970819349933284827304),(1238,9335178527112722612397),(1239,7121289990348513476753),(1240,8892375604550803300525),(1242,116004785676310),(1243,140204712829121),(1245,69826572378185),(1246,123709823836373),(1247,1035925232349929606),(1249,463901001746030614),(1250,887312493034512518),(1252,123709823819986),(1253,77380144799411771899830473),(1254,990910679573143685),(1255,77077913344508114605703313),(1256,116010826260646),(1257,9445881521099398504670),(1258,8117549289861649940613),(1259,8523368657784919343254),(1260,109960827248721),(1261,3800452665382795665449),(1262,968384433152663702),(1263,139101174472756),(1266,118761551708365),(1267,1013428677710028996),(1268,9076798003793396162695),(1269,9076770979996205637767),(1270,124809335447748),(1271,16980304085),(1273,1130525566757953671),(1274,68010268698602297154412704),(1275,138554573168781),(1276,463926291520200745),(1278,77380661308244735987212496),(1279,120960776315027),(1280,118757994446857),(1282,7969930299079227113605),(1283,8781695141207319584934),(1284,508967235931873297),(1285,1135039063399170237),(1286,508967236401635369),(1287,562985691106394148),(1288,127008023060627),(1289,1148557009375502517),(1290,2597141),(1291,1062977070777794597),(1292,463922444504735795),(1293,609136020754362200886062153862),(1294,9076798003793396162710),(1295,887268506998317097),(1296,72846340934460285912645768),(1297,7969898764533436170375),(1299,77380661420846272550281435),(1300,968374537145335958),(1301,1148557009375502556),(1302,91816133935174),(1303,495452590168531017),(1305,1153060609606852826),(1306,139653010940125),(1307,423386197419933718),(1308,19647073935790005314174980),(1309,1031430430090764457),(1310,1040432681274720422),(1311,1819524072137408556),(1315,79171347292193),(1317,563003285440069692),(1318,123709689569481),(1319,959377233897848968),(1320,67707742059747068282585233),(1321,1148541614467629239),(1323,563000534983090213),(1324,131957436235919),(1325,563000534513369133),(1326,72846562344937562689806512),(1328,140204713058535),(1329,9335178463332792803345),(1330,1153045212618490032),(1331,572025879535558743),(1332,106115154362518),(1333,828755250907365511),(1335,1107988325019869350),(1338,8855504633851362640032),(1344,1148557009173881015),(1345,69822255308813959751778391),(1346,954875284611965093),(1348,1153054008711504032),(1349,9445818439364641202336),(1351,633901768398830479986183807017),(1353,463926290647785513),(1357,995412079304810661),(1359,495452590638293065),(1360,66498778815166203975770182),(1361,9408979012556504359090),(1362,77380144799411771899814089),(1363,1085491219550249153),(1364,121502545084448),(1365,47832447107091),(1366,28588510330884),(1370,14315123789751604518916),(1371,972895729361354899),(1372,1013428676367679624),(1373,1013427027100237960),(1374,7896107245602079424593),(1375,139652338819167),(1376,139646366089276),(1378,8892402627796626940069),(1379,2656412220204165152772),(1380,508967237542551600),(1381,2072797),(1383,999917878961954963),(1384,1153060608667254963),(1385,9445746396616157954241),(1386,130306893258912),(1387,135252212621462),(1388,1148524020133937302),(1389,118211661537463),(1391,69827176570988),(1393,454899300049502253),(1394,968384431541895313),(1397,120960574890180),(1398,117661167575177),(1400,454892702644117512),(1401,9076870068535266394247),(1402,9076766459352336187558),(1403,463901001410486280),(1404,1153061709118554343),(1405,549493036447842323),(1407,7969961814929762943112),(1408,118757323317384),(1413,31131795439656287464644612),(1414,3800484189480675614761),(1416,118209849516198),(1418,126457260597415),(1419,292763116058746912),(1420,4612194981816908029993),(1421,69827377856572),(1422,55617265986633110162939977),(1423,55617339782617703767531593),(1424,68723436593188),(1425,69827176489057),(1426,14942326625993236824068),(1428,143617668984422448746939432964),(1429,62128917299232),(1430,68726724976693),(1431,1107986125795172502),(1432,508967236401504301),(1433,62129789599789),(1434,6375940164),(1437,67627347927078),(1439,62127776071727),(1441,56630687752199),(1442,6913015855),(1443,508950742452011053),(1444,118760209318038),(1445,968384432145957014),(1446,1787975784867184646),(1447,7584079920),(1451,1148557009711014110),(1453,69827377741895),(1454,69827377684562),(1457,563017030409134125),(1459,15101305050),(1460,1843421),(1468,12885942327),(1474,140200014946454),(1476,1026941674272915508),(1479,106115490054320),(1483,1148518522240155798),(1488,972883634666340502),(1495,29688357502980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135620585850c8d 0x1b042c989b707fd 0xf8c3bd43ff877a 0x22c428486bc8a33) (w 0x1c1ff85190b26 0x41428c843887ff 0xb74575451988c6 0x1abc4d5869b13f2)) (q (w 0x102c37a87030566 0x142433c451b87fe 0xc5a284c4390b0a 0xacc07d86ab0f52) (w 0x146c28486f905e6 0x19841ff85190b0a 0x118c08284390816 0x19cc082843910ee))) (q (q (w 0xc5e01c8252820b 0x164c20582a10cf9 0xffe33381050872 0x17cc2d6802d12ed) (w 0x19a2284c2ad0c86 0x146633a86790bc6 0x163c26a82b30cf1 0xffe21c83e507fe)) (q (w 0x10e41f284d50cf1 0x15bc28c44d588c6 0x1bc17981628a33 0xf94332825f0a32) (w 0x118c26a86710816 0x41621c810507fe 0x262a1ffc3850691 0x10e41f287211196)))) (q (q (q (w 0x198a082c1050817 0x41433944638246 0x12340218320820b 0x1c17145198916) (w 0x1352003c439020a 0x1994082c4950566 0xb8e21c80071356 0x1c08282a70705)) (q (w 0x25c497400785c6 0x1e2058006820b 0x13ba171c0ef12b9 0x11c41eb81d30912) (w 0x14cc2bd857d0a46 0x102e16f89648707 0xf3221cc0bd0e8d 0x65a24ac42b07ba))) (q (q (w 0x15242a5883b0fa2 0x13940fd8af90a42 0x3fc22644d58b16 0x15461fb855c8a37) (w 0x26522b4c0ef1021 0xcec007458f874e 0xe142798ac48b63 0x4cc59444f38322)) (q (w 0xd7c28883c08b9f 0x12d427c45d992f2 0x122c02181588bc7 0xc3364159891a) (w 0x191e003866a8c43 0x191a325c04304a5 0x21e41a446478006 0x112c21385930542))))) (q (q (q (q (w 0x104c2c9810707be 0x125629884948b27 0xf3c1e983f10861 0x12e425a88f287a7) (w 0x14c42158b5687e3 0x15ac2a1859c8973 0x10c1fc465f8ada 0xa143e540438ea2)) (q (w 0xb5e16b89568cfb 0x28233fc4b30abd 0x1a061d38227017e 0x1a1e35380030d49) (w 0x1052344c0030d71 0x18ec260437f86fe 0x40441644c18bf2 0xf844f585b08d1b))) (q (q (w 0x16c618c85351422 0x113a348c4c30ed9 0x7ac2f1469587be 0xeec1fa855e8d33) (w 0xcaa34dc2dd08ca 0x1b1e4bc869f8612 0x1bb62a1858310d5 0x9a2384c41113e9)) (q (w 0x2d32389c0d51696 0x102442147218146 0x163421586948e4b 0x1c9e20683ba8d2b) (w 0x1ca621383fd0895 0x16fa398c40d1379 0x1cd64058285022a 0x1cea393c3e50e4d)))) (q (q (q (w 0xfc431473b820e 0x1d1e10f8255103a 0x22da10cc0b90431 0x158411c474b900a) (w 0x1d041d845618a4a 0x1d3e0fc88328e83 0xf1a3abc1eb02cd 0x186c1724771883e)) (q (w 0x186e1098a0e85cb 0x180a3b9c87b0dfd 0x1ca41a446038812 0x67c167477b8c06) (w 0x1164320419f8352 0x27e04f80e28c83 0x112206fc3ef01bd 0x9cc07543ef87c6))) (q (q (w 0x109c50e40e581ca 0x101620283b484e7 0x22d21f7c40d07dd 0x269c06d83b50042) (w 0x1e0607d840d0e4e 0x279a3d0c5890a0d 0x10444ea42f785ee 0x75404147af868e)) (q (w 0x1ec60f4816a83ab 0x244a3bdc3d90ef5 0x12de25b88870336 0x1d3e16c874f05a9) (w 0x17fa050c2290141 0x27a41914229898a 0x14e44cb432392f6 0x1d4402183208f97)))))) (q (q (q (q (q (w 0x1d462c589d28087 0x12423e8c91112ed 0xc6422c849903a6 0x126627684f10a6a) (w 0x1852276c0671309 0x6408c44f1935e 0x15c41b2832a8fb7 0x10f21b2c42306e6)) (q (w 0x201621187dd86e6 0x275a408c531129d 0x2fc1274819863e 0xf4205fc539044e) (w 0x10241a4424f8a6a 0x11b60d0846c903b 0x15ea416c5950c05 0x14407848398a92))) (q (q (w 0x3ec00587ae9087 0x941aa82fe8f5f 0x1604292824a85ff 0xd742ec43558a66) (w 0x1f64287867c86bb 0xbee17d83488bb3 0x3a1d2c3a50f9d 0x20ac00747cf817e)) (q (w 0x214605c88808fb3 0x1f663ec821f04b2 0x14dc12c80b504a1 0x188433547d98fb2) (w 0x217e12e82d090bb 0xd123e1c2df0f85 0xbae1758345870a 0x22e2ae826b0115)))) (q (q (q (w 0x130c2ff8a9b0d21 0xe4e1c9851a870b 0x160228dc0ff139d 0x216e29d850b10b6) (w 0xd8425e82e10655 0x8742d348659376 0xf041ce886506c2 0x109431d8749078e)) (q (w 0x1d2210ec5f90be6 0x64c03b48658392 0x21ae07b87fa80ef 0x1e5a34ac1070d29) (w 0xc1c3b8479787ca 0x1d0616f87408ee3 0xdfa389c3e10e25 0x734041437f82be))) (q (q (w 0x285a041c093011e 0xebc2b385b90966 0x392047c28105ba 0x198a049c9f715aa) (w 0x72c0ac41cd84ca 0x289a0acc503091a 0x19e4132c5890a92 0x1f540e5848c90e3)) (q (w 0x1eea0e5c52f0a42 0x21de1428b1b034a 0x21e60ca84ef107d 0x3a344c6890d6d) (w 0xcd40ac487b8176 0x14d4245812b0246 0x125c2ff876d08b2 0x5661b183c28247))))) (q (q (q (q (w 0x1b8c00180070db5 0x122e1b18b5a866b 0x1db61b0835f0e91 0x21f60e281c9090d) (w 0x19ea43fc2e9065d 0x19c069467b87ea 0x221e19083b69103 0x1422446c3e112cd)) (q (w 0x212422245098562 0x2284295883c888b 0x22464d3800e907b 0x2722283c58b0a0d) (w 0x288a44ac3a107fa 0x3a44fc0bb07c2 0x227e44f88a1956e 0xf7c05b83a70e55))) (q (q (w 0x219621088648e57 0x2c621e80b109f5 0x2a92458c3e101b5 0x1e944b448b58b12) (w 0x22f646e83c09173 0x24c2462c2dd109d 0xbe41dd48cf860e 0x7f610481fc85f3)) (q (w 0x1f32104c06d1601 0x1352045c53d0116 0x13fc1a447cd892e 0x13fe27282650b12) (w 0x1f160cb87d50f89 0x12261eb84890b01 0x822468c5430b3d 0x70c243420987c2)))) (q (q (q (w 0x13142814487837e 0xddc20f843c8a07 0x198c13187ec91ab 0xff4214873a84c7) (w 0x235e51d86628fdb 0xeda46ec0070ced 0x125c4d848f3863e 0xf6439448f788b2)) (q (w 0x240e29788388e53 0x9a2489c51d15ad 0x245e06980d500d6 0x45c2ef82b11259) (w 0xb5a494c019123f 0xdec425492b806a 0xcac42684fa9097 0xaee15d8826909b))) (q (q (w 0xbe2316c4b50c59 0x2ec40c42f98812 0x324061883c9033 0x209e21688388187) (w 0x1d2a41ec27d11e1 0x11944ba48f187ea 0xec452d85b90abe 0xfdc2a8850d014a)) (q (w 0x287c1dd492d8426 0x18921ddc3f50aae 0x155e1f08a110632 0x84c12381c5027d) (w 0x22044c280d2827f 0x14c42168a1c8c4b 0x1026204876a9263 0x27723b5c849113d))))))) (q (q (q (q (q (q (w 0xf8406a489f816e 0x9543314947817a 0x252610b8afa84ab 0xcea4a7c42b04dd) (w 0x1b7a19dc49d0632 0x257637389578006 0xd224b2ca8b0cc5 0x116c296496784e6)) (q (w 0x158e12e85628a5b 0x198a204c3e30811 0x158c33a4907920e 0x38c06f80ea8ac7) (w 0x9840fd89be92d3 0xeec45f41fb85a6 0xe2c22842618222 0xe2e0288af085a7))) (q (q (w 0x268a1ddc8f11029 0x35406d89a7016a 0x1ef625a87bc902b 0x87206fc0df01c5) (w 0x151c2b2421d860e 0x3cc054456581a6 0xd041a5834291e3 0x2adc43388908687)) (q (w 0xd2e07c88ad0532 0x1ef2202c3a10809 0x1a6e25a87eb0d36 0x1c8a448c2771495) (w 0x3fc169496d8836 0x196e3d5865a85a7 0x112a3d5c97b0691 0x156a169c2d30c8a)))) (q (q (q (w 0x157a2a0c2850a82 0x113a4b8c7eb075e 0x10344ff497781f6 0x25c625a897092f3) (w 0x171a3abc13b0ead 0x14c441c45c7855a 0xa6614c86629073 0x2321d9c8cb0765)) (q (w 0x8e433148cb83aa 0x261624e8a068473 0x1a0a274c4e90af1 0x10b41914579883e) (w 0x88e11186628647 0xbe24c3c5150a81 0x66c2df42f987ca 0x9fc0cf82cf12fe))) (q (q (w 0x67e15186628337 0x198a08dc11b0cc5 0x8ec3314237846e 0x94612886628477) (w 0x198a145c28b0cc5 0x8fc331423d847a 0xa8e3858662847f 0x198a090c1210cc5)) (q (w 0x964331425784ae 0x87e10f866284b3 0x198a110c2210cc5 0x49c33142918522) (w 0x4ae0958662824f 0x4b2134c22b04d1 0x8d4331412d8456 0xa9e1538662846b))))) (q (q (q (q (w 0x198a2dfc8ad0cc5 0x219c331470b8fde 0x1fde3fb86628fdf 0x198a3dcc7b90cc5) (w 0x220c33148679126 0x21d643a86629107 0x198a449c8a70cc5 0x236c33147c98f92)) (q (w 0x181e3038662914f 0x198a456c96f0cc5 0x271433148239046 0x25be509866291b7) (w 0x198a430c8610cc5 0x16cc331401f803e 0x258e4b186628b67 0x198a4bfcad70cc5))) (q (q (w 0x2c74331482b9056 0x262e59786629313 0x198a3c5c78b0cc5 0x1a4c331498d970a) (w 0x16ee2dd86628d27 0x198a152c2a50cc5 0x50c33141a38346 0x6f60de86628287)) (q (w 0x198a3b1c7630cc5 0xd9c33144938926 0x17ae2f5866286cf 0x198a039c0730cc5) (w 0xa4c331485390a6 0x1c5638a86628527 0x198a0f8c1f10cc5 0x8ac38943038606)))) (q (q (q (w 0x39611580e48e27 0x198a10cc2190cc5 0x1d1c33145618ac2 0x1f663ec86628e8f) (w 0x198a049c22b0125 0x257c33141238246 0x115e22b866292bf 0x245a489c9130cc5)) (q (w 0x30c331422b8456 0x7ee0fd86628187 0x198a47bc8f70cc5 0xd2c33148c39186) (w 0xc8e1ef83228697 0x33622380cd0899 0x198e29e84b515bd 0x245e3b6848b0661))) (q (q (w 0x15f21bfc4f506fd 0x2346297858111a2 0x12d434c83610ea5 0x884148823c86c3) (w 0xf641cf83b28523 0xf6643a84768767 0x155a34cc3e50f01 0x16b22abc319140a)) (q (w 0x146a3c0c5cf0fce 0xf1a200c4290802 0x8fa28dca370ba2 0x10b42bb45d1839a) (w 0x203a4cac5310a92 0x2f448944998932 0x147c11d49138f96 0x1a541a6873a8a3f)))))) (q (q (q (q (q (w 0x128c239434d8856 0x110a262c2ed098a 0x199c3378381148e 0xf8405d80d28d2b) (w 0x21243d4473b80ba 0x26660118080932f 0x7e60fc810305a1 0x1eea4d1c3a312a5)) (q (w 0x20a4d5c0a5123e 0x1d43918347072a 0xe5607b800b0012 0x23e140808f1495) (w 0x18a2391c2a70471 0x296c2af853f096a 0x77459f46298aba 0x26c655e8442935f))) (q (q (w 0x2c8459681110979 0x15241a449b38316 0x11e40dc8028936f 0xe844a141298252) (w 0x6e614f82f115d6 0xa7e3c484050691 0x11ea178c0410c95 0x207c1e043a18cfe)) (q (w 0xf0620f84dd0626 0xd221f7c38f07dd 0x49c11e4405871a 0x105e20b896a8c97) (w 0x79c11981a509f1 0x125c27f41e784fe 0x13fe1bd84f684ff 0x1f2a33fc37509ed)))) (q (q (q (w 0x2ec068478987be 0x2cc45a7481f80b2 0x296c4d5435f86be 0x2d3a4a1c2810426) (w 0xdcc25e843d03be 0x17742f285ab0c76 0x14fc2dc8567022e 0x294140845d0aa2)) (q (w 0x77c2878a5a83bf 0x292a0efc2810aa2 0xfdc14085670b9a 0x1e1c27482948b9b) (w 0xb8c02945dd8692 0x28c2d285b7166a 0xdec460832b005e 0x169659a87dc80a7))) (q (q (w 0x1d02236c1a908d9 0x142c1b245b78462 0x18d2235c46b0f0f 0x119c18584bf0e42) (w 0xd941b9850b0656 0x12fe323866c88cf 0x17da151c2710545 0x25c01847818f02)) (q (w 0x21ba018c213000a 0x142412287dd873a 0xac415687808a13 0x9e613c85ce9357) (w 0x7e10f8259003d 0x10521cbc347072d 0x10941b7441582be 0x25c21b7c76d09c2))))) (q (q (q (q (w 0xebc48549b98502 0x4c0178aac937b 0x2c24dfc3330656 0x2941c849c18faa) (w 0xe461098a0f0b8e 0x271615c8877147d 0x19aa4b0c9610d49 0x1e324e3c67707ee)) (q (w 0xc84248426784ce 0x19d426c81e68f1b 0xe4610983910b02 0x194e32980030ca9) (w 0x16f4455829911b5 0x16f405d8b4891b7 0x198246dc8db07b6 0xa643f74187830e))) (q (q (w 0x19bc08383df01b6 0x22823f7c66d0b7a 0x22861ef85bd020e 0x8fa4e4c5910511) (w 0x277c11c49cf8532 0x1fbc450866e93ab 0xd3c19e47ef8cda 0x14a411c433d86a6)) (q (w 0x118e2318660869f 0x19bc08383df134d 0x1fbe33685bd0fde 0x16f407c829905a1) (w 0x16f41a548a183ae 0xa64181434b87c2 0x19840b6810913af 0x3a450c8a1008a)))) (q (q (q (w 0x88c11d49e19422 0x279e39686f893c7 0x228433683e10b7d 0x5c605d81708b7f) (w 0xc9a46dc8db0cd5 0x1fcc2af82dd0966 0x19c4095830304ee 0x16f44c483f704c6)) (q (w 0x16f42cb882284c7 0x1dca193c54f086a 0x91c39681310276 0x220c181821104ee) (w 0x98c19386710256 0x19842de8989001e 0x2ec1e4866907ee 0x34406d80ab016e))) (q (q (w 0x196a108c8db0b7a 0x276422142638ff2 0xfdc10880ed0206 0x2624338421191b6) (w 0x2f445343278cd2 0x22842df82110cca 0x37a108c7ef0cda 0x214c1b38b891152)) (q (w 0x277c2de829301f2 0x20206fc2110cee 0xfd42b580eb099e 0xec1eb841d087a) (w 0x98c00780bb01a2 0x1584295812b024e 0xd9c03982891392 0x16f407c88530e46)))))))) (q (q (q (q (q (q (q (w 0x1fbc33680df13be 0x275201dc2110cee 0xb42039c5bd0446 0x40c3918221118e) (w 0x19dc4ef85bd0076 0xee336834b0422 0x152c13a817101a1 0xb443b281790442)) (q (w 0xa6407c89d70546 0x98c22140818b7a 0x4843a6878481bf 0x1bc2548267054a) (w 0x49e2de889f07c2 0x20601d80810cd9 0x19c20b8c12113ad 0x1e94068417992c6))) (q (q (w 0xec2de817101f2 0x16f40de41718cda 0x19ac3a08670837b 0x1f244eb81090cd2) (w 0xa3c09385bd001e 0x5c4032805b086a 0x49e33687ef0076 0xfd44e385910379)) (q (w 0x10d401d828f024e 0x3e416a41278fde 0x16f42cb829902e3 0x2ec53541bd886a) (w 0x277c2de82a3001e 0x16f40a1421180e6 0x27720dec1bd07ea 0x99e2de82a310f6)))) (q (q (q (w 0x99a0dec0f90379 0x37a039c07313be 0x6f406fc0ed0206 0x21b4564407380e6) (w 0x84213ac6df0dba 0x5e413a407380e6 0x5bc0bd805682f3 0x16f429a89d7069e)) (q (w 0x5e43b2828b03e6 0x75c3b288d70cd2 0x1cc33b81bd0b7a 0xb6a0b7c435051e) (w 0x2b0206fc5bd01be 0x6f40b780df04ee 0x1cc33b84350b2e 0x9dc2dd89e681bf))) (q (q (w 0x1bc152867504ce 0x1cc33b80df113e 0xec0408127037a 0xee3f7866d0b7a) (w 0x25fa039c5bd02e1 0x149411c4081817a 0x49e2dd867081bf 0x5be1fa88c50771)) (q (w 0x26620bcc1b90cd1 0xb44071870f118e 0x3e42c0842f0fc6 0x37c3b1803b077a) (w 0x88418186930b7a 0x2e3a06fc7150446 0x8842de8197039e 0x2e3a06fc0df0e2a))))) (q (q (q (q (w 0xc0c2de80df0356 0x19aa039c0730b2e 0x16f40398003013a 0x1dfc01d40738076) (w 0x224c11c409d87ca 0xef42de89a701aa 0x27403981070076 0x24ec168403b80e6)) (q (w 0xec2de87150442 0x2a8201dc29901f2 0x1982039c4250eda 0x87c428405b80b6) (w 0x10441c48ad2813b 0x5ee0c1866081bf 0x13c00d8307065d 0x84c237839d125e))) (q (q (w 0x6f61d5890c8307 0x18ba0e7c25d1621 0x2a3c16f83ab0b6e 0x99e05e898c8423) (w 0x412103c2070375 0x51c38541058032 0x9d612b821f0496 0x3c03a80610119)) (q (w 0x92c05c80b503a2 0x1c2c4338275108e 0x8e412c8533043e 0x3bc3248259043e) (w 0x27c4b4428981da 0x27e0c9819f00f2 0x14cc09082750ba1 0x3c05a898a84eb)))) (q (q (q (w 0x86610c853304ea 0x1d54437839b0cd5 0x1ec213ac66f07ca 0x267c06d8649008a) (w 0x3c125813104ea 0x2f405c80b50cda 0x87c339898d0156 0x86433082590a66)) (q (w 0x1fea10cc0ed0512 0x215c456427596d2 0x86610c821f04b2 0x19ba145c0dd001d) (w 0xf7c42e428f948e 0x96407680d507ca 0x1ea4061885c8527 0xa4e12c8293017a))) (q (q (w 0xf9406880bd10b9 0x964076829301b6 0x115c49988608527 0xc1e1866b0732) (w 0x19b455f86470cee 0x2e405a86790cde 0x86410f80ab017a 0x19ba151c29304b2)) (q (w 0xb2c0b642a58526 0xc0e022806b0cc2 0x19643288b1f0ca9 0xf6c06880ef0606) (w 0x19e407680d507ce 0xa8c0d184570212 0x86615282590432 0x964528853904a1)))))) (q (q (q (q (q (w 0xa4c0768219051e 0x150c1ab42198546 0x1a9c00386868527 0x193407b81428547) (w 0x1d4c31586610f06 0xa9c350865f0966 0x50e21a84f50076 0x27f2152c34712d9)) (q (w 0x12a433043038b12 0xd2e16f8972868f 0x151a04ec2590139 0x14c4413435781ee) (w 0x30e06380c28733 0xd32063c3e30e49 0x3f43a7434d87be 0xe761f0876a8737))) (q (q (w 0xc8a1d5c589129d 0xf842ab43238a62 0x7c614081f08787 0x7a07fc0ff05a5) (w 0x14bc3c6401f8372 0xf26297848885a7 0x1ffa1ebc0f70ac9 0xc4c1b7442f8b06)) (q (w 0xdbe087891a8627 0x1982130c2610775 0x80433041ff83fe 0x80e10186608403) (w 0x198208ec11d0cc1 0x7cc330411b8236 0x82e105866083e7 0x1982244c4a50cc1)))) (q (q (q (w 0x129c330449b8936 0x127e24f8660894b 0x1982250c4a10cc1 0x9c4330425b84b6) (w 0x836106866084e3 0x19820fbc1f70cc1 0x5d433041f583ea 0x5de0bb866082eb)) (q (w 0x1982035c06b0cc1 0x194330406f80de 0x18e031866080cb 0x198202fc05f0cc1) (w 0x97c33041218242 0x95e12b866084bf 0x19820a3c1470cc1 0x52c33041498292))) (q (q (w 0x5460a886608297 0x19820a7c14f0cc1 0x494330411f823e 0x1a60348660824b) (w 0x19820b9c1730cc1 0x734330414d829a 0x5fe0bf8660839b 0x19820bec17d0cc1)) (q (w 0x6043304185830a 0x56e0af815a8303 0x4b2097c15f025d 0x57c258412d82be) (w 0x12a60af84ae894f 0x9a2038c15f00e1 0x13d420a415f82be 0x1056105818484d3))))) (q (q (q (q (w 0x1af435a81b90d6d 0x12c60a6800e895f 0x582267c58b0cf1 0x5862c5820b0ece) (w 0x151e10f82590471 0x1f7c04d8373137d 0x292a04dc3f705be 0xb7c1fb87410462)) (q (w 0x75c578820a8aaf 0x151428a86968ac3 0x283436145458466 0x1943e745b78e02) (w 0x96c20a45bd84be 0x16fe0378184882b 0x174612f806f02f5 0x2bd2315c25b1479))) (q (q (w 0xf22323c53904be 0x2b6c5348ad90a4a 0xeb61d689f88793 0xb7c3a0867b0c5d) (w 0xfdc2b346558222 0x34c0af806e8acf 0xbd4043465b81aa 0x160c48e4661824a)) (q (w 0x53c12d88628cf7 0x19fe26e867e84b7 0x19b2349c58d0cf1 0x17862ca86930bc2) (w 0x2e82349c0651575 0x843d4470f816a 0x41c3938b4901b6 0x11e238ac3e504ba)))) (q (q (q (w 0xa2c0cb472593da 0x2a0a145c15302ae 0x16c007474f829e 0x3e44c8475581b6) (w 0x1d9608e817c8ec7 0x27323b5c4b504c1 0x1e440734773928a 0xeea3c1c2770502)) (q (w 0x89c3bc47858502 0x35c033805d001e 0x2b94147478d817a 0x94a3d8c0bd01da) (w 0x2f429884390a56 0xd0e4bd834284a7 0x23d2050c0dd0141 0x1f2611780dd89b2))) (q (q (w 0x5f608481d702f9 0x35a3e7c12108ad 0x53453447df80ca 0x494401414d8172) (w 0x205a3f7c49b08b2 0x28d41da47f985fa 0x4b6279812c8ff7 0x7cc0cb82250c55)) (q (w 0x12840a7818503fe 0x10e40a7879889e7 0xd12315c25f017a 0x22aa176c2ed0946) (w 0x48411f434585fa 0x1ffe0a785bc8f33 0x5760c3815d02f5 0x8941248147032d))))))) (q (q (q (q (q (q (w 0x80c0c348038ef2 0x178c0e387c68407 0x89c56c45e383ba 0x7fc0328764902f) (w 0x14ac11387c5001e 0x96c0a6814f0a52 0x2cb447447658ece 0xf1239ac4b50e6a)) (q (w 0x1284190415982b2 0x13ac29483b7091a 0x5340a78191032a 0x96e297876504b6) (w 0x1422190c0b5102d 0x14cc53742438486 0x4c447e8476878b 0x14261fc8459092e))) (q (q (w 0x14a60a7849b0c81 0x1d9625d811508d1 0x1eb610587670f59 0x87c3a381fb0495) (w 0x13a43dc41fb84aa 0x22ba274c5430526 0x205e2988747885a 0x1b1a411cacb1455)) (q (w 0x46c0c346c788aa 0xe60a48039032e 0x20c20a4c9950691 0x32c2de800f162a) (w 0x232a065c05b00ca 0xc0a004c00900c6 0x18e1ef83230d16 0xc0e31f8759001d)))) (q (q (q (w 0x16f62158b691395 0x13943d087d30395 0x65c08f84d28397 0x15f42a5834909d6) (w 0x134e22c857b1206 0x10ac1a688390691 0x18fe3b38a648a97 0x15ea3d0c10111f1)) (q (w 0x1f4e298842b136e 0xd2201cc03902fd 0xf9408386030fda 0xff4214844c82ff) (w 0x82c40d83488853 0x11362728265093e 0x1c3c12e86930ea9 0xd22349c3e5020e))) (q (q (w 0x37e083884501be 0x113c22583fd1499 0x31e063864507c6 0x296427d81d70121) (w 0x97c399409189b2 0x47c23a43fd817a 0xe9c551444b89a2 0x1940074755844e)) (q (w 0x61a40dc05b0fdb 0x3420d7c1af036a 0x2f43aa81b59036 0xf4046482784be) (w 0x8040c381850366 0xff4413483980d6 0x922413c6650b3e 0xbfc15481bb02ee))))) (q (q (q (q (w 0x12ac268811f08f2 0x97c05e88030b3e 0x474258411f87fa 0x98c55441778492) (w 0x61c0d682010ad6 0x6bc2a1875502ee 0xff412f80bd1006 0x75c58b41778b3e)) (q (w 0xb7c3c78109030e 0x1b6436586bb0dd2 0xff408f844b02ee 0x97c05e88030b3e) (w 0x209c33980cb01da 0x1aaa08fc85d0cca 0x50c23183f51186 0x1abc1bd82a706ce))) (q (q (w 0x73435486a30d4a 0x5de05a82508287 0x8ea0d6c1cd10cd 0x6b405c800f0242) (w 0x50c10f853302ee 0x47e2cf811f039a 0x92c0a387b90471 0x1dd20a1c257043e)) (q (w 0x2f440185310322 0x217408f866504be 0x102c0ef86aa823f 0x1a9435886af12c2) (w 0x23820c8c6a10d46 0x6b6334867506f6 0x19dc25583f703bd 0x3b414788390cd2)))) (q (q (q (w 0x97c05e8803035a 0x47c0c886670cd6 0x77c37041918cde 0xc1fb85cd0d92) (w 0x1a2433b866b035b 0x64608f81910cde 0x6440d7c2670cc9 0xfdc4d886e48377)) (q (w 0x864337866b0006 0x19dc0dd86890d0e 0x23ea08fc191023e 0x6ee33b819187ee) (w 0xdec22183af12e5 0xff633486750403 0xb2c05883af00a5 0x19d4334837b014a))) (q (q (w 0x19ac2a1853107fa 0x6760ce8b4687fb 0x250a1fec3fd0ccd 0x19dc205c5cd07ee) (w 0xff4333866b08f3 0x4fa1fec66f023e 0x2ac15682cb0362 0x194c3dd822b0146)) (q (w 0xdec07680ef0592 0x1b943648201014a 0x1a2412080030dc6 0x1b741e086d68363) (w 0xfac33781b10db6 0x13020d8c11f07fa 0xd7c16f84f7055a 0x2674158897306d2)))))) (q (q (q (q (q (w 0xa9c32f420186f6 0x2c425983f506bf 0x150c29882cb09fa 0x1e64007436986f6) (w 0x19241538853103e 0x298c10080ed039a 0xfae33a86770a86 0x244231895f0aed)) (q (w 0x734324867100d6 0x212c221841d01da 0x7344c4853106f6 0x167c33a83f7026a) (w 0xc33683eb0a9e 0x47c0d8866b0cd2 0x1542048c66f0cce 0x47e164857b0a76))) (q (q (w 0x2ccc26083630e5d 0xac42c084d909ee 0x286a09ac41d055a 0x14c42bd852313e6) (w 0x13a43a383488363 0x61a1b1c5310b06 0x1224231820d00d6 0x1b1a1f5c6ab0c9a)) (q (w 0x2b2c51586ab0fca 0x256c56843fd8d5a 0x160c4698779083a 0x97c05e88030996) (w 0x12c41fe86a28963 0x1bb434286e087fb 0xff415186e30e7a 0x173435543fd8006)))) (q (q (q (w 0x77e4b086b103be 0xff604883fd0375 0x117a1f5c98907d5 0x2f4401867b080e) (w 0x101e336866504be 0x18d20efc1df0d45 0x16e425e81170bbe 0x159c2e683f7014a)) (q (w 0x200c0cc86770502 0x45e12f84f5017a 0x77c08b81ad0ced 0xa241f58668822f) (w 0x101c08b8677039a 0x24400183fd01de 0xb8c20e88ae822f 0x3dc20241ad8b06))) (q (q (w 0x195c40b820d00d6 0x5520efc5830696 0x77a0aac5830912 0x19a42988155035a) (w 0x1b241a586e0835b 0x5560aa8003035a 0x6b6106806b0809 0x6ea0efc9890cd1)) (q (w 0x10120aac09102aa 0x19640228817041a 0x3b421d86c70666 0x19ca0ddc2df0b06) (w 0x118432185ad0fa2 0x6ec3e187410146 0x3bc33880a515c6 0x24433688230426))))) (q (q (q (q (w 0x6ee08b81550006 0x1b2432888170359 0xd8c33641ad8b06 0xc04881ad0376) (w 0x5560aa80ef01da 0x45e0aa8479022d 0xf6411f82dd1121 0x734338848908c6)) (q (w 0x45c33b81cd03be 0x61a048c09102aa 0xa440fb80390fda 0x7344f184890926) (w 0x244335403988c6 0x45e28587d08123 0x4fa048c0910ccd 0xab4321891f164a))) (q (q (w 0x19ba0aac61b0336 0x3ec06c40918122 0xf7c358825f017a 0x19120d6c72b1036) (w 0x150c2c28b570f3a 0x77e25c86768377 0x77c106c4bf0ced 0x97c57f42898122)) (q (w 0xf7c07d86650697 0x1aaa1ecc72b1036 0xe421f5c6af12e2 0x19d4571880b0a76) (w 0x34c05582ad027e 0x84c298815501da 0x206c1ec86730146 0x294215872b07be)))) (q (q (q (w 0xa2614480910c42 0x3c1ecc7af0691 0xc8c07d83df006e 0xa24344842b0e56) (w 0x63c15e42898122 0xaf618a8480831f 0x3ec01b87ed01b5 0x10ac39581cd07be)) (q (w 0xa260488289062b 0xff626e837509f5 0x932144c2890c41 0x97c05e87890a56) (w 0x101623f885a849b 0x932144c2890cd5 0x18a126c5310856 0xa24048832316ce))) (q (q (w 0x24647c87d280c7 0x18e00180630cd9 0x14c421585891131 0x18e031866a8513) (w 0x14c42158589115d 0x1d9c15081708647 0x5c633b80630b0e 0x1d9c19080bd0369)) (q (w 0x19fa0dac66501f2 0xfc610980a307e2 0x84c1f881170aa1 0x7fc0f989c0822f) (w 0x45c13b82d103ae 0x19d429883f706f6 0xec3b380f90cde 0x5c43348673036a))))))))) (q (q (q (q (q (q (q (q (w 0x45e031816100c6 0x5c633b88230ce1 0x45c0dac58d0a95 0x372031c66b00c6) (w 0x7fc0f98ac90faa 0xf3208bc2d103ae 0x18c31043cd8a46 0x23c35540638cd6)) (q (w 0x205c2ee43f18b9a 0x1e32203c5430b06 0x199403183e104be 0x118619e865e88bf) (w 0x4d61c081350881 0x3b4298854301ea 0x64433a86771162 0x199c33988b101da))) (q (q (w 0x150c09a864888ff 0x17b400441358cee 0x20c47a837109b2 0x1d415287ab0796) (w 0x1cec2a183e100de 0xa3c09a4009816e 0x19dc38987a70012 0x117c12083bd0816)) (q (w 0x199c33a80630a62 0x3b40c881348013 0xebc3c740758cea 0xa408481250d7a) (w 0xe9c007807d05de 0xf3c1e8831b0692 0xce4327841d0d2a 0x3dc49880750d82)))) (q (q (q (w 0xf842988009018a 0x18c037845f08fe 0x101a004c66f0ce6 0x1d7c32d40758a62) (w 0x29409f81358156 0x24b452d827d0146 0x11e436186bf07ee 0x9041f0832500ea)) (q (w 0x117c03184f50426 0x1822004c66f0012 0x132c137407583de 0x2b2c1a4856d085a) (w 0x7be33d873d0b06 0x9be2528661001d 0x93403783eb0eb2 0x1cac25c81ad0502))) (q (q (w 0xe3c2c48976835b 0x6b61ee842b035a 0x19d4405840503cd 0x2ac40082ad027e) (w 0x14c40aa80ed0e26 0x9ba09fc2130482 0x26e407d86f30e76 0x2940ef813f0df6)) (q (w 0x1bc21584b90146 0x113a09fc1ad0e56 0x4fc1c785890f26 0x241ee842b086a) (w 0x16242de400980c6 0x19ac0048666827f 0x97c06d40098c42 0x5561f480fb00de))))) (q (q (q (q (w 0x66e0cd843714b5 0x24aa004c0090cd5 0x6410989290336 0x14c40a1419b8c36) (w 0x50e33b80090cca 0x2584221838103c5 0x1e34076854f0d52 0x50c1f081cd073a)) (q (w 0xe920a1c00900c6 0x116c1a4842d06d6 0x14c42c1896f09d2 0x574090800e835b) (w 0x4860e680bb016e 0x1bc1f081cd01ae 0x95c1f0878c82bb 0x79e08d820283c7))) (q (q (w 0x19d41a381e302b9 0x50e0a1800900c6 0x298c0e680f50739 0x18c33b85430cde) (w 0x7941ce415d8012 0x57433783f7039a 0x19d20aec00900c6 0x3620d6c677035a)) (q (w 0x1bc1f081cd0242 0x19d41a3819101da 0x57433781ad0482 0x199c0a1800900c6) (w 0x1e4c1ce40d98c42 0x244a090c435039a 0x48403141438856 0x26310800901b2)))) (q (q (q (w 0x3663f982dd0741 0x1e8a004c0090cd5 0xf843b3812180de 0x19b4031800902bb) (w 0xe6451940098006 0xaf2031c5870a86 0x157428589a909ba 0x19aa0d6c3f71496)) (q (w 0x7cc34640098012 0x2ae2080c10105b2 0x78e037876707d2 0x19c405282df00a5) (w 0x14e33a86670cd2 0x6020f2c66f0936 0x1ac4038109007a 0x80442a8a470f76))) (q (q (w 0x19a42a1837b1596 0x7520f9c08f0cee 0xf42468491063e 0x7ce0f9866683ab) (w 0x291c25981f51299 0xdec565820109fa 0x23c33b86690896 0x11640f9866703ae)) (q (w 0x19d400481e50cca 0x922029c66f00a6 0x53c05e81e584be 0x188402981f38012) (w 0x24c417d847680a7 0x12cc490847a83eb 0x13ec27c864d06e2 0x136406281d71412)))))) (q (q (q (q (q (w 0x1164246817b0302 0x232062c1250936 0xd241cb817505fe 0x1ebc22480db010e) (w 0x206c06280fb16d2 0x4940fa81d50e56 0x11641ef842b1172 0x2425c852f0936)) (q (w 0x19dc2b98390810f 0x2004098848d09a6 0x7d405584b9010e 0x14bc1ef88b9024a) (w 0x116424d845d0856 0x19d402986690012 0x3164dc8676810f 0x1fca092c4b90ce2))) (q (q (w 0xa040bac7eb037a 0x12e416f87010c36 0x1b4435786f50426 0x199c0298087024a) (w 0x4960cc891e810f 0x24c23d82ff01ca 0x29406c80fb07ea 0x19dc30d82810212)) (q (w 0x14bc22e849b0376 0x14c34386890012 0x12fc0624093810e 0x1a2437280930dc2) (w 0x7cc043c003010e 0xb4c02081e48127 0x53c22c849b0c82 0x29d206cc009018b)))) (q (q (q (w 0x103c3b7856d01f6 0x1b844dc86770b0a 0x24c34486e501b2 0x240298003010e) (w 0x1bc1f0834280a7 0x14c043c3190942 0x189a029c6210012 0x97c2e881850356)) (q (w 0x24e0a784a100de 0x19ba06cc3851455 0x36424f8677011e 0x191a06cc00900a6) (w 0x19da072c14f0e3e 0x5ee272852f085e 0x25843f941818012 0x6ae2a786a90fca))) (q (q (w 0x1b2c37482df02e9 0xa04109861b0816 0x5d407281aa82eb 0x139406c81810502) (w 0x199c0048053093e 0x16c44bd83fe81b3 0x261424f83e101cb 0x249c293831909ca)) (q (w 0x2402980d90377 0x6f624f808e81b3 0x53c38f825f1479 0x6ac0eac4e5093e) (w 0x6041408009037a 0x60433781bd02ea 0xfc20bac0530012 0x19bc496849f0126))))) (q (q (q (q (w 0x5d419281810502 0x1a2402984f50012 0x1a2c0e5409381b2 0x9942c4842b13a6) (w 0x127c049862101b3 0x73a029c00900a6 0x243328093829e 0x2b2c444417580a6)) (q (w 0x2b2446f899c8303 0x266c46c84d9083a 0x2438d85870a5e 0x19a433a867700a6) (w 0x18a40e080b08357 0x9dc2a887bb0a76 0x10740448213022e 0xdec22180ed1096))) (q (q (w 0x24297876707ee 0x6ac0ba867500a6 0x24043866f0cd2 0x10743a840b18c42) (w 0xfdc2ac843d0a76 0x29841b884b30cee 0x127c33785070a02 0x2c4105858b09ca)) (q (w 0x1882058c0530012 0x14e02980b1036a 0x46c0b988f3001d 0xd9c3cc834f0442) (w 0x734153872310a6 0x65c2758af28163 0xd3c110811b001e 0x1c8c42983670f32)))) (q (q (q (w 0x45e0e6852f054e 0x11dc25982dd0e21 0x46e22c846308ea 0x5262c184e90291) (w 0x2402980b10ced 0x14c0048677022e 0x17c034800e8163 0x1a624d811a80bf)) (q (w 0x45e1fb81cd024d 0x1b4437a82df0b49 0x1a404383f7022e 0x21e1fb80530012) (w 0x45e14385df0c09 0x21e33780870161 0x14bc27281490ced 0x1a40e683268163))) (q (q (w 0x14c05881bb07ee 0x612004c009010e 0x1a624f81f70296 0x2631080090cdd) (w 0x19b400480530629 0x170a004c66b0006 0xc400c80a90b8e 0x73c12d4031822a)) (q (w 0xc3c0244053829e 0x17a407985a68093 0x2c620f899c810f 0x3ce2e285e911e1) (w 0x20fa08ac3531415 0x13bc47a411b8e1a 0x2b2426e8672824f 0x19d40a4c66903d6))))))) (q (q (q (q (q (q (w 0xa20b9c0090cde 0xbbc03e827701d2 0x13b4167841b10f2 0xf3c44583490e9a) (w 0x150c0048209159e 0xa3c05e83e11262 0x2caa03ec0bd0412 0x199403e841d0f62)) (q (w 0x46c093407d82e6 0x19bc03e867481d3 0x19c203ec0030cda 0x19cc33b8b19011e) (w 0x2f45728a46811f 0x19dc332819101da 0x19d404784a9024f 0x1b8c5a282c4811f))) (q (q (w 0x42c285853f0006 0xfdc14085b90aba 0x242b7808f0cee 0x11fa03ec66f00fa) (w 0x57c3398af7008a 0x7ac03e82c70482 0x217400481490012 0x1eca03ec66f0cea)) (q (w 0x74c0e7408f8622 0x19942c38a810eea 0x526298807d0cce 0x19c20b9c07d0ccd) (w 0xc3368a9300c6 0x19b40a481730ce6 0x19a2031c0090006 0x52620e86771096)))) (q (q (q (w 0x97456c852501d1 0x18c0a48665017a 0x1d8c33240e982e6 0x19b40b980e907c2) (w 0x8c428240e98006 0xfdc33e897d11d6 0x84c2b781490cee 0x1f220b9c13b0a62)) (q (w 0xf441e78523060a 0x2b9432441758a62 0x5d420e843d0702 0xf8433b83f701f2) (w 0x199c4e180ab02e6 0x3a4004806300fa 0x22405941738ce6 0x23aa047c9c3011e))) (q (q (w 0x2cc0d6803310fa 0x2c64001808f014a 0x28c4e182130cfa 0x3a40b986770dc6) (w 0x1f4004856f0006 0xce337867500c6 0x16045cb81d302b5 0x2f4291852b05e2)) (q (w 0x14c43328a530f12 0x18e00480330856 0x270c05583df02e9 0x24019842b00c6) (w 0x18e05581748067 0xce31080330ce5 0x234426c8ac90cdd 0x21cc03ec03303d6))))) (q (q (q (q (w 0x199c33480090cca 0x2f4446866510e6 0x1e52047c0330cca 0x13ac2ba84f9052a) (w 0x89c15240e989b2 0x5ce07b896a82b7 0x56c5cb8153052a 0x23340768a4700f6)) (q (w 0x3b44b58a4682b7 0x11820c8c66f133a 0xc641f08a1109da 0x56c13b81910cd2) (w 0xcc163866f1596 0x107433280bd0012 0x56e047842d0692 0x199c38d85870525))) (q (q (w 0x23c216834902b6 0xe0a047c6770066 0x56e2a782c70b3e 0x56c33380bd0791) (w 0x49c0a4415b817a 0x12c1858330824f 0x49c337414986ea 0x55c04141278a9e)) (q (w 0x193c03d806d04a6 0x1dc007407b8d6a 0x251c0ab803d04c6 0x9741908a690c2a) (w 0xdc41c080ed00f6 0xfdc425843d087e 0x1f8c071403d817a 0x1854112829d00fe)))) (q (q (q (w 0x3e412e832115b2 0xd24093803d0d76 0x23c0ad841d085a 0xf60198665017a) (w 0x19a400482c700f9 0x192203bc033111a 0x1d4565829510d6 0x1e9446884d909d6)) (q (w 0x19dc163803300ee 0x47c33740758cde 0x1d42a787d70b3e 0x7ac16380330a5e) (w 0x42c26040758012 0x9dc45b8233055a 0xdec0c889af0ea6 0x28c13c40778426))) (q (q (w 0x227405287f515c6 0x203c334407b8426 0x19c456580e900ee 0x10740f580330cee) (w 0x2403d842d0692 0xb9c52540778cde 0x190c4d5861d0cde 0x19f414080a3014a)) (q (w 0x7ac03a807b00ee 0x1d601e82130012 0x199a03bc2110ce1 0x19dc03a80330302) (w 0x1f629f855080f7 0x77441b407f84fa 0x173c40088e90166 0x1ec33e80a300fe)))))) (q (q (q (q (q (w 0x1d410983bd0ade 0x19bc004803d014a 0x1e432a403d8cea 0x2f449883d880eb) (w 0x1e04334407987be 0x212405182ad0562 0x199c0f585d90f26 0x19dc03c815f0cca)) (q (w 0xf7c45c8011036a 0x10ac21a80330972 0x19b433a8009007a 0xda410040118006) (w 0x199401d86690067 0xf6008867704ce 0xbc123821b158d 0x4ec0ba87c90156))) (q (q (w 0x10b41ad8348805f 0x1d5c57b8015005e 0x7ac2a186730c92 0x199401e83e1064a) (w 0x150c0048a6304ce 0x19c2017c0110cee 0xbc01ec67312a2 0x2400882670cca)) (q (w 0x440d7402f8cde 0x19dc01d803280f3 0xf0c1a8835e8067 0x25ec1a4833d070e) (w 0x19a418c83e100da 0x298c01d86490066 0xbc03c86770a86 0x144a017c66f0022)))) (q (q (q (w 0xbc333403381ba 0x47a017c0110076 0xec33340798a62 0x20e473802e80f7) (w 0xec2cf807900f5 0x20c017854f0022 0x10741bb843c80f3 0xbe01783f700f2)) (q (w 0x19ba03cc88f0479 0x13ac47a402f805e 0x26dc21582750e16 0x1fa41a440838f5e) (w 0xf7c0a18664811f 0xff206ec011005e 0x19cc334866703d6 0x38e00880090076))) (q (q (w 0x1924412837f0ce1 0x38c33386690106 0x12e433b80090076 0xf7c0088037001e) (w 0x20e017872b0856 0xc144fb86230929 0xbd409587170052 0x23c339803d0276)) (q (w 0x1c2431280670156 0x2401b800f0106 0x12e406e872b0856 0x3ec008802f07be) (w 0x67c3254011805e 0xbe1b086708053 0xca008c0110ce9 0xc141e6403380c6))))) (q (q (q (q (w 0xce298877d0066 0x188201ec3df0285 0xf0a008c66b0022 0x20cc42f406385ba) (w 0x1494112811b118e 0x20e081825d15b2 0x23e109846f125d 0x276a06ec10f158d)) (q (w 0x7bc33240e3883e 0x44336867701d3 0x3a4008411b8006 0x1f9c2d040e98cee) (w 0x25d41628631038a 0x26f42b3810b097a 0x1fc41d885b90b9a 0xa041fb80a50146))) (q (q (w 0x2400884f50ade 0x10e208fc66f0236 0x1552093c9270a4e 0x86447d412b8506) (w 0x47c1fb81438cca 0x63a08fc66f0236 0x16e4285810b168a 0x8c40b341578aba)) (q (w 0x1fc0ab8285026e 0x55e1fb80a3014a 0x56e35f858b067d 0x25920bac03b0d41) (w 0x442c589070ffa 0x199c3e686708303 0x7140a241918cca 0x51608887c702da)))) (q (q (q (w 0x514332819102b5 0x18441ea801102ae 0x242b7811f057e 0x60433341458236) (w 0x47c0a2866502af 0x47e337811b07ee 0xac0b3810b1471 0x29457b89c30276)) (q (w 0x5ec33941458426 0x47c0088009028a 0x60605185ce828b 0x5140c8c3630ced) (w 0x19f44c141458022 0x67e10985cd0ace 0x295a0d5c5c71569 0x59c00a81ab0506))) (q (q (w 0x17ea0d5caf70276 0xb2447d41ad87ee 0x171c31881ad035f 0xfe433841b587ee) (w 0x6940b381310ce6 0x6ac0da82830abe 0xac40a2819f07ee 0x4427a811f055a)) (q (w 0x1402a41ab8012 0x24fc23280a702da 0xfdc1678a4b0abe 0x171c0d785c30b6a) (w 0x6ac09583f70136 0xac40a2819f07ee 0x4427a811f055a 0x42002c6210012)))))))) (q (q (q (q (q (q (q (w 0x9ac0c0405582e2 0x29402a889d0f8e 0xb0204dc009023e 0x28c09c85ad0c26) (w 0x62c0c4810b02ce 0x47c00480a50136 0x19b40c880050ade 0x2ca04dc0110006)) (q (w 0x5ac05180a50056 0x28c33e85cf1002 0x2ce052821300fe 0x16ac2f287db0a09) (w 0x6b429f86310c76 0x462085c3f70aba 0x9ac2fe8167022e 0x1414474410b8216))) (q (q (w 0x292c2af853f08ca 0x91a08bc3f70aba 0x29a095c21b012e 0x17f40958287142a) (w 0x2cc085811704d6 0x3c422140a7927e 0x176c173832900a2 0xb0430686130c32)) (q (w 0x157c0d2816d0167 0x62c1fb893f1496 0x2cc388410b8312 0x42c0d081a902da) (w 0x6240c583f7127e 0x43425d88be8167 0xef41fb80a70166 0x2400884f50ade)))) (q (q (q (w 0x188404d8005023e 0x26e4c1855a800b 0x77c002c0050cdd 0x1572053c0030cda) (w 0x332059c2cf1026 0x18ec25e855907ea 0x5411b81190bca 0x7140b3816b0212)) (q (w 0x9dc140827b058a 0x2427a856f0166 0xe2429d8525014e 0x14c42bd85490692) (w 0x4400285890856 0x71441a8672802b 0xe24059827b058a 0x13642728349002a))) (q (q (w 0x15ec2be853b0a92 0x16242b785310856 0x18840538011000a 0x1ac42b186c2802b) (w 0xafa053c01109ea 0x156c25e86310c16 0xbfc10340b389ea 0x1aac35084c51146)) (q (w 0x4243c484cd0a42 0x9ac0c781c502ce 0x148c2b780b304ee 0x15ec2a483490a76) (w 0x14c42158899014e 0x4433684b90b12 0x2400280150006 0xfd41ef84468167))))) (q (q (q (q (w 0x1afa085c389019b 0x1f1c41a86ad03f6 0x9dc135818f038a 0x15bc059810b0aba) (w 0xd2429d84d90012 0x1394053857b0a92 0x1624298842b0afa 0xc008866d0972)) (q (w 0x156200ac005002a 0xe2427a8983019a 0x29c4648672814f 0x14ec2a483490cee) (w 0x15f42bd84d909ca 0x162429884b90856 0xac433680090022 0xc0c0d840a7855a))) (q (q (w 0xd3439583df0d7a 0x15241a4857d09ca 0x162421585310af6 0x2ce00880030cda) (w 0x2446487a10d7d 0xd242be84e509b2 0x10ac298857b0a92 0x442c480030cda)) (q (w 0xc00a80a70166 0xa243364015800a 0x1400180150332 0xec35f40058022) (w 0x29e109867c802b 0x19b440889370029 0xcba00ac54f0022 0x26f459081650612)))) (q (q (q (w 0x1c8428584848167 0x76405985f30136 0x23ea04dc28103c2 0x16ac31881ad059a) (w 0x5a2059c3f71216 0x1c840ad8137008e 0x18c40d680a50462 0x13d42f985ab11fe)) (q (w 0x1448480a30022 0x11e1fb8009107a 0xfdc2ae8b3b02b5 0x8c419b8168819b) (w 0x120c24385110762 0x70c0df83f70146 0x1afc07e89388217 0x33413b810b0cb2))) (q (q (w 0x11c0df81c303b6 0x140eb80110cca 0x17340a140478012 0x7840ec83f70166) (w 0x2408d866f019b 0x3f6002801109ea 0x42e22a83ad0a2d 0x42c0ad410d8d5a)) (q (w 0x16e42a9822d021a 0x240238111117e 0x55a023c3f70022 0x11c085c17507ee) (w 0x19b407e80e90cde 0x2a4c33940478006 0x644004804700aa 0x15600180110cda)))))) (q (q (q (q (q (w 0x1fc0e0819f11d1 0x19ca03fc3f71212 0x24240ec80b312a2 0x4427a800507ee) (w 0x23ac03e40b38012 0xfdc48481c111d2 0x19bc002856f0166 0x42023c04700aa)) (q (w 0xd2202ac04702f6 0x140a03ec5490452 0x10b421e834906e2 0x131c52e40b3883a) (w 0x15243ea807d0692 0x199426a87b5126e 0xfdc24b80b30a9e 0x140eb804709ca))) (q (q (w 0xc02a866d0022 0x1a8409386b480fb 0x1a8c07c885e81d3 0x3a42c58501093a) (w 0x44413b88bf0966 0x75c33885570e96 0x19b41fb804709ca 0x240028055019a)) (q (w 0x1f4001801109ea 0x13d400480cd0216 0x1f602a80050022 0x3361fb82cb11f5) (w 0x12cc00a853b0ab1 0x125c47b81230166 0x11c272847d03ae 0x334336824107ee)))) (q (q (q (w 0x15403e856f00fe 0x4427a8009000a 0xec35e40158006 0x292c377890e8167) (w 0x149c07240e985be 0x2614493831907c2 0xec27286b5093a 0x19b400a80b301d2)) (q (w 0x1f403f8909019a 0x13d4004856f07ee 0xc02380050022 0xebc317401580aa) (w 0x19ba023c2810e96 0xc8c0084015802a 0x1561068677002a 0x194403ecb690725))) (q (q (w 0x5421580110b12 0x26c03e865880ff 0x442c484f500fe 0x54215800503d2) (w 0x4409f80550012 0x10045b3407d802a 0x10ac2c4864d0726 0xeac10f802880ff)) (q (w 0x140f4807d00fe 0x19c400480150022 0x11c01e807e8053 0x7a402a8011007b) (w 0xa400a80050012 0x15401e86708053 0x125c002800903d2 0xa4008801501b2))))) (q (q (q (q (w 0xf7c01986588053 0x240088589105e 0x240f480290856 0x16244918015000a) (w 0x188400a842b0022 0x162439f8090800b 0x44002866d0856 0x1633580150006)) (q (w 0x1e6a004c1110a89 0xa6a008c0ef083e 0x206c3d140158c3a 0xce140869a8053) (w 0x19da01ec69b0ce1 0x25143bb404793de 0x172c30f4055800a 0x1fe0a7824880fb))) (q (q (w 0x2461cf83db13c9 0x26e1a3806f05d5 0x1eb2059c0550cf1 0x33633386770b22) (w 0x36612f80bd01a1 0x19a434184230165 0x199403580d881cb 0x3bc07682b30c92)) (q (w 0x19da06cc0e50166 0x19d426f84fb0832 0xfdc07686670ece 0x39405980d90876) (w 0x3641fb80cc81cb 0x201405940cd81ca 0x19ac33480cd01b3 0x11cc16e869e819b)))) (q (q (q (w 0x39422989a481cb 0xdec26d84ff0966 0x33425486750ce6 0x2012072c6690166) (w 0x2c3437c40e987ee 0x27e207ec6d50dfe 0x42e35686ab0fca 0x2032086cb0d0ce1)) (q (w 0x230405e825d01f2 0x1bcc10882df0b3a 0x43602a8435021a 0x3a437e8b0d0ded) (w 0x1bec58686f4822f 0x4da086c117021a 0x2c2c11980a304d6 0x44425b80a5106a))) (q (q (w 0x1b4436786cd09b6 0x39407e810b021a 0x2832072c055019a 0xebc42640fd89c6) (w 0x54c333845903d6 0xdec29a83f506da 0x42e21a80550b3a 0x97430a86371359)) (q (w 0x20141fa810b0542 0x3340598665017a 0x137c2db410b81ca 0x9741cd410d86f6) (w 0xdec134865d021a 0x42c2cb80e90d62 0x2cc066843500aa 0x1f02085c6690cea))))))) (q (q (q (q (q (q (w 0x1aac3f2810d8f0e 0x1542ce8076822f 0x1d43384077886a 0x5aa03ac0f90c92) (w 0x14456483050eba 0x185208cc1ed0de2 0x1dc05e825d00ea 0x129c08c80b3022e)) (q (w 0x1d606680e50216 0x3a437b857f0219 0x42c05980cd00ea 0x44416f846a80eb) (w 0x2cc06680750dea 0x3aa03ac6690216 0x17fc41d82ff052a 0x1de2648459092e))) (q (q (w 0x130c03b8a850bfd 0x1c8449240778d22 0xc2c28782b50592 0x10ec1d7832b06ca) (w 0x3962118683055e 0x201203bc38500ed 0x39605980cd01ca 0x3a6327898f0cb9)) (q (w 0x2c8c27083091081 0x1afa086c0b30217 0x20a203bc0770dd6 0x1bf412e8615053a) (w 0x1de05e80770d86 0xb7c233846d0c5d 0xebc377411787ee 0x45c089807701d2)))) (q (q (q (w 0x108c1b9844101da 0x13d406683f507ee 0x39433280b300ea 0x1d633480d9021a) (w 0x1d603a82b30165 0x3c402587210bad 0x1bbc1b989730666 0x3640668075075e)) (q (w 0x22dc4c1404b8cd2 0xba41b240758cfa 0x22dc31c810f0c3a 0x85413e89b31642) (w 0x126c23a40778a7a 0x39621383b281b3 0x37a074c5950ef5 0x17ca06fc3df0b2a))) (q (q (w 0x259a086c27d050a 0xdc4031411387ba 0x45e40d80d680c7 0xbb42e480670259) (w 0xe9c1eb41198946 0x2074072411b9326 0x36622c80d881cb 0x103445a411f8966)) (q (w 0x49e0ce82c28247 0x1fa095c25f0e9d 0x1634063407f84be 0x2d605a881a818f) (w 0x3a07fc0ff0c91 0x47c58d412d9346 0x137c2118570823f 0x12e025866a826f))))) (q (q (q (q (w 0x1bf209cc0550cd9 0x107c16b413f866a 0x3cc2eb80f10092 0x2b40ac40498112) (w 0x2b6044808f0306 0x175430c83070535 0x50e0a3824a81e7 0xef44ae80070e09)) (q (w 0x55e059866c828b 0x56635380550d65 0x24620b2c14f0b45 0x12ec58d416d8a7a) (w 0x2c841364171850a 0x123c3f089ec82eb 0x15435c417b891a 0xa8c35841818d8a))) (q (q (w 0x626245868e8307 0x1db400d80130659 0x146c2f9802d0916 0x2452009c2b9056e) (w 0x84c2a0850b0a1a 0x641218a388317 0x63e1098b430c36 0x28620c8c41f0e31)) (q (w 0x261c3df4199883e 0x1440c4419d8a7a 0x17bc2ea816d01e2 0x6260888b210572) (w 0x67e0e081c50f8d 0x17bc46785d51085 0x219421080770d06 0xabc10e40778006)))) (q (q (q (w 0xa6a0d0cb1b056a 0x187c186800306ba 0x4f443441a58bf2 0xc590841f020a) (w 0x18e41ae8014827b 0x69418680031366 0x22dc1708b0a802b 0x5600a89f910b2)) (q (w 0x4da0d4c4230f35 0x1436f41378a7a 0x19e432281228357 0x5d2091c6750812) (w 0x5d6088819f02e2 0xfd408484b30e49 0x67e41e8b21165a 0x1d603a851516b9))) (q (q (w 0x6b633e850f1015 0x18f20d7c2810011 0xd1c02f8a21063a 0x24f4117405f87c6) (w 0x47a0d8c4031386 0x84c14082330212 0x6d63b38698823f 0x6ee10585950c7d)) (q (w 0xa2074c10701d1 0xa63b380d5016e 0x19c20dec2b30cc9 0x45a0dfc28111c6) (w 0x97c0a780bd017e 0x19b4339866507be 0xa433340bf8566 0x19b405f83df01f6)))))) (q (q (q (w 0x2fe337866d0166 0x6406c812509ad 0xa0417b87bb0212 0x45e1f2845d0a9e) (w 0x1994092c7a900fd 0xed2005c05f0016 0x17e12f814f13a2 0x1a8c0b8c1710341)) (q (w 0x1cb41fa805f0d56 0x19bc1f282810016 0x2fc0038677017e 0x2fc001866b0cea) (w 0x1943c880da8017 0xf943a2807f0f52 0x6ec350405f8cde 0x1b0202fc66f00be))) (w 0x19bc02f86af0d26 0xbf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,2089172),(3,16980287575),(4,30528587057080167267999785),(5,38386083082149702075958060618885799976),(8,53332152950801),(9,4706090994733344266211868006604844),(10,20771459319056864424069302102176137257),(11,31133049948873632766033936),(14,8117540273316546396293),(15,7969952817076356956212),(20,972895729965334568),(22,1787976884513071108),(23,1026889442101043241),(24,252570296490508614065193287717),(25,65289853135177458309931061),(26,423386197420032007),(27,999917878961766535),(28,132506519502888),(29,1581108),(30,8412688192237445455932),(33,9408924972111030304968),(35,14430150780),(36,18777414486428174032471711205137121313),(37,968390481539768373),(41,1148544911525994536),(42,2089175),(43,628947897750361596845895303334),(45,9195020328),(47,69823324900176174227308584),(49,1040449724912115781),(50,9195003944),(52,8892371076208741384232),(53,9731907624),(55,13490004008),(56,7379346223155702169641),(57,66498778963805882869686342),(58,21104030011617511179664327403274354729),(59,21104030011613884402264033609440919593),(60,8117414167029421744180),(61,524340),(62,2662677),(63,127005875159080),(64,135254360121396),(65,9408839382824301805713),(67,119989651124386389173518340),(68,62128917127173),(69,4686035995257477693486),(71,26297235877349687069655044),(72,14430150861),(73,1040449724376080424),(76,328798509677707281),(77,8892303538159263227944),(78,127005875036212),(79,779210706599944244),(80,115461271502995),(83,562980193548214313),(86,279803768539733408214715637801),(88,508960090045882400),(89,1761406),(90,100615448502312),(95,56081536172072),(97,959349742952816692),(98,77077544427636639535652904),(99,9408852904619508506784),(101,69521167628613414246490152),(102,968390481539768360),(108,1062976521021718568),(110,178279385437004310549113151494),(111,132506252402881),(113,3800466176181677776937),(114,8449622218285310992597),(116,1085491219684565185),(121,10662668482401251491913),(122,1318928),(126,311995045006091760207533539369),(127,9445881507354093748240),(128,1153045212618489896),(130,46181971582982),(133,69825901371465),(134,1783494176009527342),(137,9076811512392449597590),(138,1135039063399112893),(139,39881525677210467651915593509843148840),(140,5152328795948144050492272667959337),(141,609136020532996760152227102865),(142,95118829854760),(143,571997513839054604937114066984),(144,972888033384136744),(145,1013427027636633712),(146,127005875011624),(147,37480869732537321430401070),(148,8449626707038510841989),(149,8523219990610918957096),(150,8412688192242478792836),(151,1026915284114505769),(154,65289410715098794982547479),(155,69827377897569),(156,2089046),(158,2535556245424212779248830527119383),(159,126458199507046),(160,17531416839961858464342022),(161,9076626847213796319272),(162,139646433460311),(163,100617059360808),(164,62127306252295),(165,127005338427432),(166,106115154108456),(167,127005875298344),(168,127004801294376),(170,123708548505640),(171,1032278),(172,100064014549046),(173,9408924971558186565696),(174,118210990448680),(175,864792845494951977),(176,140203907358760),(177,972878686863818884),(178,70126220757639103253241896),(182,69827377766432),(183,64383048090002044171821092),(184,314474552636983703179534762037),(185,120960037912721),(186,38388006913681654045646889),(187,1107986675685023796),(188,15369674824),(189,4990062092083231689621448895832072),(190,6789149491433337847845),(191,9445881516150522290369),(192,105561572687936),(193,117659959001142),(194,8560118009300832550952),(195,8560118009300698333224),(196,21104029984379203021436296153344081961),(197,37782732284089649324269613),(198,617055276256231441),(199,309516142871262412762109091884),(200,463924093772177430),(204,463924093772177459),(205,2535548817783977116510075702648872),(206,38388006895679900993626157),(207,8449568160240133169205),(209,127005875159092),(210,31133529595744746807345196),(211,9335178533710396661980),(212,69825498185745),(213,14228111444),(214,563012079385419817),(215,309515538408402148892384600105),(216,4381532826993217757468535107788841),(218,123709353893928),(219,7858736364898371633225),(220,15369674953),(221,132506252222504),(222,12214853697),(223,8412287323491292160053),(230,12415565864),(234,1148550411634270248),(241,123708548587560),(243,72846340749789057327202344),(248,828760196360183869),(251,132503030849576),(252,869298094524981393),(254,132503634845841),(255,106114751766568),(261,132504104607784),(268,100609676443681),(270,314474552932131608358417711148),(271,12282388532),(272,12550823988),(273,12013690932),(277,65289078628657383081123893),(282,103916265316404),(284,103366442500148),(285,101167016476724),(286,103366039732276),(287,103366442385460),(292,101167352037526),(295,8523395679932775022742),(296,1107986675685048372),(298,106115288719412),(300,12416639028),(301,9408879926766491590696),(303,12416639016),(304,65289853135174709530763305),(306,1148550411634614491),(312,106115287646248),(313,9076811514592278274198),(319,1148550411634647265),(325,8523220015354830086276),(328,12550701108),(331,963870386218524806),(332,12953559092),(335,14497259721),(341,1148557009375371447),(349,572019281996005446),(353,4575080794195117850668),(361,631419546256495281921452195974),(363,423386199365828612),(369,436900845800923153),(370,1787975236386856964),(377,120960574890117),(379,1031448024223228109),(380,123709353992325),(393,69827377815639),(395,9076622340863510519943),(400,140200686051475),(413,72846304000439192561197189),(418,125908511531141),(419,132506789158952),(421,7969961814378463428648),(426,9408911456361325715622),(427,118757323317381),(430,6912925777),(439,215419098289421144135301373970),(447,1031386441974095889),(453,3726571094802407170065),(454,8892253978219376681096),(458,72543814309124651277680773),(461,140750441873553),(475,77077544414117043620905126),(477,65289853135170858488602665),(479,139104395993289),(480,62129319977047),(481,1040449725382860996),(482,1148520721666203814),(489,76775866352538295910056086),(503,8892344075504248758432),(509,56631359103008),(522,72846340790326953545629736),(523,959379433189539985),(532,77380661308244186030014624),(546,5111702070972503789226668195807286),(550,77380661380308377942892584),(555,12282265652),(561,125905154768936),(566,55529901105197),(567,391843407506776071),(568,138000991568022),(581,8523849799),(583,1071984270166769830),(588,9372026980363983839433),(589,128108608659496),(591,132506789404712),(598,1049465172316979241),(599,864746109674258496),(615,141303418986622),(630,13490077833),(632,571986635757446627523355132049),(633,69822882543158361513328680),(642,30239724216356),(644,77077913371533559049035784),(652,74357719601440902302318792),(655,135802035404852),(660,1040457421293019176),(662,9224480048822248685746),(675,12617965620),(688,8892199935569643872264),(690,972865490509774993),(692,436884902009708561),(700,53332153016352),(711,609136020532996760151555989641),(713,139103322169537),(720,213856219611140),(723,218254266122244),(724,8855464086055177527368),(726,222652312633348),(727,869298094524858417),(729,959351393092788276),(733,6788964831207722025012),(735,8560194574893215694888),(736,1004423677880828044),(749,3318049),(752,1157548813655277761),(753,4612194980714175127593),(755,30829748429675369062522886),(757,103366442246196),(760,869295894964731965),(761,217707194990636),(762,218259904036963),(763,222105241501740),(768,38083524775852071021019158),(769,77380144799408472895103136),(771,106115490046004),(775,1153045212618522808),(778,1040432681274671254),(779,391853304319385607),(781,562985691240636452),(789,1040449724912951336),(790,4612194980715181809705),(791,454900949786730537),(793,1085494518890438791),(813,65289410715098801425793077),(817,69827377897573),(830,562979093835259945),(832,118209782169747),(833,53332622778400),(834,56631627620384),(835,117661972742198),(836,117661972824128),(837,132506252427473),(839,436889300727111688),(841,1013427027100229672),(843,391858250309730311),(844,15101239480),(845,7969952775290217078844),(846,38385424153325907069779974),(887,436889300593090577),(888,4169401049959085973521),(899,463922444504809545),(900,8302034751047589240992),(901,12685000756),(903,972883634666340499),(906,123709353894071),(908,463922444504735766),(910,8560329707621518287023),(915,15101239492),(916,9445746396066402181280),(918,69827377725500),(920,15101255893),(921,124806919282838),(922,38085775512841533916618798),(923,12953329760),(924,9445818463007429484711),(925,118210990178439),(927,15100813376),(929,977386677893398592),(930,101709120978984),(932,69827377872990),(935,69822255308792517060386856),(941,977381180335259702),(943,1318976),(944,972878684649226304),(945,118761685786807),(946,563005485335617581),(947,12953526312),(948,12415664168),(949,65289853135177458309832745),(952,53332153016342),(953,118761551634565),(955,14765711573),(956,1148519072331612310),(959,1736791),(961,8117261015500737454133),(962,65289853135170858824146985),(965,16980041780),(969,1319008),(971,123709353541768),(972,846777893941313576),(975,119861264687314),(978,14429642884),(980,12282159236),(987,76171182117838041390874820),(989,32989040255012),(990,563012082606768164),(994,77077544414123640489361580),(995,454892702644117542),(997,999917878962176183),(999,100614239846440),(1000,463924641380319239),(1004,127008962437172),(1006,463918595274096659),(1007,972878684649201704),(1009,122608030015634),(1012,1040455223679312073),(1015,1040457422299242536),(1019,101167016550452),(1020,1031443076353794181),(1021,9371954918371026968786),(1023,8523364136588206456872),(1024,30240126844950),(1025,9408668240540165390376),(1028,122060220833975),(1034,972878686864015505),(1036,1040450275608510599),(1037,9799016488),(1040,495452589698629654),(1042,4612194980715517452305),(1045,125906363392052),(1046,72846082639509208333557920),(1048,972895730301067411),(1049,12953559214),(1063,563012082606833700),(1067,1040432681274720431),(1068,463926292795432998),(1070,1753300),(1071,869298094457880736),(1074,572025878663061551),(1076,463922444504735782),(1079,463918595878494230),(1080,1085494518890586238),(1082,124806919127092),(1083,572025875844210733),(1086,6912786479),(1087,97926681115942210632744964),(1088,972888031169265797),(1090,117659959222405),(1091,5172586445541530719305840131883142),(1098,15101288661),(1099,9298239956233342033961),(1101,8855337954475728314409),(1102,454896551404675113),(1106,3099323250600973582342),(1110,101167016558644),(1113,100615448576132),(1115,454896551270432809),(1117,4612194980714644938793),(1118,508966137829711954),(1123,106115355779217),(1126,508942496047636512),(1130,62128917282903),(1134,14295203927),(1138,109959686529111),(1141,567488741514788908),(1142,125357748953229),(1143,68916889244808477935108256),(1151,33852284393686771224117264),(1152,59380406231045),(1154,14295916748),(1157,68725651284027),(1160,56631425687559),(1163,69827377569800),(1173,3468379745208156700676),(1175,46180696375300),(1178,2751774725),(1179,77078319285472674971369664),(1183,3221561349),(1184,124801348304932),(1186,1810645),(1188,549493036447866899),(1189,51682885427219),(1190,1139540462862188716),(1193,8412688192243150422148),(1194,1026939476592099475),(1195,139652204838999),(1196,563012082606932016),(1212,123709555384467),(1216,123709890928844),(1227,7969898764534979756183),(1230,508960090515644448),(1232,508966138030718993),(1235,118759605141639),(1239,62127776063529),(1242,116004785676310),(1245,69826572378185),(1249,463901001746030614),(1250,1819524076835102773),(1255,106115221454900),(1256,116010826260646),(1264,1040449724912550020),(1265,101166076813364),(1268,9076798003793396162695),(1280,118757994446857),(1288,127008023060627),(1300,968374537145335958),(1302,91816133935174),(1303,495452590168531017),(1307,423386197419933718),(1318,123709689569481),(1319,959377233897848968),(1331,572025879535558743),(1348,1153054008711504032),(1359,495452590638293065),(1363,1085491219550249153),(1365,47832447107091),(1373,1013427027100237960),(1398,117661167575177),(1400,454892702644117512),(1421,69827377856572),(1423,55617339782617703767531593),(1424,68723436593188),(1425,69827176489057),(1441,56630687752199),(1444,118760209318038),(1457,563017030409134125),(1468,12885942327),(1488,972883634666340502),(1495,29688357502980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x53c03f80b50829 0x1b743438689093e 0xc1de800b00be 0x78c333400b817e) (w 0x21dc212801280bf 0x17c00580bf0d6a 0x127c15981bb0d86 0x2fc003800b0cde)) (q (w 0x2fc001866b0cea 0x1c0df86768017 0x1a4c3334013817e 0x1bc527405f8cca) (w 0x199c3b488e5020e 0x2c00980bf0cde 0x2e05f80030cd6 0xd22009c1d50cf1))) (q (q (w 0x6ac1f2809b10e2 0x149c3cf407f8006 0x99429784e50a32 0xef424f807f0cf2) (w 0xc00581ab07ca 0x1fe33a80bf0cde 0x19dc33888250cd1 0xcc33b409b8c92)) (q (w 0xf94003807f0ce2 0x19bc001800b0356 0x6ac02f8033817e 0x2fc337800b0006) (w 0x1fe0dd86c480bf 0x1fc2c4844d0ccd 0x31e08380c680ff 0x2d244d382970f05)))) (q (q (q (w 0x1a6c0838767081a 0x1be438181450d8a 0x6ac12083e5077a 0x199a0a2c66f0006) (w 0x3aa063c66f018e 0x103439381a191da 0x1b0c34d827701f6 0x183a0ddc3e50d7a)) (q (w 0x19da0dfc58d0ece 0x6fc13b86710d36 0x51406386750376 0xf94019805f00fe) (w 0xc00581ab000e 0x492005c0bf0cde 0x47c33b40338fde 0x2fc00380330cca))) (q (q (w 0x1c740c240338016 0x53c294805715da 0x116424d825f0a6e 0x17e47286ae80af) (w 0xcc33781b50ccd 0x1fe13f86788067 0x199402bc0c500ad 0x6e4337803300fe)) (q (w 0x31605f83bd0016 0xcc062807f022d 0x1c33b866f0016 0x6d4362407f817e) (w 0x10424840c784fe 0x634327411782a2 0xb4a08fc22b01a6 0x2ac08b88010262))))) (q (q (q (q (w 0xbdc3db82dd023e 0x1b1435a86c10a5e 0x15c1f284590936 0xed2063c1b9018e) (w 0x2aec40d83a31302 0x1cfc063876705ee 0xf94019807f018a 0x2fc33783bd000e)) (q (w 0x2fc001866b0016 0x1ffc06b400b8ce6 0x2064332825f017a 0xce33683db073e) (w 0xef4332801300ad 0x59433240578066 0x11f4005849b00ae 0x5f44ac40578066))) (q (q (w 0xa041bd87bd00d6 0x19a433886750136 0x97c009814f0cee 0x1c23e800b0cca) (w 0x5c2009c0570066 0x1aac35181830502 0x15c00984210256 0xcc23e800b077a)) (q (w 0x1ea44a282f28027 0x199412f814f0492 0xc40cd40138026 0x1c33b800b0c36) (w 0x55c00983a908fa 0xce08282328063 0x15e1ed839f049d 0x4e01882b30025)))) (q (q (q (w 0xc633683db0051 0x12600580490161 0x1fe10980af0065 0x84c11980191255) (w 0x2c057c41f0033 0x2fe00986668163 0x3161be804d0665 0x31e10584cf05b5)) (q (w 0x31c33a80490cd1 0x55c058827701f2 0x1d9c23e83a90026 0x4d430040c7817e) (w 0xa141f382130482 0x1d82082c3a90162 0x45e10986010156 0x45a08fc0f9149d))) (q (q (w 0x2c414281050ece 0x19dc03783e70752 0x11f40ab8007018e 0x96c33c40b18026) (w 0xef405880bf0cca 0x14c04986e6818f 0x2c406381590302 0x122c19640538026)) (q (w 0x1a0c078837d009a 0x21dc43285f70bb6 0x13600d8421056e 0x1343a1865b0d69) (w 0x1d7c0438a370156 0x21dc00c810d0bce 0x1c1d486c310ca 0xadc10980350482)))))) (q (q (q (q (q (w 0x165a01ac00b0842 0x9dc16882d50416 0x15bc21a801901f2 0xea401a87670842) (w 0x11f400580530026 0x1d3c3504019800e 0x11f400580530842 0xd600980190e8a)) (q (w 0x82c009874505a1 0x13601a80f90032 0x139c0a58aed091d 0xef4026883300d2) (w 0x127c00980190e8a 0x1d3c02f404d806a 0x2c0298421009a 0x4c00c874508fa))) (q (q (w 0x1bc2798664809b 0x4c00c8745009a 0x3e40144013806a 0x4c07c80308033) (w 0xc35b4013817e 0x19b400289570566 0xa65bc80b30026 0x482018c01310b9)) (q (w 0x1d9c01880cd07c2 0x4c23e800b0052 0x33431586648053 0x2c00980290062) (w 0xa04057401388fa 0xc61d480298cce 0x107c171835d002d 0xc409f86c30da6)))) (q (q (q (w 0x63a01ac0070026 0x2c33386690316 0x2e01a80070cee 0x1b3c02481610df5) (w 0xd616380130dfe 0x2d0c03f87dd1149 0x2240b086748093 0xb1c1098601005a)) (q (w 0x62c0248679021a 0xea401a830d10fa 0x2c00386770cd2 0x17843b38100806b) (w 0x19b400580350cde 0xf9c01e81228017 0x19bc33382810372 0x1c33b800b0062))) (q (q (w 0xd63b3811e8063 0x19b4005806f0062 0x36c05a80d48017 0xf600986728063) (w 0x244401982150281 0x2a7c42c81c70322 0xea433484550eca 0x1f405440498502)) (q (w 0x25c000802b10fe 0x40cc80328003 0x124334830d0322 0x199c01e82810752) (w 0x3ec018402b8016 0x19bc1f2866504be 0x1c33b800b0056 0x2e00586648057))))) (q (q (q (q (w 0x107c220837901e9 0x97c1f3803101da 0xc40aa866e8063 0x19e2015c00b0056) (w 0xd52018c02b02c2 0x107428884d9145a 0xc3438c886f1042 0x1264a283948067)) (q (w 0x1d9c05580330cd1 0xbf40944033807a 0x7fc08e81870956 0x3c01988030e66) (w 0x4c0a683211036 0xf0438140338ece 0x4c01880330dfe 0xac00586930cde))) (q (q (w 0x2c03780348017 0xf2005c66d0056 0x1c33b800b0626 0xae27087488017) (w 0x2e42e800b0cd9 0x6f433340318166 0x55a018c0310067 0xf61de8035837a)) (q (w 0x2a026c15d0015 0x3341ed80198032 0x136018800b009a 0x14e33b85930cdd) (w 0x6402fc3df0cdd 0x66018804d0016 0x97c1f0806f01ad 0xc60058019017a)))) (q (q (q (w 0x3543ef80cb02c5 0x97c00980cd07b6 0x1360058019017a 0x14e4009858f1035) (w 0x4e0058019017a 0x6400987930695 0x17c018804d0016 0x2e0058031009a)) (q (w 0x4e1de803302ad 0x661ed83e10095 0x1fea018c5690c91 0x4c1cf880900aa) (w 0x15418d83d2809b 0x192202fc0bd0a72 0x21407a407d8352 0x1f606980ed00fa))) (q (q (w 0xfcc340800f00ce 0x2f402a87cb0862 0x1f202fc01300be 0x2f402f83a709da) (w 0x19bc026804b0026 0x4e33780190166 0x253200cc1730691 0xd240c9819506b2)) (q (w 0x1c400680370fc6 0x7407580e70032 0x464296400d8826 0x7600585990a9a) (w 0xefc33982bb0ce9 0xe9c0508305003a 0x10744188a11044e 0x1c24208800f08a2))))))) (q (q (q (q (q (q (w 0x44c02e8881149a 0xf7c069827300aa 0xf429c80bd01f6 0xa0433b401d8026) (w 0x9cc0058277001a 0xf7c05e80d30a72 0x122c197400d81f6 0x19ac33b872d075e)) (q (w 0x7400680450cd2 0xf7c05e80d30e62 0x36009803d01f6 0xdfc23881a70ce9) (w 0x2bc40b586710262 0x28a201bc00b03d2 0xaa411386810516 0x46c02c8019001e))) (q (q (w 0x19a401b864906ae 0x9cc00e800d0826 0x2f406980450a72 0x4c07d83df007a) (w 0x2782006c6670166 0x3e439d401380ce 0x142c5914019801a 0x4ec0b4869d0fa2)) (q (w 0x254500800b0426 0x270c0558881001e 0xf8400680f90cca 0x6c4005401d8016) (w 0x740ab403789b6 0x19bc00c8673077a 0xf8405d83d28033 0x250200ec3190a6a)))) (q (q (q (w 0x4c433884910222 0xb7417a80ab1002 0x2c24e834107a6 0x284400783190a6a) (w 0x1541f0801d0026 0x49c031846c8027 0x227433182b70586 0x19d415c82c70ce2)) (q (w 0x2c02a8499001a 0x55c00c86650026 0x3406f8013877a 0xf8401b86728033) (w 0x55c33280190cea 0xcec0074019877a 0x293450883e10c66 0x18b433b401d8fd2))) (q (q (w 0x12641e182dd0ce2 0x2c02a801d0cea 0x1fa4526800d0b26 0x1d8a009c0130032) (w 0x4e009800d07c2 0x42c33940198096 0x19ba00ec0130cd2 0x76006801d01d2)) (q (w 0x3400c80df0cdd 0x761de8157003a 0x7433980370ce9 0xf7c00c866e803b) (w 0xef40ab801d07b6 0x1fec02b401d8cca 0x19c201bc3db073e 0xdc3d287f90312))))) (q (q (q (q (w 0xb1c02a800b0cd2 0x10d41ed8013001a 0x29c00e83bd02ae 0x3201bc00b008e) (w 0x19d201ec03700a6 0xd24338882d0ed6 0x1cdc337827301ca 0x14d4006800b00ae)) (q (w 0xf401b83db003a 0x1ca42ca8674809b 0xbe433883490ed6 0x19bc00781070ff2) (w 0x2c006804d016e 0xf6c00e839f1032 0x6400ec03d006e 0xde00680530033))) (q (q (w 0x19bc00680df0ce9 0x7433540198032 0x27140a485ac803b 0x6400986690146) (w 0xdc005801d014a 0x6633283bd02ae 0xf6c1cf87fb1011 0x4c02a84350096)) (q (w 0x352009c66f0032 0x974009810707be 0x3600c80bd001a 0x34009c8dd0cd9) (w 0x3415986b88033 0x2de40148156803b 0x1d2014c3a90032 0x299c58d82af09be)))) (q (q (q (w 0xde140800b10ca 0x85c1708697125d 0x44445b862f0a2a 0xa4332403d8016) (w 0x7600e81568053 0x36c00780210e4d 0xdbc04a8793134e 0xa0415882ad0f76)) (q (w 0x199c33783e50016 0x64005815f003a 0x19b200ec6650052 0x122c1e34021801a) (w 0x17cc2d38935048a 0xae421082b71296 0x2c109846f014e 0x12e0bc86708053))) (q (q (w 0x44444e850511d5 0xa400580a70096 0x23fa026c2c70042 0xb400d893f018a) (w 0x84c13e810d0c02 0xa4057800b014e 0x14407885788037 0x16840e085d302d6)) (q (w 0x4cc2828aab021e 0x2c109846f0036 0xea41638021009a 0x6c056804a8037) (w 0xb61d480210016 0x5ac1c08aab01b9 0x7744d781330a0a 0x136005821308de)))))) (q (q (q (q (q (w 0x2b402687350059 0xa400582c70036 0x19a200dc3a90042 0x245a014c675154e) (w 0x17d44a4808f009e 0x14f415c82b70be6 0xb600580a70626 0x4441308b210439)) (q (w 0x29c1d48029005a 0xae400d866f07ca 0x12a014c0210016 0xf94005876b1376) (w 0x8400d80290cde 0x16540bf86788053 0xa400d866f0cea 0x3fa016c019003a))) (q (q (w 0x2c338837f081a 0x12c33c858d07ca 0x2c016876b0052 0x7400d866f07ca) (w 0xc1c0ce401b8032 0x199200ec00b00ee 0x19f40d2401b8036 0x21a40e3813d0a2a)) (q (w 0x267407980f08053 0x1dfc010402d86f6 0x40c40a401b8036 0x1dcc3d4404d84ba) (w 0xf9c027c06d01a6 0xf9c4cb8ba080a7 0xc202bc0f904ba 0x2c33780190502)))) (q (q (q (w 0x24fc0008bae8063 0x64443e801503c2 0xc00d8241061a 0x600580210502) (w 0x5633c80430ce5 0x433a81b9001a 0x6401b845d02f2 0x1b32000c0210cde)) (q (w 0x6c00581af00a6 0x14e07b80210006 0x4029803d0ce1 0x8400c82810006) (w 0xf40d740018062 0xa0401080030016 0xb7430b82d68063 0x242c0cf893f086e))) (q (q (w 0xc025837b01fa 0xc400d8241006e 0x446681ad03d6 0xa0400580210cde) (w 0x6401886710032 0x14ac18b87968003 0xed43d4800f0a3a 0x1c9c206897905fa)) (q (w 0x4018c3e50036 0x180c2148348806f 0xdc33840538b12 0x6400583e50f0a) (w 0x162c54440018002 0x7600e8020806f 0xcc4284830d02b5 0x1bbc1be805105ba))))) (q (q (q (q (w 0x176010800b0036 0x19e402e80370c9d 0x7433a875f0036 0x19bc00c800102f2) (w 0x17e00e867880bb 0x1c643838029145d 0x56a014c0210016 0x6c006805f0086)) (q (w 0x1f12021c45d0052 0x7e410280ab136a 0x974010885f09e2 0x2e4443405f8036) (w 0x20cc146861502a6 0x97422c805f053a 0x10c38186c10df6 0x6c006801d0052))) (q (q (w 0x199a014c0f708ba 0x19d407b8679006e 0x1740bc80290842 0x4010801b0032) (w 0x1922014c1b90cde 0x2c22e804b06fe 0x324024800e806f 0x13419080830172)) (q (w 0xb420e86790cce 0x2140bc8019026e 0x6e401484f5006e 0x4001801b08ba) (w 0x1112014c0210cde 0x3e41f38ba10e1e 0x90436186d304ba 0x1b340ba86d4805b)))) (q (q (q (w 0x199c54480570b16 0x90433a802d0ebe 0x2c01080070036 0xf42b085f0806f) (w 0x1bdc12e80f900a2 0x6c36187010cba 0x10e00580210006 0x193c02883070d1d)) (q (w 0x2a22024c00b0042 0x12433a801b099e 0xdc021801d0ebe 0xde0108001000e) (w 0x3dc35a8743009d 0x1b342f880088087 0x10c12e820f00ae 0xc00d800b0cea))) (q (q (w 0x199a004c0f70042 0x17c401e404b8002 0xc107858b0df2 0x9741cd80f70042) (w 0x4c41e2404d8036 0x75c4638167009f 0x44401e827705a2 0x7402686f50e06)) (q (w 0x24025825d0032 0xc00d803701ee 0x84014866f0002 0x16a44d040098016) (w 0x199c02b86511136 0x1c01684f50016 0x43200cc01b0042 0x178c427890105ca)))))))) (q (q (q (q (q (q (w 0x1b342d481111176 0xb400c804300ae 0x8400380030036 0x1bda00cc4f50016) (w 0x2c44b865d0716 0x195c18386f0803b 0x16ba016c00b0042 0xb445d895904ee)) (q (w 0x12412e80f9003a 0xdec27a800b0036 0x13c3e3401d8cde 0x9dc16881d7118e) (w 0x9741cd803d0b2e 0xc00d86c30dee 0xb607b80210016 0x11a4288841f1179))) (q (q (w 0x840058111096a 0x6400e802d0ce2 0x1c014800909ea 0x26010866f0002) (w 0xfbc02983f30865 0x1dac3c18675071e 0x3425786b50776 0xf9421a800b0006)) (q (w 0x1c54361840d01f6 0x1c00080090036 0xc4004400b8042 0xf413b81a0801b) (w 0x8419280030d7a 0x103438a800b001a 0x2407d801b0e4e 0x84001866b0002)))) (q (q (q (w 0x2602380128003 0xd2400783ed13d1 0x1ddc1a2851f13c6 0x423181cd07b6) (w 0x401c400b8122 0x40e68698801b 0xea00cc66f0027 0x122c039401b8002)) (q (w 0x8600d8b78803b 0x126c06c811508ed 0x423180090a9e 0xb600686748053) (w 0x19b401683c10ce5 0xa400580130cde 0x118c43a823f001a 0x52005c001039a))) (q (q (w 0x55c1de81b901c6 0x107c0db88d4801b 0x5e4006867506f6 0x2e010800b02ae) (w 0xd22006c00100f5 0x19bc44a83e505ee 0x9c44e7400b8016 0x44f140138002)) (q (w 0x86000808a802b 0xa600085390101 0xb6005866d0cca 0xfea005c00b0cc9) (w 0x6e425786cf0432 0x1f641d4845d0076 0xfd400e40318002 0x42a382770e5a))))) (q (q (q (q (w 0x1de40bb88b2803b 0x96400e86790a66 0x410f80091056 0xb4005866f0062) (w 0x412c86988013 0x732004c00b0012 0x24335400b8002 0xb601a800c803b)) (q (w 0xef400482b30d0d 0xb4004800512ae 0xef401d86888063 0xc401680010012) (w 0xb6000823a8013 0x952018c0010471 0x411e40358002 0xe60008222806f))) (q (q (w 0x88201dc001043d 0x411a403d8002 0x11e000870a8087 0x181a024c0010fed) (w 0x4456404b8002 0x13e00085b2809b 0x16ea028c0010f15 0x412840578002)) (q (w 0x17e00081a280bb 0x115a031c0010bd5 0x406140678002 0x1c6000825880db) (w 0xa42039c0010531 0x404f40758002 0x1ee000809c80ef 0x7a03ec0010431)))) (q (q (q (w 0x42a3401f8002 0x206000879880ff 0x79a041c00102ed 0x43e740858002) (w 0x60008078810f 0x65a018c0730061 0xe4007403d807a 0x19b401480088073)) (q (w 0x24001801c8013 0x76040800e8013 0xa633680290065 0x7203cc0090ce1) (w 0x6c014401d80c6 0x21401e804c8053 0x60a01ec49f00d2 0xa433b83bd00a2))) (q (q (w 0xd1c2df405196f2 0xae210802a80c7 0x14dc0438083001d 0x3bc2bc406980f6) (w 0x1ac037864d0d46 0x1be00586ad007a 0x1b3a031c00b00c5 0x18c2bc87a900be)) (q (w 0x21c026814703ee 0x2c037803b00fa 0x1bec03486ae80bf 0xae015800b00be) (w 0x1d0c04387a9003d 0x2c7c00186890d6a 0x4ac35f401f877a 0xac3b486a1003e)))))) (q (q (q (q (q (w 0x2de401480510842 0x19ac46e8028803f 0xa7a015c0290006 0xc9415983a90eb6) (w 0x2c6c5b1821d0d46 0x5b403e82c90d56 0xa41598865055e 0x2742028c0090a7a)) (q (w 0xee425684b30e72 0x215c58d802705e6 0x1240268277025e 0xec038807f00ce) (w 0x841fa8b790d42 0x14436087490392 0x166c014801f0842 0x242b7802b0a9e))) (q (q (w 0x5b403e8686803f 0x1a2401483bd0566 0xa41de802b003e 0x86024812e803f) (w 0x1e200dc01b003d 0xac00d801f8cc6 0x1a64335401b8cde 0xa400d80030016)) (q (w 0x1261898028804f 0x6a028c0710379 0xc33580510d32 0x6cc09740518052) (w 0x23bc2958001006e 0x10340398aa701d6 0x6c00484350e6e 0x20cc02540018066)))) (q (q (q (w 0x199c339803510ae 0x19ac000803b0092 0xa400180510056 0x840164001804e) (w 0x433a401b8012 0x55c000c02b003e 0x860008678803f 0x6ac013c3e7053d)) (q (w 0xa6000801f0006 0x19a2015c0ef0d09 0xdcc00b402d8052 0x6ac01680190056) (w 0x403c801f0006 0xec0a140038cca 0x84026853304be 0xe001825f0076))) (q (q (w 0x52c070817b0cd1 0x3c02380c9009e 0x19402d801d025a 0x127c272803d008a) (w 0x2429780050016 0x3440558770802f 0x19d404d806b01ee 0x5c004800b0cd2)) (q (w 0x1c01480030ce6 0x640108005003e 0xe3338021000a 0x2e33a802102c2) (w 0x14ac084816f00ad 0x1e43b380310026 0xc00f80070cee 0xe000800b0356))))) (q (q (q (q (w 0x8400183a90009 0x2e00081aa8007 0x4e00580270cd1 0x10403a8527076d) (w 0x1dc0978953007e 0x25542b288850182 0x24da00bc0030012 0x152418080250b82)) (q (w 0x25141a489050772 0x7f41c680198012 0x16400a800e803b 0x1d400e80cf00c2) (w 0x10c20b8018801f 0xe400d401581a2 0xc067806100b2 0x221403b812e8033))) (q (q (w 0x5c0078019002a 0x19cc00880f50c92 0xc9402a82c701c6 0xc3378139000e) (w 0x8400986650012 0x192407a808c801f 0xb3c12581d703a2 0x7c404c806d0046)) (q (w 0x42402e801b009a 0x14cc01d806700e2 0xaac33b800300fa 0x340108013001e) (w 0x3e33a80010356 0xf9434580fb00a5 0x3c010800b112a 0xbc001400b8cea)))) (q (w 0x7c00386770012 0x3400081ab0016 0x1401040018752 0x2) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h31 h38 h39 h44 h52 h58 h59 h60 h64 h76 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u103 := (R u39 Z1958 39)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1220,(R u78 Z2359 78),Z3557⟩,⟨(R Z296 u69 69),Z1513,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4022⟩,⟨(R u78 Z819 78),(R Z1761 u97 97),Z2907,Z4163⟩,⟨Z1038,Z2031,(R Z3263 u95 95),Z1038⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1268 121),Z2388,Z3742⟩,⟨(R Z455 u74 74),(R u78 Z1542 78),Z2683,Z4050⟩,⟨Z923,(R (R Z1813 u97 97) u103 103),(R u121 Z2939 121),Z923⟩,⟨(R u21 Z1081 21),(R u121 Z2096 121),Z3317,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1341,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨(R Z564 u79 79),(R u31 (R Z1577 u15 15) 31),(R (R Z2778 u38 38) u53 53),Z4075⟩,⟨(R Z957 u17 17),Z1868,(R (R Z3129 u45 45) u53 53),(R Z957 u17 17)⟩,⟨(R u31 (R u21 Z1131 21) 31),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3378,(R u31 (R u21 Z1131 21) 31)⟩⟩,⟨⟨(R u76 Z178 76),Z1431,Z2548,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u78 Z707 78),Z1728,(R u39 Z2823 39),Z4125⟩,⟨Z992,(R u39 (R u37 Z1961 37) 39),Z3188,Z992⟩,⟨Z1193,(R u76 Z2258 76),Z3493,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1224,Z2366,Z3603⟩,⟨(R Z376 u136 136),(R Z1524 u14 14),Z2639,Z4030⟩,⟨Z883,(R u39 Z1771 39),Z2911,Z883⟩,⟨(R u21 Z1044 21),Z2051,Z3298,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z87 u74 74),(R u121 Z1280 121),Z2411,Z3765⟩,⟨(R (R (R u10 Z481 10) u12 12) u14 14),(R u78 Z1546 78),Z2692,Z4056⟩,⟨Z928,Z1831,(R u121 Z2943 121),Z928⟩,⟨(R u21 Z1085 21),Z2117,Z3322,(R u21 Z1085 21)⟩⟩,⟨⟨Z148,(R Z1388 u95 95),Z2483,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u76 Z600 76),(R u31 Z1609 31),Z2793,Z4104⟩,⟨Z968,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R u121 Z3143 121),Z968⟩,⟨(R u31 (R u21 Z1144 21) 31),Z2205,Z3418,(R u31 (R u21 Z1144 21) 31)⟩⟩,⟨⟨Z183,(R Z1442 u124 124),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u78 (R Z722 u74 74) 78),(R (R Z1737 u33 33) u38 38),Z2841,Z4133⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u39 (R u37 Z1972 37) 39),(R Z3207 u122 122),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1199,(R u76 Z2267 76),Z3501,Z1199⟩⟩⟩,⟨⟨⟨Z35,Z1235,(R u78 Z2370 78),Z3610⟩,⟨Z404,(R u78 Z1532 78),Z2644,Z4035⟩,⟨Z898,Z1775,(R u57 Z2926 57),Z898⟩,⟨(R u85 Z1060 85),Z2056,Z3305,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u10 Z1305 10),(R (R Z2432 u79 79) u103 103),Z3810⟩,⟨(R (R Z533 u12 12) u15 15),(R u31 Z1558 31),(R Z2699 u124 124),Z4063⟩,⟨Z936,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z3037 121),Z936⟩,⟨(R u85 Z1107 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3327,(R u85 Z1107 85)⟩⟩,⟨⟨Z160,(R Z1392 u95 95),Z2487,Z3906⟩,⟨(R u76 (R Z612 u74 74) 76),(R Z1653 u95 95),Z2797,Z4110⟩,⟨Z972,(R u101 Z1936 101),Z3166,Z972⟩,⟨(R u85 Z1167 85),Z2219,Z3428,(R u85 Z1167 85)⟩⟩,⟨⟨Z190,(R u31 (R u21 Z1462 21) 31),Z2586,(R (R Z3973 u15 15) u79 79)⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1752,(R (R Z2856 u103 103) u117 117),Z4140⟩,⟨Z1018,Z2011,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1018⟩,⟨Z1206,(R u101 Z2313 101),Z3519,Z1206⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u57 Z1248 57),(R u78 Z2374 78),Z3633⟩,⟨(R u10 (R u1 Z414 1) 10),(R u78 Z1538 78),Z2676,Z4043⟩,⟨(R Z908 u17 17),Z1799,(R u121 Z2935 121),(R Z908 u17 17)⟩,⟨Z1076,Z2064,(R Z3312 u124 124),Z1076⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1337 u74 74) u122 122),Z2444,Z3816⟩,⟨(R u76 Z546 76),(R u31 Z1571 31),Z2768,Z4069⟩,⟨Z944,Z1859,(R u121 Z3041 121),Z944⟩,⟨(R u85 Z1112 85),(R (R Z2168 u74 74) u122 122),Z3357,(R u85 Z1112 85)⟩⟩,⟨⟨(R u76 Z172 76),(R u76 Z1423 76),(R u121 Z2516 121),Z3911⟩,⟨(R u76 Z616 76),(R Z1657 u95 95),Z2806,Z4115⟩,⟨(R Z983 u81 81),(R u101 Z1941 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z983 u81 81)⟩,⟨Z1187,Z2250,Z3472,Z1187⟩⟩,⟨⟨(R u78 Z287 78),Z1501,(R Z2592 u122 122),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u78 (R u76 Z815 76) 78),Z1756,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4147⟩,⟨Z1027,(R u39 Z2020 39),(R Z3259 u95 95),Z1027⟩,⟨Z1216,(R (R (R Z2353 u14 14) u38 38) u45 45),Z3525,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1221,Z2361,Z3598⟩,⟨(R (R (R Z352 u69 69) u79 79) u103 103),Z1515,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4024⟩,⟨(R u76 Z820 76),(R Z1763 u97 97),Z2908,Z4164⟩,⟨Z1039,Z2048,Z3292,Z1039⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1271 121),(R u39 Z2390 39),Z3747⟩,⟨(R u10 Z469 10),(R u78 Z1543 78),Z2685,Z4053⟩,⟨Z924,(R (R Z1814 u97 97) u103 103),(R u121 Z2940 121),Z924⟩,⟨(R u21 Z1082 21),(R u121 Z2100 121),Z3318,(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u31 Z1352 31),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u76 Z596 76),(R u31 (R Z1578 u15 15) 31),Z2790,Z4077⟩,⟨(R Z959 u17 17),Z1869,(R u121 Z3132 121),(R Z959 u17 17)⟩,⟨(R u21 Z1133 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3412,(R u21 Z1133 21)⟩⟩,⟨⟨Z179,(R u76 Z1432 76),Z2551,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u78 (R Z718 u74 74) 78),Z1732,Z2824,Z4126⟩,⟨Z995,(R u39 (R u37 Z1969 37) 39),Z3199,Z995⟩,⟨Z1194,Z2260,Z3495,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1226,Z2367,Z3606⟩,⟨(R Z377 u136 136),Z1527,Z2641,Z4032⟩,⟨Z894,(R u39 Z1772 39),(R u57 Z2923 57),Z894⟩,⟨(R u21 Z1046 21),Z2052,Z3299,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1288,Z2414,Z3769⟩,⟨Z512,Z1548,(R Z2694 u124 124),Z4057⟩,⟨Z929,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2944 121),Z929⟩,⟨(R u85 Z1103 85),(R u10 Z2124 10),Z3323,(R u85 Z1103 85)⟩⟩,⟨⟨Z151,(R Z1389 u95 95),Z2484,Z3901⟩,⟨(R u76 Z609 76),(R u31 Z1614 31),Z2794,Z4105⟩,⟨Z969,(R u101 Z1932 101),(R u121 Z3144 121),Z969⟩,⟨(R u85 Z1156 85),Z2214,Z3420,(R u85 Z1156 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u31 (R u21 Z1449 21) 31),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u78 (R Z723 u74 74) 78),Z1749,Z2850,Z4134⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u39 (R u37 Z1973 37) 39),(R Z3209 u122 122),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1200,(R Z2270 u124 124),Z3503,Z1200⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u57 Z1239 57),(R u78 Z2371 78),Z3611⟩,⟨Z405,Z1533,Z2645,Z4038⟩,⟨Z899,(R u39 Z1782 39),(R u57 Z2927 57),Z899⟩,⟨(R u85 Z1062 85),Z2057,Z3306,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2434 u79 79) u103 103),Z3811⟩,⟨(R (R Z534 u12 12) u15 15),(R u31 Z1560 31),Z2753,Z4064⟩,⟨Z941,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z3038 121),Z941⟩,⟨(R u85 Z1108 85),(R Z2164 u122 122),Z3328,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z162 u12 12),(R Z1393 u95 95),Z2488,Z3907⟩,⟨(R u76 (R Z613 u74 74) 76),(R Z1654 u95 95),Z2798,Z4112⟩,⟨Z980,(R u101 Z1937 101),Z3167,Z980⟩,⟨(R u85 Z1168 85),Z2220,Z3469,(R u85 Z1168 85)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R u85 Z1481 85),(R Z2588 u122 122),(R (R Z3974 u15 15) u79 79)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1753,(R (R Z2858 u103 103) u117 117),Z4141⟩,⟨Z1019,(R u39 Z2016 39),Z3239,Z1019⟩,⟨Z1213,(R u101 Z2317 101),Z3521,Z1213⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u57 Z1251 57),(R u78 Z2375 78),Z3635⟩,⟨(R u10 (R u1 Z415 1) 10),Z1539,Z2677,Z4046⟩,⟨Z920,Z1800,(R u121 Z2936 121),Z920⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R Z3313 u124 124),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1338 u74 74) u122 122),Z2450,Z3817⟩,⟨(R u76 Z547 76),(R u31 (R Z1574 u15 15) 31),Z2771,Z4070⟩,⟨Z945,Z1865,Z3105,Z945⟩,⟨Z1128,(R (R Z2169 u74 74) u122 122),Z3372,Z1128⟩⟩,⟨⟨(R u76 Z175 76),Z1425,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3914⟩,⟨(R u76 (R Z617 u74 74) 76),Z1658,Z2811,Z4117⟩,⟨(R Z985 u81 81),Z1957,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z985 u81 81)⟩,⟨Z1188,(R u76 Z2253 76),Z3473,Z1188⟩⟩,⟨⟨(R u78 Z288 78),Z1504,(R Z2593 u122 122),Z4017⟩,⟨(R u78 (R u76 Z816 76) 78),Z1757,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4150⟩,⟨Z1028,Z2028,(R Z3260 u95 95),Z1028⟩,⟨Z1217,(R (R (R Z2354 u14 14) u38 38) u45 45),Z3545,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1222,(R u78 Z2362 78),Z3601⟩,⟨Z353,Z1518,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4025⟩,⟨(R u76 Z821 76),Z1765,Z2909,Z4167⟩,⟨Z1040,Z2049,Z3293,Z1040⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1274 121),(R u39 Z2399 39),Z3749⟩,⟨(R u10 Z479 10),Z1544,Z2686,Z4054⟩,⟨Z925,Z1818,(R u121 Z2941 121),Z925⟩,⟨(R u21 Z1083 21),(R u121 Z2102 121),Z3319,(R u21 Z1083 21)⟩⟩,⟨⟨Z141,(R u31 Z1358 31),Z2476,Z3871⟩,⟨(R u76 Z597 76),(R u31 (R Z1579 u15 15) 31),Z2791,Z4078⟩,⟨(R Z962 u17 17),Z1870,(R u121 Z3137 121),(R Z962 u17 17)⟩,⟨(R u31 (R u21 Z1140 21) 31),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3415,(R u31 (R u21 Z1140 21) 31)⟩⟩,⟨⟨(R u76 Z181 76),(R u76 Z1434 76),Z2560,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u78 (R Z719 u74 74) 78),(R (R Z1734 u33 33) u38 38),Z2837,Z4129⟩,⟨Z1001,(R u39 (R u37 Z1970 37) 39),(R Z3205 u122 122),Z1001⟩,⟨Z1195,(R u76 Z2262 76),Z3496,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1227,(R u78 Z2368 78),Z3608⟩,⟨Z400,(R u78 Z1529 78),Z2642,Z4033⟩,⟨Z896,Z1773,(R u57 Z2924 57),Z896⟩,⟨(R u21 Z1050 21),Z2053,Z3300,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u10 Z1294 10),Z2420,Z3773⟩,⟨Z528,(R u31 Z1554 31),(R Z2697 u124 124),Z4058⟩,⟨(R Z930 u81 81),(R (R Z1840 u44 44) u164 164),(R (R u121 Z2945 121) u122 122),(R Z930 u81 81)⟩,⟨(R u85 Z1104 85),(R u10 Z2126 10),Z3325,(R u85 Z1104 85)⟩⟩,⟨⟨Z154,(R Z1390 u95 95),Z2485,Z3902⟩,⟨(R u76 Z610 76),Z1620,Z2795,Z4106⟩,⟨Z970,(R u101 Z1933 101),(R Z3155 u117 117),Z970⟩,⟨(R u85 Z1158 85),Z2217,Z3424,(R u85 Z1158 85)⟩⟩,⟨⟨(R u76 Z185 76),(R u21 Z1456 21),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z3971 u15 15) u79 79)⟩,⟨Z777,Z1750,(R (R Z2853 u103 103) u117 117),Z4137⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u39 (R u37 Z1974 37) 39),(R Z3210 u122 122),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1201,(R u101 Z2304 101),Z3505,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),Z2372,Z3613⟩,⟨Z406,(R u78 Z1536 78),Z2646,Z4041⟩,⟨Z901,(R u39 Z1784 39),(R u57 Z2928 57),Z901⟩,⟨(R u85 Z1066 85),(R Z2058 u103 103),Z3310,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1325,Z2435,Z3813⟩,⟨(R u76 Z541 76),(R u31 Z1562 31),Z2764,Z4067⟩,⟨Z942,Z1845,(R u121 Z3039 121),Z942⟩,⟨(R u85 Z1109 85),(R (R Z2166 u74 74) u122 122),Z3351,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z163 u12 12),Z1421,(R u57 Z2490 57),Z3908⟩,⟨(R u76 (R Z614 u74 74) 76),(R Z1655 u95 95),(R Z2802 u117 117),Z4113⟩,⟨Z981,(R u101 Z1938 101),Z3168,Z981⟩,⟨(R u85 Z1171 85),Z2221,Z3470,(R u85 Z1171 85)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1496 u95 95),(R Z2589 u122 122),(R (R Z3977 u15 15) u79 79)⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z1754,Z2859,Z4144⟩,⟨Z1020,(R u39 Z2017 39),Z3245,Z1020⟩,⟨Z1214,Z2329,Z3522,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1256 u17 17),Z2382,Z3639⟩,⟨(R u1 Z420 1),(R u78 Z1540 78),Z2679,Z4048⟩,⟨Z921,Z1801,(R u121 Z2937 121),Z921⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),(R Z3315 u124 124),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1339 u74 74) u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u76 Z548 76),(R u31 Z1575 31),(R (R Z2776 u38 38) u53 53),Z4071⟩,⟨Z946,Z1866,(R u57 Z3106 57),Z946⟩,⟨Z1129,Z2170,Z3375,Z1129⟩⟩,⟨⟨(R u76 Z176 76),(R u76 Z1426 76),Z2541,Z3916⟩,⟨(R u78 Z650 78),Z1712,(R u39 Z2812 39),Z4120⟩,⟨(R Z988 u81 81),(R u39 (R u37 Z1959 37) 39),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z988 u81 81)⟩,⟨Z1189,Z2254,Z3488,Z1189⟩⟩,⟨⟨(R u78 Z291 78),Z1507,Z2594,Z4018⟩,⟨(R u78 Z817 78),Z1758,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4152⟩,⟨Z1036,Z2029,(R Z3261 u95 95),Z1036⟩,⟨Z1218,Z2356,Z3548,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1223,(R u78 Z2365 78),Z3602⟩,⟨(R Z375 u136 136),(R Z1521 u14 14),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4027⟩,⟨(R u76 Z822 76),(R u39 Z1770 39),Z2910,(R u76 Z822 76)⟩,⟨Z1041,Z2050,Z3294,Z1041⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1277 121),Z2409,Z3756⟩,⟨(R (R (R u10 Z480 10) u12 12) u14 14),(R u78 Z1545 78),Z2689,Z4055⟩,⟨Z927,Z1822,(R u121 Z2942 121),Z927⟩,⟨(R u21 Z1084 21),(R u121 Z2106 121),Z3321,(R u21 Z1084 21)⟩⟩,⟨⟨Z147,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2482,Z3872⟩,⟨(R u76 Z599 76),Z1606,Z2792,Z4103⟩,⟨Z967,(R u101 Z1891 101),(R u121 Z3138 121),Z967⟩,⟨(R u21 Z1142 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3417,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z182 76),(R u76 Z1437 76),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u78 (R Z720 u74 74) 78),(R (R Z1735 u33 33) u38 38),Z2839,Z4132⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u39 (R u37 Z1971 37) 39),(R Z3206 u122 122),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1197,(R u76 Z2264 76),Z3500,Z1197⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1228,Z2369,Z3609⟩,⟨Z401,Z1530,Z2643,Z4034⟩,⟨Z897,Z1774,(R u57 Z2925 57),Z897⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2054,Z3304,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z92 1),(R u10 Z1296 10),(R (R Z2430 u79 79) u103 103),Z3774⟩,⟨Z532,(R u31 Z1557 31),(R Z2698 u124 124),Z4061⟩,⟨(R Z932 u81 81),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z3036 121),(R Z932 u81 81)⟩,⟨(R u85 Z1106 85),(R u10 Z2135 10),Z3326,(R u85 Z1106 85)⟩⟩,⟨⟨Z157,Z1391,Z2486,Z3903⟩,⟨(R u76 Z611 76),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2796,Z4107⟩,⟨Z971,(R u101 Z1934 101),Z3158,Z971⟩,⟨(R u85 Z1159 85),Z2218,Z3427,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u31 (R u21 Z1458 21) 31),Z2579,(R (R Z3972 u15 15) u79 79)⟩,⟨Z797,Z1751,(R (R Z2855 u103 103) u117 117),Z4139⟩,⟨Z1016,(R (R u39 Z1983 39) u167 167),Z3211,Z1016⟩,⟨Z1202,(R u101 Z2311 101),Z3517,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),(R u78 Z2373 78),Z3632⟩,⟨(R u10 (R u1 Z408 1) 10),Z1537,Z2674,Z4042⟩,⟨(R Z906 u17 17),Z1785,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z906 u17 17)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2060 u103 103),(R Z3311 u124 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1336 u122 122),Z2439,Z3814⟩,⟨(R u76 Z542 76),(R u31 Z1566 31),Z2766,Z4068⟩,⟨Z943,Z1858,(R u121 Z3040 121),Z943⟩,⟨(R u85 Z1111 85),(R (R Z2167 u74 74) u122 122),Z3352,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z165 u12 12),Z1422,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3910⟩,⟨(R u76 (R Z615 u74 74) 76),(R Z1656 u95 95),(R Z2803 u117 117),Z4114⟩,⟨Z982,(R u101 Z1939 101),Z3178,Z982⟩,⟨Z1182,Z2222,Z3471,Z1182⟩⟩,⟨⟨Z285,Z1500,(R Z2591 u122 122),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u78 (R u76 Z814 76) 78),Z1755,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4146⟩,⟨Z1022,(R u39 Z2019 39),Z3258,Z1022⟩,⟨Z1215,Z2341,Z3524,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1265 121),(R u39 Z2387 39),Z3641⟩,⟨(R u65 Z443 65),Z1541,Z2680,Z4049⟩,⟨Z922,Z1811,(R u121 Z2938 121),Z922⟩,⟨(R u21 Z1080 21),(R u121 Z2093 121),(R Z3316 u124 124),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1340 u74 74) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩,⟨Z554,(R u31 (R Z1576 u15 15) 31),(R (R Z2777 u38 38) u53 53),Z4072⟩,⟨Z956,Z1867,(R u57 Z3112 57),Z956⟩,⟨(R u21 Z1130 21),Z2188,Z3376,(R u21 Z1130 21)⟩⟩,⟨⟨Z177,(R u76 Z1428 76),Z2547,Z3917⟩,⟨(R (R Z670 u69 69) u79 79),Z1726,(R u39 Z2814 39),Z4123⟩,⟨Z989,(R u39 (R u37 Z1960 37) 39),(R (R (R Z3184 u58 58) u64 64) u190 190),Z989⟩,⟨Z1191,(R u76 Z2256 76),Z3491,Z1191⟩⟩,⟨⟨(R u78 Z293 78),Z1511,Z2613,Z4019⟩,⟨(R u78 Z818 78),(R Z1760 u97 97),Z2906,Z4153⟩,⟨Z1037,Z2030,(R Z3262 u95 95),Z1037⟩,⟨Z1219,Z2358,Z3553,Z1219⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
