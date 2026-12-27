import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (lf 57349) (lf 69823216705591) (lf 128108608430249) (lf 57349)) (node (lf 237587) (lf 8560262138234951729288) (lf 1007715) (lf 237587)) (node (lf 56627600613383) (lf 5839167571) (lf 9445881521099734106302) (lf 56627600613383)) (node (lf 62125695639569) (lf 69825498701903) (lf 3211631) (lf 62125695639569))) (node (node (lf 1105927) (lf 11953868503918762827780) (lf 132507057823917) (lf 1105927)) (node (lf 712727) (lf 7315628109) (lf 1728691) (lf 712727)) (node (lf 26940786647049) (lf 522468140014780484) (lf 3293443) (lf 26940786647049)) (node (lf 12282388627) (lf 1008928926708973774) (lf 123155772080156) (lf 12282388627))) (node (node (lf 2751537157) (lf 56630687899719) (lf 132507192058063) (lf 2751537157)) (node (lf 119859250946194) (lf 16040730831) (lf 7986667575) (lf 119859250946194)) (node (lf 12483674284) (lf 9076798002144061571222) (lf 3178801) (lf 12483674284)) (node (lf 531454995955236886) (lf 1876069) (lf 116560447045686) (lf 531454995955236886))) (node (node (lf 112710479126669) (lf 963883583378350214) (lf 62129789829168) (lf 112710479126669)) (node (lf 10773348923201055662084) (lf 62127843385361) (lf 16846266557) (lf 10773348923201055662084)) (node (lf 3288719375) (lf 16846119067) (lf 3293515) (lf 3288719375)) (node (lf 12819341499) (lf 531485236082262086) (lf 131954818023496) (lf 12819341499)))) (node (node (node (lf 1204359) (lf 8523341879) (lf 132506789159081) (lf 1204359)) (node (lf 434205) (lf 745551) (lf 811059) (lf 434205)) (node (lf 100617059377319) (lf 5839151123) (lf 9408965512754617893054) (lf 100617059377319)) (node (lf 132503030833321) (lf 6376087639) (lf 3252619) (lf 132503030833321))) (node (node (lf 4764917767) (lf 112713432342661) (lf 15906676909) (lf 4764917767)) (node (lf 47832446984211) (lf 1062963875027648652) (lf 958517) (lf 47832446984211)) (node (lf 26391030824968) (lf 14295908548) (lf 3326221) (lf 26391030824968)) (node (lf 522450545680990244) (lf 6510329936) (lf 126455112319016) (lf 522450545680990244))) (node (node (lf 4899282953) (lf 56630687883271) (lf 132507191861423) (lf 4899282953)) (node (lf 103364630364300) (lf 8781650092566125265038) (lf 16577781975) (lf 103364630364300)) (node (lf 7315234853) (lf 123709622509781) (lf 3178821) (lf 7315234853)) (node (lf 105015642742935) (lf 522473088689405988) (lf 131953610063926) (lf 105015642742935))) (node (node (lf 360297316978098184) (lf 44535120453701) (lf 132507192107217) (lf 360297316978098184)) (node (lf 125906229469349) (lf 114912858284177) (lf 16779149500) (lf 125906229469349)) (node (lf 12819243183) (lf 53332555767885) (lf 3244369) (lf 12819243183)) (node (lf 12550824091) (lf 128108608413863) (lf 126458065109076) (lf 12550824091)))) (node (node (node (lf 106501) (lf 105015844192430) (lf 1080992018976014504) (lf 106501)) (node (lf 696373) (lf 1794255) (lf 2023651) (lf 696373)) (node (lf 127004935774343) (lf 14295916691) (lf 17248952545) (lf 127004935774343)) (node (lf 3959857203) (lf 8523604047) (lf 98965710602256) (lf 3959857203))) (node (node (lf 13355786375) (lf 125908377247941) (lf 69826572574823) (lf 13355786375)) (node (lf 118209782145159) (lf 7449747535) (lf 974951) (lf 118209782145159)) (node (lf 8560118009301034123428) (lf 423386199232135190) (lf 3211559) (lf 8560118009301034123428)) (node (lf 101167217918116) (lf 1013431976446263456) (lf 109963242962996) (lf 101167217918116))) (node (node (lf 110512261111943) (lf 118211393167559) (lf 1144046262788341966) (lf 110512261111943)) (node (lf 10805805200) (lf 62128917192783) (lf 8523833435) (lf 10805805200)) (node (lf 12684992677) (lf 123159866687688) (lf 3342661) (lf 12684992677)) (node (lf 9076626847213796245654) (lf 130307497435301) (lf 1753174) (lf 9076626847213796245654))) (node (node (lf 7674638256168252833928) (lf 40136872591368) (lf 8892402629997261095088) (lf 7674638256168252833928)) (node (lf 810742502202318980) (lf 132506252353741) (lf 572024230805094494) (lf 810742502202318980)) (node (lf 11745419407) (lf 12839352759550854397980) (lf 3244381) (lf 11745419407)) (node (lf 12685107381) (lf 8781695141208057757862) (lf 126458199326806) (lf 12685107381)))) (node (node (node (lf 11074084997) (lf 55531042054213) (lf 62129722466349) (lf 11074084997)) (node (lf 3691175955) (lf 6241787981) (lf 2056403) (lf 3691175955)) (node (lf 819750800968704134) (lf 981902380739747986) (lf 3195139) (lf 819750800968704134)) (node (lf 12282405043) (lf 140202833862871) (lf 139647641436176) (lf 12282405043))) (node (node (lf 1122313) (lf 1026932878649892996) (lf 69826438291503) (lf 1122313)) (node (lf 180232) (lf 7449862223) (lf 8523800663) (lf 180232)) (node (lf 163831125229612) (lf 122609976631447) (lf 3195179) (lf 163831125229612)) (node (lf 34638307581975) (lf 1859683) (lf 131953475846196) (lf 34638307581975))) (node (node (lf 110512261177481) (lf 127007083520135) (lf 62129856946257) (lf 110512261177481)) (node (lf 29139809902597) (lf 62128917192781) (lf 2056379) (lf 29139809902597)) (node (lf 15906218125) (lf 6241869907) (lf 3162443) (lf 15906218125)) (node (lf 12416630964) (lf 1062975421309026468) (lf 1966192) (lf 12416630964))) (node (node (lf 10403111059) (lf 119311039013061) (lf 958547) (lf 10403111059)) (node (lf 30239724216359) (lf 132505178546321) (lf 572022031244836926) (lf 30239724216359)) (node (lf 16040452239) (lf 6510338139) (lf 3195245) (lf 16040452239)) (node (lf 12684992669) (lf 132506789404901) (lf 131956428636256) (lf 12684992669))))) (node (node (node (node (lf 141838207991812) (lf 8523341883) (lf 132506789388489) (lf 141838207991812)) (node (lf 434195) (lf 8560262142083443769480) (lf 1007699) (lf 434195)) (node (lf 56628540137479) (lf 6107603027) (lf 9445881521099733975230) (lf 56628540137479)) (node (lf 11216124826914795126800) (lf 6510338127) (lf 3244399) (lf 11216124826914795126800))) (node (node (lf 2617319431) (lf 11953940565911115702276) (lf 16175177933) (lf 2617319431)) (node (lf 3691175943) (lf 14027432133) (lf 1126035161941164210) (lf 3691175943)) (node (lf 26391030841380) (lf 118761551708356) (lf 3326211) (lf 26391030841380)) (node (lf 12550824083) (lf 1843297) (lf 139648446742556) (lf 12550824083))) (node (node (lf 4899020805) (lf 47833655336967) (lf 132507192058031) (lf 4899020805)) (node (lf 1286173) (lf 16040714439) (lf 17114783975) (lf 1286173)) (node (lf 3288703013) (lf 9076770979996205891734) (lf 3211569) (lf 3288703013)) (node (lf 531458844581478422) (lf 59930162274341) (lf 117659958689846) (lf 531458844581478422))) (node (node (lf 918828892453707908) (lf 1035941177416278150) (lf 62129789599792) (lf 918828892453707908)) (node (lf 99517413531813) (lf 62128917192721) (lf 17181917420) (lf 99517413531813)) (node (lf 7449485359) (lf 1126021967331868826) (lf 3342667) (lf 7449485359)) (node (lf 12685107355) (lf 531485236082262054) (lf 139651399532616) (lf 12685107355)))) (node (node (node (lf 9798992004) (lf 8523341871) (lf 1080992019110461608) (lf 9798992004)) (node (lf 696349) (lf 181425459019852) (lf 679987) (lf 696349)) (node (lf 127005338443943) (lf 12470404365078758055954) (lf 17249067249) (lf 127005338443943)) (node (lf 132503030800529) (lf 8523604059) (lf 3187075) (lf 132503030800529))) (node (node (lf 4765048839) (lf 125908377215173) (lf 130307497500845) (lf 4765048839)) (node (lf 5838921751) (lf 1695823) (lf 7852564565) (lf 5838921751)) (node (lf 101716705222821) (lf 14497259716) (lf 3277077) (lf 101716705222821)) (node (lf 103916265447589) (lf 6510313552) (lf 131952670539816) (lf 103916265447589))) (node (node (lf 79791760605864921497911300) (lf 12027664488512367419398) (lf 140203773452495) (lf 79791760605864921497911300)) (node (lf 6375858199) (lf 1712209) (lf 16577781943) (lf 6375858199)) (node (lf 11879686309) (lf 119311441764553) (lf 3195205) (lf 11879686309)) (node (lf 7010591510958326464662) (lf 522476937181429796) (lf 139650191573046) (lf 7010591510958326464662))) (node (node (lf 7674566190327676371080) (lf 40136939708425) (lf 132507057660081) (lf 7674566190327676371080)) (node (lf 125905424130181) (lf 132506252353743) (lf 17181802684) (lf 125905424130181)) (node (lf 11879702671) (lf 53332555767837) (lf 3293521) (lf 11879702671)) (node (lf 16845856923) (lf 131407143297191) (lf 131955623329876) (lf 16845856923)))) (node (node (node (lf 303109) (lf 139650796044462) (lf 1941613) (lf 303109)) (node (lf 10182981059645553131524) (lf 14631420108) (lf 2023635) (lf 10182981059645553131524)) (node (lf 127005875364007) (lf 14698602707) (lf 141304291786976) (lf 127005875364007)) (node (lf 3959873587) (lf 123710025195735) (lf 100065222246416) (lf 3959873587))) (node (node (lf 11208351879) (lf 117111747289221) (lf 69826572574799) (lf 11208351879)) (node (lf 100065692762246) (lf 6375989319) (lf 974935) (lf 100065692762246)) (node (lf 8560081976655523119240) (lf 531476438915366934) (lf 3309863) (lf 8560081976655523119240)) (node (lf 103366241173668) (lf 1153045214564909216) (lf 117659824472116) (lf 103366241173668))) (node (node (lf 92918464454789) (lf 127007486189767) (lf 1080995317645164718) (lf 92918464454789)) (node (lf 1351717) (lf 53331750412305) (lf 8523833403) (lf 1351717)) (node (lf 11611185293) (lf 123159866671304) (lf 3211591) (lf 11611185293)) (node (lf 9076653869361651826838) (lf 1062977070778040516) (lf 1835104) (lf 9076653869361651826838))) (node (node (lf 1204243) (lf 43985364631560) (lf 9445818464107209818288) (lf 1204243)) (node (lf 1026915284316102788) (lf 123709085556881) (lf 572024230805094462) (lf 1026915284316102788)) (node (lf 16040452263) (lf 1826911) (lf 3277149) (lf 16040452263)) (node (lf 12685107357) (lf 9076843046387410583718) (lf 131955757547606) (lf 12685107357)))) (node (node (node (lf 13221568645) (lf 55530236715013) (lf 1639371844329504812) (lf 13221568645)) (node (lf 5838659603) (lf 7315529805) (lf 2056371) (lf 5838659603)) (node (lf 1384489) (lf 1744981) (lf 3227907) (lf 1384489)) (node (lf 12550840499) (lf 140202833862863) (lf 100066027552796) (lf 12550840499))) (node (node (lf 1140924423) (lf 1026937276964839556) (lf 13503521126143398363182) (lf 1140924423)) (node (lf 120407060603027) (lf 6375989263) (lf 8523800631) (lf 120407060603027)) (node (lf 1433773) (lf 118211661586583) (lf 3244331) (lf 1433773)) (node (lf 279253416822489110) (lf 6913040483) (lf 139650057355316) (lf 279253416822489110))) (node (node (lf 900812293645844612) (lf 127008023109831) (lf 62129856716849) (lf 900812293645844612)) (node (lf 55528894308389) (lf 53331750395921) (lf 17114816731) (lf 55528894308389)) (node (lf 1433647) (lf 6376087635) (lf 3195211) (lf 1433647)) (node (lf 12416630952) (lf 1892455) (lf 2080894) (lf 12416630952))) (node (node (lf 14161207443) (lf 8560262142083443769540) (lf 1007735) (lf 14161207443)) (node (lf 56628003282983) (lf 132506252353681) (lf 140204578824415) (lf 56628003282983)) (node (lf 1450033) (lf 53332690001999) (lf 3309933) (lf 1450033)) (node (lf 851282596235411612) (lf 128108608659657) (lf 139653278580836) (lf 851282596235411612))))) (node (node (node (node (lf 1106053) (lf 4228309039) (lf 132506789388457) (lf 1106053)) (node (lf 696339) (lf 8560262142083443753096) (lf 1007667) (lf 696339)) (node (lf 10847144907794660253702) (lf 5704933395) (lf 9445881521099197104318) (lf 10847144907794660253702)) (node (lf 132503030849705) (lf 8523620447) (lf 3285391) (lf 132503030849705))) (node (node (lf 4764803079) (lf 117111747322053) (lf 16175177901) (lf 4764803079)) (node (lf 5838659591) (lf 15906480325) (lf 958565) (lf 5838659591)) (node (lf 22542538801160) (lf 14497259730) (lf 3350935) (lf 22542538801160)) (node (lf 1482805) (lf 53332690051153) (lf 1376296) (lf 1482805))) (node (node (lf 2751602697) (lf 56629748359175) (lf 140203907735759) (lf 2751602697)) (node (lf 6241361933) (lf 16040845519) (lf 17114783959) (lf 6241361933)) (node (lf 4094042157) (lf 9076798002144061472918) (lf 3227955) (lf 4094042157)) (node (lf 105015777091751) (lf 522476937181675588) (lf 123157516910646) (lf 105015777091751))) (node (node (lf 113809185431687) (lf 1035945575462789254) (lf 62129655382064) (lf 113809185431687)) (node (lf 125905692598437) (lf 101553901283135817486237712) (lf 140754267504828) (lf 125905692598437)) (node (lf 7449468967) (lf 53332555817045) (lf 3178833) (lf 7449468967)) (node (lf 16845873339) (lf 531481387455791142) (lf 117661971955796) (lf 16845873339)))) (node (node (node (lf 1089541) (lf 140200551866551) (lf 1049465172316979368) (lf 1089541)) (node (lf 434181) (lf 1695949) (lf 4501537042519412064306) (lf 434181)) (node (lf 100616656707719) (lf 14430150867) (lf 17249067233) (lf 100616656707719)) (node (lf 1466419) (lf 69825364418639) (lf 3219847) (lf 1466419))) (node (node (lf 10134560903) (lf 117111478853765) (lf 1080994217999302828) (lf 10134560903)) (node (lf 47832446984199) (lf 5436465223) (lf 7852564533) (lf 47832446984199)) (node (lf 128105521160357) (lf 1761367) (lf 3178789) (lf 128105521160357)) (node (lf 846777897163571364) (lf 141302345490649) (lf 139649252048936) (lf 846777897163571364))) (node (node (lf 92918464454791) (lf 12027736546106405347334) (lf 140203773452463) (lf 92918464454791)) (node (lf 51681207435278) (lf 53331750412361) (lf 16577650871) (lf 51681207435278)) (node (lf 12685025453) (lf 123709622509769) (lf 3227973) (lf 12685025453)) (node (lf 9076653869361651925158) (lf 130307766132933) (lf 1638472) (lf 9076653869361651925158))) (node (node (lf 7674638247921714299016) (lf 44535120453641) (lf 9445818464107210014928) (lf 7674638247921714299016)) (node (lf 125906229502117) (lf 123709085556937) (lf 2089087) (lf 125906229502117)) (node (lf 16040468655) (lf 53332555702301) (lf 3162451) (lf 16040468655)) (node (lf 9224227824150620029082) (lf 9076870068535266394310) (lf 139652204838996) (lf 9224227824150620029082)))) (node (node (node (lf 565253) (lf 1613893) (lf 62129722662989) (lf 565253)) (node (lf 1237015) (lf 1679437) (lf 2023603) (lf 1237015)) (node (lf 127005338427527) (lf 14430134419) (lf 3162371) (lf 127005338427527)) (node (lf 3691405331) (lf 140202833862875) (lf 1179664) (lf 3691405331))) (node (node (lf 11208417415) (lf 125907840311429) (lf 69826572574767) (lf 11208417415)) (node (lf 117657878806662) (lf 7449731143) (lf 974903) (lf 117657878806662)) (node (lf 8560118009301034123400) (lf 531472590289027094) (lf 3326247) (lf 8560118009301034123400)) (node (lf 103366442524836) (lf 1153045214564843680) (lf 125356405981236) (lf 103366442524836))) (node (node (lf 110510650499205) (lf 113812943986823) (lf 1144046262788145326) (lf 110510650499205)) (node (lf 29140078370853) (lf 53331750395977) (lf 2089211) (lf 29140078370853)) (node (lf 15906218149) (lf 1794139) (lf 3227975) (lf 15906218149)) (node (lf 9076653868811560468630) (lf 1062977070778040484) (lf 1867876) (lf 9076653868811560468630))) (node (node (lf 188435) (lf 43985364615176) (lf 9445818464106941382832) (lf 188435)) (node (lf 1026919682631049348) (lf 132506252353737) (lf 572024230804963390) (lf 1026919682631049348)) (node (lf 12819226767) (lf 53332690034775) (lf 3318163) (lf 12819226767)) (node (lf 12685058221) (lf 9076870068535266164902) (lf 139652339056726) (lf 12685058221)))) (node (node (node (lf 11074117765) (lf 55531042086981) (lf 16175177957) (lf 11074117765)) (node (lf 188423) (lf 6241755205) (lf 1859795) (lf 188423)) (node (lf 26940786663461) (lf 6241820755) (lf 3252619) (lf 26940786663461)) (node (lf 12148170899) (lf 140202699612375) (lf 1277980) (lf 12148170899))) (node (node (lf 2751537159) (lf 1630279) (lf 13503584177088541343790) (lf 2751537159)) (node (lf 102265051635858) (lf 7449731087) (lf 7986798679) (lf 102265051635858)) (node (lf 1532077) (lf 9076798002144061571270) (lf 3309867) (lf 1532077)) (node (lf 531458844581576742) (lf 15504023779) (lf 1490998) (lf 531458844581576742))) (node (node (lf 9887797121271134789636) (lf 127007486173319) (lf 62129722499121) (lf 9887797121271134789636)) (node (lf 55528088969221) (lf 62128917192777) (lf 17114816699) (lf 55528088969221)) (node (lf 3288719399) (lf 14967070931) (lf 3244363) (lf 3288719399)) (node (lf 12416614568) (lf 61029808365639) (lf 116561655005256) (lf 12416614568))) (node (node (lf 14161240211) (lf 7969930299079227113608) (lf 974931) (lf 14161240211)) (node (lf 30239321546759) (lf 8855378520966094717072) (lf 140203773386943) (lf 30239321546759)) (node (lf 62125695688745) (lf 69825498701911) (lf 3342701) (lf 62125695688745)) (node (lf 1564735) (lf 128108608659625) (lf 139653412798566) (lf 1564735))))) (node (node (node (node (lf 1204357) (lf 69823216672815) (lf 128108474212521) (lf 1204357)) (node (lf 237573) (lf 647245) (lf 811091) (lf 237573)) (node (lf 10847144912193109417990) (lf 6107619411) (lf 9445881518900173848766) (lf 10847144912193109417990)) (node (lf 132503030849681) (lf 69825364451415) (lf 3342703) (lf 132503030849681))) (node (node (lf 2617434119) (lf 125907840344261) (lf 15906676941) (lf 2617434119)) (node (lf 5838921751) (lf 15906480269) (lf 958549) (lf 5838921751)) (node (lf 26391030841352) (lf 118761551708356) (lf 3211529) (lf 26391030841352)) (node (lf 3557187621) (lf 6510329948) (lf 123156577386536) (lf 3557187621))) (node (node (lf 4899086345) (lf 56630687948871) (lf 140203907735727) (lf 4899086345)) (node (lf 103914654638235) (lf 16040714383) (lf 17114783927) (lf 103914654638235)) (node (lf 7315267629) (lf 9076798001593970114710) (lf 3350935) (lf 7315267629)) (node (lf 101717107859607) (lf 522476937181675556) (lf 126456051843126) (lf 101717107859607))) (node (node (lf 113261375774854) (lf 1646665) (lf 141303419363565) (lf 113261375774854)) (node (lf 99517145063557) (lf 123709085573321) (lf 17181917372) (lf 99517145063557)) (node (lf 7449600047) (lf 53332555816989) (lf 3211601) (lf 7449600047)) (node (lf 16845889723) (lf 531485236082032678) (lf 123159530176596) (lf 16845889723)))) (node (node (node (lf 73733) (lf 140200551833775) (lf 1080992019110232232) (lf 73733)) (node (lf 696325) (lf 1794253) (lf 2056439) (lf 696325)) (node (lf 127005875314855) (lf 14698586323) (lf 141304358904033) (lf 127005875314855)) (node (lf 3691421747) (lf 8523604055) (lf 92368640737296) (lf 3691421747))) (node (node (lf 11208302727) (lf 125907571875973) (lf 1957999) (lf 11208302727)) (node (lf 118209782145171) (lf 6376005711) (lf 1040503) (lf 118209782145171)) (node (lf 6789194545579406164104) (lf 531476438915366982) (lf 3309861) (lf 6789194545579406164104)) (node (lf 103366442524850) (lf 1153045214564909264) (lf 1474612) (lf 103366442524850))) (node (node (lf 110510650499207) (lf 12027736550504854511622) (lf 131407143362735) (lf 110510650499207)) (node (lf 123705863938193) (lf 62127843434569) (lf 2056315) (lf 123705863938193)) (node (lf 15906250925) (lf 123709622493385) (lf 3293509) (lf 15906250925)) (node (lf 9076653869361651925142) (lf 130307766132901) (lf 1736788) (lf 9076653869361651925142))) (node (node (lf 7674638256168252850312) (lf 43985364631620) (lf 9445818464107210014896) (lf 7674638256168252850312)) (node (lf 125906229436549) (lf 114912724066449) (lf 69826438225983) (lf 125906229436549)) (node (lf 12819226791) (lf 12839366271999406604316) (lf 3277139) (lf 12819226791)) (node (lf 1548349) (lf 9076870068535266394278) (lf 125358687682646) (lf 1548349)))) (node (node (node (lf 4630814725) (lf 55530505183301) (lf 62129722662957) (lf 4630814725)) (node (lf 188435) (lf 5436448837) (lf 2056419) (lf 188435)) (node (lf 127005875298439) (lf 14698569875) (lf 3187075) (lf 127005875298439)) (node (lf 11289668611578937106450) (lf 123710025162959) (lf 123154966773776) (lf 11289668611578937106450))) (node (node (lf 13355901063) (lf 125908377182341) (lf 69826438291535) (lf 13355901063)) (node (lf 188425) (lf 5302181903) (lf 8523800679) (lf 188425)) (node (lf 483373) (lf 531476438915268630) (lf 3162411) (lf 483373)) (node (lf 1499191) (lf 1153045214162190496) (lf 126455917625396) (lf 1499191))) (node (node (lf 110512261111941) (lf 127008023060679) (lf 1974385) (lf 110512261111941)) (node (lf 55528357437477) (lf 62127843418185) (lf 2056411) (lf 55528357437477)) (node (lf 15906349229) (lf 6376104027) (lf 3342663) (lf 15906349229)) (node (lf 101717107974313) (lf 1044961022799544484) (lf 1884262) (lf 101717107974313))) (node (node (lf 679955) (lf 119311039013063) (lf 9445818463007429755056) (lf 679955)) (node (lf 1368103) (lf 123709085524113) (lf 572024230268092478) (lf 1368103)) (node (lf 16040583343) (lf 69825498701915) (lf 3178861) (lf 16040583343)) (node (lf 12685058205) (lf 9076870067985174806694) (lf 126458870415456) (lf 12685058205)))) (node (node (node (lf 13221798021) (lf 55531042021381) (lf 132507057823949) (lf 13221798021)) (node (lf 450583) (lf 7315497029) (lf 1859763) (lf 450583)) (node (lf 26940786663433) (lf 6241820741) (lf 3260675) (lf 26940786663433)) (node (lf 12550856883) (lf 140202699579599) (lf 117658213859356) (lf 12550856883))) (node (node (lf 4899020807) (lf 47834058006599) (lf 140203907735783) (lf 4899020807)) (node (lf 119859250954395) (lf 4058707078566841466894) (lf 7986798647) (lf 119859250954395)) (node (lf 1532079) (lf 8191327264458147414166) (lf 3326251) (lf 1532079)) (node (lf 531458844581576726) (lf 15436906723) (lf 109963377180726) (lf 531458844581576726))) (node (node (lf 86321394720901) (lf 127008023044231) (lf 62129789829200) (lf 86321394720901)) (node (lf 10773132750418941878276) (lf 53331750363153) (lf 16846119099) (lf 10773132750418941878276)) (node (lf 4228259887) (lf 14698569883) (lf 3260747) (lf 4228259887)) (node (lf 4228341811) (lf 61029808136231) (lf 123158724870216) (lf 4228341811))) (node (node (lf 945853788618670227) (lf 8560226109437932765320) (lf 974899) (lf 945853788618670227)) (node (lf 56628540153895) (lf 1728595) (lf 9445881521099734106334) (lf 56628540153895)) (node (lf 62125695672361) (lf 6510338135) (lf 3162479) (lf 62125695672361)) (node (lf 4228341815) (lf 132506789404841) (lf 139654083887216) (lf 4228341815))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74a300c241065d 0xa4a0e5c1cb092a 0x8cc1a881d3873a 0x180e1948325045a) (w 0x180c186830f0741 0x75419c83a08c07 0x73a19cc4a106ba 0x120c27a435d8332)) (q (w 0x11f419843a188fa 0xcde1bf8331866e 0x11f6262839f0679 0x6f2302c2410661) (w 0x38409c820701f2 0x145c28e852d0a76 0x12ec00185150a36 0x125424f83ee81c3))) (q (q (w 0x3a4071842c840f 0x14b625082a50366 0xa4c031806500d9 0x124c24c84fe80c7) (w 0x181e187832480cb 0x13d4304c485037d 0x11fc24583328c17 0x138c24c83248c1b)) (q (w 0x2ac0c781be8c1f 0x184e26a84e28c23 0x185626080ab0669 0xcfe19f84930689) (w 0xcda1a2c39704a2 0xeec1f043378142 0x175420e86128c2f 0x139a30cc5db0bb2)))) (q (q (q (w 0x7d4273461b89aa 0xfca30ec50d09aa 0x16f412b84c9021e 0x17442d285cd0bae) (w 0x188612b83f28c3f 0x173430f84010bad 0x95c1a1461f8b4a 0x189624184f08c47)) (q (w 0x8941914627865e 0x139626a84e48c53 0x13a2315c50d0c35 0x1074275462d8826) (w 0x18c625784f48c5f 0xa2c29e85750ac1 0xaf431346338272 0x149429f42b7856e))) (q (q (w 0xc3419242bd8272 0x18d626381ce8a7f 0x139a31bc4890791 0x10940a0463983ee) (w 0x18f6106820f0c77 0xa0a31fc4d90281 0xea2140c2810546 0x52c0a042a386e6)) (q (w 0x190621184ea8297 0xfd2321c4d50c71 0x502322c10f0996 0xeec1e44647841a) (w 0x192e20984ea8c93 0x742326c4d109e9 0xd8a327c4930942 0x14f409c465189ae))))) (q (q (q (q (w 0x194e21884f88a7b 0x2ee18b80bb06c5 0x19561dd843107c1 0x74232bc3a10665) (w 0x8ac1eb4659899a 0x197626a84fe8cb7 0x50232fc5890a35 0x1572330c1f103ea)) (q (w 0x197e14580030cbe 0x198e25c837d065d 0x128a332c42707a5 0x5020d1c1a309b2) (w 0xea2333c1f303f2 0x14942914669870a 0x1fe0ce807e8a47 0x67619084870789))) (q (q (w 0x128a292c19f0945 0x8642e6466b89ae 0xb741d5466d8baa 0x184626086108cdf) (w 0x2e226ec4dd0281 0x25405c46718142 0x19d610c83208ce7 0x146e28e851b0005)) (q (w 0x9c228ec0450171 0x6640d646778092 0x19e60858140835b 0x19ee02482dd04e5) (w 0x4e233ec2dd04dd 0x1574145453b8a76 0x19fe0a881ae8abb 0x1a0602480470b1d)))) (q (q (q (w 0x70a341c42907a9 0xa342c4bb013e 0x1a1228ac5170a2a 0xdac1d345178412) (w 0x1a1e04a83308d0b 0x1402344c0a30171 0x11fc0dd468b89aa 0x122c0e041bb8386)) (q (w 0x8dc1eb41c3866a 0x12406d812488ff 0x1a3e08785a48d1b 0x7a425146918b7a) (w 0x25419a41e983d6 0x1a4e10a832a83d7 0xf1a193c30d064d 0x5c403346958912))) (q (q (w 0x1a5e024812682e3 0x1a66120838f0661 0x1a6e19a848707c1 0x13c234ec08b0b35) (w 0x1405a469f8862 0xe4c19e40b5800e 0xc541a146a18626 0xf8a351c4cd015e)) (q (w 0x16342a546a58776 0x1a9e16184548a97 0xfba354c48707c9 0x10c435246ab877a) (w 0x1abe11e83f68d5b 0x732358c2e104e9 0x9041f246b38226 0x10bc27846b58776)))))) (q (q (q (q (q (w 0x1ae610a83c88d6f 0x1aa612086a9065d 0x5bc0e480350231 0x4662578652806b) (w 0x52a0e4c2410669 0xc41f9414b82d2 0x1aee10a82748ca7 0xcfa291c5230005)) (q (w 0x13241f946bd8732 0x84a35fc3bd07f2 0x83c323421383c2 0xd740b781d08c8f) (w 0x132c359416f8332 0xcbe11e832e8d67 0x5be1ae816f0425 0x6c2109c2590505))) (q (q (w 0x7f40e5435d8cfe 0x10c423041cb81ee 0x1b0626784e88cff 0x5be0cc816f035d) (w 0xf4a35ac4bd0d69 0x1762361c41f044e 0xf62362c5950302 0x123c28346c7892e)) (q (w 0x54c07945058a0a 0xcc0b8401d803a 0x54e1a683448067 0xce20b8c0a10d31) (w 0xe3415b43398926 0xd1625d84f4856f 0xa0e4c4bd0391 0x146400145078a42)))) (q (q (q (w 0xe28f80028a33 0x4e228fc5370271 0x15140cb41398a72 0x14862ac828a832f) (w 0xa2a29bc55b0515 0x158414545398abe 0xa2e2b1828a8a8b 0xc2a2acc56f0615)) (q (w 0x162c2bf430b8ada 0x147e2c5851e8ab7 0xc2a290c58b0a41 0x16342bc430b8b16) (w 0x14662c685188abf 0x14da09cc58d0271 0x16242a645378b1a 0x15562c485548a9b))) (q (q (w 0xa0cbc589032d 0x161429c40038b0a 0x153e2ba854e8a73 0x141a2b0c5750ad5) (w 0x15d42a245078aea 0x14d62a385348a8b 0x1ab2294c5470a51 0x12e415b4547896e)) (q (w 0x18e0028062856f 0x19603284450525 0x6a22b1c0db0795 0xa4a2b5c0db0c6e) (w 0xc3c21180650736 0x2a032c3250c1e 0xc941958311045a 0x15ae256856a8adb))))) (q (q (q (q (w 0x43c2b7c4cb07e5 0x15e60ab84e68aeb 0xa9424c857f885a 0x161630783250656) (w 0x18d22c4c2090c21 0xa7c319458b8c8e 0x16361e383c9028e 0x183e2d882410b6d)) (q (w 0x197428181770421 0x90c28d463589aa 0x90e19983310612 0x16de2dc84310b6d) (w 0x16e60cc80e70361 0xeba2bfc57f09c5 0x1a661cd863785d6 0x16d625284a90b69))) (q (q (w 0x6060c080450251 0x1ab606d84ad0351 0x197a364c2150651 0x9d2182c3050606) (w 0xb641d546cb85ba 0x1b3e0aa842c8d9b 0x13ac273814f0c7d 0x1b4626a85028c7f)) (q (w 0xe9a369c0990a35 0x27c0df46d5870a 0x19361bb864c8daf 0x1b6616882d90515) (w 0xd0a36dc41508bd 0x134c15e46dd8932 0x193422d86d909e6 0x1b8607f86a48dbf)))) (q (q (q (w 0xe9a316c62d08c9 0x6e409346e386f2 0x26432f46e58172 0x182e04f860a8dcf) (w 0x13bc1d446e98412 0x28c29146eb88c6 0x1bb605c808f010a 0x1bbe020803d0a45)) (q (w 0xa2a376c0850dda 0xeac1d483690702 0x1bce37686f18db2 0x148c0c98099037d) (w 0x35c07e80f9057a 0x1bd6094812701ba 0x1bde04c8195037d 0x1bbe37b86ef0de9))) (q (q (w 0x23c042809d0a45 0x21429146f58172 0x1be637a8041007a 0x1b64371c3650dc5) (w 0x1bf61bb83a68df7 0x131436846ff86ca 0x192e32584648e03 0x192c37cc6f90df5)) (q (w 0x1c0e24581be8c97 0x18b2382c4b107c1 0x1c1e2e784d50df2 0xe8c38385130c95) (w 0x139a325c5cf08ae 0x1bfc378470789b2 0x1b361b486cc8de3 0xc92295c0030a55))))))) (q (q (q (q (q (q (w 0xd9c37e47098696 0x20429186d90dfb 0x2e2385c03d0082 0x8541e5470d813e) (w 0xaf420b80d70646 0x1bf436c820b0406 0xf1c06e82208e1f 0x1b92388c4a5078a)) (q (w 0x1bbc2ea46e58e16 0x1b9637e86d90dca 0x1734252834b0e1d 0x1c2e16e830d0baa) (w 0x6cc387c01f0471 0xca424d834b054a 0xc3427384eb064a 0x192c22b83a30a26))) (q (q (w 0x2c4301800a8e27 0xcf41a1847d0d46 0x66425183bf04ae 0xe8c2e685bd0696) (w 0x1c3a1a1c4c5061a 0x6d41a58603854a 0x76c27483250652 0xd0c26a830d036e)) (q (w 0x135431682dd0236 0xeec07f83e48c5b 0xcf411e82570bae 0x12d42ea85cd0696) (w 0x18b4389470f861a 0x1bbc145462d8c96 0x1bac15082b906ae 0xeac1d4846508c6)))) (q (q (q (w 0x18b631685d08c97 0x192a23ec25108f9 0x18a40e9464b8dca 0x99c1a5870f08fa) (w 0x11920e9c4c5061a 0xb7413a81290786 0x192c2ed447d8092 0x11f42e684b503a6)) (q (w 0x133c2bf41d38baa 0x115c385838509ea 0x11f42e6834b0c52 0x12bc2e8830d0baa) (w 0xe8c27685130cd2 0x167404585cf08ae 0xd0a325c62d03ee 0x74c32585db09aa))) (q (q (w 0x167404585cf08fa 0x18b40fb85d50ba2 0xd0e24281bc83a7 0x11f6024821904e9) (w 0x13d2316c0fd0381 0x27405c464b8406 0x80c36f46e5807a 0x12bc37882bd0cd2)) (q (w 0x6ca36fc17f02fa 0x10bc284864702aa 0xdcc274841308be 0x176c26a81990752) (w 0x16f426686f90dbe 0x1bae37f86f28dbf 0xa2c20982b908bd 0xea41b4836509d2))))) (q (q (q (q (w 0x135437686fb0756 0x74c36f86eb0bb6 0x22c2cf41d38b9e 0x74e0e985d08b3f) (w 0x7dc36fc08b0b39 0x1b4a0e9c5cf03a6 0x12405c46d38146 0xb7436482748dd7)) (q (w 0xd2c29f46ed8092 0x1732378c5cd0ddf 0x174418686ed0e12 0xe0c1d441d383a6) (w 0x57c0b184f28ddb 0x57c0b184f88de7 0x49401385148df3 0x23c04283c30172))) (q (q (w 0xc0c1728321008a 0x15dc2bd85210ac2 0xe9c14d82af0836 0x12940a383c38756) (w 0x1b8c290456184ce 0x197a2b2c2e50aca 0x214371857b813a 0x8742b280450172)) (q (w 0x159a10fc2af043e 0x6640ed45658a6e 0x49232fc1b50366 0x1bee01e80b9004e) (w 0x15840ce8267043d 0x74c25283ab074e 0x15862b282e4843f 0x60c20d855f0a85)))) (q (q (q (w 0x1c260a3829b0acb 0x1c2e29085770835 0x19d2387c1470536 0x51c38783c30606) (w 0xf0e1d583a7055e 0x12941e1866d0339 0x49210fc1d3043e 0x51c38543c38082)) (q (w 0x5741a186f28e1f 0x10ec278434382be 0x1634389c4810776 0x16040c181370286) (w 0x150238ac5370a86 0xf2a28fc1830a3e 0x4740de4717802a 0x6f61e283cb0912))) (q (q (w 0x1c6626482570679 0x158220dc1470835 0xde613382af06f2 0x5411085230aa1) (w 0xc341a583408e37 0x1c7e285865c8e3b 0x171c2e584c9087e 0x1c742e747218b92)) (q (w 0x1c8405c84cd012a 0xf141e583bb0242 0x12941bc82970536 0x47c0e0437986e6) (w 0x37438b411f8172 0x26405185190e2f 0x106c3888489023e 0xb942b3854b0abe)))))) (q (q (q (q (q (w 0x47a2afc4b5094a 0xa6c1e28489013e 0xde425a855f052e 0xde613382af094a) (w 0x176c04a84c50e39 0xde402280b90b9e 0xeac10f81d3070a 0x1c321bcc3a706e6)) (q (w 0xb7c2e645678092 0x128c21f83be8e3b 0x1314285865d0332 0x16f42ed830d09aa) (w 0x14ea390c5cf0bb2 0x19820cbc1df032e 0x74c39041df82e6 0x6f2391c38506e6))) (q (q (w 0xa5c14d850303fa 0x157c28584d5098a 0x12d425285e10bc6 0x10fc37085d6837b) (w 0x142c262865d085e 0x6f22afc5d90bb6 0x1c741c287230ace 0xdcc10f81d306f2)) (q (w 0x6f61d583a7055e 0x87e0af815d0375 0xde621d83bb0919 0xf92049c52b0125) (w 0xeec1e3452b8052 0xf82391c4a50dc3 0x148a392c2b30572 0x48406e80b900ea)))) (q (q (q (w 0x14ae013852a8e4f 0x4842448709078d 0x1ca605c811f043e 0x106a395c2970441) (w 0xeec1e2472d8536 0x41c02481248e5f 0x145439383c28e63 0x6ca1e1c5770afa)) (q (w 0x1cce0cc85778cc2 0x1a2a39ac2cd0ab9 0x17642ed8447041e 0x18f427247338e66) (w 0x7440d585d90bb6 0x1c2a39bc19903aa 0x16341e381370542 0xa7415083ca826f))) (q (q (w 0x21404083708b1b 0x157429c851b0ae6 0xd6403b830a8e17 0x51c2b24077863a) (w 0x65c15883788617 0x156c03b84f509e2 0x2e42a084d300ea 0x50c09081830a3e)) (q (w 0x1caa03bc6f9034a 0xd942a585350e62 0x10ec38a85810b0e 0x120400a84f10562) (w 0x1bec39183c70796 0x1be4252870900ee 0x1de1d48299095e 0x1b7c0cbc6ef0b9d))))) (q (q (q (q (w 0x46c38e865f03ee 0x13d42408136863b 0x3dc0ea81fd0c9a 0x25418e80d3024a) (w 0x1dc02282d30172 0x6641c286f90752 0x6f425285bd099a 0x146203bc1d3095e)) (q (w 0x2e42a180a30132 0x50c09080dd0306 0x54373811e826f 0x1c3c1e383cb0912) (w 0x1720c1c6fb0b1a 0xac421d405d818a 0x5428d84f10b06 0xf2c37d80990902))) (q (q (w 0x4dc3948723078e 0x12bc1a184a50e12 0x1c4418f83c4818b 0x1cb43898137894a) (w 0x1c9c1e185510b0e 0xc7614c84af023a 0x4940c181b90c99 0x2e40518099063a)) (q (w 0x31402282df05a6 0x1dc1a183850752 0x12bc0de84a503a6 0x6cc24d84e680ef) (w 0x28e150870e8133 0xaec294805d00d1 0x106c387830b0afa 0x176202ec3570542)))) (q (q (q (w 0x60e2ed80c58a16 0xda41b6809d0125 0xe0c2bd41b980ea 0x37405c80750372) (w 0x6e61ab81a50242 0xd5c05187170af5 0x4403440a380ea 0x1c6a008c05d0616)) (q (w 0x51c008405d863e 0xaec139805d0796 0x2e403a80a30566 0xd5c38540118b1a) (w 0x44034c0410706 0x6e42c686fb074a 0x1a40924011894a 0x1bec2c6801102ba))) (q (q (w 0x173a008c4a50372 0x133439940698de2 0x332051c1830b7a 0xf12066c15f02c2) (w 0x1c34051415f8542 0x1a2090c0d30242 0xda4034416186ca 0xf40b0870b0373)) (q (w 0xace05c80490082 0x2042a6857106e1 0x88618f805d0442 0x884066830b0795) (w 0xf402282870512 0x2e415980490082 0x6e414540cd894a 0x124020852302c2)))))))) (q (q (q (q (q (q (q (w 0x5863728097024a 0x16542e682f900d9 0xe402480450bb2 0x5841558033024a) (w 0x28c39b80f702f6 0x60c2de8095099a 0x46c06680a3003a 0xf22008c0110242)) (q (w 0x12240ca804900ba 0x163437d811f0172 0x48400884b5013e 0x74c0de8077094a) (w 0x7612b83ec8023 0x17625883bb0a55 0x9ca03bc30d0651 0xac427840a38092))) (q (q (w 0x2a066c3810752 0xf4344411f803e 0x4600885d48243 0x1da009c0130249) (w 0x1040944161842a 0x12c435241b981ba 0x8860698128837b 0x16740fb82878cbe)) (q (w 0x1a402482898236 0x1dc16686ba8567 0x49c05c80270e16 0x173c03480490372) (w 0x44159836706da 0x60c32185da80d3 0xf8410581068373 0xac4156848109f2)))) (q (q (q (w 0x14642ae8531019a 0x19a41d280850a36 0x46c32f80d30246 0x16740fb836506d2) (w 0x6e401e804106d6 0xa1c0e9836b0b3a 0x16740fb81b9095e 0xdac00881d30236)) (q (w 0x104c09b404180d2 0x12041d484e9059a 0x15240668381099e 0x14540fb81b90aba) (w 0x12d4090859d0a36 0xd94020808f010a 0x74c034836906d6 0x1a60fe84f48083))) (q (q (w 0xb94042851b0ad1 0x672022c03d008a 0x167209bc2970536 0x114144419d83ee) (w 0xabc09b808b011e 0x12940e983ab074e 0xc840138304808b 0x4dc16680b9024e)) (q (w 0x86404784a504ea 0x12d42af41378092 0xdcc0e983850e42 0x13ca0dcc041074e) (w 0x27c0e041d389a6 0xa26222865c850f 0x1392022c1370089 0x11209bc1f5084a))))) (q (q (q (q (w 0x460dc80410022 0x752020c50b0c35 0x1752022c09501ee 0xd41a340118022) (w 0x44c1f740358a12 0x442e841b98886 0x4de28581368023 0xd1a14dc6470a05)) (q (w 0xc0c19042b3861a 0x13e423d84f68577 0xd2c186871885a7 0xbe622183f485cb) (w 0x1b94042808f0a35 0xe041bb85448607 0x32e06580b8860b 0xd1a185c2df0751))) (q (q (w 0xa1218ec095047a 0x6c13d42858452 0x5dc229427b8506 0x9f218fc7010cba) (w 0xd0e02a822905de 0x1bb21b5c4230c25 0xfc1274377859a 0xea21bcc27504de)) (q (w 0xac12543838e4a 0x1b4c08181c08497 0xe9629e853b0a0e 0xe0c15882ad07c1) (w 0x134029800a8563 0x14e08481cc809b 0xe9206fc14901bd 0x1e40604149897e)))) (q (q (q (w 0xe0e1bf83a68183 0x1a2a1d2c22b01e5 0x144427143c3898e 0x106e20e84e28797) (w 0x194a27bc21904e1 0x104c1e2402f805e 0x145616e83a889f3 0xe92171c2e30755)) (q (w 0x12cc19943a5845a 0x14a621484e88a3f 0x1452295c4d309e9 0x3b41ea4541870a) (w 0x12ac33a44218842 0x152e1de83d48a87 0xcaa2adc2ff0665 0x29429143a5874a))) (q (q (w 0xa2c121855f8136 0xadc15f45658aba 0x1a7a11fc433047e 0x8ac19142b7896e) (w 0xe922b4c34f057f 0xd2429f43a5869e 0x15c602386b08a7f 0x15ee17a834d075d)) (q (w 0x14442bec2fb0769 0x94e12983ec8b1b 0x13fa321c4c30896 0xec2326c4c3087e) (w 0x721d8c39705ce 0x55407846538992 0x188e26486228cbf 0x1b5a1e8c3d10651)))))) (q (q (q (q (q (w 0x12ec1048675831e 0x1a9620e83d48d3f 0x1822358c0470171 0x12642734609896a) (w 0x1b4e1de83d68d77 0xd8a328c3930ca1 0x18ba372c39509b6 0x112423746e783ee)) (q (w 0xd0618983408de3 0x197e1eb865f07a5 0x138a37cc4cd03a9 0x1bee26a841d0a16) (w 0x184a0d3c1a70919 0x43c0e847018a1a 0x1c360cc81b08e13 0x1c32144c39b0511))) (q (q (w 0x9f2387c1d701d2 0x18340e0471180aa 0x1c560b684548e27 0x199c221818508dd) (w 0x132c0e6471789d6 0x1c8626183ec8e33 0x16ba292c4cb0a49 0x7c07847238c72)) (q (w 0x1c9e1de85748e4b 0x1942394c31100fd 0xbb414946518626 0x191c1e1472d85ce) (w 0x130430681be8787 0x55c0f081408c1b 0xcca398c4e709c6 0xc0425987338142)))) (q (q (q (w 0x10ae21583d88603 0x19c2393c3fd0e4d 0x1b0427847378092 0x16e60eb85b88d83) (w 0x1aaa39cc3730665 0x189419946ab8226 0x1cee07686828c4b 0xe1410486090689)) (q (w 0xd2c15f4345813e 0x130c34542bf861a 0xef400e434b887e 0x1cf60028238803b) (w 0x98217cc10b05f1 0xca239fc3ef0586 0x1cfc2ba47418456 0xa9c0ac842c8e7f))) (q (q (w 0xa9e24c832882b3 0xeda3a1c29906e1 0x198a1dbc2f5069e 0x33606682ad0906) (w 0x11da355c4cb0d55 0xd2a23bc42305e2 0x143c34c434b8a16 0xec61a683b08d33)) (q (w 0x15b217cc3ff05f1 0x12b42b1456d869e 0x158e0c18618895b 0xc7a032c50f00c9) (w 0x12f434d431f898a 0xd626280348c33 0x1c4a11fc38d047d 0x12e4312438d8982))))) (q (q (q (q (w 0x1a6e1ff87168c4b 0xfc61f8849107e9 0x8fa1fac4b70ca9 0x12641e8423f859e) (w 0x7dc27384eb0132 0x11d422482928923 0x8e4096812b04f2 0x7c15280f3085a)) (q (w 0xc9419481af0282 0x126c26c84d702aa 0x18e404c84eb0932 0xf4092409983ee) (w 0x143432e40f38202 0x4b6287857c8257 0x13aa287c4d70c71 0x26c19a457d854a))) (q (q (w 0x26e25e82410612 0xeec32ac24107c1 0x135426384a28e27 0x10940fa84ea8e2f) (w 0xbd41a783ae8e8b 0x85c20a83c48e8f 0xd1a23cc48708f2 0xe323a4c4c50626)) (q (w 0x8e4194438d814e 0xe141bf85f48473 0x12bc25a85ca8e97 0xe3c10486568e9b) (w 0x59423146578156 0xd6c2ac416582ba 0xb4018833e8ab3 0xa7c20b8632805b)))) (q (q (q (w 0x1a8214fc3c9078e 0x1c42350c4c904ae 0xe1c278422d845a 0xe3c312438789a2) (w 0xe2419947118142 0x182427943898142 0x148c2ab824c8e9f 0x1d4e24e83288ea3)) (q (w 0x1d561d48299074d 0x41628385330209 0x1d0c299c5390ae5 0x761fd801c8e87) (w 0x10ee21d851b0b05 0xef408783fd07dd 0x4d400c81308eaf 0x4d624d84e28033))) (q (q (w 0x1d6625784b10bf9 0x117a3adc67907e1 0x1d7621984f1055e 0x4ee09d813f03f5) (w 0x6b23afc09d0a35 0x97c1f9476183ae 0x15723b1c4c90222 0x1c221bac37b06ea)) (q (w 0xe3c399437b8996 0x1d9626587568e13 0x9323b3c03104c1 0x1ad23b4c55d0aaa) (w 0x10c438846b581fe 0x1db607f838c8ed7 0x140232bc4b30cad 0x8f4343476f8986))))))) (q (q (q (q (q (q (w 0x132c1fb868783aa 0x1dce05381c28ee3 0x1c961ea872507a5 0x1852054c0a90665) (w 0xca230ac0a70e06 0x6640e646b98d72 0x1dd605586048e07 0x18ca3bbc0490251)) (q (w 0x9ca20ac417082a 0x7f43084633808e 0x52604181488ef3 0x37e1e480df0789) (w 0xb5410b815f0755 0x6f408e86e08ef7 0x1df6181855c837b 0x1dfe29d80fd0a35))) (q (q (w 0x14ea110c0490441 0x51c22f4781886a 0xa8422f478388c6 0xda61b483aa8f0b) (w 0x29c01280230385 0x1e1e24083e28387 0x118a3c4c431056e 0xac093416782ce)) (q (w 0x118a126c24d004a 0x1b42157c2b9055e 0x92419a478b8a1a 0xaea124c55f0a46) (w 0x57c19042bb86ae 0x15cc1b7415f843a 0x574083421d8a72 0x492190c1250252)))) (q (q (q (w 0x29401e83350056 0x2962598386807b 0xfca19ac5110dcd 0x7dc315436f891e) (w 0xe3c2ce85d30bb6 0xc06180808b06fe 0xc0618080910b5d 0x4621c3c3dd0919)) (q (w 0xfca0e5c7890396 0x3c00943dd822e 0x123629883208027 0xa2a29cc4d30c95) (w 0xb4c27a82b509a2 0x51e0a381288ae7 0x36c0c780d501c1 0x192e26381d481c3))) (q (q (w 0x1b9e0bf817d0a75 0x174a3c4c5110ba5 0x49a3c6c5db0a1a 0x3fc1f340398072) (w 0x1e4624b83d28f1f 0x1984261844d0255 0x1e561fc83d28f27 0x1e4e31587930bad)) (q (w 0x17223cac3bd0f29 0x18d22c9c5930b1a 0xa6a3cbc4950336 0xff4369429b898e) (w 0x1e6621785048da7 0x1e6e28686670c35 0x14a369c0e90da5 0xec05c40538c8e))))) (q (q (q (q (w 0x6140c481408077 0x1d8607487608313 0xa4a3cec15109d5 0x1984273479f884e) (w 0xbd420484748f43 0xdee0cc837a8f47 0x5023d2c413078d 0x3429147a783da)) (q (w 0x1ea633081ac801b 0x1eae042808f0a45 0x1d5a3d6c43509e5 0x1d5e26587270d4e) (w 0xed23d7c46907e1 0x1e423d8c51105d6 0x1e4620d8405083a 0x1cc23d9c29904dd))) (q (q (w 0x8a413e47b5841e 0x394341422985da 0x1ede288841a85db 0x18d23dcc4290281) (w 0x6c424a81b503e2 0x125621783ee836b 0x13ca31ac7ab0515 0x1407a47bb890a)) (q (w 0x1efe01181048f7b 0x4b416586330b21 0x9041fa412d876a 0x164625c860087eb) (w 0x12b206cc0d901c1 0x72a070c4eb0826 0x72e25c8333012a 0x135428082c50da1)))) (q (q (q (w 0x1806168870a8a03 0xd2a319c4bd0ca9 0x11341f7463d8c7a 0x195626181410cf2) (w 0xf0a332c2270cc9 0x199c0fc87c1888e 0x13640dc81408f87 0xfe42a547c5892e)) (q (w 0x1f1e22683c28a97 0x1ee2229c4530d15 0x109c27147b989b2 0x1f2e06c81a88f93) (w 0x13aa037c0cf00dd 0x1ee633384e70f72 0x1a0a229c50108a5 0x1aaa341c4290f3a))) (q (q (w 0x184154479d889a 0x1f36213822705de 0x1f603e835f0631 0x67e0cf852503da) (w 0x1d220f6c34d0d41 0x132400e4319873a 0xd7e0eb837a803b 0x11da144c50d0511)) (q (w 0x132c0dc437b8a22 0xe2618383888373 0x1e3a23bc4bd0e25 0x142c3e144bf897e) (w 0x1aa625e86a88d43 0x1e5a30ac4c10c29 0x12ac1e447138332 0x70e26081c28e93)))))) (q (q (q (q (q (w 0x1d3a0afc4ab02bd 0x12f4124474f895e 0x26624880988493 0x139c27584d90c75) (w 0x5a423a44918cce 0x78410844bd8e62 0xf12108c13b08a6 0xcbc1f94415882a)) (q (w 0x152c0a88724865f 0xdfc3994453877a 0x7540fe82d28c77 0xfcc1f8849f085e) (w 0x198c199823d012a 0x502392c37d0996 0x139a383c6610e0e 0x5dc3ab4733892e))) (q (q (w 0x41e01181068f1f 0x1e5e115834f0655 0x184a3e1c44308e9 0x5022bcc4d50af2) (w 0xfec32d47cf8226 0x55407a47d1877a 0x50200cc1310032 0x132c39f40f582d2)) (q (w 0x81c3434131821e 0x13c40fe842f07e2 0xdf439284830742 0x1e3c3b241558996) (w 0x62c17d87c282d3 0x1f1a103c5110922 0x1a1e286879b0af2 0x1572392c4790ac9)))) (q (q (q (w 0xccc121830708f2 0x18a424c83ca88f3 0x127c38c46298846 0x8f421781fd07ee) (w 0xccc19886250742 0x1c661c783a18996 0x43c08584910b35 0x4cc3b383f08e7f)) (q (w 0xed43d8846b08d2 0x6241bd446987fe 0x135c1f784410526 0xffc247849709b2) (w 0x11a43de826088d7 0xffc1da87af0f62 0x166c09d8756876b 0xfbc16182928277))) (q (q (w 0xca433c823107e6 0x123c24c84d909ae 0x1dc2234c3fd077a 0x125c24d84cf0d6e) (w 0x133c25c80690972 0x8f434883f680d3 0x125c3888331085e 0x126e050811b091e)) (q (w 0xa9435bc55b0651 0x12e424d84e30afe 0x139a24dc3c10142 0xef4341813b08d2) (w 0x10bc313413b87fa 0x12e43938765047a 0x4cc18783d08c4f 0xb0c0b6802f0526))))) (q (q (q (q (w 0x1c9c3b287570262 0x16f41fe83bd0996 0x1f240f986790f2e 0x4ec23484e709c6) (w 0x17541de83fd0d06 0x224276832d0936 0x4ee1a783248263 0xcc4217823d0eb5)) (q (w 0x7e40f980a10e22 0x16741ff846b09ce 0x4c604481310e7e 0x1d4c20082ff065d) (w 0x161415283510652 0x5b6271832d0afe 0x4c61c781310ba5 0x16720f9c0cf0b19))) (q (q (w 0x10cc392432f8112 0xccc2ec85cd0baa 0x12e405083890e22 0xf462c2834f011a) (w 0x1ee2234c2310525 0x2842de83a10226 0xf4619783d10972 0x16f41d081130921)) (q (w 0x11ae2ce84b90142 0x2240ee838f07a2 0xc042e781310ba6 0x5541fe816c8263) (w 0x12e4265810f00d2 0x1a62de837d0746 0x55625c810f02a9 0x1cfc20e81850031)))) (q (q (q (w 0x166c0ec869b0922 0x1a41ff815507fe 0x1da200cc1310112 0x1d5428a82b5004a) (w 0xcdc1c487110172 0xdf41ed85d90142 0xdf423540698972 0x22400c81dd00d2)) (q (w 0xffc0aa40198262 0xc0400c85ce80d3 0x96424e85748033 0xd3c200856d064a) (w 0x189c23c85d48263 0x17642e680a1047e 0xe3c09884b9011a 0x6427685130b7a))) (q (q (w 0x3dc37386968263 0x28429c83a10486 0xe3c2d285d90b9a 0x193a0aac4b9011a) (w 0x8408b875103d6 0xa4c15582ff07b6 0xc94112830f0ada 0x554133834f0656)) (q (w 0x13b42898083011a 0x642de84b903ba 0x1e2418085cf0262 0x943a840218032) (w 0x2dc1988625056a 0x2de1be8083011a 0xe8c28980690b79 0x7f42b9406989da))))))))) (q (q (q (q (q (q (q (q (w 0x2542af81cf0eaa 0x128417f86630666 0x2341968351064a 0x4c625c837d0746) (w 0x4c413380b70ce1 0x173c2de84cb07b6 0x64010806903ba 0x28438c40198602)) (q (w 0x1a628c848c8043 0x1a4a05bc5490445 0xc1c2b0413186a2 0x14741998625056a) (w 0x5561be84b90662 0x6632b80190b5d 0x174c2ce86870bb5 0x5b604480190b7a))) (q (q (w 0x1e6c22687790edd 0x174c2ed850d09aa 0x5b404480190b3a 0x5b61ca82928033) (w 0x16b42cc83ff040d 0x1d420e7c049008e 0x12cc31d41d985a2 0x99c1a8832505fe)) (q (w 0x7ae00c83a3065a 0x2e41d4802503b1 0x20c046837f066e 0x641ed85d90142) (w 0x9430041d983d6 0xe0c05c83a90eaa 0x2841bf83370712 0x7642f584b303d7)))) (q (q (q (w 0x76600c808d0602 0x1d5401282ad0e15 0xe241c180b90752 0xcb43a580a1066e) (w 0x142c3da834a840f 0x64046820709aa 0x16f212cc4b303b2 0x81c1a581fd0c22)) (q (w 0x6404684b304b2 0x7662d7801983b2 0x119423184190f01 0x81e2ae86e705ae) (w 0x1cd2054c3090151 0x9663aa83a90dfa 0x15aa056c0ad0c59 0x1a5435642b583de))) (q (q (w 0x15aa1c1c0db06a3 0xfe422943a18d92 0x1b2425643d1883a 0xbfc24386b88833) (w 0x173413c832888a7 0x17342048475064a 0x111c34587750926 0x19843b685a5030a)) (q (w 0x11960fe860c84f3 0x16bc055837f04f2 0x11941a542798bb2 0xdfc2ec82790bae) (w 0x1062ec80410156 0x178a018c03100c5 0x135c23440638e6e 0x106213cc41b0f22))))) (q (q (q (q (w 0x139c27584990826 0x1e941e5434b83de 0xe8435684990912 0x12f21a5c34b01b6) (w 0xd3c2618505081a 0x1a64144839b088a 0x85433b440d85d6 0x11ae120832908cb)) (q (w 0x2ae05582090c19 0x6d223cc7c10e0d 0xc3c1ca83290c06 0x1034032834f0526) (w 0x76c380836b09aa 0x1943a2847880cb 0xc941a7806280cb 0xdcc3a385e280c7))) (q (q (w 0x28405c83330092 0x1942d6806305fe 0x13e41e540638966 0x132c1fb84970772) (w 0x8f42eb81130886 0x8542e686770482 0x1961928329069e 0x5020dac2ff0e11)) (q (w 0x136417681890de2 0x76e202841d092e 0x50422387790a09 0xc3c1ca86e503c6) (w 0x31c096440d8526 0x19340f1860f03f6 0xa4c18783950dca 0x18ac2bc840d0b62)))) (q (q (q (w 0x19c2096c4d506d6 0x16fc2c9840d808e 0x78c0fd86a1018e 0x115c18783950dca) (w 0xdac14985790c56 0x73c12085fc8887 0x28433885a30662 0x16620e7c3730112)) (q (w 0x78c0fd81f3081a 0x139c21281cf06c6 0x16ec26b830f0796 0x10bc23b85fc881b) (w 0x111e1bd847307fe 0xbc41e584d90312 0x178c20682930846 0x8e2206c4430bf6))) (q (q (w 0xc3c37280bd000e 0x4fc04c836b0526 0x702003c7450e0e 0xf1424483bb020a) (w 0x2040e18329042a 0x12cc05380b9010e 0x16e411c4105894a 0x104c08285cb0383)) (q (w 0xa3c26b830f0796 0x2642d1815b0236 0xbc422341058bf6 0x178c08282930846) (w 0x1c1c0c280070bf6 0x181c14940078e8a 0x1c1a7840906f6 0x1e3a28707030a)))))) (q (q (q (q (q (w 0x8f424884cb05f1 0x416198859d0bae 0xdcc050808902e2 0xed40b885d68387) (w 0x5040fd8109018e 0x16f40e1836303c6 0xf2c27384250b12 0x16bc19684d7061e)) (q (w 0x11dc2eb41c38b9a 0xdec23983ff085e 0xf2c26c818903f7 0x70c149842305e2) (w 0xa4a0c4c5d50b9a 0x6241a786070c52 0x195c0e085bc8313 0x7ea0e0c28f061e))) (q (q (w 0x704149842305e2 0x1c1c0c285d50b9a 0xca20e0c1890e8a 0x5d416482650e7a) (w 0x124c26185050e62 0x135414484450736 0x16620e1c2eb051a 0x19c42d1804703e6)) (q (w 0x178c2dd81cf0112 0x9920e1c32d0386 0x3440ba82c90062 0xa341cd85050f62) (w 0x1c1c22482eb0522 0xd6c12140318e8a 0x160c29b855f0492 0x85c21e85810b0e)))) (q (q (q (w 0xf1404d86170436 0x17f425283bb0482 0xffc01885fb0bc6 0x112423984750826) (w 0xcb4383815b030a 0xbac15584b308ae 0xc60e180990e8a 0x62c31f866701a1)) (q (w 0x1d1c16287a3030a 0x16f2018c031076e 0x5c404480a1020a 0xc42d7838f0b12) (w 0x76c13c41058b9a 0x3fc12087728387 0x45412e83f6839f 0x1ce43684115889e))) (q (q (w 0x7f4194849305fe 0x76e05384b30c22 0xccc0e483730f25 0xca41a782ff0b9a) (w 0x13542bf82a50b0a 0x1ada0e4c4b30e02 0x16f414d80a106e6 0x7ce2bc84d50966)) (q (w 0x185430c81fd0f31 0xb9c1d741fb814e 0x1c041cd879e842f 0x73e26081ce8437) (w 0xcc211cc7450e0d 0x7ee05381fb06e6 0x16a2020c4570081 0x1cdc2d2424383b2))))) (q (q (q (q (w 0xdb41d542498b9a 0x157a13cc2d504cb 0x1c6c0704289810e 0xd42070c3010eaa) (w 0x139c30981ef0826 0xad217cc4d501b6 0xf403a80e10e36 0xc043aa84530a3e)) (q (w 0x99c06d84b3094a 0xf62d285af06fe 0x16f2020c1a50081 0x176c09b804108f2) (w 0x55201ec249007a 0x1d5413384570142 0xf42d2837d0752 0xf62e985d50492))) (q (q (w 0x332020c4a50379 0x115c2b140cd8966 0x8043e540e18782 0x4de0c780ad0152) (w 0x173435480450c09 0x8ac09b85bd0bae 0x694254832907a2 0x1264247841d026a)) (q (w 0x13d40fe862f03de 0xdf4259841b099e 0x1c742ca404581c2 0x11cc23681870806) (w 0x16bc11c83a90596 0x133c278842f008a 0xdf420e84b30836 0x14ac06c404581c2)))) (q (q (q (w 0x2a409b81a9015a 0x1142d240a9831e 0x175201ec5d3007a 0x16bc20981ef0706) (w 0x48a022c5b50b4a 0x5fc3708129020e 0x2ac29c82bd01ae 0x16b41d085ba8157)) (q (w 0xadc12140ad8bf6 0x7642db40d98b56 0x7bc1d085d481c3 0xdf427880d901c2) (w 0x138c24c84cf015a 0x7bc25980450c26 0x484043870a808b 0x118402085d6815b))) (q (q (w 0x2b206cc42f089a 0xe9c1d4836705a2 0x3641e185bd06fe 0x184c2bf8413052a) (w 0x1c1c2ec85db09aa 0x10c402040d98baa 0x14d405540418cfe 0x12cc37e83a90db2)) (q (w 0x2ae1be815b094a 0x175438385d90826 0x6740fa85a501b2 0xea422c80aa81c3) (w 0x138c26784f106fa 0x1c1c06c837d01c2 0x7d42ea85a50bb2 0xf42598045033a))))))) (q (q (q (q (q (q (w 0x2ae30d85da808b 0xf1c1e280dd0e55 0x15541268663090e 0x1bf422d855d0a9a) (w 0xdf41d487550a2a 0x2642ce84a50082 0x1064278875d0b5e 0x139c2098499099e)) (q (w 0x17541be830109d6 0x169405585d90966 0x1762020c03d008a 0x2242d74045807a) (w 0x16f405383328157 0x10bc3a183c3060e 0x366259830108c2 0x63c0d4811d0719))) (q (q (w 0x191c28040dd8952 0x37406c40e1898e 0x3842de85af03de 0x2ac3a183550526) (w 0xb443aa83a70602 0x109c20985790752 0xce43a040ab8c26 0x191c1e180e103be)) (q (w 0xd9c05685bd0536 0x15e4055819d0b9a 0x14543aa83a709aa 0x2ae2ed83a905a2) (w 0x2aa056c19d0b5d 0x1042d2804506fe 0x139a055c61b008b 0x14542f1822b054e)))) (q (q (q (w 0x11405585ff06fe 0x72a022c041007a 0x7742eb82b70906 0x12a405485bd03b2) (w 0x7aa054c4b3034a 0x2b4055c4b3010e 0x17640f7837d0152 0x2a6022803d0b4a)) (q (w 0x36615b84830b21 0x94a06ec1150525 0xa4c2eb842f07f6 0x133c26b82b709e2) (w 0x139c3998427091e 0x12cc28a85cd09d6 0x11405485d906fa 0x1062e98041007a))) (q (q (w 0x11625980870ac9 0xdc2054c2d904c9 0xa240aa41078a66 0xea406680450516) (w 0x1161be86fd0eaa 0xea40668389020d 0xdf41808755074e 0x115c0c184b3008a)) (q (w 0x3361d180410b4a 0x11605580450305 0xe9a055c2d10751 0x16940228301020e) (w 0x2ac1c483a30082 0x1d5425980cd0bb2 0x10bc238404586fe 0x33628a85d88157))))) (q (q (q (q (w 0x45604680830a45 0xdd41d4826d0661 0xd9c385411d84f2 0xe9c3aa8331055a) (w 0xb6c13241218752 0x474025812106ea 0x20428d85190a4e 0x14c330404b801e)) (q (w 0x131c0cc81d703ea 0xcdc123874280a7 0x1d5425980890712 0x16bc18083a9074e) (w 0x24a08ec1d90bae 0x3c012804b0612 0x28405c83330662 0x12e18084b30236))) (q (q (w 0x139a08ec37f0239 0x135406285bd00a6 0x4740d2804a818b 0x101c32d4045808a) (w 0x1161bf80448097 0x7c40cd852d0945 0x47626a84c30caa 0x48611c81850f85)) (q (w 0x48e3e880e903b1 0x16942ea834b0b5d 0x1143c4803d0b6a 0x175c0e785cc8253) (w 0x4ea09ac5a50b7a 0x12cc3a383730ab6 0x1e2401e80a18142 0x10201ec135008a)))) (q (q (q (w 0x19da09ac0450f12 0x11ac2e641378482 0x4a43db81558932 0x192094c1350b4a) (w 0x169403181b5094a 0x144411c84b30baa 0xf609a803d0252 0xf43db81550b49)) (q (w 0x144405085d7026a 0xe3c06c403d826a 0x177c098813680cb 0x11419685f70b4e) (w 0xfd417c85da81b3 0x16d42ec85d50b5e 0x169401e85d70b9a 0xa2c006865e8253))) (q (q (w 0x18cc1f383b90202 0x28c10a8297047e 0x12cc12081370136 0x176a006c431014a) (w 0x4dc006821503e6 0x175c2ec85cd039e 0x169401e840f0252 0x176403285cc801b)) (q (w 0x114006878d0bae 0x18741e1400d807a 0x11dc2ed85bd085e 0x86a04dc3f50d6a) (w 0x135430e829b072a 0x4a60b885da814b 0x17540e785bd014a 0x175c2ec85cd0136)))))) (q (q (q (q (q (w 0x3406c803d0b4a 0x754249846a8137 0x120407b84f303fa 0x186431983e7012a) (w 0x90425f85bd0332 0x175c2ec85cd0862 0x3404d878d0b4a 0x3601e80450966)) (q (w 0x17e404dc76b0f19 0x106020803d008a 0x104006834f0b09 0x26c2ec40a5807a) (w 0x1e5c01e8045014a 0x362eb800d0082 0x176a01ec0450ba5 0x4140c4840d025a))) (q (q (w 0x176a020c0450f12 0x18540fd860509de 0x4a2052c241014e 0x11dc02080a5018a) (w 0x1e2422b800d0b9a 0x1062ea803d008a 0x10402287890141 0x76c0f94041807a)) (q (w 0x16f405381c88143 0xa9405085af00a6 0x1354380862b0afe 0x176a052c0450ba6) (w 0x26c2ec80a50ed6 0x3402280410bb2 0x144401880068083 0x14440e187b6800f)))) (q (q (q (w 0x15a424e804a8063 0x14e02987608097 0xa6a04dc1fb0bb5 0x109c2de80e102da) (w 0x1e3426a87010af2 0x1e3404d85db008a 0x9040b8803d008a 0x28411585cc814f)) (q (w 0x2843cb85e28143 0x1762050c0450f1a 0xc405380a10ed6 0x90404d40a1807a) (w 0x14c02585bd0b9a 0x1e342d785db01d2 0x104050803d008a 0x1942ec4053801a))) (q (q (w 0x12a032c03d0062 0x1942d785cd01d2 0x10401e80a100a6 0x764006c5d7001a) (w 0x13a436781b28083 0x15b406e86608097 0x18c0da813a80a7 0x10412484b30a22)) (q (w 0x14c0254063807a 0x128424e830f044a 0xc9419584930932 0x34031804b869e) (w 0x14e01e82490082 0x1040e082eb0241 0x1444006805307fe 0x1c0294063807a))))) (q (q (q (q (w 0x1e031803d0082 0x1c02980a50bb5 0x195c003c0450f1a 0x1a440eb8020808b) (w 0x12cc022811b0b7a 0x1c0298041001a 0x144417a8120800f 0x34003804b0802)) (q (w 0x1e0298041007a 0x43c0eb84cb0e05 0x1c3c32b85bc8043 0xbb4018811d0bb6) (w 0xef407483d50da6 0xf4124804107fa 0xf2018c00d000e 0xf4c0918429074a))) (q (q (w 0xc43e8822b07f6 0x1e0068007077a 0x1dfa006c2190e91 0x143418f403181f2) (w 0x78c06380bc807b 0x116273804180f2 0xeca025c3010ba1 0x14e1d782f701a2)) (q (w 0x14c031c0c709cd 0xecc26b804b0ca2 0xcfc004826280a7 0x139c0f18041017a) (w 0x19604885b28083 0x135c1d980630ca1 0x18c180806480c7 0x135c1d980d10c72)))) (q (q (q (w 0x167a031c3af05f6 0x1141a040658602 0x19432880410992 0x14c03182fd019e) (w 0xebc26b828f0522 0x1c2e840418766 0x173a029c5cf008b 0x9ca020c0410c0e)) (q (w 0xcf2031c0b9063a 0xe5c10b407984a2 0x28610c872e8137 0x1e2052c78709e5) (w 0xfda03cc397069a 0x26a053c3bd0f9e 0x1314095409b869a 0x1061c98040817b))) (q (q (w 0x1c82062c48f0db9 0x2a063c44b04b6 0x2e2068c0b1015e 0x3342e940d9801e) (w 0x1e2a06ec5cd019b 0x144a070c4c50732 0x41627584e909aa 0x3ac1eb801b0265)) (q (w 0x47623483228037 0x2e4011802507c9 0x12c029402380ba 0x48616c86da80bb) (w 0x1eca091c41d0a95 0xe6405e412b853a 0x4b621383d8817b 0x155a098c20103a5)))))))) (q (q (q (q (q (q (q (w 0x92c1f041358f56 0x23c283413787c6 0x5cc22a413b810a 0xa4a0aac3f307da) (w 0xef412d84a306c2 0x1ca418881e882b7 0x5c620f83d282db 0x61e16182c5067d)) (q (w 0x9e01f80270171 0x18a0c4c04900c5 0x66e13582690546 0x15ba0cec03f0d11) (w 0xa5c11141b5877a 0x7061c98340837b 0xa7a0bcc17900cd 0x3fc28b40d781ae))) (q (q (w 0x19fc0a186e081ff 0xc20a1c4a5082e 0x66c36540318326 0x5e20cdc0490cf6) (w 0xfc28d4179858e 0x12bc30541c38086 0x119c27341c98412 0x5cc1f941cb89d2)) (q (w 0x132412b83bd07f6 0xf20b9c45108aa 0x131438f403d8732 0x1d8a0e7c445073e) (w 0x9620ecc3bd07fa 0x2bc0e841db8a36 0x1da0e8c4cd0342 0x142c1b541dd846e)))) (q (q (q (w 0x1cc40bb865c83bf 0x142c0f1c4d50a06 0x7be0bb845483d7 0x3d60f0814d01e9) (w 0xcf435e83150165 0x12520a6c4c50732 0x25c3af41f381ee 0xf540ab81b2812f)) (q (w 0x6641de815781da 0x191c0f783ee83f7 0x132c0cf81af038a 0x71c03f42018332) (w 0x75210bc199035e 0x44c355821982ee 0x1b0c100421b8996 0xb0c0f0829304c2))) (q (q (w 0xef4265856f03aa 0x126409e80090332 0xc5c03d83150622 0x7840e281ae8403) (w 0x7c40cf41c58332 0xc541888499077a 0x71410083ee833f 0x67e1de84cb033e)) (q (w 0x2bc14986c304c1 0xfbc0ea82c30d4e 0x79c26f80090ade 0x6640cf84a309ba) (w 0x4f409f84cb077a 0x128c0f481e5042e 0x6641de84cb033e 0x44c0ab8140827b))))) (q (q (q (q (w 0x4fe09e8199077a 0x128c33284d70525 0x86c057807b04c2 0xfbc16181570282) (w 0x2409e813f0ade 0x260cc83bd0996 0x115433087c50395 0xfbc01b825d0436)) (q (w 0x66426581170ade 0x2400583bd0e76 0x2d410d857680f7 0x1ee0cc807b01de) (w 0x50205ac3010bd9 0x3bc0ab81b303e2 0xfbc35581170016 0x240cc83bd0996))) (q (q (w 0x1f433087a6827b 0x1c5c26a844d0c8e 0x6641de873b00f6 0x5c4149407b827a) (w 0x79c251830f08d2 0xfac130803703aa 0x6e421081410332 0x1104265807b077a)) (q (w 0x4f6077800a80fb 0x11fc005413f822e 0x4fe08b813f02e3 0xef4004807d07e6) (w 0x5c203ec4cb00f6 0xfba0b8c00b01de 0x1ec00483bd027e 0x55c323413f8996)))) (q (q (q (w 0xdc10d81d50d4e 0xef40b881170ade 0x132c03d80090332 0x10741e94037827e) (w 0x4fc01b807d0456 0xf7201bc3bd00f6 0x6ca03dc4cb04be 0xf5a03ec11f03e2)) (q (w 0x7ec0a0807d027a 0x66426583f30226 0xef401b807b0012 0xc4c27084a280fb) (w 0xf5411a81b30526 0x132c00580ef07ae 0xef403d80090332 0x2601b807d04b6))) (q (q (w 0xde00483f90bb1 0x4b203ec3130cd5 0x47e0778293046a 0x70c31882bb0ab9) (w 0x9bc16786770b5a 0x8542e684a704e2 0x1842ca407380e6 0x18605182cb0552)) (q (w 0x163a037c2f300dd 0x1a0413982e100c2 0x2fc082806f0b9a 0x52c0a0807f02ea) (w 0x1cc1ec80ed0356 0x16c0fe84cf03ce 0x128c38b8295084e 0x2bc18a82930df2)))))) (q (q (q (q (q (w 0x1f408f800b03a2 0xfec0cc83bd0996 0xfa411e83f907fa 0xdc12d825f0012) (w 0xde2e7804b0b9e 0x17841fe87370b55 0x17cc00483fb07f2 0xc8202dc00907f2)) (q (w 0x15241118001002e 0xe2429b85210a62 0x19dc05182d7059e 0x17342e880490966) (w 0xf040db805b0b4a 0x8f41fe83fb07b6 0x601b831b0012 0x56c00bc2310651))) (q (q (w 0x77400580af0e52 0xdc000825f061a 0x5a000c1990996 0x10a40824017861a) (w 0xb1405380bf03f2 0xd841a480170526 0x1ca40b686a3068e 0x400483f9015e)) (q (w 0xef40cc830d0946 0x13ec0f740178996 0xd1c1fb86f9058a 0xde26580b1022e) (w 0xdc0ee80170015 0xef4265830d0946 0x400483f90332 0x3b40fa81b2802f)))) (q (q (q (w 0x29c0898218806f 0x40cc84cb0282 0x6cc1e784e880b7 0xfec12485d080c3) (w 0x5e00b800907fa 0x5ba037c0ed0855 0x1ce0cc835d0b16 0x1fe08981c70f51)) (q (w 0x1fc1fb844f0aed 0x2c400580ef023e 0x6641de84cb00fa 0x17203fc05d0002) (w 0x1ba03fc07f015e 0x16c14981f50afa 0xd4c26c83ad072e 0xc5435184a3068e))) (q (q (w 0x5c03f805d00fa 0x66400483fb0002 0x75202dc4cb077a 0x45c037c3f703de) (w 0x17403e811f0016 0x241fc800100fe 0x16c26583bd0332 0x113c3308060814f)) (q (w 0x132c1a384990332 0x1fc02e80a7072e 0x6ca030c0090002 0x45c330800b01de) (w 0x403083f70226 0x16c26583bd0332 0xfdc08987a080c3 0x144c1a980c5030e))))) (q (q (q (q (w 0x1fc02e80a700c2 0xfec1fc8001002e 0x18626583bd0012 0x45c1fb84fd03a9) (w 0x1f41cf811f0016 0x664000807f00ba 0x18402d84cb077a 0x38401b864680b7)) (q (w 0x18402d833f06a6 0x400b807f00ba 0x60cc800907f6 0x4c2004c3b90d5d) (w 0x12ac05040178976 0x16e14c8742806f 0x1c4035816b00cd 0x18616a836880bb))) (q (q (w 0xf5a033c04b0b9d 0x1882035c3fb045e 0x1c626483bd07f6 0x17c418080070bd1) (w 0x9cc0de827080ff 0x29e09a824e8143 0xa0a05fc1990cb1 0x129439740c584aa)) (q (w 0x44e10486d681db 0xea208fc0570509 0x1374292412d859a 0x70c37a41318282) (w 0x1b8c042828b0aba 0x522030c37700c2 0x12d436b413583fe 0x4fe28d8206827b)))) (q (q (q (w 0x7520a4c511075d 0x76400581a1015e 0x8143df414b8996 0xc60ca803082af) (w 0x56e262839d0681 0x173a0b5c0b50be9 0x442d7416d8122 0x9e01380688023)) (q (w 0x1a6220825b07e1 0xc60df80310375 0x41a017c02f0425 0x2da0b7c3a906ae) (w 0x1cb406240b78a42 0x87c0b340c58526 0x5c60d785ae82cf 0x118a0a4c2f10291))) (q (q (w 0x16ba0c3c4350de6 0x6c42d740e381c6 0x67e0d985ae832b 0x16ba073c0e70b5d) (w 0x6642d741a183ae 0x3a607485ae8333 0x3c2077c0ef0b5d 0x7dc2d740f1834a)) (q (w 0x6be0fa85ae8357 0x16ba0d6c1ad0b5d 0x16e42d741b18cc2 0x6e638685ae8367) (w 0x16ba0ddc3350b5d 0x2642d741bd8a1e 0x6fe3c985ae8133 0x16ba0e2c7130b5d))))))) (q (q (q (q (q (q (w 0x69410841cb86be 0x660d2801883a3 0x16ba010c0210b5d 0x1cc2d741a58472) (w 0x600085ae80e7 0x1aa05fc0bf0b5d 0x1354284406b877a 0xd41f841d78986)) (q (w 0x112c3228497093a 0xd612d839f018e 0xf3427281d10361 0xb4062827d0476) (w 0x1041cc814d000a 0xf416182e7051a 0x1434262834d0f36 0x1607080bd02ee))) (q (q (w 0xb61a4830d0239 0xaca01ec47b0f0d 0xd3419240bd898a 0x195c2f240c5861a) (w 0x136c1ce84fe818f 0x1b1401c40e1898a 0x45c00583430452 0x13340e082930d46)) (q (w 0xe60a980f70b4a 0xfec2e780910021 0x19a4165827b045a 0xcb4068851d0b2a) (w 0xec402e4117812a 0x1654067805f00aa 0x1cb4045851d0b3a 0x174c06281ed0b9e)))) (q (q (q (w 0x2c2d28095022e 0x169202ec0b1015e 0x14fc0b640cf8dd6 0x82401085bc822f) (w 0x6140d2411d83fa 0xffc08b851106f6 0x5361cb83930526 0x2a0bbc1730039)) (q (w 0xa0408f86a300a2 0x95c200834d0e5a 0x47e1cb83930526 0xe642ed80910239) (w 0x105208ec53f0b9e 0x47c3b285d50cda 0x1ba42de411f894e 0x10bc21a8433023e))) (q (q (w 0x13d4169848109a2 0x5342ec8539023a 0x12bc1b9853f0b9e 0x176a08ec3990bb6) (w 0x244000411f8392 0x61627b85d5029b 0x22c05641a5847a 0x5b4288842309d6)) (q (w 0x173c1cb83930526 0x53420841d18a7e 0x127403741d984ce 0x17431180390942) (w 0x176c2648257069a 0x1be02481848073 0x1174053802b0d2d 0x19b423e83c5059e))))) (q (q (q (q (w 0x5541dc83bd0baa 0x17340ec806f047a 0x16f40e885d90072 0xe5c08e85a5023e) (w 0xf6c19683730732 0x14fc2e784a70992 0xac22e86968073 0xb3c1dc80a7078a)) (q (w 0x104423e84f702aa 0x129c1ed85d50cda 0x169402485d904ce 0x13b4264832d029a) (w 0x1240d2853f0b9e 0xae29f85cf0b4a 0x5a438a801b0295 0x43c1de83fd0eca))) (q (q (w 0x4bc07a81708037 0x2bc068804d01ce 0x66401081cb0342 0x19b42b885950122) (w 0x13b4015810f0036 0x176429f85cf04ce 0xa40d980ce8037 0x6cc2d28677014e)) (q (w 0x433683db065a 0x8629f85cf04ce 0x127418a807b0015 0x3440e583470822) (w 0xe426480010042 0x6c12d82ab04ce 0x6e29f85cf0122 0x127402e811b0c3d)))) (q (q (q (w 0x95c1a6833d067e 0xf6c196801b0b9a 0x6e0db80390992 0x14fc1ed816d037d) (w 0x6c2ed80218072 0xa606a81468037 0xae34580f508dd 0x1b2012c0250a45)) (q (w 0x2440d5404d82f6 0xe640f1405d8d82 0xf2036c50d098a 0x10c425b818702ca) (w 0xe2c1c8828a80df 0x12042a9813680f7 0x12dc0e984f30272 0x1bcc0ae803c814f))) (q (q (w 0x14442bd403d896e 0x14440d584ea819f 0x43e25d811281eb 0x9d4137800f0049) (w 0x44e19d864a804b 0x72a074c0e90b49 0x4762d281b301a2 0xfda08fc0d3033d)) (q (w 0x110412d8347038e 0x13a2097c4cd072e 0x58c01e41378d8e 0xae285802a807b) (w 0x1692011c3bb0045 0x10142d240e381c6 0x51e1fe85a48273 0x16920a5c3ff0b49)))))) (q (q (q (q (q (w 0x62c2d2414d8802 0x16602c85a482ab 0x1692028c0510b49 0x6842d240e781ce) (w 0x42608485a482bb 0x1692085c10b0b49 0x3942d241118222 0x3ae07585a481cb)) (q (w 0x169202bc0570b49 0x4cc2d2410d821a 0x3c608d80f08267 0x11c208dc11b0815) (w 0x34c0c041638272 0x5a618080c682cb 0x66196801900fd 0xb04017827b0015))) (q (q (w 0x741fd83bd02e6 0x32200ec2570992 0x1eec36b402f8cce 0x3a40dc407f8412) (w 0xae01584ea8193 0xdac149839d03d5 0xc620b9c1cf098a 0x18da0adc15b04ee)) (q (w 0x3941ea417b872e 0x38c0d640e58852 0x61603085cc8303 0x2c405f41878b9e) (w 0x602058c15d021a 0x5c2086c15d035e 0x191c0e681090362 0x4260ae8199021a)))) (q (q (q (w 0x192086c1870ba5 0x19628684d50e46 0x19a064c15d0191 0x1b2a086c10d00da) (w 0x1e0a007c015001e 0xb443764015885e 0x13b40c181728303 0xec28d417388ae)) (q (w 0x42626281088077 0xa4c1ce81c500f9 0x142c37d836b077e 0x17640c1c4c5039e) (w 0x62e08485bc830f 0x63414341a182da 0x157428d819f0206 0x1b8c0c0808501b2))) (q (q (w 0x2b425a86cd013e 0x40e07485d30116 0x8c15886e30c69 0xeec2e984b50d9a) (w 0x61c2eb81030baa 0x40e033816d0342 0x60c08681090009 0x1c8a002c10302da)) (q (w 0x14032410989aa 0x162e7816d0206 0x19625884b50b8d 0x6042ae80970075) (w 0x63c09a813c8077 0xfcc12f8178812f 0x44a019c03307de 0x39432381310942))))) (q (q (w 0x51c0da879d077a 0x3ac03541038d1e 0x50418981a30016 0x53433280e50526) (w 0x1c40858111077a 0x142c31e802a80d7 0x1aa015c43f0986 0x53426183bd0c86)) (q (w 0xcc165804c80d7 0x104c0ac845f08c2 0x194c321842f020a 0x1640d5814d0986) (w 0x3380d6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127008962437172),(1,220453289377796),(2,140203169316904),(3,1744983),(4,9076870067981147463751),(6,454917444139032612),(7,62128917127173),(8,1026874047126208553),(9,2751774725),(10,131399223476269),(11,69826370822199),(12,6845816885),(13,1080990919263183031),(14,628946084029577262529404018834),(16,140203236532439),(17,64878099079175),(18,1842016232959148050),(19,2068986535140217422234470829850628),(20,490921499461754888),(21,1148550411701772471),(22,8449622215536330580174),(23,95668048969868),(24,35665599322618872151064580),(25,2843671722270941308992724805951953501742858280),(26,9408884439713444389047),(27,486445391383535689),(28,127008694329559),(29,34155733477829322951761924),(30,69825900978223),(32,1153045214363582679),(34,1753301),(37,1753173),(40,110510113611816),(41,1753172),(43,110510113595432),(44,110510650499112),(45,3431499767861364768796),(46,71332416206924297351708757),(48,6510256201),(49,74357129229057795260227592),(50,15436529783),(51,1753300),(52,8892375605649576943782),(53,9408879935014305341480),(54,17114603735),(55,572019281995890735),(57,1107986675685048372),(59,14430150852),(60,9076811512392852299977),(61,224308895670348),(62,1108009767845683378),(63,69826908110903),(73,3099287206958198734852),(75,3800277006303818514436),(76,140751783829556),(77,1153045214095073481),(80,97926681115942210632744964),(81,43985364631593),(82,4686004479958308077606),(83,2576138397605417973879515526840364),(84,62128917159965),(85,8892393620597372223599),(86,12684001308),(88,968374534258720808),(90,139652204838999),(91,30226466282644251840389124),(93,1126021967331434643),(94,9408839394920943370390),(95,7932928714642998607924),(96,119859250946199),(98,123709488275657),(99,963886877013344311),(100,125906362728488),(101,6375858184),(102,131956428488777),(103,1085491220154343625),(104,118209782145156),(107,19276098101260002734855728285442482217),(108,180229),(110,131956429357150),(111,722992045518114597826852093956),(112,1153061708313092311),(113,95118829191208),(115,90718635196456),(116,125905154768936),(118,59380540940356),(119,125905155432500),(120,774709854475821097),(121,56627600588807),(122,1085497267669147700),(127,69825901027369),(129,9408879935014305194024),(130,131957234860220),(131,3431499767861163425820),(132,140754602401844),(135,8523276338),(136,127004801294376),(138,27447959558),(139,15101255733),(140,572019281996005438),(141,1080992019110461481),(142,1040449723703918632),(143,103366038814757),(144,508967237811183693),(145,132506655170724),(148,139644889653321),(149,51132458672198),(150,53332622827593),(151,4888632711090813229307391123071159),(153,8560081975006121230376),(155,1062975419295695012),(156,132506789388328),(157,27179786246),(159,21103786568223535939442643953273323524),(161,572019281996062765),(163,128108608659496),(164,1085491220154351821),(165,132506789404712),(166,128108608430120),(169,1013428127551529110),(170,132503030603816),(171,252558810625198520023753236484),(173,9408825884121792848022),(174,101717106917416),(175,454917444139106381),(176,14430150725),(177,72846562344935913623519272),(178,90717292929041),(179,4169324483266855952406),(180,963886877013368887),(181,139652339761278),(182,1736757),(183,29319882598398821862572060),(184,103366442500148),(185,17114734807),(187,76775645023141755612676297),(189,9445818456959042117839),(192,7584096335),(194,13422567509),(196,74357129229057795260227625),(197,1148536106103767080),(202,101167016476724),(203,14430052436),(204,12282388532),(205,74356870952069440016556073),(206,4899397639),(207,103366039732276),(211,36876591452319023630819365),(213,12684861492),(221,1085493419378450484),(222,140752186482740),(224,9076811514592278274198),(225,218257957208073),(228,8523595831),(231,140203907539151),(233,572022031244574779),(235,1148548762367148222),(237,314466089897928909156184539140),(238,125908511531141),(239,17114734797),(245,140204243296478),(246,1040455223679312073),(249,9076843046387409870887),(270,3542193746400837730332),(272,90714608631849),(316,53331481927709),(317,8560262142083443769477),(323,64874877435942),(343,62128782958640),(351,125908511531209),(369,62128917282833),(370,1040453574143418569),(384,712789),(385,26642915369),(386,1824027674583752780),(389,53332622778385),(403,118761685950660),(407,1278005),(418,8523620407),(437,140754603090125),(439,9261310487124506099878),(443,6510207049),(444,98531217821736868141146180),(451,302093037177455999925646581810),(525,140754267545829),(541,277332120254906584634660798468),(562,108306794856489),(574,454910296977907753),(584,140753663017117),(643,222652312633348),(650,62128917299273),(651,8523276326),(660,137454322942125),(668,69826907979835),(669,217707194990636),(670,222105241501740),(671,15101255893),(672,69826572460105),(673,454914145604223049),(674,222657145061452),(675,572019281996062758),(679,3318085),(684,14757823148216879308818),(686,217709342736460),(691,4899397673),(772,67624126308374),(800,140753663271100),(804,522474188402360356),(820,8523620432),(822,125357748035653),(823,62128917282889),(825,1237000),(826,64875347238965),(827,40136872591401),(830,508960089106333764),(834,53332622876701),(838,454903698095939622),(839,127005875298344),(846,100066027806774),(847,8523276341),(849,972895730301067411),(850,1085495068914892964),(856,4899127313),(857,8523251547150365376687),(861,17181597884),(863,8892371100950437871782),(864,8707709949347762126942),(866,131951059410985),(869,508960089106317320),(870,62128917225549),(874,8523620444),(875,64875347238962),(879,1278037),(880,522476937315917860),(881,6510305365),(885,4899282966),(887,14430150857),(891,64875347238931),(894,69825498669085),(895,69825498669141),(898,60480052543558),(901,3431499764562493751300),(918,123709689569481),(921,17181728956),(934,17047142519),(935,572017629976780822),(938,6510329933),(940,17047535735),(955,40135395975204),(957,4280099542545560346697),(958,405370700942639145),(961,62129789599789),(962,508967237274173517),(970,1085497268072390852),(982,4686022498755535159343),(998,1031437028099858577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xa4a026c0910315 0x73c285836b01c2 0x6142e94071887e 0x38c088813281c3) (w 0x2ec216814f0166 0xa4c082839d02b6 0x13540a682e905de 0xf22059c0590356)) (q (w 0x2cc13f8215023e 0x164019849f0772 0x53402681b7094e 0x14070806b04ae) (w 0xea019c0910356 0xd9404f808501b2 0xcc2ca82e30d9a 0x17642ea808b0b3a))) (q (q (w 0x14070806b009a 0x12c00280710ba6 0x1603380050042 0x4ac3bd842f0011) (w 0x20c0ab40098242 0x27c14380d90172 0x860c784b50cea 0x1df2002c0050b9d)) (q (w 0xce36681810dc6 0x16f2002c5d3000a 0x1434084401b8036 0x176404880050dbe) (w 0x5cc2e840058b9e 0xee2e780050602 0x7f404b80150a11 0x131404f867502ce)))) (q (q (q (w 0xb7400785d709aa 0x16f42e985cd0bb2 0xdcc06e400f80ca 0x1e12007c00f002b) (w 0x7f4284870b085e 0x1361b9835709aa 0x8f413686730179 0x1bdc13c809280b3)) (q (w 0xb741bb804d0e16 0x10c026c66f06ae 0x14541b98063007e 0x19418684c50636) (w 0xb742de800f0076 0x3e2e985d90b9a 0x3c032c6ef0075 0x17540ee80d0801f))) (q (q (w 0xa8411e80ed068e 0x604385829d0256 0x10c2ec866f061a 0x19bc0318357007e) (w 0xb7418684c501ba 0x175c2e985d90b9a 0x1bbc00a800f0076 0x13140f5400f8076)) (q (w 0xec29f800e802b 0xf6c01085bc801f 0x58433e4043801e 0xc340688347047a) (w 0x26004810680cf 0xb942e684c500cd 0x604004866e80cf 0x1dc119829306aa))))) (q (q (q (q (w 0xcbc18d84c50186 0xb942e685d500ce 0x10c081868f0952 0x17642e9803b001e) (w 0x19e0b783aa8013 0x1dec03382dd0bb1 0xc6c2e685d50112 0xba033c4a90076)) (q (w 0x2242cb85a100be 0x30403385df0d62 0x83c1dc809501a2 0xfdc1a38147041a) (w 0x112c12d803503ae 0x131400482910556 0x3c34782e5061a 0x2603680430076))) (q (q (w 0x2e428a803f0099 0xec18d809f01b2 0x17342ec85d3096a 0x3c17284c50b7a) (w 0x47429f803b0012 0x5401d800f0012 0x3e16e81888013 0x62402c846500ed)) (q (w 0xec18684c50bc2 0x3c2e6402f8012 0x2401d830d098a 0x5403285d3005e) (w 0x332004c03b0a7e 0xa4c1cc837303be 0x26004839f073a 0x1772007c0650b9a)))) (q (q (q (w 0x1842e740158122 0x10740b14015802a 0x1040bd8292805f 0xb201ac5110292) (w 0xa4a016c393072e 0xfe1a681530382 0xb61a4802d0069 0xd607d803d024d)) (q (w 0xf602b80510015 0x10e20d84970d49 0x18a026c5410bb1 0x176a028c30b06e6) (w 0x14a026c5d3009a 0x155a029c31b001e 0x12012c379004a 0x1742026c04d00a6))) (q (q (w 0x14fc0264053801e 0x6e00d85d6809b 0x1362e8804d02d9 0x15e122810107cd) (w 0x174402cc53f0b9d 0x4a400c804c80bf 0x1c0024061809a 0x142002c061009a)) (q (w 0x174418684c905be 0x179a023c0470ba6 0x1a7c2de404d802a 0x17f400485f080a3) (w 0x170c00485ca80c3 0x2aa004c0510042 0x134414984f10846 0x554044805b06aa)))))) (q (q (q (q (q (w 0xe1436a85950596 0x174c023866906ee 0x1a3c034831b095e 0x2400285d70296) (w 0x84048804c8043 0x174408b85d104ce 0x11e00785da8043 0x52c023802b0be9)) (q (w 0x14004802100c2 0x8f435f40098032 0x854092867701ee 0x1074091879501a6) (w 0x23401340218092 0x36c041868d0092 0x1401085d5004f 0x175c0048051036e))) (q (q (w 0x14a411e836e8057 0x3c433b80f702a2 0x34c00f8215024a 0x107409183f90f2a) (w 0x9a00fc049077a 0xac00f85ef0d3e 0x11c2eb8009000a 0x176a004c0190ba2)) (q (w 0x69c324401980a6 0x85401785d50776 0xd64278842f00ee 0x554044805b09a2) (w 0x5418d85d10b2a 0x19a41bb830b0596 0x99c25483850daa 0x174c00484b1000a)))) (q (q (q (w 0x14048805e800b 0x8c05040058032 0x153c28381c3048a 0x56258853d0a76) (w 0x7e18080070b9d 0x15641c34005800a 0xc101853903a6 0x64425884a9048a)) (q (w 0x45403d400389a6 0x19dc14b809d0a72 0x2e400a80030146 0x20c04680910962) (w 0x13c2001c049006a 0x2841ef84f30196 0x4540d48551090a 0x3cc09286e1028a))) (q (q (w 0xc06a80290eee 0x23404884b10952 0x1400480190092 0x4b42a24003803e) (w 0x1613c86fd060a 0x65a004c20303a5 0x562e685d10122 0xcf414183150079)) (q (w 0xd340f6872d0072 0x8e12b814d0992 0x17fa001c0030029 0xa00ac5f3001e) (w 0x82c0524003803e 0x9e258843901f6 0x10c408c82af014d 0xae01d85ec8053))))) (q (q (q (q (w 0x8e2eb80230ba1 0x1e2017c03b0169 0x13240bb801d062a 0x10c403f401d869a) (w 0x14f201cc4af006b 0x1bc00b8783000a 0x1732002c2dd0862 0xd142e94017857e)) (q (w 0xb60038019005a 0x2041c080b70049 0x1437e8515010e 0xb7404c859d0152) (w 0x1c18d85d90a26 0x3c1e080030746 0x9629f85d2800b 0x6400b802d000a))) (q (q (w 0xc0644005800e 0x11400285bd005b 0x1b041ef8012800b 0xc06181ab0126) (w 0x167404381da8027 0x1dc10a86770026 0xe143758075013a 0x1d6420e85d70636)) (q (w 0x5c002800f0042 0x66a009c0070032 0xc342ec85bd099a 0x5843654021868a) (w 0x1c0098021002a 0x9400280170092 0x4e40214005808a 0x1e00180e90a22)))) (q (q (q (w 0x1401d83450bb5 0x15400540138b7a 0xc0ca4015809e 0x860018170802f) (w 0x662012c003033d 0xc077403d8006 0x11e00181aa8087 0x6ea008c0030021)) (q (w 0xc0de404d8006 0x14600180ac809f 0x37a029c00300e5 0xc00040558006) (w 0x16e00180be8003 0x39a030c00301e9 0xc0ae40638006 0xe00180b080cb))) (q (q (w 0x1c033c0130ba5 0x3e41c8843a800f 0x23c3a786f701fa 0x27c10485170392) (w 0xcb42e7801901fe 0x1401d874d000e 0x5ac0b485d0800f 0x176400380050076)) (q (w 0x1704026869c800f 0x1c2e285c9000a 0x64c09f40078026 0x23c37b80fd0572) (w 0x72436b807f0716 0x4e25d82090a2e 0xe62eb8039000d 0x12ec03f81f30a2d))))))) (q (q (q (q (q (w 0xe41de81470992 0xe407f85d68073 0x5fc0be853c80d3 0x173c009803880d7) (w 0x1a400e85cd000a 0x1c22b806709da 0x12c00280c6800f 0xc0400c8007800e)) (q (w 0x16f400280070056 0x92009c02d000f 0x14017401d8086 0x1c01e801c805b) (w 0x1600285ce803b 0x16742ae843700b9 0x107434287550606 0x174c2ec83850dfe))) (q (q (w 0x1c00087590026 0x1c00085d709da 0x4c01985d2805f 0x1b7a017c005005e) (w 0x4da019c5d9009a 0x1f34113859502ca 0x1334009803f084e 0x1c023801d01a2)) (q (w 0x940358220803b 0x742e680570276 0x10c4004803d008e 0x43ac80130bae) (w 0xcc36f84ed000e 0x6002802f0ba2 0x600083010009 0x6000802d0032)))) (q (q (q (w 0x162e983450b79 0x14a003c063002d 0xc003800b015e 0xe266803d00ca) (w 0x1400180110ba5 0x35a001c5d10002 0x10cc1c584890326 0x23c01886090f5a)) (q (w 0x82403f81c90dae 0x1625784a7013e 0x1752001c01f0005 0x19401040098002) (w 0xdcc067400b807a 0x152008c0030392 0x141c193852f042a 0x2e437b84890092))) (q (q (w 0x27c104810f01b2 0x6740018349095e 0x872009c5cf094a 0xe441c5854302be) (w 0x72404584890916 0x5e00183a3021e 0x4400485cd0026 0x173406285ce8023)) (q (w 0x6602c80028027 0x16f4005808b00a1 0x190404d82928017 0x22c1a6804100a2) (w 0x4bc359401d8006 0x112416485d702ea 0x104c1498037072e 0x190424886bb0e66))))) (q (q (q (q (w 0x16740288061009e 0xb2c11e808b007a 0x1734336847d0cee 0x2c28885bd003a) (w 0x4400080030012 0x7c2ec85d10032 0x462de80350017 0x8c02f80170b99)) (q (w 0x16f400880030012 0x1c0684011895e 0x1e032803d00b6 0x6c00bc5470015) (w 0x440db800701ee 0x1744004800b08ae 0x159c00940078006 0x2c00380050ba2))) (q (q (w 0x162de80030012 0x75436281fd0051 0x9ec35180d1002a 0x99c1a6872d0506) (w 0xf400584570006 0x1440124011899a 0x173400680d30116 0xf403e805f0022)) (q (w 0x9c1dd85d1099a 0xf6c08d83bf0286 0x3dc11e800b08ae 0x40018009002e) (w 0x1421883bb0e0a 0x6c004800b000e 0x140db800b08ae 0x600f80030ba2)))) (w 0x11401540038bb6 0x60008003001e 0xc000831b0075 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h12 h15 h16 h28 h32 h33 h44 h52 h53 h60 h62 h64 h76 h96 h110 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u126 := (R (R (R Z4077 u32 32) u62 62) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1566,Z2683,(R u1 Z3 1)⟩,⟨(R u12 (R u10 Z460 10) 12),Z1868,(R u57 Z2923 57),(R u12 (R u10 Z460 10) 12)⟩,⟨Z946,(R u57 Z2067 57),Z3259,Z946⟩,⟨Z1201,Z2390,Z3820,Z1201⟩⟩,⟨⟨Z88,(R Z1734 u33 33),Z2792,Z88⟩,⟨(R u15 (R u12 Z519 12) 15),(R u37 Z1913 37),(R u121 Z2944 121),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1001,(R (R Z2138 u44 44) u170 170),Z3325,Z1001⟩,⟨(R u121 Z1277 121),(R Z2430 u79 79),Z3952,(R u121 Z1277 121)⟩⟩,⟨⟨(R u12 Z155 12),Z1773,Z2838,(R u12 Z155 12)⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1987 101),(R u57 Z3015 57),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2219,Z3545,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1365 u28 28) u155 155),Z2541,Z4054,(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨Z288,(R Z1813 u97 97),(R (R (R Z2881 u52 52) u64 64) u184 184),Z288⟩,⟨(R Z906 u17 17),Z2030,(R u126 Z3193 126),(R Z906 u17 17)⟩,⟨(R u21 Z1132 21),(R u101 Z2322 101),Z3668,(R u21 Z1132 21)⟩,⟨(R u85 Z1475 85),(R (R Z2615 u52 52) u179 179),Z4110,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u15 Z1572 15),Z2692,(R u65 Z25 65)⟩,⟨(R u12 (R u10 Z471 10) 12),(R u37 Z1879 37),(R u57 Z2927 57),(R u12 (R u10 Z471 10) 12)⟩,⟨Z967,(R u57 Z2080 57),Z3263,Z967⟩,⟨Z1221,(R u15 Z2395 15),Z3854,Z1221⟩⟩,⟨⟨(R u1 Z103 1),Z1751,(R u126 Z2797 126),(R u1 Z103 1)⟩,⟨Z528,(R Z1957 u110 110),(R u60 (R u57 Z2950 57) 60),Z528⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z2168 u74 74) u110 110) u122 122),Z3380,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1310 u28 28) u154 154),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4027,(R (R Z1310 u28 28) u154 154)⟩⟩,⟨⟨(R u12 Z161 12),Z1785,Z2842,(R u12 Z161 12)⟩,⟨(R (R Z722 u74 74) u110 110),Z2009,(R u121 Z3039 121),(R (R Z722 u74 74) u110 110)⟩,⟨(R u21 Z1083 21),Z2250,Z3632,(R u21 Z1083 21)⟩,⟨Z1384,(R (R Z2565 u52 52) u178 178),Z4061,Z1384⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z1819,Z2888,(R (R Z375 u16 16) u136 136)⟩,⟨Z924,Z2044,(R u126 (R (R Z3209 u110 110) u122 122) 126),Z924⟩,⟨(R u85 Z1157 85),Z2340,Z3691,(R u85 Z1157 85)⟩,⟨(R u85 Z1490 85),Z2630,Z4117,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z1600 u79 79) u96 96),(R Z2699 u124 124),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u12 (R u10 Z475 10) 12),(R u101 Z1895 101),(R u121 Z2936 121),(R u12 (R u10 Z475 10) 12)⟩,⟨Z972,(R u121 Z2100 121),(R u126 Z3304 126),Z972⟩,⟨(R u57 Z1242 57),(R u15 Z2402 15),Z3901,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z118 65),Z1755,Z2811,(R u65 Z118 65)⟩,⟨Z558,(R u37 Z1961 37),(R u60 (R u57 Z3001 57) 60),Z558⟩,⟨Z1037,(R (R Z2192 u44 44) u171 171),Z3500,Z1037⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z2483 u110 110),Z4038,(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨Z177,Z1796,(R Z2853 u117 117),Z177⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z2019,(R u57 Z3117 57),(R (R (R Z824 u76 76) u79 79) u96 96)⟩,⟨(R u85 Z1107 85),(R (R Z2274 u76 76) u124 124),Z3641,(R u85 Z1107 85)⟩,⟨Z1391,Z2586,(R (R Z4069 u32 32) u96 96),Z1391⟩⟩,⟨⟨Z405,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2908,Z405⟩,⟨(R Z930 u81 81),Z2051,(R (R Z3232 u64 64) u191 191),(R Z930 u81 81)⟩,⟨(R u85 Z1167 85),(R Z2354 u62 62),Z3745,(R u85 Z1167 85)⟩,⟨(R u126 Z1533 126),Z2643,Z4126,(R u126 Z1533 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1726,Z2769,(R u65 Z64 65)⟩,⟨(R u12 Z515 12),(R u37 Z1907 37),(R u121 Z2940 121),(R u12 Z515 12)⟩,⟨(R Z983 u81 81),(R Z2112 u97 97),Z3319,(R Z983 u81 81)⟩,⟨(R u121 Z1265 121),Z2414,Z3917,(R u121 Z1265 121)⟩⟩,⟨⟨Z141,(R Z1761 u97 97),Z2824,Z141⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z1972 37),(R u57 Z3011 57),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2209,Z3519,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1358,Z2488,Z4046,Z1358⟩⟩,⟨⟨Z186,Z1801,Z2862,Z186⟩,⟨Z897,Z2025,(R u126 (R u121 Z3138 121) 126),Z897⟩,⟨(R u85 Z1112 85),(R u37 Z2281 37),Z3661,(R u85 Z1112 85)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z2592 u122 122),(R (R Z4075 u32 32) u96 96),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z443 65),Z1855,(R u57 Z2917 57),(R u65 Z443 65)⟩,⟨Z941,Z2056,(R (R Z3236 u64 64) u191 191),Z941⟩,⟨(R u85 Z1171 85),(R u15 Z2386 15),Z3811,(R u85 Z1171 85)⟩,⟨(R u126 Z1546 126),Z2674,Z4137,(R u126 Z1546 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u15 Z1569 15),Z2685,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 (R u10 Z462 10) 12),Z1869,(R u57 Z2924 57),(R u12 (R u10 Z462 10) 12)⟩,⟨Z956,(R u57 Z2070 57),Z3260,Z956⟩,⟨(R Z1206 u32 32),(R u15 Z2391 15),Z3821,(R Z1206 u32 32)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1737 u33 33),(R u126 Z2793 126),(R u1 Z91 1)⟩,⟨(R u12 Z520 12),(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),(R u12 Z520 12)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2164 u110 110) u122 122),Z3327,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1280 121),Z2435,Z3960,(R u121 Z1280 121)⟩⟩,⟨⟨(R u12 Z156 12),Z1774,Z2839,(R u12 Z156 12)⟩,⟨Z671,(R u101 Z1996 101),(R u121 Z3036 121),Z671⟩,⟨(R u21 Z1077 21),Z2220,Z3546,(R u21 Z1077 21)⟩,⟨(R (R Z1366 u28 28) u155 155),Z2560,Z4055,(R (R Z1366 u28 28) u155 155)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1814 u97 97),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z298 u69 69)⟩,⟨Z920,Z2031,(R u126 (R (R Z3205 u110 110) u122 122) 126),Z920⟩,⟨(R u21 Z1133 21),(R Z2325 u110 110),Z3670,(R u21 Z1133 21)⟩,⟨(R u85 Z1481 85),(R (R Z2616 u52 52) u179 179),Z4113,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u15 Z1573 15),(R Z2695 u124 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 (R u10 Z472 10) 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2928 57),(R u12 (R u10 Z472 10) 12)⟩,⟨Z969,(R Z2086 u33 33),(R u126 Z3292 126),Z969⟩,⟨Z1227,(R u15 Z2398 15),Z3866,Z1227⟩⟩,⟨⟨(R u1 Z104 1),Z1752,Z2798,(R u1 Z104 1)⟩,⟨(R u15 Z531 15),Z1958,(R u57 Z2954 57),(R u15 Z531 15)⟩,⟨Z1026,(R (R (R Z2169 u74 74) u110 110) u122 122),Z3417,Z1026⟩,⟨Z1325,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4030,Z1325⟩⟩,⟨⟨Z164,(R Z1787 u33 33),Z2849,Z164⟩,⟨(R u15 Z743 15),Z2011,(R u121 Z3040 121),(R u15 Z743 15)⟩,⟨(R u85 Z1103 85),Z2251,Z3633,(R u85 Z1103 85)⟩,⟨Z1388,(R (R Z2567 u52 52) u178 178),Z4064,Z1388⟩⟩,⟨⟨Z401,Z1822,Z2901,Z401⟩,⟨Z925,Z2045,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z925⟩,⟨(R u85 Z1158 85),Z2342,Z3694,(R u85 Z1158 85)⟩,⟨(R u85 Z1493 85),Z2639,Z4120,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z1603 u79 79) u96 96),Z2753,(R u10 (R u1 Z43 1) 10)⟩,⟨(R u10 Z484 10),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2937 121),(R u10 Z484 10)⟩,⟨Z980,(R u121 Z2102 121),(R (R Z3315 u96 96) u124 124),Z980⟩,⟨(R u57 Z1248 57),Z2409,Z3902,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z126 65),Z1756,Z2814,(R u65 Z126 65)⟩,⟨(R (R Z559 u76 76) u79 79),(R u37 Z1969 37),(R u60 (R u57 Z3002 57) 60),(R (R Z559 u76 76) u79 79)⟩,⟨Z1038,(R (R Z2193 u44 44) u171 171),Z3505,Z1038⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z2484 u110 110),Z4040,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨Z179,Z1797,(R Z2855 u117 117),Z179⟩,⟨Z883,Z2020,(R u57 Z3118 57),Z883⟩,⟨(R u85 Z1108 85),(R (R Z2275 u76 76) u124 124),Z3644,(R u85 Z1108 85)⟩,⟨Z1392,(R Z2588 u122 122),(R (R Z4070 u32 32) u96 96),Z1392⟩⟩,⟨⟨Z406,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2909,Z406⟩,⟨(R Z932 u81 81),Z2052,(R (R Z3233 u64 64) u191 191),(R Z932 u81 81)⟩,⟨(R u85 Z1168 85),Z2382,Z3746,(R u85 Z1168 85)⟩,⟨(R u126 Z1536 126),Z2644,Z4129,(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1728,(R (R Z2777 u53 53) u62 62),(R u65 Z65 65)⟩,⟨(R u12 Z516 12),(R u37 Z1908 37),(R u121 Z2941 121),(R u12 Z516 12)⟩,⟨Z989,Z2117,Z3321,Z989⟩,⟨(R u121 Z1268 121),Z2416,Z3945,(R u121 Z1268 121)⟩⟩,⟨⟨(R u12 Z146 12),(R Z1763 u97 97),(R Z2829 u53 53),(R u12 Z146 12)⟩,⟨Z651,(R u37 Z1973 37),(R u57 Z3012 57),Z651⟩,⟨(R u85 Z1060 85),Z2211,Z3521,(R u85 Z1060 85)⟩,⟨(R (R Z1362 u28 28) u155 155),(R u57 Z2490 57),Z4049,(R (R Z1362 u28 28) u155 155)⟩⟩,⟨⟨(R Z191 u76 76),Z1808,Z2869,(R Z191 u76 76)⟩,⟨Z898,Z2026,(R u121 Z3143 121),Z898⟩,⟨Z1129,(R u37 Z2287 37),Z3663,Z1129⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z2594,(R (R Z4078 u32 32) u96 96),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z1865,(R u57 Z2919 57),(R u65 Z447 65)⟩,⟨Z943,Z2057,Z3251,Z943⟩,⟨Z1182,Z2387,Z3816,Z1182⟩,⟨(R Z1547 u96 96),Z2676,Z4147,(R Z1547 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u15 Z1570 15),Z2686,(R u65 Z19 65)⟩,⟨(R u12 (R u10 Z463 10) 12),Z1870,(R u57 Z2925 57),(R u12 (R u10 Z463 10) 12)⟩,⟨(R Z959 u17 17),(R u57 Z2074 57),Z3261,(R Z959 u17 17)⟩,⟨Z1215,(R u15 Z2392 15),Z3823,Z1215⟩⟩,⟨⟨(R u1 Z92 1),Z1749,(R u126 Z2794 126),(R u1 Z92 1)⟩,⟨(R u12 Z521 12),(R u101 Z1937 101),(R u60 (R u57 Z2948 57) 60),(R u12 Z521 12)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2166 u74 74) u110 110) u122 122),Z3328,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1288,Z2437,(R (R Z4019 u32 32) u96 96),Z1288⟩⟩,⟨⟨(R u12 Z158 12),Z1775,Z2840,(R u12 Z158 12)⟩,⟨(R u10 Z689 10),(R u101 Z1998 101),(R u121 Z3037 121),(R u10 Z689 10)⟩,⟨(R u21 Z1078 21),Z2221,Z3557,(R u21 Z1078 21)⟩,⟨Z1372,(R (R Z2562 u52 52) u178 178),Z4056,Z1372⟩⟩,⟨⟨Z333,(R Z1815 u97 97),(R (R (R Z2885 u52 52) u64 64) u184 184),Z333⟩,⟨Z922,Z2034,(R u126 (R Z3206 u122 122) 126),Z922⟩,⟨(R u21 Z1142 21),Z2330,Z3689,(R u21 Z1142 21)⟩,⟨(R u85 Z1482 85),(R (R Z2618 u52 52) u179 179),Z4114,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨Z35,Z1592,(R Z2697 u124 124),Z35⟩,⟨(R u12 (R u10 Z473 10) 12),(R u101 Z1889 101),(R (R u57 Z2929 57) u185 185),(R u12 (R u10 Z473 10) 12)⟩,⟨Z970,(R u121 Z2093 121),(R u126 Z3293 126),Z970⟩,⟨Z1235,Z2399,Z3868,Z1235⟩⟩,⟨⟨(R u65 Z116 65),Z1753,(R Z2802 u117 117),(R u65 Z116 65)⟩,⟨Z532,(R u37 Z1959 37),(R u57 Z2955 57),Z532⟩,⟨Z1030,Z2170,Z3488,Z1030⟩,⟨(R Z1336 u122 122),Z2467,Z4033,(R Z1336 u122 122)⟩⟩,⟨⟨Z173,(R Z1788 u33 33),Z2850,Z173⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z2016,(R u121 Z3041 121),(R (R (R u15 Z749 15) u16 16) u143 143)⟩,⟨(R u85 Z1104 85),Z2254,Z3635,(R u85 Z1104 85)⟩,⟨Z1389,Z2579,(R (R Z4067 u32 32) u96 96),Z1389⟩⟩,⟨⟨Z402,Z1825,Z2906,Z402⟩,⟨Z927,Z2048,Z3211,Z927⟩,⟨(R u85 Z1159 85),Z2344,Z3697,(R u85 Z1159 85)⟩,⟨Z1496,Z2641,Z4123,Z1496⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1712,Z2765,(R u10 (R u1 Z44 1) 10)⟩,⟨Z512,Z1905,(R u121 Z2938 121),Z512⟩,⟨Z981,(R u121 Z2106 121),Z3317,Z981⟩,⟨(R u57 Z1251 57),Z2411,(R (R Z3903 u32 32) u96 96),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z128 65),Z1757,Z2815,(R u65 Z128 65)⟩,⟨(R (R Z560 u76 76) u79 79),(R u37 Z1970 37),(R u60 (R u57 Z3003 57) 60),(R (R Z560 u76 76) u79 79)⟩,⟨Z1040,(R (R Z2194 u44 44) u171 171),Z3506,Z1040⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z2485 u110 110),Z4042,(R (R Z1340 u74 74) u122 122)⟩⟩,⟨⟨Z180,Z1798,(R Z2856 u117 117),Z180⟩,⟨Z894,Z2022,(R u126 (R u121 Z3132 121) 126),Z894⟩,⟨(R u85 Z1109 85),Z2276,Z3645,(R u85 Z1109 85)⟩,⟨Z1393,(R Z2589 u122 122),(R (R Z4071 u32 32) u96 96),Z1393⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2910,(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z934 u81 81),Z2054,(R (R Z3234 u64 64) u191 191),(R Z934 u81 81)⟩,⟨(R u85 Z1169 85),Z2383,Z3756,(R u85 Z1169 85)⟩,⟨(R u126 Z1544 126),Z2645,Z4132,(R u126 Z1544 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1729,(R u126 Z2790 126),(R u65 Z67 65)⟩,⟨(R u15 (R u12 Z517 12) 15),(R u37 Z1910 37),(R u121 Z2942 121),(R u15 (R u12 Z517 12) 15)⟩,⟨Z990,(R u10 Z2124 10),Z3322,Z990⟩,⟨(R u121 Z1271 121),Z2420,(R (R Z3946 u32 32) u96 96),(R u121 Z1271 121)⟩⟩,⟨⟨(R u12 Z149 12),Z1765,(R Z2830 u53 53),(R u12 Z149 12)⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1974 37),(R u57 Z3013 57),(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1062 85),Z2217,Z3524,(R u85 Z1062 85)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u121 Z2516 121),(R (R Z4050 u32 32) u96 96),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨(R Z272 u5 5),Z1810,Z2875,(R Z272 u5 5)⟩,⟨Z899,Z2028,(R u121 Z3144 121),Z899⟩,⟨(R u21 Z1130 21),(R u101 Z2313 101),Z3665,(R u21 Z1130 21)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z2606,Z4103,(R (R (R Z1446 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z450 65),Z1866,(R u57 Z2921 57),(R u65 Z450 65)⟩,⟨Z944,Z2060,Z3257,Z944⟩,⟨Z1189,Z2388,Z3817,Z1189⟩,⟨Z1553,Z2677,Z4153,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1571,Z2689,(R u65 Z21 65)⟩,⟨(R u12 (R u10 Z470 10) 12),(R u37 Z1873 37),(R u57 Z2926 57),(R u12 (R u10 Z470 10) 12)⟩,⟨(R Z962 u17 17),(R u57 Z2076 57),Z3262,(R Z962 u17 17)⟩,⟨Z1218,Z2394,Z3825,Z1218⟩⟩,⟨⟨(R u1 Z102 1),Z1750,(R u126 Z2796 126),(R u1 Z102 1)⟩,⟨(R u12 Z522 12),(R u101 Z1941 101),(R u60 (R u57 Z2949 57) 60),(R u12 Z522 12)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R Z2167 u74 74) u122 122),Z3352,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u10 Z1296 10),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4025,(R u10 Z1296 10)⟩⟩,⟨⟨(R u12 Z159 12),Z1782,Z2841,(R u12 Z159 12)⟩,⟨Z700,(R u101 Z2000 101),(R u121 Z3038 121),Z700⟩,⟨(R u21 Z1080 21),Z2222,Z3613,(R u21 Z1080 21)⟩,⟨Z1375,(R (R Z2563 u52 52) u178 178),Z4058,Z1375⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1818,Z2887,(R (R Z352 u69 69) u79 79)⟩,⟨Z923,Z2042,(R u126 (R (R Z3207 u110 110) u122 122) 126),Z923⟩,⟨(R u21 Z1144 21),Z2333,Z3690,(R u21 Z1144 21)⟩,⟨(R u85 Z1488 85),(R (R Z2619 u52 52) u179 179),Z4115,(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1597,(R Z2698 u124 124),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u12 (R u10 Z474 10) 12),(R u101 Z1891 101),(R u121 Z2935 121),(R u12 (R u10 Z474 10) 12)⟩,⟨Z971,(R u121 Z2096 121),Z3298,Z971⟩,⟨(R u57 Z1239 57),(R u15 Z2401 15),Z3900,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z117 65),Z1754,Z2806,(R u65 Z117 65)⟩,⟨Z554,(R u37 Z1960 37),(R u60 (R u57 Z3000 57) 60),Z554⟩,⟨Z1036,(R (R Z2191 u44 44) u171 171),Z3495,Z1036⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z2482 u110 110),(R (R Z4035 u32 32) u96 96),(R (R Z1337 u74 74) u122 122)⟩⟩,⟨⟨Z174,(R Z1791 u33 33),Z2851,Z174⟩,⟨Z818,Z2017,Z3105,Z818⟩,⟨(R u85 Z1106 85),Z2260,Z3639,(R u85 Z1106 85)⟩,⟨Z1390,Z2580,(R (R Z4068 u32 32) u96 96),Z1390⟩⟩,⟨⟨Z404,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2907,Z404⟩,⟨Z929,Z2050,Z3231,Z929⟩,⟨(R u85 Z1166 85),(R Z2353 u62 62),Z3703,(R u85 Z1166 85)⟩,⟨Z1500,Z2642,Z4125,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1724,Z2766,(R u1 Z45 1)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u37 Z1906 37),(R u121 Z2939 121),(R u15 (R u12 Z513 12) 15)⟩,⟨Z982,(R u121 Z2109 121),Z3318,Z982⟩,⟨(R Z1256 u17 17),Z2413,Z3909,(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),Z1758,Z2823,(R u65 Z129 65)⟩,⟨(R u12 (R u10 Z567 10) 12),(R u37 Z1971 37),(R u57 Z3010 57),(R u12 (R u10 Z567 10) 12)⟩,⟨(R u21 Z1046 21),(R (R Z2195 u44 44) u171 171),Z3517,(R u21 Z1046 21)⟩,⟨Z1341,(R Z2487 u110 110),Z4043,Z1341⟩⟩,⟨⟨Z183,Z1799,Z2859,Z183⟩,⟨Z896,Z2023,(R u126 (R u121 Z3137 121) 126),Z896⟩,⟨(R u85 Z1111 85),(R u37 Z2278 37),Z3651,(R u85 Z1111 85)⟩,⟨Z1422,(R Z2591 u122 122),(R (R Z4072 u32 32) u96 96),Z1422⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z1849,Z2911,(R u10 (R u1 Z415 1) 10)⟩,⟨Z936,Z2055,(R (R Z3235 u64 64) u191 191),Z936⟩,⟨(R u85 Z1170 85),Z2385,Z3810,(R u85 Z1170 85)⟩,⟨(R u126 Z1545 126),Z2646,Z4134,(R u126 Z1545 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1732,Z2791,(R u65 Z71 65)⟩,⟨(R u15 (R u12 Z518 12) 15),(R u37 Z1911 37),(R u121 Z2943 121),(R u15 (R u12 Z518 12) 15)⟩,⟨Z995,(R u10 Z2135 10),Z3323,Z995⟩,⟨(R u121 Z1274 121),Z2425,Z3951,(R u121 Z1274 121)⟩⟩,⟨⟨(R u12 Z150 12),Z1770,Z2837,(R u12 Z150 12)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1983 u167 167),(R u57 Z3014 57),(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1066 85),Z2218,Z3525,(R u85 Z1066 85)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4053,(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨Z284,Z1811,(R (R (R Z2880 u52 52) u64 64) u184 184),Z284⟩,⟨(R Z904 u17 17),Z2029,(R u121 Z3150 121),(R Z904 u17 17)⟩,⟨(R u21 Z1131 21),(R u101 Z2320 101),Z3666,(R u21 Z1131 21)⟩,⟨(R u21 Z1458 21),Z2613,Z4105,(R u21 Z1458 21)⟩⟩,⟨⟨(R Z455 u74 74),Z1867,(R u57 Z2922 57),(R Z455 u74 74)⟩,⟨Z945,Z2064,Z3258,Z945⟩,⟨Z1195,(R u15 Z2389 15),Z3818,Z1195⟩,⟨(R u15 Z1565 15),Z2680,Z4164,(R u15 Z1565 15)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
