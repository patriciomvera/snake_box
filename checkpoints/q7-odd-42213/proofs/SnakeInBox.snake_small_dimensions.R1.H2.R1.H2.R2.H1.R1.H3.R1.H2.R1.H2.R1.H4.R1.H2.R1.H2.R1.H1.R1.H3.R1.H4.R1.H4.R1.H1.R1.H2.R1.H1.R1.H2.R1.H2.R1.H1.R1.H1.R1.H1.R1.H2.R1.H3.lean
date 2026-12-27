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
private def s2755308 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 109961632350236) (lf 155655) (lf 155655)) (lf 1433763) (lf 647245) (lf 62129722662957)) (node (node (lf 110512261177481) (lf 116560447045686) (lf 110512261177481) (lf 110512261177481)) (lf 8855234388183685070992) (lf 123709085573321) (lf 958547)) (node (lf 712727) (lf 16980091067) (lf 119311441764553) (lf 69827243532351)) (node (lf 99517413531813) (lf 11953940565911115702276) (lf 1013431976446263456) (lf 3350935))) (node (node (node (lf 106501) (lf 1597475) (lf 106501) (lf 106501)) (lf 15906250925) (lf 7315497029) (lf 9298240007368015970476)) (node (node (lf 113811198713999) (lf 2064579) (lf 113811198713999) (lf 113811198713999)) (lf 522450545680990244) (lf 8855378520966094717072) (lf 2023603)) (node (lf 180232) (lf 69823216705591) (lf 16846119067) (lf 9408965512754617893054)) (node (lf 30239321546759) (lf 56630151028807) (lf 4280131069392286416932) (lf 3178833))) (node (node (node (lf 1543626759) (lf 16107044899) (lf 1543626759) (lf 1543626759)) (lf 12819243183) (lf 7449731143) (lf 140203907735759)) (node (node (lf 1204243) (lf 131955623329876) (lf 1204243) (lf 1204243)) (lf 100617327796375) (lf 8043744303020015894674) (lf 974903)) (node (lf 6375858203) (lf 12819308721) (lf 69825498701903) (lf 3252619)) (node (lf 127005875298439) (lf 127008023109831) (lf 531485236082262054) (lf 3244397))) (node (node (node (lf 1140924423) (lf 16912810024) (lf 1140924423) (lf 1140924423)) (lf 11216124826914795126800) (lf 8781650092566125265038) (lf 62129722499121)) (node (node (lf 5704687635) (lf 126459138850916) (lf 5704687635) (lf 5704687635)) (lf 4228341811) (lf 531476438915366934) (lf 8523833403)) (node (lf 1368227) (lf 1153025970560958624) (lf 140202699579599) (lf 3211559)) (node (lf 6789194545579406164104) (lf 114912455614661) (lf 128108608430249) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 125354795368476) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 1679555) (lf 1639370194458083372)) (node (node (lf 1155085) (lf 126456051843126) (lf 1155085) (lf 1155085)) (lf 3557187603) (lf 123709085573265) (lf 974931)) (node (lf 3691175955) (lf 12685058205) (lf 123159866687688) (lf 572024230804963390)) (node (lf 125906229469349) (lf 125908377215173) (lf 1153045214162190496) (lf 3293509))) (node (node (node (lf 9463472261) (lf 14227767331) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 14027432133) (lf 62129856897103)) (node (node (lf 1187857) (lf 123158724870216) (lf 1187857) (lf 1187857)) (lf 101167217918116) (lf 5839167571) (lf 1859795)) (node (lf 120407060603027) (lf 8523341879) (lf 53332555767885) (lf 141304358904033)) (node (lf 56628540137479) (lf 56629748359175) (lf 128108474179749) (lf 3342673))) (node (node (node (lf 4765048839) (lf 17046683683) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 7449731087) (lf 140203773452463)) (node (node (lf 679955) (lf 125358687682646) (lf 679955) (lf 679955)) (lf 9076653869361651925142) (lf 6241820741) (lf 7986798679)) (node (lf 51681207435278) (lf 17248542881) (lf 6376087639) (lf 3350935)) (node (lf 1384489) (lf 7896134315035445444742) (lf 131407143297191) (lf 3211631))) (node (node (node (lf 4899020805) (lf 109963242962996) (lf 4899020805) (lf 4899020805)) (lf 11879702673) (lf 62128917192783) (lf 62129655382064)) (node (node (lf 434181) (lf 139653278580836) (lf 434181) (lf 434181)) (lf 12685107355) (lf 122610110881991) (lf 17114816731)) (node (lf 29140078370853) (lf 1728707) (lf 1843297) (lf 3162411)) (node (lf 8560118009301034123400) (lf 128106595147913) (lf 132506789159081) (lf 123154966773776)))) (node (node (node (node (lf 1335431) (lf 16912711708) (lf 1335431) (lf 1335431)) (lf 3288702989) (lf 1794255) (lf 139104396091597)) (node (node (lf 112710479126669) (lf 139650191573046) (lf 112710479126669) (lf 112710479126669)) (lf 12282405043) (lf 132506252353741) (lf 1007667)) (node (lf 5838659591) (lf 16980091037) (lf 6241869907) (lf 141304358985967)) (node (lf 125906229436549) (lf 125907840311429) (lf 15504023779) (lf 3227975))) (node (node (node (lf 13221601413) (lf 15033172003) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 13758931085) (lf 69826438291535)) (node (node (lf 360314359609655304) (lf 131954818023496) (lf 360314359609655304) (lf 360314359609655304)) (lf 34638307581975) (lf 5839151123) (lf 958565)) (node (lf 1286173) (lf 12819292335) (lf 12839352759550854397980) (lf 17249050865)) (node (lf 100617059377319) (lf 12027736546106405347334) (lf 1044961022799544484) (lf 3244381))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 16040730831) (lf 9372026984762366017710)) (node (node (lf 14161207443) (lf 16913186902) (lf 14161207443) (lf 14161207443)) (lf 12416639157) (lf 118761551708356) (lf 17114783959)) (node (lf 15100813457) (lf 12685025441) (lf 8523604055) (lf 3277077)) (node (lf 26940786647049) (lf 1646665) (lf 9076843046387410583718) (lf 3252619))) (node (node (node (lf 4899282953) (lf 125356405981236) (lf 4899282953) (lf 4899282953)) (lf 97318390276241) (lf 62128917192781) (lf 141303419314385)) (node (node (lf 5704687621) (lf 139653412798566) (lf 5704687621) (lf 5704687621)) (lf 12550824091) (lf 122609976533143) (lf 139105067180221)) (node (lf 55528894308389) (lf 55530505183301) (lf 6510329948) (lf 3309867)) (node (lf 483373) (lf 128107668971721) (lf 1080992019110232232) (lf 16912613392)))) (node (node (node (node (lf 873787397950718084) (lf 12080021539) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 5436448837) (lf 139104127590573)) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (lf 12282388627) (lf 123709085524113) (lf 4501537042519412064306)) (node (lf 118209782145159) (lf 139100905906333) (lf 14967070931) (lf 9445881521099734106302)) (node (lf 8412526040113556504708) (lf 8412670170696942895236) (lf 59930162274341) (lf 3244363))) (node (node (node (lf 1006706695) (lf 15435874339) (lf 1006706695) (lf 1006706695)) (lf 4228243495) (lf 5436465223) (lf 13503584176538181550126)) (node (node (lf 7674638247921714299016) (lf 123159530176596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 531454995955236886) (lf 14295916691) (lf 7852564533)) (node (lf 87971467575436) (lf 140200551833775) (lf 6510338139) (lf 3162371)) (node (lf 127004935774343) (lf 113812943986823) (lf 61029808365639) (lf 3195235))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 62125695672361) (lf 13893165199) (lf 1974385)) (node (node (lf 237587) (lf 15772418144) (lf 237587) (lf 237587)) (lf 101717040857256) (lf 52232641470535) (lf 16577650871)) (node (lf 319523) (lf 855787295642878112) (lf 123710025162959) (lf 3227941)) (node (lf 26391030824968) (lf 43985364631620) (lf 128108608659657) (lf 10939924496))) (node (node (node (lf 110512261111943) (lf 16912908340) (lf 110512261111943) (lf 110512261111943)) (lf 11879653521) (lf 62127843385361) (lf 9445818464107209818288)) (node (node (lf 3691175955) (lf 16913399920) (lf 3691175955) (lf 3691175955)) (lf 1423171021246464028) (lf 9076770979996205891734) (lf 140754468946108)) (node (lf 55528894275589) (lf 55531042086981) (lf 123710025113761) (lf 3309873)) (node (lf 1433773) (lf 8560226109437932765320) (lf 1925347) (lf 92369446043676))))) (node (node (node (node (node (lf 286727) (lf 116558702215196) (lf 286727) (lf 286727)) (lf 1532079) (lf 745551) (lf 62129722466349)) (node (node (lf 756683911430455428) (lf 117659958689846) (lf 756683911430455428) (lf 756683911430455428)) (lf 1466419) (lf 132505178595529) (lf 958515)) (node (lf 3691175943) (lf 139100906021045) (lf 123709622509769) (lf 69826438225983)) (node (lf 95119098552453) (lf 117111747322053) (lf 1153045214564909216) (lf 3178821))) (node (node (node (lf 303109) (lf 1597603) (lf 303109) (lf 303109)) (lf 12684992677) (lf 5167947789) (lf 9298226494919463764140)) (node (node (lf 95667176464518) (lf 17047249022) (lf 95667176464518) (lf 95667176464518)) (lf 103916265447589) (lf 8855446076609906933904) (lf 2056419)) (node (lf 1269787) (lf 8523341883) (lf 1126021967331868826) (lf 141304359002353)) (node (lf 56628540153895) (lf 43435608825863) (lf 522476937181429796) (lf 3211601))) (node (node (node (lf 2617368583) (lf 16107462768) (lf 2617368583) (lf 2617368583)) (lf 16040468655) (lf 5302181903) (lf 140203907735727)) (node (node (lf 188435) (lf 16913170516) (lf 188435) (lf 188435)) (lf 105015642742935) (lf 1744981) (lf 8523800679)) (node (lf 6375858199) (lf 12819308705) (lf 6510338127) (lf 3260675)) (node (lf 6715398561535624495238) (lf 118211393151111) (lf 531481387455791142) (lf 3309933))) (node (node (node (lf 2751537159) (lf 139649252048936) (lf 2751537159) (lf 2751537159)) (lf 11879702697) (lf 1712209) (lf 62129789829200)) (node (node (lf 237573) (lf 15772450916) (lf 237573) (lf 237573)) (lf 8254906427) (lf 531472590289027094) (lf 17114833147)) (node (lf 1466531) (lf 1153024871049330848) (lf 1008928926708973774) (lf 3227943)) (node (lf 8560118009301034123428) (lf 119310502125765) (lf 132506789388489) (lf 109960827043856)))) (node (node (node (node (lf 1335429) (lf 126454307012636) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 1794253) (lf 139104396091621)) (node (node (lf 9887797121271134789636) (lf 15772074038) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3959873587) (lf 123709085556937) (lf 974899)) (node (lf 5838659603) (lf 16980091061) (lf 123159866671304) (lf 572024230268092478)) (node (lf 125905424130181) (lf 117111478853765) (lf 1859683) (lf 3342661))) (node (node (node (lf 11074084997) (lf 14228414548) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 15906513101) (lf 62129856897071)) (node (node (lf 44533509398537) (lf 125357748158536) (lf 44533509398537) (lf 44533509398537)) (lf 103366241173668) (lf 6107603027) (lf 1859763)) (node (lf 120409073868947) (lf 8523341871) (lf 53332555767837) (lf 17249067249)) (node (lf 88858040197222780681601030) (lf 56630687948871) (lf 130307497435301) (lf 3162451))) (node (node (node (lf 9597689991) (lf 17046986878) (lf 9597689991) (lf 9597689991)) (lf 12819226767) (lf 4058707078566841466894) (lf 131407143362735)) (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 9076626847213796245654) (lf 522468140014780484) (lf 7986798647)) (node (lf 10805813393) (lf 12685090993) (lf 8523604059) (lf 3178761)) (node (lf 26940786663461) (lf 8486430125394151096454) (lf 9076870068535266394310) (lf 3244399))) (node (node (node (lf 2751602697) (lf 116560312827956) (lf 2751602697) (lf 2751602697)) (lf 16174686383) (lf 53331750412305) (lf 141303419363565)) (node (node (lf 696325) (lf 15772467302) (lf 696325) (lf 696325)) (lf 16845873339) (lf 122610110881943) (lf 17114816699)) (node (lf 24741763391493) (lf 1859779) (lf 53332690051153) (lf 3195179)) (node (lf 8560118009301034107016) (lf 119311039013061) (lf 1080992019110461640) (lf 125353990062096)))) (node (node (node (node (lf 1597575) (lf 139648446742556) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 1794243) (lf 139104396091565)) (node (node (lf 774704907479523460) (lf 13423370312) (lf 774704907479523460) (lf 774704907479523460)) (lf 12550840499) (lf 123709085556881) (lf 811091)) (node (lf 5838921751) (lf 103915996946589) (lf 8255152219) (lf 141304358953199)) (node (lf 6641602578041397330052) (lf 125908377182341) (lf 8634112179769926238370) (lf 3342663))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 15906480269) (lf 69826438291503)) (node (node (lf 114910844559501) (lf 16913072200) (lf 114910844559501) (lf 114910844559501)) (lf 279253416822489110) (lf 12470404365078758055954) (lf 958549)) (node (lf 6241361947) (lf 17114325175) (lf 1826911) (lf 17249050849)) (node (lf 127005338443943) (lf 12027736550504854511622) (lf 1062975421309026468) (lf 3277149))) (node (node (node (lf 10134610055) (lf 109962437656616) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 14027448463) (lf 8855513644349823500462)) (node (node (lf 12013756563) (lf 139652339056726) (lf 12013756563) (lf 12013756563)) (lf 101717107974313) (lf 14295908548) (lf 17114783927)) (node (lf 123156108116112) (lf 12416589985) (lf 8523604047) (lf 3277083)) (node (lf 26391030841380) (lf 44535120453701) (lf 9076870068535266164902) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 126455917625396) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030833321) (lf 53331750395921) (lf 9445818464107210014928)) (node (node (lf 10182981059645553131524) (lf 16108052592) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 16845856923) (lf 9076798002144061571270) (lf 141304224653501)) (node (lf 55528088969221) (lf 55531042054213) (lf 6510329936) (lf 3326251)) (node (lf 385059) (lf 128107668906121) (lf 1080992018976014504) (lf 139647641436176)))) (node (node (node (node (lf 1089541) (lf 12080930868) (lf 1089541) (lf 1089541)) (lf 3984766962290204639244) (lf 6241787981) (lf 130307497500845)) (node (node (lf 1140973575) (lf 15302418532) (lf 1140973575) (lf 1140973575)) (lf 6863008549520194945170) (lf 132505178546321) (lf 2056439)) (node (lf 100065692762246) (lf 9298010295745849426076) (lf 16846151899) (lf 9445881521099733975230)) (node (lf 1368103) (lf 8412670172895966150788) (lf 522476937181675588) (lf 3260747))) (node (node (node (lf 1543577607) (lf 15436374118) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 6376005711) (lf 140203907735783)) (node (node (lf 7674638256168252850316) (lf 125358553464916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 531458844581478422) (lf 14698602707) (lf 1040503)) (node (lf 103364831715482) (lf 1144019321196298414) (lf 53332690001999) (lf 3187075)) (node (lf 100617059360903) (lf 127008023060679) (lf 61029808365607) (lf 3342691))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 16040845519) (lf 62129856946257)) (node (node (lf 434195) (lf 131956428636256) (lf 434195) (lf 434195)) (lf 1531963) (lf 52232641372183) (lf 1144050110474928310)) (node (lf 417827) (lf 1153025970829459632) (lf 140202833862871) (lf 3260709)) (node (lf 101716705222821) (lf 40136872591368) (lf 128108608659625) (lf 92368640737296))) (node (node (node (lf 92918464454789) (lf 139650057355316) (lf 92918464454789) (lf 92918464454789)) (lf 16174686377) (lf 62128917192721) (lf 9445818464106941382832)) (node (node (lf 5838659603) (lf 139654083887216) (lf 5838659603) (lf 5838659603)) (lf 1423171021246398492) (lf 9076798002144061472918) (lf 139105000063164)) (node (lf 88253503491431971867082756) (lf 55531042021381) (lf 141302345490593) (lf 3227955)) (node (lf 1417379) (lf 8560262138234951729288) (lf 2056427) (lf 98966515908636))))) (node (node (node (node (node (lf 1161947396767268868) (lf 117658213859356) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1925295) (lf 181425459019852) (lf 59930162339885)) (node (node (lf 900799099506311300) (lf 123157516910646) (lf 900799099506311300) (lf 900799099506311300)) (lf 3691421747) (lf 114912858284177) (lf 1007735)) (node (lf 5838659591) (lf 139100906021021) (lf 123709622493385) (lf 572024230805094494)) (node (lf 125905692598437) (lf 125907840344261) (lf 1153045214564843680) (lf 3195205))) (node (node (node (lf 565253) (lf 13422362659) (lf 565253) (lf 565253)) (lf 11611185293) (lf 7315628109) (lf 1957999)) (node (node (lf 113259362508934) (lf 116561655005256) (lf 113259362508934) (lf 113259362508934)) (lf 846777897163571364) (lf 8855446076609772716176) (lf 2056403)) (node (lf 10404369013426366930962) (lf 4228309039) (lf 53332555817045) (lf 141304359002337)) (node (lf 56627600613383) (lf 56630687899719) (lf 130307766132933) (lf 3244369))) (node (node (node (lf 2617434119) (lf 2064419) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 7449862223) (lf 132507191861423)) (node (node (lf 221203) (lf 139652204838996) (lf 221203) (lf 221203)) (lf 7010591510958326464662) (lf 51132995625029) (lf 8523800663)) (node (lf 51678791516174) (lf 12819243169) (lf 8523620447) (lf 3293443)) (node (lf 8486285992611741450374) (lf 127007486173319) (lf 531485236082032678) (lf 3342701))) (node (node (node (lf 4899020807) (lf 100067638165556) (lf 4899020807) (lf 4899020807)) (lf 97318524493969) (lf 53331750412361) (lf 62129789829168)) (node (node (lf 434205) (lf 131956697071716) (lf 434205) (lf 434205)) (lf 12819341499) (lf 531476438915268630) (lf 16980599003)) (node (lf 1859747) (lf 1614019) (lf 1144037465621479630) (lf 3309863)) (node (lf 8560081976655523119240) (lf 128106595147973) (lf 132506789388457) (lf 116557896908816)))) (node (node (node (node (lf 1597573) (lf 15771861020) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 1925325) (lf 132507057823949)) (node (node (lf 86321394720901) (lf 131953610063926) (lf 86321394720901) (lf 86321394720901)) (lf 3691405331) (lf 132505178579145) (lf 1007715)) (node (lf 47832446984211) (lf 12684992669) (lf 1794139) (lf 572022031244836926)) (node (lf 125906229502117) (lf 125907571875973) (lf 6913040483) (lf 3162439))) (node (node (node (lf 13221568645) (lf 14362001443) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488437388) (lf 14027432077) (lf 69826572574799)) (node (node (lf 360297316978098184) (lf 126457259802696) (lf 360297316978098184) (lf 360297316978098184)) (lf 103366442524836) (lf 5704933395) (lf 1728691)) (node (lf 102265051635858) (lf 12819325111) (lf 53332555702301) (lf 17249067233)) (node (lf 88859811084653856798556166) (lf 56630687883271) (lf 1062977070778040516) (lf 3277139))) (node (node (node (lf 10134560903) (lf 98967321215016) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 14027448519) (lf 140203773255855)) (node (node (lf 10403111059) (lf 15772336214) (lf 10403111059) (lf 10403111059)) (lf 9076653869361651826838) (lf 118761551708356) (lf 7986667575)) (node (lf 123705863938193) (lf 12685090977) (lf 69825364418639) (lf 3211529)) (node (lf 22542605918217) (lf 8486466154191170060422) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 4899086345) (lf 117659824472116) (lf 4899086345) (lf 4899086345)) (lf 132503030849681) (lf 53331750395977) (lf 132507192107185)) (node (node (lf 696373) (lf 131956831289446) (lf 696373) (lf 696373)) (lf 12819325083) (lf 119311441649815) (lf 16846119099)) (node (lf 55528357437477) (lf 1613893) (lf 53332622934096) (lf 3244331)) (node (lf 385069) (lf 128107668906181) (lf 1080992019110461608) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 11274616867) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 1053962173398220994) (lf 132507057627309)) (node (node (lf 918828891648401540) (lf 14228676692) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 132505178579089) (lf 811059)) (node (lf 47832446984199) (lf 139100905971885) (lf 6241869851) (lf 141304358756543)) (node (lf 8412490009117514285188) (lf 7822338331541218279556) (lf 1876069) (lf 3162443))) (node (node (node (lf 882795696314450053) (lf 15301640227) (lf 882795696314450053) (lf 882795696314450053)) (lf 3288719375) (lf 1062963875027648652) (lf 13503521126143398363182)) (node (node (lf 6493974569610265067656) (lf 139651399532616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 531458844581576742) (lf 14430150867) (lf 958517)) (node (lf 6241361933) (lf 17114325167) (lf 53332690034775) (lf 17248952545)) (node (lf 100616656707719) (lf 118211393167559) (lf 1062977070777794724) (lf 3342685))) (node (node (node (lf 11208351879) (lf 116559507521576) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 14966972615) (lf 9372026984762365821102)) (node (node (lf 14161240211) (lf 125359358771296) (lf 14161240211) (lf 14161240211)) (lf 12416639145) (lf 14497259716) (lf 16577781975)) (node (lf 1335331) (lf 17248493745) (lf 123710025195735) (lf 3326235)) (node (lf 22542538801160) (lf 44535120453641) (lf 9076870067985174806694) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 15772057652) (lf 92918464454791) (lf 92918464454791)) (lf 11879686289) (lf 62128917192777) (lf 9445818464107210014896)) (node (node (lf 1237015) (lf 2064619) (lf 1237015) (lf 1237015)) (lf 9224227824150620029082) (lf 8191327264458147414166) (lf 140754468946156)) (node (lf 55528894341157) (lf 46734143692805) (lf 6510313552) (lf 3178801)) (node (lf 483363) (lf 8560262142083443769540) (lf 1941739) (lf 10469269532)))) (node (node (node (node (lf 73733) (lf 12214255651) (lf 73733) (lf 73733)) (lf 11879686309) (lf 7315529805) (lf 139104127393965)) (node (node (lf 96216999387271) (lf 15436636262) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 132506252353681) (lf 2023651)) (node (lf 117657878806662) (lf 1564735) (lf 14967070875) (lf 9445881521099197104318)) (node (lf 30239724216359) (lf 1630279) (lf 522476937181675556) (lf 3293515))) (node (node (node (lf 2617319431) (lf 1925155) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 7449747535) (lf 132507192058063)) (node (node (lf 7674638256168252850312) (lf 126458065109076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105015777091751) (lf 14430134419) (lf 974951)) (node (lf 103364630364300) (lf 12819341489) (lf 69825498701911) (lf 3195139)) (node (lf 127005875364007) (lf 118210990497927) (lf 61029808136231) (lf 3178861))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (lf 11215841098488869093392) (lf 14966972559) (lf 62129856946225)) (node (node (lf 696339) (lf 16913268832) (lf 696339) (lf 696339)) (lf 4228358203) (lf 531476438915366982) (lf 2056315)) (node (lf 811043) (lf 1153025970829459616) (lf 140202833862863) (lf 3309861)) (node (lf 101716168319113) (lf 43985364631560) (lf 132506789404873) (lf 98965710602256))) (node (node (node (lf 110510650499205) (lf 13087719478) (lf 110510650499205) (lf 110510650499205)) (lf 132503030800529) (lf 101553310987325458780586000) (lf 9445818463007429755056)) (node (node (lf 188423) (lf 17047715966) (lf 188423) (lf 188423)) (lf 12685107381) (lf 9076798001593970114710) (lf 140754468831420)) (node (lf 88255274378863047984037892) (lf 11953868503918762827780) (lf 123709622460577) (lf 3178813)) (node (lf 1532077) (lf 8560262142083443769480) (lf 1941613) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 1695949) (lf 1639371844329504812)) (node (node (lf 900812293645844612) (lf 125356540198966) (lf 900812293645844612) (lf 900812293645844612)) (lf 3959857203) (lf 132506252353743) (lf 974947)) (node (lf 5838921751) (lf 12685058221) (lf 119311374647496) (lf 572024230805094462)) (node (lf 99517145063557) (lf 112713432342661) (lf 9445746397715736690848) (lf 3227973))) (node (node (node (lf 4630814725) (lf 13423108168) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 6241755149) (lf 69826572574823)) (node (node (lf 113261375774854) (lf 117661166649416) (lf 113261375774854) (lf 113261375774854)) (lf 103366442524850) (lf 1728595) (lf 2056371)) (node (lf 102814874558611) (lf 69823216672815) (lf 53332555816989) (lf 17249067261)) (node (lf 56628540203047) (lf 47833655336967) (lf 130307766132901) (lf 3293521))) (node (node (node (lf 4764917767) (lf 2064547) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 6375989263) (lf 140203773452495)) (node (node (lf 417811) (lf 123159664394326) (lf 417811) (lf 417811)) (lf 9076653869361651925158) (lf 6241820755) (lf 8523800631)) (node (lf 51681207468054) (lf 17248542897) (lf 69825364451415) (lf 3326211)) (node (lf 8486322024707295297670) (lf 127008023044231) (lf 128108608413863) (lf 3162479))) (node (node (node (lf 2751537157) (lf 13087703092) (lf 2751537157) (lf 2751537157)) (lf 132503030849705) (lf 62127843434569) (lf 62129789599792)) (node (node (lf 696349) (lf 16913301604) (lf 696349) (lf 696349)) (lf 12685107379) (lf 122610110882003) (lf 16980598971)) (node (lf 1351717) (lf 1630403) (lf 1144036915530088654) (lf 3326247)) (node (lf 8560118005452542083208) (lf 128107668906183) (lf 128108474212521) (lf 117657408552976)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 1695939) (lf 132507057823917)) (node (node (lf 95118293082253) (lf 16912924726) (lf 95118293082253) (lf 95118293082253)) (lf 92484965266054652776169490) (lf 114912724066449) (lf 1007699)) (node (lf 3691175943) (lf 16980091053) (lf 6376104027) (lf 4686022498755334094910)) (node (lf 125905692565637) (lf 125908377247941) (lf 1594330349893869602) (lf 3211591))) (node (node (node (lf 11074117765) (lf 14362632278) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 15906480325) (lf 69826572574767)) (node (node (lf 360314359609671688) (lf 15772221512) (lf 360314359609671688) (lf 360314359609671688)) (lf 1499191) (lf 6107619411) (lf 1126035161941164210)) (node (lf 119859250946194) (lf 17114325179) (lf 12839366271999406604316) (lf 141304224686305)) (node (lf 88859811120685952352403462) (lf 12027664488512367419398) (lf 1062977070778040484) (lf 3178845))) (node (node (node (lf 11208302727) (lf 100066832859176) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 14966989007) (lf 9372026984762366017742)) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (lf 9076653868811560468630) (lf 14497259730) (lf 17114783975)) (node (lf 15100813469) (lf 17248526521) (lf 6376054863) (lf 3326221)) (node (lf 26940786663433) (lf 8486466157489704943750) (lf 8781695141208057757862) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 123157382692916) (lf 40134926016521) (lf 40134926016521)) (lf 11879686313) (lf 62127843418185) (lf 141303419363537)) (node (node (lf 5704687645) (lf 16913317990) (lf 5704687645) (lf 5704687645)) (lf 16845889723) (lf 135804250415255) (lf 9372081034554964132026)) (node (lf 29139809902597) (lf 46734412161093) (lf 53332622934096) (lf 3260715)) (node (lf 368675) (lf 119310502109321) (lf 1049465172316979368) (lf 131951059927056)))) (node (node (node (node (lf 1597587) (lf 11275624488) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 1679437) (lf 139104127590605)) (node (node (lf 918828892453707908) (lf 14362894422) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550856883) (lf 132506252353737) (lf 679987)) (node (lf 118209782145171) (lf 139100905971869) (lf 6376087635) (lf 9445881521099734106334)) (node (lf 8412526037914533249156) (lf 8412634141899923931268) (lf 59930162520101) (lf 3195211))) (node (node (node (lf 1105927) (lf 15302156388) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 1695823) (lf 13503584177088541343790)) (node (node (lf 7674566190327676371080) (lf 117661971955796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 531458844581576726) (lf 14698586323) (lf 7852564565)) (node (lf 414364153013288972) (lf 140200551866551) (lf 69825498701915) (lf 1157564759124345056)) (node (lf 127005875314855) (lf 127007486189767) (lf 1892455) (lf 3318163))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 26941055115281) (lf 16040714439) (lf 9372022478413690945710)) (node (node (lf 945853788618670227) (lf 126458870415456) (lf 945853788618670227) (lf 945853788618670227)) (lf 12416622761) (lf 1761367) (lf 16577781943)) (node (lf 303139) (lf 17248493729) (lf 140202833862875) (lf 3178789)) (node (lf 26391030841352) (lf 44535120437257) (lf 132506789404901) (lf 85771570872336))) (node (node (node (lf 110510650499207) (lf 131953475846196) (lf 110510650499207) (lf 110510650499207)) (lf 16174686381) (lf 53331750363153) (lf 8892402629997261095088)) (node (node (lf 188435) (lf 17047576702) (lf 188435) (lf 188435)) (lf 1548349) (lf 9076798002144061571222) (lf 1153060609606910140)) (node (lf 55528357404677) (lf 55530236715013) (lf 123710025179297) (lf 3211569)) (node (lf 1342104577880981538) (lf 7969930299079227113608) (lf 1958123) (lf 10940022812)))) (node (node (node (node (lf 2483101701) (lf 12215148598) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 6241755205) (lf 8855504637150434525356)) (node (node (lf 113809185431687) (lf 16107724912) (lf 113809185431687) (lf 113809185431687)) (lf 4094074917) (lf 8855446076609906966728) (lf 2023635)) (node (lf 188425) (lf 4228341815) (lf 14698569883) (lf 9445881518900173848766)) (node (lf 56628003282983) (lf 47834058006599) (lf 522473088689405988) (lf 3342667))) (node (node (node (lf 4764803079) (lf 1925283) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 6375989319) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 15772319828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107859607) (lf 14698569875) (lf 974935)) (node (lf 103364831715468) (lf 12819341473) (lf 6510338135) (lf 3227907)) (node (lf 127005338427527) (lf 127007083520135) (lf 531485236082262086) (lf 3195245))) (node (node (node (lf 1122313) (lf 131952670539816) (lf 1122313) (lf 1122313)) (lf 11216124826914795126824) (lf 16040714383) (lf 62129856716849)) (node (node (lf 3557007379) (lf 139653010145376) (lf 3557007379) (lf 3557007379)) (lf 4094124083) (lf 423386199232135190) (lf 8523833435)) (node (lf 1351843) (lf 1153025970829394080) (lf 140202699612375) (lf 3326245)) (node (lf 128105521160357) (lf 43985364615176) (lf 132506789404841) (lf 100065222246416))) (node (node (node (lf 110512261111941) (lf 109963377180726) (lf 110512261111941) (lf 110512261111941)) (lf 16174686353) (lf 101553901283135817486237712) (lf 1007733)) (node (lf 450583) (lf 12685107357) (lf 123709622509781) (lf 2089087)) (node (lf 88255274414894044026257412) (lf 11953940561512800755716) (lf 1153045214564909264) (lf 3277117)) (node (lf 1925293) (lf 8560262142083443753096) (lf 62129722662989) (lf 13087506460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13721f8c3f1093d 0x1a8416648ff874a 0xa4416442c5858a 0x24060c382ac859b) (w 0x822481c4a909c1 0x1c22482c32f066a 0x137a483c6890d1e 0x25226fc4e50d12)) (q (w 0x14fc26f44e58862 0x1b442b084f29213 0x170c34a82b89217 0x243e1d284de921b) (w 0x7dc193819d0569 0x1d043ab876d02fa 0x1439c873f0e76 0x1aac2e649118d8e))) (q (q (w 0x189c38349138d42 0x1a7c3528716922b 0x246625b84ce922f 0x4e409f82e9025d) (w 0x246e34882b68273 0x1a5c270491d8e12 0x1a94267491f8d16 0xada491c6f51243)) (q (w 0x249e0898925850a 0x13da494c6e30de9 0x44c271492b8da2 0x24be254892d8d9a) (w 0x13d627a869f09f5 0x134227dc559076a 0x40448449318716 0x21e430588709213)))) (q (q (q (w 0x182c45d493390ee 0x1bd249ac8c11186 0x16342df49378d36 0x1b8c39386f89273) (w 0x24f63ea87969277 0x24ea49fc6e30df1 0x1a4c2cf49418616 0x1b540db85d09287)) (q (w 0xeec2e849458776 0x25261dd84f8928f 0x13744a5c68f0e09 0x253e1c184cc929b) (w 0x13d24a8c6e30ded 0x24fa4a9c55b077a 0x9bc10449558e4a 0x22fc48288c492af))) (q (q (w 0xe0c26a49599056 0x25762fe86fa92b7 0x1e724afc60b0df9 0x7dc20287710f6e) (w 0x17dc321820892c3 0x259614a82a692c7 0x112622184491299 0x624a6c27b06b5)) (q (w 0xc741644967877a 0x25ae18586f892d3 0x1dce0fb87490ee5 0xb224b6c4b5099d) (w 0x24141ad496f8da6 0x167a4b8c30b0302 0xc5c37c49738d2a 0x25de373820892eb))))) (q (q (q (q (w 0x1bf24bcc21d0411 0xc5c153497b8c22 0x25fe0d882c492fb 0x259a19bc3370411) (w 0x16342cf496786ce 0x15ee2bd86f89303 0x260e0af816103cd 0x1c224c2c5fd0df9)) (q (w 0x1b9429149878dbe 0x1dc63b881f69313 0x195a4c5c6270e19 0x1cd433d498d88ae) (w 0x26462178672931f 0x4a625f81290a45 0x148e2c686270b7d 0x19f24c9c27b06c1))) (q (q (w 0x13824cac61304e6 0x1b641654997920e 0x5840b1881f1333 0x25f6148897c9337) (w 0x26762f4827b03d1 0x1aba4cfc3890b61 0x24f43e449a18dda 0xf6249ec635080a)) (q (w 0x1b8c38b49a386da 0x269e3e8873e934b 0x18824d4c0050eda 0x26ae2d685b1044e) (w 0x26b618183150411 0x101400289a70f31 0x26be14282a0934f 0x16724d8c7d10f31)))) (q (q (q (w 0x14f426e49b38d1a 0x185c2d649b58d8a 0x26e614282b4936f 0xc1618283190411) (w 0x15ca4ddc1710b3d 0x1d243a349bd8a8a 0x1d2614a80d68e8f 0x26fe26586930b35)) (q (w 0x1bb44e0c2970d5d 0x5c40e949c38976 0x271e14b8208938b 0x1c224e4c6e50d5d) (w 0xcb41ae49cb8652 0x273e23a8574939b 0x19d422686150829 0x19ca4e8c3670cf6))) (q (q (w 0x249a4e9c67b0442 0x274c31149278d9a 0x1bac10446738ce6 0x275e08384de93ab) (w 0x4824ecc1010241 0x11ec2b949db81ea 0x277e1b984ca93bb 0x124f0c0e70ff5)) (q (w 0xd6a39fc7410e7e 0xd7a3a0c245047e 0x188a4f1c245047e 0x279633a867b0856) (w 0x4824f3c4630cf5 0x12ec4d049e980d6 0x27b603883da93d7 0x27be434837310e1)))))) (q (q (q (q (q (w 0x27c6443837310fd 0xb224f9c4630ced 0x27d60b081bd138e 0x8224fbc2910549) (w 0xc7438349f98366 0x1c423a83dc93f7 0x26a64d481f693fb 0x7da4ffc47507b1)) (q (w 0x1a5415a476d8eda 0x1e663cc84049403 0xf62501c2fd0411 0x1a9c1554a0586e6) (w 0x28260738800940f 0xa9a505c0e7101d 0x3b44f04a0d8446 0x11d423d87e293c3))) (q (q (w 0x284614182aa941f 0x284e038806d0fb5 0xaea50ac6190b5d 0x1c2250bc6c701fe) (w 0x1ce40024a198d22 0xca450b47398e76 0x285e29585708e77 0x275250dc0f509bd)) (q (w 0x14cc2b849d58bf6 0x287e03587e6943b 0x1c62510c1030241 0x1a2c1594a238dc6) (w 0x14ac3fe42b38576 0x289602f81208577 0x289e27186970571 0x4fa514c3930b61)))) (q (q (q (w 0x5c40ea4a2b8296 0x28be04780ba945b 0x218a518c0711459 0x1aba519c8570a7a) (w 0x127a51ac4b90532 0x28de05e80b5085a 0xbc617982f10d5d 0x16ba501c3071405)) (q (w 0x135251cc5b1085e 0x12d42684a3b86da 0x28fe34a859c947b 0x290633d842b0ce9) (w 0x75a521c247014d 0x4408e4a4580e2 0x154426f4a47802a 0x1a4c2df4a49874a))) (q (q (w 0x280a526c4e31497 0x293e1b0835d04d2 0x2412528c0e70ff9 0x294e1ae836304ea) (w 0x17b252ac6270e09 0x140c1fb83fb092e 0x24003811c94af 0x296e324820894b3)) (q (w 0xd74121821f0501 0x189c3334a5d86c2 0x298627f8a3c94bf 0x298e25d855509e5) (w 0x1b6408b84bd09f1 0xccc2ad871a94cb 0x15dc27c4a678db2 0x1ac3f14a6989fa))))) (q (q (q (q (w 0x23d45014a6b80e2 0xc341044a6d8616 0x16342e04a6f85fe 0x1e163ea878494e3) (w 0x115c32a4a738f46 0x18c4319896094eb 0x29e634985c294ef 0x29c253dc5910b99)) (q (w 0x189c2e04a7d8c4e 0x2a06135836094ff 0xd841b1833114dd 0x82453789cc9507) (w 0x2736541827704d6 0x16fa542c1510b09 0x122c2c44a878d1a 0x2a2e2fe86f69513))) (q (q (w 0x1894546c39d0ba9 0x2a462a888fc951f 0x11e41ef4a9391a2 0xd8254bc06f152b) (w 0x1a9c1534a99847e 0xcc413b82089537 0x2a761ae8363065a 0x170a54fc1bd058d)) (q (w 0x16fa550c58d074a 0x29e42714aa38c4a 0x2a9e3128704954b 0x822554c7330df1) (w 0xccc1634aab865a 0xdb42cf4aad8da6 0x2ac631285ca955f 0x1372533c72d14cd)))) (q (q (q (w 0x70a53cc3a514f2 0xb0e12282c300b2 0x22f2559c60b0ded 0x262a55ac8c10c4e) (w 0xe94458498b8d76 0xe942714ab7919e 0x2aee39989749573 0x17424bcc24112f1)) (q (w 0xa4c4bc4abd80a2 0x2afe1b182a7055a 0x1b3c2ea86a30e31 0x2b0e35582a49583) (w 0xaa2562c36d07bd 0x10ac2c44ac78d56 0x178c24b867a9593 0x2b3621980969597))) (q (q (w 0x17323a3c7470009 0x156c27a4acf8d9e 0x175c36a85d095a3 0x1bc1ef4ad38b22) (w 0xcc454c82c695ab 0x2b5e0e082ca9533 0x2b6647d825b0fe5 0xaa219bc339066d)) (q (w 0x9241634adb8322 0xb3412282ca95bb 0x11e452f4adf8522 0x2a7e36b8a9e94bf) (w 0xff2570c6d70599 0x28341544ae3877e 0x2b962ad892a941b 0x2b9e0cd831d0589))))))) (q (q (q (q (q (q (w 0x1aba574c6270cc9 0xc741634aeb85d6 0x2bbe017813e95db 0x1bda578c58d0b85) (w 0x1bea579c5fd0dba 0x2a8257ac5fd0dba 0x89c37e4aa18d92 0xccc36982cc95ef)) (q (w 0x2be64ea8718859b 0xaa426883890329 0x1fc412d88f895f7 0x1f9412d88c095fb) (w 0x22c412d87e295ff 0x18341c285ac9603 0xc3c18082089607 0x7e4101831a960b))) (q (q (w 0x2c263538718960f 0x2752585c5910b95 0x2c3638f871b0c86 0x26c620289b10f0d) (w 0xd8a587c113111d 0x16ca588c30704ee 0x2c5637a8b138d46 0x2afc35385f50ded)) (q (w 0x2afe185835d054e 0x1c7638e869b0e3d 0x1c7e459837311cd 0x2c5e01782250329) (w 0x290a272c03109c9 0x5841614a4380aa 0x2c5e0af8b168587 0x1bba14dc1630535)))) (q (q (q (w 0x17dc32b46ef8bf6 0x193e2fb864e8caf 0x194a1e7c367079d 0x17dc32846538bee) (w 0xf2e1b383ca8ca3 0xf222c9c36b0b25 0xda426043c986ce 0xe6e1b2839a8983)) (q (w 0xe5a1cac3650729 0xd941cc439786ca 0x13ee28184fa8733 0x71a0e1c1610385) (w 0x5840e241c782c2 0xf361b383cc838b 0x187a32ac5f70ca9 0x17d4310461f8bea))) (q (q (w 0x188e2fa86228c43 0x64a0cac15f0329 0x57c0cb419382be 0x6660af8198832f) (w 0xb324c6c5f71319 0x57c4bc42cd85a2 0x29d62fb8a7492f3 0x6ba0d5c1590355)) (q (w 0x5640d641af82b2 0xa3e0ad828e835b 0x5f20bdc15702f5 0x55c0bf417d82ae) (w 0x254e281895282ff 0x245258cc6c911fd 0x1ae44dd49158d86 0x29260808a489377))))) (q (q (q (q (w 0x27424fac6d713e9 0x153422441ff83fe 0x274636387088893 0x2ae24b8c15f12e1) (w 0x55c4884ab98d92 0x1d163a280049223 0x1239ec73d0009 0x1da40fb40058e86)) (q (w 0x1da63b581f68e87 0xa3a0fbc76f03ed 0x1e54202428f8ef6 0x1dbe3cb84048ed7) (w 0x10123bdc79b0809 0x1e7c20247958f3a 0x1e5e3d684b2880b 0x163a259c7ab0965))) (q (q (w 0x1ee42c7479b8f76 0x1e363e9878c8b1f 0x1d0a3cec7d30f8d 0x1f4c3b547438fa6) (w 0x12ce3e984b28ed7 0x1cf23cfc7d50f7d 0x1f543b4473d8faa 0x1dbe3ea876e8ed3)) (q (w 0x1d622c7c7d50b1d 0x1f443b147598fa2 0x1e1e3e887868ec7 0xa3a3c8c7d10f21) (w 0x1f343ad428f8fa2 0x163e680048eb7 0x1dea0fbc7cd03ed 0x1edc3c4477b8f9a)))) (q (q (q (w 0x1e9e3db87a68f13 0x1e523a2c7b70e89 0x1e043af47958f6e 0x1d563c087548ebf) (w 0x1d3a3b3c7810ecd 0x103c00c474f8f02 0xda61b48018881f 0x621b2c3650031)) (q (w 0xd9c00c47819042 0xdae1b5801886cf 0x62204c4090031 0x214400c44138826) (w 0x1eb644d80188f57 0x623dbc8930031 0x228400c47b9912a 0x1efe45180188f77))) (q (q (w 0x623e3c89f0031 0x21f400c47cd912e 0x1f4e44e80188fa3 0x623eac8990031) (w 0x1f8400c482190ce 0x663ff80188fc3 0x105200bc0170829 0x3420a47ff9046)) (q (w 0x4e0098414801b 0x164a20ac83f0ffd 0x5543c0459382ca 0xdae0b2836a8f03) (w 0x163a3cdc15d0f35 0x205c3d5458f82ba 0x1eb641b87ac8f57 0x1ee23dbc8270f6d)))))) (q (q (q (q (q (w 0x211c3dd47b99056 0x1efe42587be8f77 0x1f323e3c8430f8d 0x207c3e847cd905e) (w 0x1f4e41d87d28fa3 0x20823eac8330fa9 0x1f643f047ff9036 0x663fb80188fb3)) (q (w 0x29f23f0c9f50589 0x1b1422448218d86 0x208e16b89708893 0x20fe009800d06d1) (w 0x214625c89170c82 0xa82433c1710b45 0x224e0b8887d92e6 0x1844428855d107d))) (q (q (w 0x248c25c84b70bea 0xe2c1b4483f899e 0x214626784d50972 0x125c2f1838907fd) (w 0x224e35c8892912b 0x6dc44bc6d70ba1 0x155c2ae80129133 0x227611486f89137)) (q (w 0x10bc352889f8c3e 0x228649184cf09aa 0x25ba451c329124d 0x1ac445d4971866e) (w 0x10844b049738d66 0x27d62ce859f0426 0x29f643483a510e5 0x2c6e2ef863b0ce9)))) (q (q (q (w 0x137c25883a70e7d 0x189c4394b1d89c2 0xdcc45a4b1f90ee 0x61c1544b2191d2) (w 0x227c37a4b238522 0x2c9635888e6913f 0x2c9e2ae84870afd 0x2ca635886b510e1)) (q (w 0x2cae266842f113d 0x2cb612d806b03b1 0x2cbe0b886b90541 0xd7413482751555) (w 0xcc41b04aab86c6 0x2aac58282691663 0x2cd61b684d29667 0x1b742ea86250e0d))) (q (q (w 0x14042684b378d46 0x90412580b49673 0x12b425589a69677 0x2cfe23a83de967b) (w 0x11c42ba4b4180e2 0x2d160b3859e9687 0x1bf437c822112ed 0x2d1e371871a92ef)) (q (w 0x288c2fe86250cc9 0x2a6c37c4b4992a2 0x74a5a5c30b1537 0x27dc16381670336) (w 0xa4c1534b4d8522 0x9d41348208969f 0x2d4e02f80be96a3 0x7240b38b1703b2))))) (q (q (q (q (w 0x2d5e07c873e96ab 0xd625acc5450ae1 0x1f9415b8b51063a 0x764440806b023e) (w 0xa9c0b382830522 0x2d3c45f882b055a 0x3fc15b4b5b8616 0xa0c148888116bb)) (q (w 0xc2c1ac831d054e 0x231435d8b5b04a6 0xada5adcb4b0e4e 0x76408f8b5f8652) (w 0xab415381670506 0x1dca5b0cb4d1102 0x197c202870d0646 0x15cc296852708d2))) (q (q (w 0x52c40185450ae2 0x2d8412a825915fe 0xc2c4148b5b0692 0x196439388c50d76) (w 0x68c2e04b5b9696 0x22f45b0c58d0c4e 0x1b6436a888116c7 0x1c9c46286bb16b6)) (q (w 0x2d7a5adc8bb1696 0x23145aa82ab0506 0xadc145877296bf 0x17fc381862f080a) (w 0x199c28785410c02 0x118c2ba85730cd2 0x20a445d811f16be 0xeec2f94b5f918a)))) (q (q (q (w 0x18944898b658baa 0x1db435586e10e0e 0x67439f82ab117a 0x5cc0cd81a30562) (w 0x40c061816702da 0x2d7c09081d903ae 0x196441488bb0392 0x261a5afc6c1118a)) (q (w 0x11c420249878a6e 0x4fc4014b6788d2 0x2c42ba8089026a 0x2d7c3f2806b08f6) (w 0x2265ad82d11102 0x1bea5afc6df0e09 0x244155861f0d4e 0x2da609f8b17011e))) (q (q (w 0x13e25b5c5ff0cc5 0x14dc5af4b6d8d4a 0x10125afc65f16ce 0x150429b870316d6) (w 0xc843b98b5f0ae6 0x1c1c370877296df 0x2dc64c3865f16ce 0x95412c8b6f137a)) (q (w 0x231441488bb0112 0x2d6c16888810d82 0x2d8e36a8b6296df 0x220446286c116de) (w 0x22ec168872706aa 0x25743344b6f96b6 0x2dce29c857092bb 0x2dbc45b4b758a4e)))))))) (q (q (q (q (q (q (q (w 0x2dbe45b8b5b06ae 0x22ec4628b630111 0x2d6c16888810d82 0x48415881d68113) (w 0x151407f814696c7 0x1b9c14982f50246 0x48e45f882b16a2 0x111c5bbc0f9134d)) (q (w 0x15cc21380210086 0x2bc09081d70aea 0x1f94035847b0162 0xd0419489870246) (w 0x1b0441488c50112 0x24fc5ad82d11102 0x22607f891c8087 0x48e2a280b18652))) (q (q (w 0x48c46286d11691 0x220436080430686 0x1be2021cb5b05a2 0xd0638481238dba) (w 0x16742c58b650b99 0xd0e0e4819b0396 0xad40b9828b1351 0x19741a14b4983aa)) (q (w 0x1c1a1a1c6590c4a 0xd0a579c66315e6 0x22ec0d188bd0daa 0x7442ce434392e6) (w 0x40c07c86951692 0x19741a182b3056a 0x1b044b988291176 0x2bca1a1c25904aa)))) (q (q (q (w 0x2d4c090465d96e2 0x198c07f846315e7 0x25644a885fd0456 0xc741a1865d118a) (w 0x94c360882906be 0x196457f825904aa 0xacc18f87708687 0x18c0e780d90e8a)) (q (w 0x200c07f812100ce 0x96457f83430296 0xb44440804304aa 0x10e5ad86591052) (w 0xd0e33387030ae5 0xc2c45b8b6f0085 0x5640ab81d28087 0x222c40f8b508cbb))) (q (q (w 0x1b645a64aff8fbe 0x2d4257fcaff1693 0x2da25a9c355169e 0xb443fe86590392) (w 0x2bfa5adc31d06b2 0x1f7a1aac355169e 0x39c1ac8b5b05a2 0x2bfe1a1847b063a)) (q (w 0x2d6e3ef814b0ff9 0xd5c5a48b6581ce 0xd0c23d835515fe 0xd560218329063a) (w 0xa54104809d0f7d 0xaac47b884b0526 0x2fc05e808d011e 0x39c4094aff96aa))))) (q (q (q (q (w 0x2bfe2318aff1693 0x15d42958b691025 0x2bfe32c81c915fe 0x2d4c57f814b1691) (w 0x2d8c02f806b0fe6 0x2bfe39388f71096 0x2d3636c82d11699 0xc741aa8aff1122)) (q (w 0x18221aac7270086 0x1d1a57fc7950f86 0x3ac06e8b6f8206 0x18c3a34b798242) (w 0x3745bc8b7b80ce 0x14a42a0840496f3 0x2df65b385750ae6 0x19744c38b7f96f2))) (q (q (w 0x3e415b4b818d8e 0x6743b987470516 0x75c0b9816d0342 0xa3415b4b8383b2) (w 0x2dec5c14b8581f2 0x3f43a34b7b970a 0x2e0e09080eb01ba 0x19c03180dd0e8d)) (q (w 0x261c5be8b839706 0x197402183550d76 0x2dce2928b72970f 0x11142024b8996ce) (w 0x15cc33385290a4a 0x1b045bd8b890aea 0xa9a5c5c72711d2 0x2e3e1488b8d85a2)))) (q (q (q (w 0xd545c38b8b1122 0xd56021865d0e4e 0xca45c3cb8f1105 0x2e2c5c08b869717) (w 0x1c9c021835511a6 0x2e0629284ca86ab 0x14945c3c5370ae1 0x2e463688b469717)) (q (w 0x2e224c2c9850cd1 0x2e0c5c44b9396f2 0x52c3f94985930a 0xb444fb4b839026) (w 0x10c32e8984972b 0x1a5c15b435586aa 0x2e5e0b382aa930b 0x2df25ccc6e70df1))) (q (q (w 0x14a45a14b7d9716 0x2da411584e49687 0x2e6e37d813f09a6 0x2e7609f8b170555) (w 0x2e7e3f38b691009 0x2e6e5ce86a71735 0x40c5cec0050ea1 0x7645c2802301e6)) (q (w 0x29aa5d0cb630242 0x2e6c267814b0a02 0x133a5d1c4b50392 0x2e8c4008ba58a02) (w 0x196414e8ba100e2 0x2e1a5d1c4b50986 0x1d1c5b38b878a4e 0x2e9e031806701b2)))))) (q (q (q (q (q (w 0x12d45d4cba51169 0x10c404b4bab80e2 0x2d8c1948baa975b 0x51c0998570975f) (w 0x482099c0ff0a8a 0x4cc5d5814781fe 0x168a5d1cba3175e 0x1e0c300816d06fa)) (q (w 0x3643a287390ee2 0x23a4358831f064a 0x2d8c03380630652 0x2d9a5d5c47108ea) (w 0x4cc4748b7b16ea 0x2e8a099c6c11756 0x2d445aa4b758d82 0x2d3e1688b4f13ee))) (q (q (w 0x1f5c3fe880d0fee 0x13341b685a29747 0xc8c3b9860102da 0x2eae5c38b670656) (w 0x21fc35885011122 0x12d418e8b4d110e 0xd1c5aa4baf88ea 0xb445a68abf13ee)) (q (w 0x16740b9837c868f 0x27da5d8c6b10b36 0x221c5a982d116aa 0x1be42fa8bb1106e) (w 0x196c36e868d0df6 0x118c2a2870d0e12 0x26ca5a9c47108ea 0x1c3438481670cb6)))) (q (q (q (w 0xb44358854513ee 0x1e1c5a987df0fd6 0x11a423d8b870f32 0xd1c44849b388e2) (w 0x2ebc4d9884b0fe6 0x118c23d8ba30986 0x72432c84b51736 0x22421a3c35516ea)) (q (w 0x212c47b87f3169e 0x118c23d83470d76 0x22421a3c35516ea 0x15cc3538545171a) (w 0x1a345d8495d92ba 0x1e1c38687090cb6 0x151428087991756 0x2d6c35886bb170e))) (q (q (w 0xd1c443889110fe 0x11d423d846908e2 0x19742618b7512ba 0x24ec1aa8b8f096a) (w 0xd062a28340868f 0x1c324aec1a30b85 0x2dea4d9c3290a8a 0x2e1c5d3840516c6)) (q (w 0x11ec2348471173e 0x232432e86590392 0x143c5bd8404969f 0x199c1a18425088a) (w 0x19742ba85730cd2 0x52c09988048687 0xd0c23d8b4f0fce 0x232432e84c311a6))))) (q (q (q (q (w 0xa9a099c93b0d82 0xd5409988830522 0x4cc44182d1068e 0x2d82099c355068e) (w 0xed448543438d8e 0xd5606c8744868f 0x1c12099c30b0265 0x2fa485c66315ea)) (q (w 0x1a4415a4af5811a 0x1c41b983de969f 0x2d860d082b896a7 0x23dc00680130f7d) (w 0x23403e80be96eb 0x2e363938b4696f7 0xb225cdc5fd0cc5 0x27c45a04b9f85a2))) (q (q (w 0xb4440e4b4190fe 0xc745be83590ee6 0x197c382870d0dc2 0x2df62a282530ae6) (w 0x2e8e35d825904aa 0x15145d3c3230e11 0x2da456c4bab8dc2 0x724295893b1026)) (q (w 0x1dc22f80a695b3 0x241404780bf0176 0x26943fe835f049a 0x224407386d10e4e) (w 0x1f7c445881f1682 0x15c42318533171e 0x94c32c8ad90aea 0x482053cba304b6)))) (q (q (q (w 0x2d060318ad981fa 0x2d9612d8b8f16c9 0x29a5d1c32316e1 0x131434c40a796ca) (w 0x20d415a859f0e02 0x5640ad815702ba 0x1b042ba857316fe 0x167441a44c59716)) (q (w 0x2dfc380c15702ba 0x13165c584c50cc2 0x21245bc85430809 0x15cc29485251276) (w 0x1c045c94b658aea 0x2d962628b650cc2 0x10142fe84450cc5 0x15cc29485250df6))) (q (q (w 0x29a5bfcb890aea 0x25cc021813316ca 0x234c35d8b7c814f 0x220c1688aab0e4e) (w 0x2dfa5b2c82f119a 0x2de426288d30dc6 0x20b412c825516ca 0x2012262c25b0fce)) (q (w 0x1f9c262814b01ce 0x10c099825b014e 0x2d5a021c30b12e6 0x1c409040a78206) (w 0x1c045d18772898b 0x1dca330c66116be 0x2d7c5b8870505c6 0x1aec2a285730cbe))))))) (q (q (q (q (q (q (w 0x11d459a83de92e7 0x2e944554b5780e2 0x12d449d8ba896bf 0x164c14a86ae96cb) (w 0x23c4475811b0dc6 0x13cc27b83bb077a 0x25b2475c4b50a02 0x24ec4694b718a02)) (q (w 0x2dfe2a2870496fb 0x26f432f86610cfe 0x197e35d825904aa 0x2d92330c1190f7d) (w 0x197e25a8b570cbe 0x197c416897316f9 0x10c099825904aa 0x38c5b740438616))) (q (q (w 0x1cda099c0d90242 0x197e1b183590666 0x39c57e814b1021 0xb3447e49738cb2) (w 0xb444b9865e95fb 0x94c32c8569111e 0x197e02188c30086 0xc244b9c0e71021)) (q (w 0x197e021865f1186 0x15ca5b2cb890ae9 0x10145b38b6f8a86 0x2de45b285290a4a) (w 0x10c32f88c3108a 0x2d965c7888e8cbf 0x101433384450ae5 0x2d945bc8b7316ce)))) (q (q (q (w 0x2d0c07388110612 0x230c32f80430cba 0x2dc4459465f8086 0xe5a5abc4b516ae) (w 0x134c2188b658062 0x10c5ab4b7d827e 0x1b44390465f8cbe 0x10c32f88d096af)) (q (w 0x8cc11b87068087 0x8cc11b870c8cbf 0x2e4e39389509713 0x7540ac80450e71) (w 0x3ac06e85990242 0x12ac23f84cb00d6 0x1ef43e1876b0f4e 0x15c420e843b0c0e))) (q (q (w 0x1ac410985998aea 0x2dcc3b547a787a2 0x269a3d0c47f0f42 0x2e8e5b987c381fa) (w 0x2e4c30989051721 0x2e8a5d7c7311753 0x1e84035812101ba 0x1e8621d837b06f2)) (q (w 0x7525d1c76f0f45 0x2ece0318121008a 0x26fc38083d10f41 0x1ac42ba85710f4e) (w 0x2e8c23f47a78086 0x181c3cf87769747 0x84c20e8bb584c2 0x1dac3de8606976f))))) (q (q (q (q (w 0x2eee109841d1773 0x1c044df83730f41 0x1e862b885750d62 0x12ac5c58b210995) (w 0x10ec2fe8bbb1726 0xc2c3d085750ae2 0x12ac4ef47a18d62 0x10ec1098bbb0b32)) (q (w 0x1c7a2ccc5750ae2 0x1e9c2cc89bf0f42 0x7522ccc6b10086 0x84c5dc47a180ce) (w 0x8c45a7865e8f4f 0x18d43824b218466 0x27d45a7c68d0b1a 0x1f2413081f1041a))) (q (q (w 0x1dd25dec76f0eee 0x168a5dfc2610e86 0x72c15a4bc1804a 0x2f0e2cd85a30d2a) (w 0x2f1636a83bb09e5 0x2e8a5e3c2130c0d 0x2f261e8843b0a72 0xa4447580ff1101)) (q (w 0x74409082ab0d42 0x166c2d1858d02ce 0x15145e48419083a 0x23ae18585330d62) (w 0x1e2a5e4cb711101 0x2f2e012837d0e8e 0x4845c780ff1791 0x15c418588eb00d6)))) (q (q (q (w 0x140427b48eb8aea 0x1c8c4d24bc9896a 0x224436a863b179b 0xae25e7c88d1112) (w 0x2f025e8c121039e 0x40c39e8bc182e6 0x2ec434a8bd101f2 0x1e143cf8bc70e02)) (q (w 0x1b04358847f0f46 0x166402188ea8f3f 0x207c5d7888c91d7 0x14cc5c788911116) (w 0x59c5084bd38616 0x2f5603881469423 0x2e423cfc43b0f3e 0x22d418e8bd78e62))) (q (q (w 0x10742368bc31162 0x2f4c360879f0832 0x22d23cfc5330d62 0x2c0441388af175e) (w 0x15143cf80a908ee 0x15c429985750616 0xb84147876c8f3f 0x10c475879e851f)) (q (w 0xc1c58642e18b32 0x1cac168833306b6 0x73c34a85c28f3f 0xeec0908bd111de) (w 0x2f2427980f5073a 0x22ca457c4b50a02 0x1b0445788eb97aa 0x46408b87ba915f)))))) (q (q (q (q (q (w 0x14045e48931175f 0x14e43e14bc3896a 0x13f41ce89ed06ee 0x11b409080c301ea) (w 0x223c5e188b300e2 0x1b4425a88450876 0x1b44457853311fa 0xb84461854511fa)) (q (w 0x16642ba85710a66 0x8cc11882b285c3 0x18d42c686988b33 0x5640ab81d4915f) (w 0x29ce539847e9793 0x223a5cecb9d01e5 0x11c2e14bcf979e 0x2f6631d88ee97a7))) (q (q (w 0x1ac45edc58d0b39 0x266c53682ac97bb 0xc2c5d4499b85a2 0x20f442288491082) (w 0x11142df4ba982aa 0x1d1a5f0c43f17bf 0x7440b981210186 0xc2c184881097c7)) (q (w 0x2f9e1858b8e97cb 0x16725e9c04517a5 0x16640e88695176e 0xdf25f4c12117a2) (w 0x10745e34beb8832 0x1e2c5f585a317db 0x2fbe39f87470f82 0x7ce0f98bb70e01)))) (q (q (q (w 0x19ea5f8c31d0569 0x16342cd4bf38c76 0x2fde03881d497eb 0x2f8c3d04bf9835e) (w 0x1e863de87c50e72 0x25425fdc4650f31 0xc2c4fb4bfd8616 0x3d44cd4bff85a2)) (q (w 0x2ffc57e499b8242 0x223c4a0889095fb 0xa4416882ca9803 0x3016199835a9807) (w 0x301e44787311119 0x16740f884251771 0x10942d141f193ea 0x36429849f5883e))) (q (q (w 0x1dec39f87b301ba 0x3242594c098f32 0x2ed2259c4c70a22 0x10f445744c78426) (w 0x12cc3848705051e 0x1dd437080c30f3a 0x7441308bbf0242 0xa3e5c4829d041a)) (q (w 0x1e143b38bf917d5 0x2ef43e487cf0a4a 0x94382843d0c6a 0x2f742ce85a30d1a) (w 0x2edc0f9828f1766 0x106c35d8b890d62 0xb4456f428f8ae6 0x48407a86d91336))))) (q (q (q (q (w 0x1a340f844b380d6 0xb3c18e89870e12 0x12cc0b381d50336 0x11ac0908bc901ea) (w 0x2e242b9828f00d6 0x301c36c82910a8a 0x10c35d82e10d62 0x40c07c873c83e3)) (q (w 0x5cc13081210eee 0x9860ab820d03a2 0x1a540128b7717a1 0x1e9c380859d0b46) (w 0x22a3b3cbb313ea 0x10f431a408b826a 0x9439f87050f96 0x168c5d980f90d1a))) (q (q (w 0x9845f48bdd0b3a 0x2c843588bb703e6 0x13242cd41358d76 0x2d3c3588bb103e7) (w 0x1e843c587cf17da 0x106c35d81cb17c6 0x1d9c158898684c3 0x3e4130c26103aa)) (q (w 0x11ac0908bc90206 0x15cc09a806b08ee 0x10c0f88b210a8a 0x7c635d82e10d62) (w 0x4d62b98135051d 0xaac147c6a70df1 0x223c3b3c30b0563 0x13245f744b38966)))) (q (q (q (w 0x1d0a3c2cbc10b46 0x2eec3de89870646 0x59c5d9878517da 0x11ac23b82570966) (w 0x1ac09080c31792 0x95c081826084af 0x11ac0908bc90186 0x15cc09a806b08ee)) (q (w 0x1ac402185451712 0x4d60f886bb05c2 0x1f120f8c4250f4d 0x3ca12bcbc70ee6) (w 0x2b2079c5250a4e 0x1f14223874f0116 0x10945e387a7098e 0x1cc447d408b8a1e))) (q (q (w 0x3f45ce42618e4e 0x12ce06185290a5a 0x30c25985430f85 0xa740e881730242) (w 0x2f043e144b38a1e 0x1d3e061850f03e2 0x22c26380210159 0x22e2648bca8043)) (q (w 0x22c2d182130041 0x1d3c21f844707ba 0x864fa81210186 0x19c2a1850f1811) (w 0x2ecc2b58021088f 0x8635884b313ea 0x84118844703a9 0x1ac42598bb313ea))))))))) (q (q (q (q (q (q (q (q (w 0x21141308ba88043 0x23f2010c5330042 0x98613088f90e56 0x111e1688be50559) (w 0x522259cafd1801 0x166a0a4c233046a 0x14b45ce4235884a 0x1d4407984050a52)) (q (w 0x3e40818747000a 0x276c25940f38242 0x1d4631d871c8e9f 0x59c0e881470e9d) (w 0x1d3e5f28b8e83a3 0x14b43a747858a4e 0x19c03187851812 0x1ec4298474f8242))) (q (q (w 0x22c1be80d90f0e 0x131c2d147a18992 0x2dc446141498292 0x1e840a444c79166) (w 0x18c03584010806 0x4843a7807100ce 0xd8a0a4cc010d62 0x2f9416882cd1706)) (q (w 0x1d1c3c284050a5a 0x3dc0ea806700d6 0x2e2201c0f51682 0x23ec45a87f30936) (w 0x17c038806b059a 0x100c21b8a4303aa 0x1b64601819b04a6 0x2c5c1308c0101ea)))) (q (q (q (w 0x7240a480f50966 0x167a010c02103a2 0x1a5414680710116 0x27d45d98bd10242) (w 0x74401086c101fe 0x10c17081350d62 0x21144a088488043 0x172a010c1350042)) (q (w 0x18ec2ee81358776 0x1af42c68bd28293 0xb8625a84d283a3 0x2bc2201c58b0b39) (w 0x1c41ee474f8d7a 0x15cc21e87048f0b 0xa445cf47a18a82 0x1ec60618b9c8f4f))) (q (q (w 0x21fa3dec03306c9 0xf7a3e1c88116e2 0x6f416748af88ee 0x4840388b5e9337) (w 0x2f9c4434adf896a 0x2bc407f8ade95e3 0x2bc65cb8bb295bf 0x202444382d112f9)) (q (w 0x288257ec8e70a56 0x1b743d04b2180c6 0x24ec4ba88e9169f 0x1b045bc84050e62) (w 0x1494404831715fa 0x2b7c45d85290a56 0x8447288e7106a 0x14044984adf8086))))) (q (q (q (q (w 0x4843d680711156 0x12d407a8119022e 0x2d7e01181d495fb 0xb345bbc54511d1) (w 0x2bf64438afd0ae2 0x8441078141026d 0x73c5ce8bbf0566 0xa2c146806700d6)) (q (w 0x3fc2cc8bd10242 0x20d414e8b210ae2 0x2b7c45d8afd0d82 0x2dda09bc0210086) (w 0x20dc44386d90f3e 0x106426541418a66 0x2dcc5e884050d2e 0x5043608b7901fe))) (q (q (w 0x94c2b885750876 0x4dc35988e5106a 0x86021802115be 0x76209bc36d05c1) (w 0x22ca0a0c17300ce 0x73e36c88c31786 0x84625a85011291 0x1ec256fc6bd14e1)) (q (w 0x19740eb8121008a 0x1f0c5f28b4c95fb 0xa740a08afc969b 0x2d3618e8b4d00e2) (w 0xb825bbc6d90f4d 0x2f9c2634b838716 0x75a3e1c0710f86 0x276c14882cf0336)))) (q (q (q (w 0x1e846044b9f8db2 0x1a9c36e8af10282 0x300418586bb0df2 0x2e7c40e8c07111e) (w 0x2d34293852d0f86 0x59c0ec4af1863a 0xc2c4238a6c969b 0x2e7c1988b8f1753)) (q (w 0x151438447c38f86 0xc2c35d8340973f 0x1f0c603888f1802 0xd06010804315e2) (w 0x14043f1814b16f9 0x1f0e18484b5099e 0x2bc6368863b0ba5 0x2dec1fc84310735))) (q (q (w 0x9fc2ee83bb027e 0x1f9445e814b0936 0x68c3e188c1114a 0xa745ce828d0572) (w 0x1f0e07f83091642 0x1f0c4008b711005 0x2bf402f807100d6 0x1f0e0a0865d053a)) (q (w 0x1cc43cc81230f41 0x24ec45888b50247 0x133c185850115fb 0x22ca263c4b5098e) (w 0x1cfc2634afd95fa 0x2d3c4624b7d8d82 0x1cc4185893b0df2 0x2d3e46088c30f32)))))) (q (q (q (q (q (w 0x1cfc5a7807116f9 0xeca5bec6c11642 0xdb41ef83db08ca 0x75c0d182e1098e) (w 0x1cf43c78b4f16fa 0x149c29680d90e7e 0x2c8432e81410f86 0x8402183410d82)) (q (w 0xd7c12582088683 0x9fc3738613017a 0x2d6c4ba86fd0936 0x223c3fe887f0fbe) (w 0x222c40f888d180e 0x1c40358b8f17ca 0x223a263cbe500be 0x2f942238c070562))) (q (q (w 0x8402184c7169a 0x1eea263c3410a56 0xa4c14a8209013a 0x23c15588f5108e) (w 0x2dec5aa80bd017e 0x1fc40a5849b04fe 0x17c5f288f91022 0x24097409d80d6)) (q (w 0x2c5c0ca87c3827a 0x184c37386e51117 0x1cc437e89750ece 0x1fbc0a58b68969b) (w 0x27403581c9169a 0x374590873f15fa 0x1b04038865d01d6 0x48c4094b4d97ca)))) (q (q (q (w 0x27449d8b4d101e 0x2c8439f8be515fa 0x1b0432e80eb01ba 0x1494263814700e2) (w 0x10c1a085290a56 0xc74384409d8042 0xd060af87bc8247 0x1e62263c1670b45)) (q (w 0x23123dec73f0a72 0x1cfc3d24afd8a8a 0x18c035847f01ba 0x106420e89be8f4b) (w 0x3fc1668c00969b 0x11459e4b4f81ea 0x119409081d70996 0x3ac35883df169a))) (q (q (w 0x1c41b981d902ae 0x2d563e58634967b 0x29ce5f5841914e5 0x1c1a5adc06b1745) (w 0x3fc15c4b698dc2 0x2f3c5ff81ce96fb 0x16340b381cd16fa 0x166c2d186950d0e)) (q (w 0x1ac5398b5b083a 0x59c25941cf8d62 0x4840ec80f501fe 0x5042a28539039e) (w 0x15d42b8843b0a66 0x11406187bc839f 0x1c4236812103ae 0x15d42b8843b039e))))) (q (q (q (q (w 0x84021865d0282 0x19044d241cf813a 0x1a1e5a781208967 0x1a1e3438be711f9) (w 0xc543dec61312a1 0x30043d2868694e7 0x1ac0a3468781d6 0x2de43d4847f0f4b)) (q (w 0x11fc2a2868688ff 0x15d42b88b4d0876 0x840218b3d0cba 0x2760e7809d0d62) (w 0xd9a0e7c723127d 0x2504473447f802e 0x2e8403888aa8cbb 0x2e3c26788870a02))) (q (q (w 0x20d414e88090612 0x18d2343c4b50986 0x1c1c0d187a98f9e 0x1c45b181d70266) (w 0x20d43438b711156 0x10142948b588267 0x4cc45d8b8b16f2 0x1b9c3d08209045e)) (q (w 0x1bf437c86130dba 0x1cc441a88e3106e 0xc2c5c7888711ca 0x197447486bb11ce) (w 0x860218021013a 0x27631f81bd0b99 0x2c32099c72314e5 0x1b4c199879f04ee)))) (q (q (q (w 0x4c3e6465d8e56 0x1a1e4668017001a 0xd6a3cfc94111a1 0x2cf616888e38662) (w 0x3ce3588bc101e5 0x28405c8b170ecd 0x1ac45387e70906 0x220c079805f00e2)) (q (w 0x8243d0826b167a 0x1b7437386e50d0e 0x1be42fe86110c26 0x23340e4829d0dfa) (w 0x232435d882d105e 0x23445ac87310616 0x10c467879f11a6 0x1aa42e540218042))) (q (q (w 0x17741dd863b09fa 0x3ce28584f68087 0xb0c3cfc6a30e41 0x18ec57880430b96) (w 0x2bea021c3bb0daa 0x23364988295141a 0x1b641de811909f1 0x2bee25a84fc95e3)) (q (w 0x1c2e38686850e15 0x2c32386c6e70df5 0x2be259ec72b120a 0x1cac13b826b120a) (w 0x2d3e1e085d495f3 0x2e3a5adc37707b5 0x68c0ea4b638612 0x10e2ee804296f3))))))) (q (q (q (q (q (q (w 0x2e862ee863b1481 0x2ec6395863b15f2 0x2ece28084b51789 0xff25dac39d09e9) (w 0x1bda5dbc5dd0776 0x151447e4bbb8dce 0x26b430986f6977b 0x3ac39f4bc38412)) (q (w 0xf6a5a0cb4101ba 0x4c1a04bc586da 0x2f3e00683969793 0x2f462a085370f29) (w 0x2f8e2a085370f31 0xac25c0c4ab1701 0x5c5ba4be9862e 0x1b2c4ae48f791ee))) (q (q (w 0x50e0a1812092bb 0x2dd613b826b0411 0xa925f6c4770ae5 0x24125f7c16302be) (w 0x1a9c1544a7394e6 0x3d41ce84fc97f3 0x13f435485d09807 0xed41de847e9817)) (q (w 0x5c00987c688ff 0xe1c1ff4c0d91e6 0x58c4e48414981f 0x70a608c36b06ce) (w 0x304e2e885cb0492 0xfd22c9c5f90b25 0xfd22fcc3fd005a 0x9343294c158736)))) (q (q (q (w 0x30665c889a5182f 0x306e1de811909e9 0x4fa60ec4bd06d1 0x190c38c4c1f8122) (w 0x308e30889289843 0x15ca457c06d115d 0x221a612c3d9087e 0x3092613c85b05a6)) (q (w 0x1940904c2588ca 0x5640ad82b89853 0xe845ef4c2b81fe 0x30be2178396985b) (w 0xeca618c46516dd 0x30ce1ef83d900ca 0xeba5f0cbe10ae5 0x17c0f24c358092))) (q (q (w 0x29c0d482b8986f 0x30e63b8876d0e8a 0x10f621e84390b7d 0xa405d4be197c2) (w 0x6c41634c3b817a 0x30fe2af84f2987b 0x522620c21702f5 0x1b2c61c41498da2)) (q (w 0x310e22b83ca9873 0x15c2622c0cd025d 0xe240ca4c478a7e 0x312e24085869893) (w 0x288a626c455079d 0x1cbc37a4c4f8da6 0x314e30586f498a3 0xc045828b751661))))) (q (q (q (q (w 0x1b5c56b4c55953a 0x1b3c31d8af895af 0x31661b983da98af 0x2af262dc0510795) (w 0x183433e4abd809e 0x317e2fe859a98bb 0x288a630c53f09c1 0x1cc462a4c638e4e)) (q (w 0x319623a857298ab 0x16fa633c47b0ae9 0xd72634c6290742 0x285a635cb11120a) (w 0x16a40ca4c6d8a8a 0xe2c6244c6f8066 0x31c635f84e09893 0x31ce1548a0d0329))) (q (q (w 0x1bea63ac3110ff1 0x12dc2694c778c32 0x31ee370870898f3 0x16ba63ec54518c9) (w 0x15ca63fc60f031a 0x1adc4ef4c818a7e 0x320e2c885ae93bf 0x2b72642c4a709c1)) (q (w 0x12d427c4add849a 0x32263648902990f 0x2ab2645cc4909a9 0x6f43248c8d9612) (w 0x324602c81c4991f 0x24ea649c4750cd1 0x94c3324c958622 0x32663168704992f)))) (q (q (q (w 0x326e2cf82171771 0x2c7407d81050e8d 0xd6a64ec799080a 0x11242254c9f8442) (w 0x2952224c62d073e 0x2b744ea444b8d86 0x295619b871d0e36 0x1332650c54510c5)) (q (w 0x32962828ca38712 0x25b2645c5051915 0x1b454a4ca789fe 0x32a664582a8952b) (w 0x19f2655c23f0389 0x5445994cad892e 0xd7417689789667 0x1b0415b497986c6))) (q (q (w 0x16443574caf850a 0xa9c14a83409963 0x190c38e4cb3855a 0x125c281857e996b) (w 0x32e61c584d4996f 0x32ee397849d0b09 0x191c65ec3b70b95 0x18ec38b4cbf8d9e)) (q (w 0x1b5409a4cc18d9e 0x33162ae871c9987 0x89c0c94cc78c82 0x332e18886fc9993) (w 0x2522666c6470ba9 0xc4437c49498daa 0x25e64bc82ac999f 0x33460c482d70559)))))) (q (q (q (q (q (w 0x78a669c5ab09a5 0x335613d82d70bd2 0x1bda60ac5f91829 0xada66bc6e3061e) (w 0x335a66cc0ff063a 0x12242c34cd78c32 0x13dc22a84f899b7 0x337e1428b5c99bb)) (q (w 0x1612670c6c70652 0x16c27b4ce3829e 0xe542d84ce589e6 0x33a6036812099cf) (w 0x305e38b8c170e35 0x2ce2675c1070241 0x14044a74b39896a 0x1b0448d4ced896a))) (q (q (w 0x33be0cd82b29237 0x33c634d86a519c9 0x1602564cac90df9 0xc2409d4cf38916) (w 0x9ec33e4cf5829e 0x33e61c484d499ef 0x2eea67dc4b9099d 0x15544c44bbb8c16)) (q (w 0x33f6399896a9313 0x33fe22784510e39 0x340636a83bb0ba5 0x3392681c2290c41) (w 0x24405f4d058976 0x342618b895e9a0f 0x17ba685c6450ce9 0xf2c2794d0d8392)))) (q (q (q (w 0x344618e82ce9a1f 0x16b2689c4bb09ed 0x332635485b11992 0xb3a68ac72f12bd) (w 0x1c8c37a4d178db2 0x18da68cc6e30c16 0x1c944944d1b8476 0x347e0db82ca9a3b)) (q (w 0x2542690c40b0ac9 0xa441544c9f993e 0x12ce2ae84b29a47 0x349616981891a45) (w 0xfda693c3170555 0x247c15c4d2980fa 0x3400b87b89a57 0x307245fc8bf0026))) (q (q (w 0x1b5427a84f7078e 0x34b61218654983b 0x624697c2930549 0x255e13189569a63) (w 0xc1431f82670ce9 0x1b5c1634d338dfa 0x34de25484e29a6b 0x101269cc6cf0b95)) (q (w 0x84269dc4250a1e 0x1b5c4e042118daa 0x18ec36785d29383 0xc8419389609a7b) (w 0x350601981929a7f 0x16fc2e1823b0355 0x35162c888989a87 0x351e18887310df9))))) (q (q (q (q (w 0x1c3610483050e19 0x4a4c4c4bb1311 0x313a6a4c4810916 0x247c15b4c4f866e) (w 0x352e083891f8d9a 0x1bd411482e50411 0x346064d4d8df2 0xa40f048f391e6)) (q (w 0x12ec61f4029805e 0x4042704c0d8da2 0x353e25486bf187f 0x194a6a2c5db1a89) (w 0x2a626a8c24f08be 0x1242714d538d4e 0xec26aac1150572 0x1c44ec4d578872))) (q (q (w 0x356e1988c3c9ab3 0x35764208a7f1071 0x5740ac85e30bb2 0x55c0ac8bf69abf) (w 0x176c2f28d5c9ac3 0x357c4128d61102a 0x357635d815d02b2 0x13426afc06b03a9)) (q (w 0xb4c5914d6389fe 0x35965f388449647 0x29ea6b3c53309c1 0x252c2704a7b837a) (w 0x4c00b87809297 0x1b046154781801a 0x285240ecd65103a 0x246c4e84c2b831a)))) (q (q (q (w 0x274607f85450652 0x359625a85011945 0x35a631d86cf1445 0x1e5a09ac5910269) (w 0x10bc1ca4d6b8ef6 0x1c8435284fc9adb 0x5740ac8a7e9adf 0x233625c88cc82b3)) (q (w 0x29fe16b82fd1a61 0x2c4450189051501 0x12ac34c4a0398d6 0x264e19989928957) (w 0x2a062e684570791 0x7aa588c38909a5 0x10ac2d64c6b8306 0x35c614b82c69a63))) (q (q (w 0x35ce0db827903d1 0x35d640e80ed1031 0x35de219822b0c3d 0xa826bcc6a509a5) (w 0x190c5824d7b85ee 0x35fe22785889afb 0x56c25786df0d31 0x207440c86b502ba)) (q (w 0x360e20d85309b03 0x16226c2c53d0ae1 0x134a6c3c4970a0a 0x25ec09f86a516ca) (w 0xbdc3fa86f912be 0x56c6c382a101ca 0x207440c86b502ae 0x21146ba88290e66)))))))) (q (q (q (q (q (q (q (w 0x20e46ae85ca96cb 0x1a6c35184330c3e 0x8ac1ce86250c4e 0x137c4a586f90dfa) (w 0x3943fa8311027e 0x207440c8b651082 0x4042a888450e66 0x357607287f496cb)) (q (w 0x207440c8b65029e 0x2d946c2883096cb 0x10e434789b49b0b 0x1ebc3b58d898f42) (w 0x36042b98d830836 0x20646ba853d01ca 0x29ea3d7cd85103a 0x2d944184a7b8dae))) (q (q (w 0x1ad438047af8f5e 0x2422380c81d1032 0x118c2b94b65873a 0x1fd26c2c5331b03) (w 0x1ebc42480e5192a 0x1ebe40e8819108a 0x1fd6369833318c5 0x1e023d7c6bf0f5d)) (q (w 0x16444a24781907a 0x56635e8158928b 0x26e26c5c6c10571 0x3b44144d8d8d82) (w 0x191421487809b1f 0x64c13386750cfa 0xc142d785ad0066 0x257c35186e50632)))) (q (q (q (w 0x20f40aa860b18a6 0x56c6bd4d91903a 0x207440c86b502ae 0xf0432585ca9b27) (w 0x186430b82090f02 0x56441c8d930dfa 0x1b8c37386e51092 0x20f40aa869b0d46)) (q (w 0x364442087af105a 0x5546bd86f882ab 0x206435a815702b6 0xdb42d04155903a) (w 0x3b441484b509a6 0x1ebc416815d02ae 0x17f440e88190d6a 0x55441a8d930dfa))) (q (q (w 0x168630986fc82ab 0x1e0630884910cf9 0x207440c81551ab9 0x167c2ed883482ab) (w 0x14044128d61102a 0x12d417084cf06da 0x5740ab80ed1052 0x206435a87af105a)) (q (w 0x1c020aec155103a 0xb8449485fd0b4a 0x3b40ac88291092 0x1ebc416881d1032) (w 0x57441c884102aa 0x57627f84ce82ab 0x1bf44af85fd0e01 0x55c0ad82a105ee))))) (q (q (q (q (w 0x207440c81550d6a 0x1c06188897a82ab 0xe5a0aac1551089 0x1cc40aa48158862) (w 0x20e631289f2906b 0x211241ac8351089 0xeca0aac1550e4e 0x1df41ec878d184a)) (q (w 0x56417082fb06da 0x210423a81551092 0x39427f8831106a 0x56c07682a11052) (w 0x7d40f781570006 0x206435a87af105a 0x14046c74003903a 0x1ebc4168003104a))) (q (q (w 0x20a2001c81d1032 0x1ebc4168d7512da 0x14cc63240038006 0x55e3938cd682ab) (w 0x1c020acc7231ad1 0x141444a415b8e62 0x7d63948b2683df 0x26ca380c5db1289)) (q (w 0x1414428478d8d8e 0x206635c88668f5f 0x208a40ec0151199 0x1ca441f48238e4e) (w 0x20a63678bb0904b 0x2d32416c6b7137d 0x1b4460c48318d6e 0x20f63958a02906b)))) (q (q (q (w 0x323a41fc72b14e5 0x1ccc59948418dae 0x21263648a4c908b 0x3552428c6bf1a6d) (w 0x1a6c59b48678d9a 0x11262a68448912b 0x34aa466c6d314a9 0x1b144a549458d9a)) (q (w 0x26ce5068ca89297 0x128a4dfc5df1a65 0x174a251c4a5080e 0x148a252c5cf0d3a) (w 0x103441445238d86 0x173e20d8830881b 0x11222e9c3391081 0x6045ff444988ce))) (q (q (w 0x149429484049053 0x21062c689ba9063 0xd5600180e306a9 0x1bf415886a519a5) (w 0x27ce18b89bb8df2 0x1914501c0171791 0x77c0ed83eb0cf6 0x10bc0ca861f072e)) (q (w 0x134c15382090066 0x1b940af8227099e 0x17ec35286a70dce 0xc5c4ba82b10dfa) (w 0x77e6bb813e83b7 0x2f4c4d44a4d8dfa 0xa8411982dd0186 0xa144dc82b903a6)))))) (q (q (q (q (q (w 0x26a600181a30d96 0x26a40e9820f0541 0x26a600e81a3050a 0x1ae44d44a5583aa) (w 0x26a62c681a303aa 0x1f2c3b686010c6d 0x18c0ea4a738006 0x1c944d24b27834a)) (q (w 0x2cde0d182b89667 0x1aba5a6c6e512e9 0x10bc37e4bb18b26 0x306631289e69793) (w 0x138a647c4990b11 0x1b241d284b101f6 0x161424b85069953 0x28042e04cd38b06))) (q (q (w 0x335e11b82331403 0x34ae2c683a50b7d 0x34ce37186d30d5d 0x34de30983150df9) (w 0x355624b85050afd 0x13826aec7271995 0x53c2c44d6181f6 0x1cd424b85051ad3)) (q (w 0x3ec1d589a69aeb 0x269e0018c8909ba 0xdc4644c5ff0b35 0x133a6bbc6930d02) (w 0x13f26bdc4d307c6 0xae26c7c6d10976 0x5fa6c8c10d051a 0x41c4a2417f841a)))) (q (q (q (w 0x151429f88d29b27 0x1aec36088909b2b 0x1c4c38886ae9b2f 0x1afc36088828e23) (w 0x366659f88b28e27 0x265a6cdcd950ae1 0x367608985510652 0x1b3c2ea85f714b5)) (q (w 0x11ec23b88b08bef 0x35fe6bf858294b7 0x367e368855b09f9 0x3686118823b0ccd) (w 0x326634786891931 0x368e16a81b71559 0x198c333821315fd 0x1e5e28b87969b4b))) (q (q (w 0x1674210860112c1 0x298a6d3c0030b3e 0xaca6d4c6d50776 0x34a26d5c3290226) (w 0x151c3824d298716 0x15444a54dad8dbe 0x15242704daf8202 0x246c3834db18202)) (q (w 0x36d63c983b09b67 0x48401f80eb0e8e 0x12a4496800301ba 0x12240064db78202) (w 0x186437a4db98926 0x1aa42694dbb913e 0x15cc20d85709b7b 0x29de0018a769b7f))))) (q (q (q (q (w 0x1239cc0030e71 0xc39e40058006 0x1d1e00187468e7b 0x1d1239fc0030e7d) (w 0xc3b847458006 0x1dce00187728ee3 0x1d0a3b6c0030ed9 0xc3b447438006)) (q (w 0x7de00181f68ed3 0x258258ec0031639 0xc5df49618006 0x2d060018b40977f) (w 0x3022045c0030115 0xc5ce4c098006 0x1ec600187b0973b 0x95a5e5c0031795))) (q (q (w 0xc05342578006 0x30e60018c38814f 0x34fa64ec0031939 0x1a2c50c40038006) (w 0x28660ba8a768d17 0x34fe3a287650359 0x360c6e0c77b0f65 0x4d62ec81349b87)) (q (w 0x1f2a6e2c7450ee1 0xe9c6e3c6350e7e 0x372658c89b50882 0x16440db85db0b99) (w 0x23240b888569b97 0x22cc23b87f09b9b 0x117e22f80b89b9f 0xbc097c12f0279)))) (q (q (q (w 0x87433b4dd18012 0x1ce43a5421d844e 0x1d143ae474b80e6 0x1d8c0d54dd382fa) (w 0x11d43334dd58eda 0x3400987d49baf 0x101246cc8d9002e 0xe7c1ec4dd98e8e)) (q (w 0x52c1af4ddb88ca 0xae434a85c09bbb 0x325a6f0c1a31bbf 0x45c27b4c978bfa) (w 0x318a6f1c4bd0db2 0xac0f14d7d9afa 0x1af44784de583d2 0x3944014de78d76))) (q (q (w 0x4fa6f5c0ed1bd3 0x27e26f6c22b0452 0x8c6e949f982c2 0x8841af4dd38542) (w 0x3f439f4def8452 0x37ce16989f69be3 0x37d629d85350f31 0xb144b881b1138d)) (q (w 0x37de19b8720938f 0x347a6fcc36f1bb1 0x66c5464d1f8dae 0x1b142a88c3e9bf7) (w 0x37fe0cd85d49bfb 0xf226e5c6d71b95 0x175c2e64e0180a2 0x38160b881d89c07))))))) (q (q (q (q (q (q (w 0x381e2e6805d0b95 0x38263cc87910761 0xad2705c1a31541 0x68c0eb4e0d8346) (w 0x1af41428e0c9c1f 0x68c07f82b29c1b 0x384e2a288d89c23 0x15b270ac52b0ae9)) (q (w 0x189c6d74e178a8a 0x386e0d18d929c33 0x271270ec0db1795 0x324416449c58346) (w 0x32441634e1f858e 0x36aa648c2910f4e 0x3944064dab8346 0x38860a88588901b))) (q (q (w 0x1c626cec6bf1b39 0xe742524e238d9e 0x2b160388ac49c4b 0x286a6dac7471b69) (w 0x175450dc2cf073a 0xf9c2ea4e278dae 0x38ae0838a269c53 0x35062d78d410b59)) (q (w 0x318a086c10d09c1 0x1640e14e2d8d9e 0x38c634582b49c5f 0x38ce08389851259) (w 0xb1a557caaf09a5 0x8c0bd4e358522 0x85410c859c9c6f 0x4e601881389c73)))) (q (q (q (w 0x38ee1d787470f25 0x2a961d681151549 0x76271ec113121d 0x23405b4e3f80e2) (w 0x390e02e83ca9c83 0x391603689db09e9 0x1d92723c17117b5 0x17fc4b04e498e8a)) (q (w 0x3b470e4e4b8c02 0x393602b83ca9c3b 0xf72406c3111019 0xc747084e4f80da) (w 0x394e06d8c389ca3 0x275a72ac06d028d 0x118c4de49d78a7a 0x32461688c909caf))) (q (q (w 0x31062cf8c410b35 0x1c1272cc0db1bb1 0x1ec272dc5410c62 0xdec2cf4e5d804a) (w 0xeb43a7437b82e6 0x107c2ba41a5834a 0x15d272fc46d07be 0x39862368371046a)) (q (w 0x398e21c8c9909b9 0x399656f81cb17b5 0x11f2733cb410f31 0x1c41ef447d80d6) (w 0x76401e81d29cd3 0x1db40d0873e9cd7 0x2ea440688749cdb 0x17d410285fb0df6))))) (q (q (q (q (w 0x4143a3420591ea 0x18bc3b645f581f6 0x203602d83c88bf7 0x21d633382130cc5) (w 0x15d247ac0eb1811 0xf45134e6f8a52 0xf62513c107007e 0x2452738c43b087e)) (q (w 0x25409f49158dc2 0x39d63998cca9ce7 0xa8273bc49d0cf1 0x1a342e04e79841a) (w 0x39f6313844b1cf7 0x2a9273fc23d0ccd 0x8f42e04aa58352 0x13c42ea4e818472))) (q (q (w 0x3a1610c86689d07 0x29560b8858d14a9 0x7924a1c3731285 0x3c439f4e878332) (w 0xfc02481d681e3 0x2d1a1d8c3b11d13 0xeb42714e8b8e4a 0x132a746c5f50e8e)) (q (w 0x2fa211ac379046a 0x144c34c4be98e5e 0x3a3e0e68a708a27 0x1e644d383ab17bd) (w 0x14ba4d3c4a90e7e 0x138a297c77b0f66 0x1ece2fa87471d12 0x30225efc06313b1)))) (q (q (q (w 0x277c1d385cf0a1e 0x10fc07584a916a6 0x3a466d884049d13 0x3ac21f8e891b69) (w 0xe9c6db4e8981ba 0x204c16687fc9d27 0x76411881ae9d2b 0x1b8c55d4e9783aa)) (q (w 0x3746d889a69d33 0x16340d2837b046a 0x269e25486bf0d66 0x18c271804903a9) (w 0x47c74b4e9b820a 0x3a2439e84e30ec2 0x37407584a91d36 0x2aec29f88849d3b))) (q (q (w 0xc2c3fe82ab0d4e 0x111c4474e9f97ce 0x3a740b38e9f088f 0x353c4d386bf01ce) (w 0x3a3411a8e90934f 0x24b421f86b30b1a 0x1afc08389030952 0x3a22748c0dd01d6)) (q (w 0x24b421f8e911d26 0x1afc08389030952 0x1ccc54d49a7934e 0x2f9c4304e918616) (w 0x2932749c9a7109e 0x334e0a7873319a6 0x135c669853f10b1 0x1fe418488610a66)))))) (q (q (q (q (q (w 0x3a4c083890301ce 0x1afc2618595134e 0x36b635f8dac934f 0x1742684c72f1a11) (w 0x16ec34c4e938d36 0x1d1c0bf8e9a8b77 0xec23d9c75f0f66 0x1d6c1d68e9b02fe)) (q (w 0x1e4c3be877f0e72 0x334c473417f8f66 0x3a6a1d8c80911aa 0x74a3adc8671422) (w 0x17040b3863704b2 0xa0c34a87710556 0x384415c8325063e 0x1d6c6db87450346))) (q (q (w 0x1f3c5f28b8f1802 0x12a435f829d0f66 0x1cfc20d87988eb7 0x13243ad83a71cd2) (w 0x138c06e80eb01ce 0x132625486bf1b62 0x1d6e5f28b8f1801 0x2f9417c8b970435)) (q (w 0x1dc42e0863704b2 0xc9418f82830d2a 0x68c70887450572 0x108c3ad8db7075a) (w 0x138c1bf817f0842 0xa743d987cf0f16 0x1acc25484cb0d7e 0x5fc1b7840482ff)))) (q (q (q (w 0x15446d884c90996 0x1ecc271843f01ce 0xa7407580dd0d66 0x353c08086bf0952) (w 0x3a64430417f934e 0x404481855110c6 0x39c3fc88590d7e 0x404481853f02fe)) (q (w 0x7dc3bf417f8d7e 0x2f7c3a341f785f6 0x86e35f8db1080a 0x3a2417cc0630241) (w 0x10fc10d82350b1a 0x1afc359810109c6 0x334a10dc0dd0952 0x3404a42fb8622))) (q (q (w 0x1b9428384810932 0x4fc2c1822b0c2e 0x39d418886f90b0a 0xdfe102814f0e66) (w 0x21bc10d887110f2 0x135c26180ed13c2 0x3ac6a7853302fe 0x108e21c85728437)) (q (w 0x86e10d853f1a9d 0x1a6c4bb89e3059d 0x81439986f906be 0x86c076884c8933) (w 0x125c1fa417f82fe 0x16e434c421b8bba 0x16e601381d48993 0x1d6e185873306c5))))) (q (q (q (q (w 0x1df673e8ae71315 0x1dfe47e82cd111d 0x8223d9c1c10ba1 0xb2c196833102c2) (w 0x131a433c2050592 0x131e37e82b10bfa 0x762481c01d16bd 0x25d24d3c01d0046)) (q (w 0x1b8c44287fd0e4a 0x2d7e3b08e969423 0x2e5e21c84410cc5 0x7625d3c6e1174d) (w 0x18fc2ea4cd38426 0xa3e14784989d13 0x244224cc32118f5 0x24460b8828502d2))) (q (q (w 0x175c31d85911a71 0x3a6636982ce98f7 0x288a74ec3110ff9 0x1db274fc6d30666) (w 0x3a6212ac25904aa 0xc441af4ea18666 0x21bc4a088dc9d47 0x1a62753c8df1d4b)) (q (w 0x3aae15a8ea985c6 0x21c443c8d1910ed 0x3a543fd4ead90f6 0x3abe5f388909d2b) (w 0x2e32758c53f11b9 0x221c759c6d30666 0x3ade39988de9d6b 0x3ae60b18161058d)))) (q (q (q (w 0x380a75bc7271d6d 0x380e36785910c76 0x3aee36983330e35 0x219275ec1a30b89) (w 0x1cbc43b4c019802 0x1b8c75d4ebf90de 0x16b2760c87b10ca 0x1c9c7604ec38d46)) (q (w 0x175c2d64ec190f6 0x3b1e30c81929d8b 0x2412762c5911d89 0x8141044905840a) (w 0x208e10288228413 0x27923f0c2050fc1 0x81418249e5840a 0x26ae10289aa860b))) (q (q (w 0x19ca537c20514dd 0x8145414673840a 0xcde10283369507 0x2c1254ec2051539) (w 0x8144d64b05840a 0x293e1028a4e935b 0x324b8c20512e1 0x814555400d840a)) (q (w 0x294e1028a529557 0x2d424bbc20512ed 0x8140094b51840a 0x5e10280168027) (w 0x2be244dc2051135 0x8145e14af9840a 0x2cf61028b3c9787 0x2dd25e7c205179d)))))))))) (q (q (q (q (q (q (w 0x81441e4b75840a 0x20fe102883e907b 0x315262bc20518ad 0x8144e64c55840a) (w 0x11fe102847e939b 0x25e2466c2051199 0x8144224979840a 0x35361028d4c908b)) (q (w 0x255a627c205189d 0x8144df4957840a 0x35261028d48937f 0x36e2386c2050e19) (w 0x8145014db9840a 0x37de1028df69407 0x35f24fcc20513f1 0x8144e34d7d840a))) (q (q (w 0x271e1458eaa840b 0x198c33482370c71 0xccc54c8e1e8c73 0x22ca54cc2910da6) (w 0x343ff4eab9572 0x3b2e76088789d93 0x3b3600680170fa1 0x34767c0170f75)) (q (w 0x3b4624584811a92 0x3400b80130fa5 0xde474684049da7 0x12a407584cb01ba) (w 0x368a746c6bf0d66 0x1cac46d4da38522 0xc1c5ca4ed58e5a 0x3b5e14888cd0302)))) (q (q (q (w 0x22146d18e8d11ad 0xb345238ed69b47 0x368c396888f05ae 0x36da6d1c17f09ae) (w 0x12a625489df1d1a 0x153c29f85331b46 0x2ab26d1c8fd0a92 0x3b443d4db782c2)) (q (w 0x1a9c6db8a6e9d1b 0xd841ae871b04c6 0xb5436983330e5a 0x2784432886f029e) (w 0x15242548db781da 0x368c746853f0a9e 0x24126d1c53302fe 0xd841b18ed7860e))) (q (q (w 0x29b4482835c9db3 0x3b6676c826304de 0x239c66880e717c9 0x3b226d1c17f1b46) (w 0x2412764c0170026 0x3b6e1ae836304de 0x368c76ec0ed10f1 0x3b7e26b8d949b47)) (q (w 0x1b8c75d8a111b6d 0x12a2508c0e70e4e 0x14cc508854f0a92 0x12a66d1853f02fe) (w 0x130c07382fb1025 0x12a476f88df0a93 0x368c29984d70b2a 0x21bc1bf89e08953))))) (q (q (q (q (w 0x153e07684c310e2 0x153c1858cd10761 0x135c29f84c301ce 0x12a40bf8da30a66) (w 0x208c14989568763 0xc2c5f782ad054e 0x153e41f894c8953 0x208e00680170f55)) (q (w 0x2846482895706c1 0xc2c5f787270a9d 0x334613189768a9f 0x255a3adc30b0eb6) (w 0x368e1b1835d065a 0xc0458289571661 0x3b44324b319b46 0x2f4e5e98d429b6f))) (q (q (w 0x3b3a76fc2d302fd 0xaa2767c00d0026 0x187a770c16302be 0x4fc37d808f0122) (w 0x3b96312871c9dc7 0x206c773c305127d 0x17a46564ee98e4a 0x4845138c089dd7)) (q (w 0x25e467a4eed81d6 0x53c16b8be50e5a 0x39c0bf88dd1022 0x7a20bfc53f1282) (w 0x30f24bcc27d0bd2 0x291c1654c3d866e 0x14a47764cf582c2 0x10fc083850f0d7e)))) (q (q (q (w 0x53c4f0492f925e 0x1c94188893e9ddb 0x24bc43789e11ddf 0x3bc60bf83b110f2) (w 0x3b6c17f830d1421 0x1c9477342ff8e5a 0x3b6e03081209423 0x1c6c19c8ee913c1)) (q (w 0x1b4c43787250dc6 0x3bc4432853f10f2 0x8220bfc53302fe 0x5fa773c26704e6) (w 0x3acc427417f81da 0x6246f94ee990c2 0x3bc66a288f09be7 0xb540a783111b45))) (q (q (w 0x5fc4be88fc9de7 0x5fc4488b491dbe 0x1522746c17f1d1a 0x39c40984c306fe) (w 0x14cc26b892f11be 0x3a340bf88fd0762 0xec66ab857282ff 0x158a2a4c77f10f1)) (q (w 0x24be5a38a2308b6 0x62102c3370409 0x6600680170026 0xffc02d85e1079d) (w 0xf3e2ae857907ee 0x23e22bcc42b07f1 0x19ea746c7250e52 0x353a76fc4970bd2)))))) (q (q (q (w 0x4c411417f82fe 0x3b360098ecc9047 0x347a77ac32d0411 0x1aac44c4ef78522) (w 0x8e40d648999a3e 0x5fe2a8817e9df3 0x34d277dc5fd0b39 0x1ccc3ad4efd836e)) (q (w 0x22145f388dc8eb7 0x57c5ff88469dff 0x5fe0bf8d4e9e03 0x3bca6a7c2f50411) (w 0xcc477a4ef38e66 0x1d6e5f7875a9deb 0x7840f485e50331 0xdd61ba8df89e07))) (q (q (w 0x37e606e80eb0e8d 0xf6a782c62f0e0d 0xee1d384e30076 0x16121d3c58d0469) (w 0x2732783c72f090e 0x177c44c49cd8e6a 0x17943058ec29133 0x6640f14f0998a6)) (w 0xf0b9bca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,38386715538020300621275180),(2,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(16,1026920227353051177),(20,6789194545579405975685),(29,4353823459647911657479),(33,77077913371529712034717864),(68,572022030170832951),(69,3431436710868706017286),(78,74357830281905344559374511),(83,218256749289476),(88,69826907979831),(120,1787975784867184646),(121,609134207365628273693405282454),(134,4353854987594686193683),(145,860257356004376670),(148,1126021967331434643),(151,8043627195132428828812),(153,1148557009375109293),(154,9076870067985376272585),(155,14430150725),(156,8043667713235424002181),(160,55528558764037),(161,6375858184),(163,450568),(164,9408924972110828986569),(170,122603130593353),(171,140204712960173),(172,1148557009375518910),(173,139104395829405),(174,123709488275666),(189,10773132750418941878276),(190,10773348923201055662084),(191,712789),(201,810742502202318980),(202,1026915284316102788),(203,1026919682362613892),(204,1026919682631049348),(210,463926292795170823),(213,10846928735012546469894),(214,10847144907794660253702),(215,10847144912193109417990),(225,819750800968704134),(226,1035923583082487942),(227,1035927981531652230),(231,140204713058492),(232,56631627014151),(237,9445872501803636400285),(239,8855504633849214927005),(247,8892362091552025682056),(248,4132561616003654074417),(249,4280131069392286621781),(250,1148550411231887567),(251,274751466194173980),(255,633898146676441616215547707565),(258,77075810226505036154028182),(260,102266259734690),(264,1040449725718405270),(269,72846304040972138493558980),(270,8892402627796626940069),(282,4280099542544755081293),(298,1783487578738401321),(299,33853944681723146380099628),(304,17248010352),(327,5192923324203793993797842125455510),(333,837769598330101906),(344,1153060605445709988),(345,34088551759894),(349,6715317457704702353462),(353,105014636109975),(354,855785096552431766),(358,140200014946454),(368,14430150852),(376,1108009767241474203),(380,2751643655),(381,76472970819354883167781021),(383,77077322864021030227411101),(386,1139514621251829917),(411,1148522920622260386),(416,108312969494662),(417,4685981958111746252841),(419,9408812373322977894601),(426,27179327494),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(442,27203967239142594794635270),(445,4280099542544754745349),(447,76473007712843030586884253),(458,954875284611965060),(459,1026932878649892996),(460,1026937276696404100),(461,1026937276964839556),(467,4280108551393277263949),(472,98531217871284160220946438),(484,963883583378350214),(485,1035941177416278150),(486,1035945575462789254),(487,347125403320250879887809131271706008281224),(504,72544146368541726703468748),(513,1022380894336098340),(514,224306412503116),(516,923326993851793540),(518,9408924972109419585698),(519,932334193106534532),(521,986377388634980484),(522,119860593524899),(529,53332622827591),(542,531481387455881295),(547,1135006622905974812),(548,572019280922140745),(549,572024230469492830),(559,72240992499850645983035528),(574,831924723608170158330560716809),(575,65894390187793823386845316),(588,572022030170808375),(593,1080987069898621072),(594,1071984270166769830),(596,1148557005549904041),(597,36876591452319024235061298),(601,77380661434359820882550991),(608,981902380739747986),(610,4899282966),(611,77380587354613807747735620),(612,302093037177455999925646581810),(623,51682885550102),(626,108313439240333),(634,999917878962077846),(637,1013428127551529110),(649,35667591764660558150385714),(657,572019281996062790),(663,3542193746400837730332),(676,1134989577925607476),(679,9408979020801096720553),(700,71637415024765417651994760),(701,9335178524913900683425),(711,216060880781411),(713,15436906723),(716,30239858483222),(720,1153060609002537133),(732,310770916827136005),(733,302093037177455999925646409767),(743,55531042119757),(745,9445881510650212442287),(762,224855966539780),(763,631419243840446821342454792354),(764,8560262142083443769477),(765,14610393325660497461292),(783,1080994217999302828),(784,1135039063399170220),(785,1135037413527748780),(796,110621361583211282659147854),(807,1144046262788341966),(808,1144046262788341934),(809,1080995317645164718),(810,1144046262788145326),(811,1144045712428351662),(814,9408924967160140701858),(815,572024230804594735),(816,76774722469722402436710526),(825,633901471333153050184327495884),(835,981902380337037398),(837,69825297104947),(887,1144052860663316666),(896,8523427204579471057065),(901,69826371108926),(902,9335115446478148223133),(904,9482775003198496850098),(905,14362787959),(910,1153061708313116862),(911,1135032463845400645),(924,213856219611140),(925,8523276326),(926,216055242866692),(927,218254266122244),(928,1153024871049322663),(929,213858904293420),(930,222652312633348),(931,224851335888900),(932,945855437886111891),(933,21762140573662811898560516),(935,56631627399206),(936,9445881516150925017278),(938,3350811),(940,3252517),(941,76472859972236361761890464),(943,3350821),(945,3252519),(947,140754468380836),(948,216057927548972),(949,213861052039244),(950,217707194990636),(951,216060075294796),(952,222105241501740),(953,224854020571180),(957,220458121805900),(958,455617248347862554591932244062),(959,1135006621967040566),(960,77380587593332632860598448),(962,43985364631593),(963,3252549),(964,3318085),(966,69826371133495),(968,3252551),(970,222657145061452),(971,14757823148216879308818),(972,217709342736460),(973,224307217989731),(974,3187055),(975,9408947493957323702462),(976,572024230804987983),(978,3691323409),(979,1107989974220185750),(980,15053047628335000698926),(981,756685010740740136),(982,1026900988382969956),(983,1013427027636928646),(984,3099287206958534279172),(985,74357498236005667501957255),(987,900800198816596040),(988,954843394345042004),(989,138548264091780),(990,9445881522748665594029),(991,1143994578694602878),(993,8043627195132428779653),(995,1080944183911415920),(998,963850593599782998),(1000,819735405523927094),(1001,1035908187637710950),(1002,1008886589873487968),(1004,657604719426961424),(1008,8523251547150365327510),(1018,140204713033911),(1023,810728206269186100),(1030,963883583378350231),(1034,1026930679424852100),(1036,486444289657053225),(1038,65289853477490068022427795),(1040,572019281996062758),(1041,981897982156013608),(1042,77078356138425126672310434),(1044,1139511323186798761),(1046,486444291267928132),(1048,1837521980522930254),(1050,633902378470248625024578281678),(1052,8892393620595224207441),(1054,9408924946269285400736),(1055,9408979020801566482594),(1056,463926291520200745),(1058,9335065912380543484049),(1060,495452589698629654),(1064,47834460635158),(1075,9076626847213796294806),(1082,62129789599789),(1086,4280099526050402705444),(1093,564566551308115938458780082333),(1097,454900949786730537),(1098,75868618468384028733915198),(1099,8560329705973257527462),(1100,72846303919357355160314006),(1101,1148541615004549255),(1102,1153060609606918317),(1103,9445872513900076630220),(1104,9445872508401713086677),(1105,69824827285557),(1111,53331213451281),(1119,981901280825409620),(1126,633902377326298265033976938658),(1132,1008926177124515936),(1137,9445579743636588200111),(1141,138551887323177),(1145,1080983771162443888),(1146,3431499768410919239686),(1147,1144034165945630846),(1151,4353895523839958990921),(1152,846777897163497605),(1153,2751774725),(1154,140200551743650),(1155,69825297276990),(1156,6510272582),(1157,626454484077928788278213591120),(1158,4353895510643671613462),(1159,463922444504735766),(1160,2576009637333004807194080471728132),(1161,1071984270166614182),(1162,572019281995743291),(1163,1153061708313116883),(1164,14698610901),(1165,67624126308374),(1166,4686004471159463534614),(1167,423386197889835030),(1168,16846094549),(1169,1153060608667222229),(1170,531458844581601302),(1171,47832917008437),(1172,140754603188460),(1173,9408839395470833500310),(1174,47834259308599),(1175,633902378470275643323539177662),(1176,972894631594893445),(1177,1067452075250319412),(1178,1067469667436363860),(1179,140754468921580),(1180,531485236082286662),(1181,17114833084),(1182,33854018585810625662386222),(1183,140754603188412),(1184,17114833077),(1185,4280099535397795209252),(1186,423386197419933718),(1187,74357498236005668642955430),(1188,8523368657784919367830),(1189,572017632124526614),(1190,9445818437715709329577),(1191,972894631594926281),(1192,1153061709319864508),(1193,9408852905719019782279),(1194,140204712927420),(1195,102266461036706),(1196,954868135906754644),(1197,118761551667401),(1198,463924642386993193),(1199,1153060609002873020),(1200,3320765255823988736044),(1201,9408924976506190790818),(1202,103366442524819),(1203,7933005284632488460420),(1204,9076626847213796114495),(1205,140754468946101),(1206,14497276117),(1207,9408695262688423854230),(1208,77075810226508334890238102),(1209,16912711765),(1210,1153060609606459549),(1211,9445872479810987868322),(1212,72845197051654290325774472),(1213,1153060609002676412),(1214,1139511873076895901),(1215,7010591510958125162646),(1216,522474188402360356),(1217,1044936279962443912),(1218,531470389923471382),(1219,572022030372397118),(1220,1139534415481462938),(1221,572019281996005438),(1222,1144045712428294318),(1223,8892402627797768077488),(1224,77380144857964063808397509),(1225,77380661380282536600871072),(1226,77380587593332631719485609),(1227,4686004471161141313558),(1228,7932928714643804045462),(1229,74357461157846294518423702),(1230,8892235968219517862024),(1231,8560320698775009566884),(1232,9076816018191502762162),(1233,108307264643142),(1234,9445881522749001547998),(1235,3221561349),(1236,3800484172986658922532),(1237,76171182117838041390874820),(1238,1139514621721690274),(1239,522450545815232548),(1240,178676679950412),(1241,68009936571622983665598632),(1242,572010484829143110),(1243,9335097462319832735940),(1244,531458844581601318),(1245,9445872502353392271541),(1246,8523620432),(1247,633901773564598946088650817693),(1248,9224412492627606724791),(1249,9076816018191838306487),(1250,3800484172986658979881),(1251,35667591764654508688728102),(1252,9335160511064878760114),(1253,572024230804963383),(1254,72846082495377524697333917),(1255,62128917282889),(1256,8523620407),(1257,9445818464106941382829),(1258,1148555905367113890),(1259,572010484829044791),(1260,712712),(1261,1237000),(1262,62128917299217),(1263,454914145604223049),(1264,12080873557),(1265,1153024870445277344),(1266,633901471333153050184327233708),(1267,9445818464106941120593),(1268,2751643665),(1269,9076816018191838306482),(1270,40136872591401),(1271,8412616116498780954676),(1272,8412616117598292582454),(1273,9445872502353392214173),(1274,522473088353935396),(1275,846777897297813668),(1276,1040433780048076967),(1277,860257356004376686),(1278,508960089106333737),(1279,508960089106333764),(1280,4353927053983474966566),(1281,981897982156251301),(1282,454910296977907782),(1283,138001327235236),(1284,109961632456776),(1285,131951865233493),(1286,101167217918125),(1287,900799097895395409),(1288,9408979012004332454045),(1289,92368641007625),(1290,9335097462319832473764),(1291,53332622876701),(1292,2576140873486050001007670894960677),(1293,609126650398519927660924878935),(1294,14966071388),(1295,963849490866184201),(1296,3691053063),(1297,9445881522749001547966),(1298,1122326),(1299,531472588476588039),(1300,8560320698775009263749),(1301,103364630290572),(1302,454892702174330888),(1303,62870636653085369849487502),(1304,454903698095939622),(1305,9371909852130196578344),(1306,9224480046622218576019),(1307,4868332964281059952614886513688712),(1308,1044961022799618212),(1309,14497259589),(1310,118761685950660),(1311,522476937181290532),(1312,9445818464106941358256),(1313,13825794191),(1314,40135395975206),(1315,14362632343),(1316,69825901289545),(1317,531485236082139206),(1318,77380587588826831726575773),(1319,77378263046846124922241169),(1320,100066027806774),(1321,77380661141591754940874897),(1322,35062649252997232725401638),(1323,4665518777507808689520197888180360),(1324,14362534021),(1325,1080973868241920017),(1326,633897844481691030827545395344),(1327,4685981958109867147281),(1328,123709488275652),(1329,9076811514592278274246),(1330,972895730301067411),(1331,1148555359034204343),(1332,74357239909522245437104278),(1333,109960826789897),(1334,103915996954786),(1335,103915527094429),(1336,531485236082286630),(1337,980486596373007170792585642030),(1338,1144046262788087982),(1339,38387490413869084560539692),(1340,4353895523839958917158),(1341,8781695141208258961583),(1342,8486403092793753395252),(1343,125906632220841),(1344,4990047236500344315685013342699654),(1345,77378041681410892001181853),(1346,1153045214564843665),(1347,554007632735428678),(1348,9445746394416463552672),(1349,1153060609606516845),(1350,9076870067985174544455),(1351,9076838540034976899143),(1352,139654888939607),(1353,139654889914463),(1354,62127306473489),(1355,508946894631018513),(1356,633902377621446170213531058336),(1357,1153060605445734581),(1358,77380144632757692482732192),(1359,8523251547150365376687),(1360,463926292795432998),(1361,1076425189040603206),(1362,531481386717470727),(1363,1076430138118160478),(1364,139104999973052),(1365,77378189259870929595662481),(1366,1148519072331612326),(1367,7859258795100470001700),(1368,9076843046387410583663),(1369,9445872513900143747260),(1370,8855473099851636269140),(1371,8855401035659521876039),(1372,463918595878494230),(1373,1139548159779184797),(1374,9076843046387410083975),(1375,9445872477612232949920),(1376,77380661366797577248817318),(1377,1022420481855627428),(1378,108307264643113),(1379,124806919266468),(1380,77380587521266241387331744),(1381,77380144857962415681773744),(1382,1067447680156934276),(1383,9408911461862038323366),(1384,9408852906269715513494),(1385,8892371100950437871782),(1386,360328106927792145),(1387,8523224525002509566087),(1388,65543),(1389,1031425481885761669),(1390,9076874545743393079471),(1391,60480052568102),(1392,8523251547150365401238),(1393,70126220906302428157116551),(1394,9408852906269715611798),(1395,828762946816958503),(1396,572019282331623472),(1397,9076816013242291151026),(1398,9076626847213796245567),(1399,846767450393649285),(1400,7969961829224622252167),(1401,7674638256168252833814),(1402,62870636594536924620849285),(1403,1153060605445644453),(1404,9408947495607328972962),(1405,9076798001594171441302),(1406,1144030860094988372),(1407,4021840617514677665836),(1408,8855337954475728314409),(1409,8892375604550803497161),(1410,139100905914530),(1411,1135011022027219100),(1412,9445881518900173586611),(1413,9076870068535266418886),(1414,633902378211998707192077582498),(1415,138550679625751),(1416,125908377288905),(1417,1130533264211607716),(1418,9445872506202756776100),(1419,125355601207437),(1420,463922444504809545),(1421,77380661380311127124476073),(1422,119990241451739539671531524),(1423,8855473082259450224692),(1424,3691323399),(1425,100617462030469),(1426,16913301621),(1427,56627600588807),(1428,15302295669),(1429,5192923331761425261497769799622866),(1430,62125158727697),(1431,454896551270432809),(1432,77380587336600512307151008),(1433,9408979023553500029150),(1434,14295908421),(1435,4353895502396998885398),(1436,118211795820740),(1437,7047444454062500708488),(1438,9408947495606255190178),(1439,508960089106317320),(1440,26642915369),(1441,62128917225549),(1442,743157716969340996),(1443,9445881522749001416894),(1444,139648446742613),(1445,140754468405429),(1446,1153060607526084765),(1447,74357719596934553157623974),(1448,102266460979345),(1449,454910296977907753),(1450,14610325770565971460142),(1451,9408965508355497582782),(1452,8523620444),(1453,454903699236519941),(1454,64875347238962),(1455,118478493701241618152095750),(1456,4353679326865501896711),(1457,12282405021),(1458,13355458647),(1459,1837530776884428881),(1460,572022031244574779),(1461,508967237811044429),(1462,9261373529272213880982),(1463,6510215247),(1464,14430150857),(1465,6510305365),(1466,132503634845858),(1467,968378385771700374),(1468,463901000940683272),(1469,62871559003799854209179781),(1470,64874877435942),(1471,572024230805094497),(1472,522470889196527684),(1473,118211795820677),(1474,64875347238931),(1475,69825498669085),(1476,572022030170726447),(1477,69825498669141),(1478,1148557009710989502),(1479,12617965749),(1480,9445881522747390746814),(1481,140204713017532),(1482,103366375415972),(1483,62129655373895),(1484,140754468438203),(1485,130299712094288),(1486,3099287206958198734852),(1487,572024230804987966),(1488,77380661380308376600780976),(1489,33853243727977340482420752),(1490,118211795894473),(1491,69826907979835),(1492,12685058222),(1493,69826908004411),(1494,887303695062114436),(1495,1135025315879510148),(1496,9224480048822248685746),(1497,1040453574143418569),(1498,999917878961684551),(1499,72846304000439192561197192),(1500,4132561614353581309996),(1501,9445872508951535780027),(1502,139654888955999),(1503,4132331908230449299472),(1504,522476937181208581),(1505,633901773896662832675353378978),(1506,108306794856456),(1507,1639371844329504817),(1508,1153060606586691772),(1509,3099395317541934088198),(1510,9408979023553701462238),(1511,8412697195593711812805),(1512,1824027674583752780),(1513,727944410211952903635519995927),(1514,4899397673),(1515,9408979020803647135934),(1516,1148556459619770470),(1517,522476937315917860),(1518,59380540940324),(1519,5838807047),(1520,531481387456012367),(1521,1783495277937418316),(1522,12685058076),(1523,16980041909),(1524,9335137992514435580061),(1525,11953868506667541897220),(1526,53332622778385),(1527,103366442524835),(1528,860252403705200678),(1529,77380661380308928101482672),(1530,522476937315917892),(1531,40134926188580),(1532,138001058799780),(1533,14610258205025279508553),(1534,1153061709319864501),(1535,139100503318692),(1536,100064014286900),(1537,9076798001593969074199),(1538,9445881487010712445104),(1539,141299458900022),(1540,3431499764562493751300),(1541,609136625549340423124380074134),(1542,1148538315999994054),(1543,70125667467949770584162437),(1544,5132058759699407531524040141357188),(1545,609136625549358428175966994566),(1546,574473094970082798742581878982),(1547,633902378359595187678180262094),(1548,9445818460804647608401),(1549,8191327264457543311495),(1550,69823657410009289765077124),(1551,923341288442667153),(1552,77380661420849022000152751),(1553,1153061709319905485),(1554,53331616145476),(1555,8412548563055132721192),(1556,4899127303),(1557,9335097462319832539309),(1558,4353895526039519092809),(1559,1067478469435760772),(1560,6510207049),(1561,98531217821736868141146180),(1562,12027664488512367419431),(1563,8560081976655523119113),(1564,255033179546539802133392408580),(1565,7674638256168252850309),(1566,5172623571047844377542671662915746),(1567,64877494984786),(1568,722992045518114597826852093956),(1569,1076486768202145926),(1570,119859250946199),(1571,6510313559),(1572,7859218307238809895077),(1573,77379554490087314904653984),(1574,1035950524204638342),(1575,77380661434355418943291554),(1576,1139548160853377249),(1577,1153060609606951141),(1578,9335137969974581412000),(1579,1148550411634221218),(1580,454910296508121096),(1581,1035941177416278153),(1582,77380144830940816776732848),(1583,1067416890140016708),(1584,531478088182808598),(1585,1148557009711120574),(1586,62128917299273),(1587,62128917282833),(1588,4353940564784773193801),(1589,70124486732196270763475077),(1590,69825498619933),(1591,1049447026616762533),(1592,51682885648406),(1593,8412544059460740776068),(1594,1139514620848177180),(1595,1139548160047677613),(1596,14698586308),(1597,1148550411634647238),(1598,69826572460105),(1599,8892375604550803300525),(1600,6510272592),(1601,1062977070912282788),(1602,950324398870159382),(1603,9076770979996407218326),(1604,4280153587390423343172),(1605,8301994210402390835365),(1606,633902378211985178800606863526),(1607,9445746394416194781329),(1608,74357424264358147300638888),(1609,508966138030923824),(1610,17114833053),(1611,130304007086190),(1612,572019281391935567),(1613,2353036845539348962563239633846340),(1614,292182262348916477983153790980),(1615,77380661434329030999867565),(1616,1144006670839177256),(1617,1031443076219551945),(1618,1031448024021876937),(1619,15101255893),(1620,56630687899667),(1621,1035925232349929606),(1622,77380144848956865694474416),(1623,34088551882774),(1624,9224480049372071608498),(1625,887312493034512518),(1626,9445881516150320775343),(1627,9445818456959444771017),(1628,118761551634565),(1629,9335137992517187010705),(1630,74357719601440902302261449),(1631,9408884439714182586569),(1632,9445881521099398504670),(1633,8781695141208057897161),(1634,9445881514501254799550),(1635,9445881516150522241214),(1636,70126147096801536703266948),(1637,140754468831389),(1638,77078097838972647616594086),(1639,140754468946077),(1640,9445872479810987827362),(1641,490917101146767368),(1642,8892235966570250420388),(1643,4353895502396931825702),(1644,105011279749170),(1645,77379554490087314904318097),(1646,9076770979996205965462),(1647,64875347238965),(1648,8523276341),(1649,1153045214564843677),(1650,9076798002144061571207),(1651,574473397570472581674774593668),(1652,4899127313),(1653,5838921736),(1654,118211795853513),(1655,91813382119446),(1656,1130525566757953671),(1657,8302034751047589240992),(1658,9076761955752708817059),(1659,9445818463007429755049),(1660,125908578640073),(1661,14497259667),(1662,139104999973045),(1663,1153061706366836926),(1664,8781695141207319584934),(1665,1135039063399170237),(1666,9076798003793396162695),(1667,62871706577752443885592712),(1668,9335137994716411764893),(1669,77380144848956864486310063),(1670,1049465172316979241),(1671,4990042282019735149658621567631494),(1672,9076622340864584368191),(1673,9076798003793396162710),(1674,1139543212245655740),(1675,7932955736241568268438),(1676,140204713058533),(1677,13503584177088541343783),(1678,140204713017569),(1679,8523224525002509721750),(1680,1144037465621381325),(1681,101167352160420),(1682,125906363785385),(1683,1139510223473770653),(1684,65289853509024612403519621),(1685,4353927053986092474441),(1686,1144046262788145329),(1687,846779546632364196),(1688,8560320698774741164228),(1689,9408979012556504359090),(1690,8523251547150365376678),(1691,1153060609002479789),(1692,9408911461862038323398),(1693,1837528577726980174),(1694,9408924972660920205478),(1695,30829305680793252013326340),(1696,71335183677961894102401192),(1697,727944410211952903635519995910),(1698,1040457421293019305),(1699,139104396083357),(1700,1013429776953188487),(1701,51682885484599),(1702,9445872513896787853474),(1703,619027450555899340452879679642),(1704,131957436235919),(1705,77380513828847945061359776),(1706,9445818456959444754633),(1707,12027736547755672788998),(1708,5839069225),(1709,9076626847213796319401),(1710,140204713017501),(1711,22542538801169),(1712,531476438915366931),(1713,1013428127954256068),(1714,125908511531209),(1715,1004367593928802326),(1716,1153045214162190493),(1717,27204004159657838140555282),(1718,1067469673342738564),(1719,631423777755100336306609701014),(1720,9076653871010986516646),(1721,70126220762173494038503560),(1722,1085491219550249117),(1723,508962288800735305),(1724,16846069956),(1725,117112082866375),(1726,77078356160951919157158050),(1727,1153045214162182304),(1728,14026547294),(1729,12839352759550854438940),(1730,14966988897),(1731,9445818456958840676512),(1732,4686004472810408910927),(1733,30239925518358),(1734,34088551882790),(1735,9408839397120100843670),(1736,531472588476825619),(1737,51682885427238),(1738,139652338819167),(1739,17047142519),(1740,9298059795204005199880),(1741,139652338819164),(1742,8523538487),(1743,9408852905719624155286),(1744,62127776063527),(1745,77378189259870930065440928),(1746,34156213138218936416452684),(1747,2353039319001465177594693394219044),(1748,8523409192380991725769),(1749,572013783363805225),(1750,69826371084375),(1751,8523726935),(1752,64877293658194),(1753,4686004479955556556822),(1754,30830486416546749686530052),(1755,100067638419510),(1756,1013429776952729733),(1757,9445872513900076433581),(1758,15235457220),(1759,6510329933),(1760,191870819483724),(1761,28110846098320300186370076),(1762,2140029502323630850052),(1763,277332120254906584634660798468),(1764,172882053839365383047538598453573272616964),(1765,1071983720276615337),(1766,8412679160296561352741),(1767,1135017066924613713),(1768,8043627195132965789829),(1769,2353007120167293719528285115924486),(1770,17531416839961858464342022),(1771,508967237542551600),(1772,3320765255821304053764),(1773,436896997912944708),(1774,9445588753034396278929),(1775,4353927053983005065238),(1776,4353927053983005089814),(1777,999917878961954963),(1778,8560118009301034123397),(1779,17047535735),(1780,116558702215221),(1781,14228357173),(1782,130303739035805),(1783,1153051809486839968),(1784,218254601764868),(1785,1031427681043259561),(1786,1783478785128718412),(1787,631424986976139917556459077794),(1788,27448221702),(1789,9076870067985173766183),(1790,8523538514),(1791,9076870067985174806567),(1792,963883583378350217),(1793,1148550411634647206),(1794,454892702644117512),(1795,9076870068535266394247),(1796,30830929165428868883472390),(1797,3800484190580187258921),(1798,463904850171043881),(1799,463901001410486280),(1800,56629010030633),(1801,8265123243004034801759),(1802,53332018855965),(1803,69825498677328),(1804,69826572509271),(1805,463922444504588329),(1806,342313158729703430),(1807,609136019573626447386241253544),(1808,1153045214162190481),(1809,9445881521099197178046),(1810,1071984270166507591),(1811,4827785482278566801817606686490711),(1812,609138439011897359808215982246),(1813,531472589483597862),(1814,1148557009174192318),(1815,819750800968704151),(1816,4686004471159463534630),(1817,531472589483655223),(1818,9076653869361651949734),(1819,1315079681447624741),(1820,522473088689348653),(1821,25994783138088232987705348),(1822,463922444504735799),(1823,40135395975204),(1824,62870046285209169761992837),(1825,1035941177416278183),(1826,8191327264457341083665),(1827,4280131070491999248425),(1828,162179173105668),(1829,34156176249234388490338350),(1830,1035941177416278159),(1831,43985364631569),(1832,105010273116201),(1833,255033179546553315131432206340),(1834,4899397649),(1835,14026793057),(1836,3320765255823652864004),(1837,4686022498754864357455),(1838,3099363781346674794502),(1839,53331481927688),(1840,4280099542545560346697),(1841,38387748713324312529608783),(1842,35062907538965853551075369),(1843,405370700942639145),(1844,43985364615209),(1845,26391030824967),(1846,143617668984422448746939432964),(1847,53332018856013),(1848,52232104517700),(1849,61662153550824910076641412),(1850,139104060448925),(1851,77380144857966263972266129),(1852,4279914870218672185389),(1853,554007632735428646),(1854,4686004481607575781414),(1855,508950742586228783),(1856,531481387455733807),(1857,609138438938087863865838977175),(1858,508950742452011053),(1859,4706083583113257583045430704406660),(1860,74357830277398994273820838),(1861,9408979023552627589310),(1862,141304358772848),(1863,35667370426254066463318025),(1864,139103321915573),(1865,9261310487124506099878),(1866,5756059760214342533148),(1867,88859811120683203371794438),(1868,9408695262138332397718),(1869,4353823459645763911687),(1870,1139514621787815964),(1871,1153061709319880887),(1872,1148518522240155798),(1873,9445872480910432272541),(1874,140202765713460),(1875,123153758814260),(1876,35667591764654508957196338),(1877,9298059789705776087062),(1878,810717209676251188),(1879,1144053405720756278),(1880,138553498263639),(1881,140204712902839),(1882,9408979013656820613174),(1883,141304223744096),(1884,1107989974287311011),(1885,1153061709118423223),(1886,4353927053984011837481),(1887,9482765963555997745204),(1888,9335052399378812026932),(1889,1130533264413204676),(1890,1085497268072390852),(1891,76473302878739515617616004),(1892,981897982156111924),(1893,999898081778909236),(1894,981897982156128310),(1895,138553096519884),(1896,1135030815786934473),(1897,1035947774888738918),(1898,141304357847136),(1899,1148522921024987298),(1900,77380661123575707633729696),(1901,1476534279),(1902,16912908373),(1903,77380144857960215047700649),(1904,12349513891),(1905,626473226597592412882832957585),(1906,1153061707239112815),(1907,1085469776657326242),(1908,1148539962044891176),(1909,77380144848953015792959657),(1910,123707139039317),(1911,140204712927389),(1912,76775239046128054444212326),(1913,9335065911829848146077),(1914,105015642783906),(1915,8523224525002711048342),(1916,10847144917140509089798),(1917,1067416890140016676),(1918,8523251547150365376681),(1919,123157449801782),(1920,12282405027),(1921,4888516330822665503396764843049092),(1922,4686022498755535159343),(1923,9335137992517187395744),(1924,9445872508951535845545),(1925,574473093789347045242760929446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755308,get4 s2755308 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755308 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195a786c7630f31 0x106c1ec4f0f8906 0x39e61078e789e23 0xd7a17dc37f05f5) (w 0x98c537437f96ea 0x17426d1cda31506 0x29d42e64a819502 0x122c1c383f69e27)) (q (w 0xa445068866870f 0xa446ad8a6c9e2b 0x380670081e89e2f 0x25e250ac1851429) (w 0x18fc2e649798102 0x3c6e21585849e33 0x314a78ec6450cf1 0x189c5434f1f8e5e))) (q (q (w 0x182c2f285ae950f 0x3c8e30c82089e43 0x16ba792c14b06b1 0x37d26b6c5b11ada) (w 0x18942e64f278e7e 0x3cae6fc84049e53 0x1c1a796c20d0cc9 0x6041044f2f8d22)) (q (w 0x3cc615382ad0526 0x1702799c3ab09bd 0x1fea315c62b034e 0x368469f4f358622) (w 0x3ce601e8d3e9e6f 0x2cca6d1c14f1b45 0x1f7279dc6470d9e 0x53479ec12100da)))) (q (q (q (w 0x3d0602f89d89e7f 0x244c22b8ee71c01 0x6dc68f8899052e 0x380631284a49133) (w 0x3cca7a1c3a50a45 0x1d8c6a1454d8a9a 0x66c15c4d438d1a 0x3d16246867c9e67)) (q (w 0xbfa6d1c2d51b45 0x5840f142ff829e 0xeac6ec4f4782be 0xe747004f49875a) (w 0x3d2e23183d89c03 0x185c1c28ec30de9 0x184c77a835a9d87 0xf727a6c2d504f6))) (q (q (w 0x1b1447f4f4f88ee 0x57c790884291ff 0x5be0b789109ea3 0x2062488c24112ed) (w 0xf227a9c6fd0bfa 0x3d43be405780ae 0x2b523bec6c509c2 0x55c4824f5588ee)) (q (w 0x1c627abc71b02af 0x1fdc58289050c92 0x1b8c18783111016 0x1c6422d8b469eb3) (w 0x1d0470f4f5b8dc6 0x9241624f5d858e 0x281e58b8a069ebf 0x129258bc4691811))))) (q (q (q (q (w 0xe6c1fc4f618c7a 0x3d9630989049ec7 0x2bb61418aed0d15 0x3d9e0ac8613066d) (w 0x25427b4c2230325 0x19ea7b5c1591eca 0x3b1c2d84f6d8c7a 0x3d9433a4ec78b5a)) (q (w 0x3d9662b863b02b2 0xe361c681910b61 0xd6a7b7c0590ba1 0x120c33e4f7184c6) (w 0x1b945ba83851406 0x7a27b9c5af0b5a 0x3dca4c1c98312ae 0x182c5598bbb0d46))) (q (q (w 0x38b63248e2c9ee7 0x78a7bac6490b99 0x62450a895713f2 0x17427bbc59114fe) (w 0x17747b24f139e26 0x20a477a8d349ef3 0x3dee16b8291036e 0x2c1418789051c59)) (q (w 0x3dce2f18f729c5b 0x2127bec8291de9 0x4c3db4f7f809a 0xd7a7c0c017001a) (w 0x52c3fd4cd199a2 0xb540d88f0a9f07 0x207c16a8aac9e17 0x2eee5dd8b749f0b)))) (q (q (q (w 0x3dd27b0c3b71ec1 0x3dd6367820913f2 0x3db24dbc385136d 0x184433e4f6d8906) (w 0x3e2630982089f0f 0x1a8c373809d0dfa 0x18f465e4f8b8df2 0xc643218c4e997b)) (q (w 0x1b9437d4f8d860a 0x38060cd8e009f1f 0x1a8c373809d0411 0x22444d488f09f23) (w 0x1b9441149a982e2 0x320e2eb8c829f27 0x1bd2791c6e71e45 0x1a8c6a04f958c2e))) (q (q (w 0x5bc1504f978dea 0x3e6e72481ae9f33 0x1bf27cec42b113d 0x3c8e18286f91e46) (w 0x1bf27cecf9d0de9 0x192453d4f9f8c3a 0x35428f84c09f43 0xa5c4e082f501ab)) (q (w 0x147e0188bac85eb 0x363a5d6c5031b51 0x1b5409a4d8f8abe 0x36a61698ef6826b) (w 0x22a77bc5dd1ec1 0x1c94259408b883e 0x1e0639787808967 0x12a26c8c6cd1b21)))))) (q (q (q (q (q (w 0xb5c2a744a985ae 0x3d460b28f508a9f 0x32f204ec6d70139 0x84c12b4cbd8bba) (w 0x36c62578db084af 0x37da695c6c91a55 0x1b546054df78da6 0x3af63658ebc9817)) (q (w 0x396a1bdc6b706f5 0x58c67a4e5b8d86 0x3c5e16b8f1699eb 0x1d6a76cc2d71db1) (w 0x53c4e6475b85ae 0x264e3958992939b 0x2cc2315c6cb0c55 0x1c9c7ac4b3185aa))) (q (q (w 0x3d863958f649eb3 0x3cc27b2c54513b9 0x1c8c7c64bef97de 0x29e63648a789e63) (w 0x38c2719c6cd1c65 0x1b345524e318d8e 0x2a661688a98954b 0x3dda7a6c7311e99)) (q (w 0x1b0c73e4f778bb6 0x335e0d38cd69cfb 0x8d2513c6cd144d 0x177c44c42358d6e) (w 0x36ce35d8db29133 0x2592731c43b1cc5 0x27cc0ed4f8d862e 0x1d6e185875a83b7)))) (q (q (q (w 0x3dda4c9c2d51325 0x1b2c66b49f385ae 0x1ae635c8e4699af 0x3e22731c6c51cc5) (w 0x3dde37c86fd0dce 0x191433d4305860a 0x1b947664f898906 0xb3a7d1c6f912f6)) (q (w 0x20327d2c69b0d4e 0x372c6a2889908ae 0x18b43138db4901b 0x122c240800c9133) (w 0x48402f83f89b97 0x3ea607387f69f4f 0x3eae39f8df50ae1 0xac437382271115))) (q (q (w 0x1fe2445cb4d0dfa 0x222c4ba4b4d81ce 0x281c37d488b862e 0x1cbc18b81df027e) (w 0x289c090488b9116 0x3eb6073880a940f 0xf861f084290729 0x164464182231a81)) (q (w 0xb3c18e870a9f5f 0x174425286ab0c4a 0x26d4270839d01ea 0x26fa7d8c53d0dae) (w 0x1cbc32c8f510c16 0x26b45cc8208937f 0x212c31d8ace9733 0xdaa567c16102ca))))) (q (q (q (q (w 0x3ece0098017001a 0x23ca7dac6a30df1 0x2e8c2b94fb78aae 0x6be01e81ae9f73) (w 0x13527ddc6e50de9 0x34527dec3890a0a 0x3efe2eb860b1f5e 0x24ea7e0c3331eb5)) (q (w 0x18fc33d4fc39c5a 0x267c5778ec69f8b 0x2bbe2c885d90712 0x3e2c58283511f89) (w 0x1b5c24b8d870bba 0x9a44bb4ec78e66 0x184420a497786be 0x1b5c2ee8f8b197a))) (q (q (w 0x1be437286fd1f6a 0x1b8c44e89289f8f 0x12bc3a38b66913b 0x15cc2348db5136a) (w 0x12bc4da4fc98a7a 0xc14135835e9f97 0x5841654fcd8622 0x11c47d54fcf82c6)) (q (w 0x15c42ba853d04c2 0x3f462208db49f57 0x237a7e9c1bd0411 0x323a7eac72f0e46) (w 0x23409f4c8f8a0a 0x16442ec899e9faf 0x185c1c785b29fb3 0x85c10686689fb7)))) (q (q (q (w 0xd7448883629fbb 0x90612082089223 0x20341878f0b1609 0xb547638f8b04f6) (w 0x286a406c7330dae 0xc7431284a51226 0x3ec434789070e0a 0x3f12489c6d70a7a)) (q (w 0x1cbc182827d093a 0x3e2e6bb87989437 0x31427d8c429072d 0x3f7e308894f0d4a) (w 0xc742ea86ab1a69 0x252c483839d0c4a 0x3f8636b84e109be 0x38947194fe38aa2))) (q (q (w 0x33bc0838db30c4a 0x12c469f4cef820e 0x2514700894a9c4b 0xc9c7124fe593ae) (w 0x1b346a5894509c2 0x41c7f24e25820e 0x12426f4fe58a7a 0x6cc18287fc9fcf)) (q (w 0x1e027f4c161036e 0xf245e780111dce 0x17342e884d30c7a 0x1a8c35286e70dca) (w 0xf227f5c5df0d36 0x17442e684570026 0x1b9426989f9071e 0x164434d86a50dce))))))) (q (q (q (q (q (q (w 0x2a9c7134fed8bb6 0x1b1435186a70dba 0x48e36e86c50246 0x2a9e3528ca51fd9) (w 0x3fac713c505099d 0x12dc2b34feb8d4a 0x14146aa8ef7099e 0x208c7348f809fdb)) (q (w 0x4fc23180950912 0x3fbe37e86190b0a 0x1a943728bcf09a5 0x3fce0a68cba9fe3) (w 0x1054009801706c9 0x134a7fac393071e 0x2f3c00b8ff786d2 0x2f3e20a8013001a))) (q (q (w 0x244a7fcc1bd0609 0x20227fdc6c5036e 0xdb42fe860b1032 0x248e28484d51246) (w 0x3fea7fcc1611ff1 0x11045aa4ffb8bbe 0x1b1426f894b163a 0x3ff601f8db496ab)) (q (w 0x47c26f894b0882 0x3ffe29e80db01d2 0x1ed46ab8fcb1b05 0x4047f14d578f26) (w 0x360e36281b705aa 0x1be45268619154d 0x3a74553ce75029e 0x135c6c187fd110a)))) (q (q (q (w 0x134c2378ac49f97 0x2c7425384af0f32 0x15440808ac589c2 0x203c4008fe38892) (w 0x172a800c6c50ff2 0x16947f7845508b6 0x53c5268ff50726 0x133c1b68bc90a12)) (q (w 0x3ed435286e509a6 0x40041888ccb0df2 0x3fbe36b8fcb09ae 0x40062828fbd1141) (w 0x2c441b6881911a9 0x1be42fe86a509a6 0x201c42c83111996 0x53c4885003a002))) (q (q (w 0x221474e82d91223 0x3fbc802c81f0ffa 0x3a40728fcb2006 0x1be47f48fea9f97) (w 0x1ff44428e9d137e 0x2d7a4dfc4d71b06 0x2d540828b5f8e7a 0x28b40ec82310aa2)) (q (w 0x2004404807102e2 0x201c3fb8ec71f7e 0x3fa632c85b70ff2 0x3fe437c85510245) (w 0x36c0748fe90622 0x40140728fcb137e 0x26fe0728fcb137e 0x6dc16a81011fc1))))) (q (q (q (q (w 0x3fa629e8fcb8d8a 0x17847f5c3e30b95 0x133c38285090c4a 0x1a6c35286dd09a6) (w 0x3fa474e8fb50df2 0x14f42b486c509ae 0x3fbe29e8c649fd3 0x3a47e4c1051f91)) (q (w 0x3fbc7ff812101b6 0x3942db880f1fdf 0x18941f68feaa007 0x134c26787050a12) (w 0x3ed437c86a50dba 0x135c36b90030622 0x400e29e85690d8a 0x16dc8018fef1119))) (q (q (w 0x6f45825003937e 0x248c2ee8fc71226 0x1fdc2b486c509ae 0x248e7f487fd0ff2) (w 0x142431285dd1fd5 0x1b7426984cf0e0a 0x3ed437c869b0d4a 0x14f480189230622)) (q (w 0x39426b89bf0ad2 0x176452649238d8a 0x116c28385cb197a 0x10cc45f8d7f08aa) (w 0x3ed409d813f0a3a 0xc440a78e7505f6 0x37246da42fb9006 0x26d474d823d0882)))) (q (q (q (w 0x1a3434987050e12 0x17f449a81710b3a 0x14f40bf86c50d6a 0x21547f788c11a8e) (w 0xbec45c853d1f96 0x248c44088030dae 0x3942db817f09ae 0x25da28ec0db01d2)) (q (w 0x4fc6f684e51dea 0x28b446a49238622 0x22641c480630092 0x129c56284d31152) (w 0x36bc27084df0c5a 0x360c42c81010aa2 0x5fc45c888511b6 0x1cc439980db01d2))) (q (q (w 0x30fa44cc6c50a3a 0x135c28484cf094e 0x15ca49ac53d0d8a 0x4142fa8fab1aae) (w 0x24d41e88fff0242 0x3a407285b702fe 0x24d629e873301b6 0x226449a8fef1181)) (q (w 0x147439885b702fe 0x22662848a3a8a3b 0x24d61e88071167e 0x3f424dfc41907b5) (w 0x137c4a5807100c6 0x12bc5d14a2d8242 0x27a4270894b0882 0x28ee29e86c509be)))))) (q (q (q (q (q (w 0x1ccc8008fe310d1 0x21dc0bf886b0d8a 0x3f245164ac5909a 0x2b14437853f18ca) (w 0x3640718d83109a 0x147443b88650b6e 0x1be44918d78958b 0xc44399814f1cea)) (q (w 0x1c340de81229247 0x2bbc04781df1dc6 0x27743ee814b027e 0x21bc29f893510d2) (w 0xc446c1884d1246 0x135c43b8ac50ff6 0x21940bf881b10d6 0x3fec43749358a3a))) (q (q (w 0x21ac26b85df101a 0x241a406c17f1036 0x2d544a584e1047a 0x15440808ac58d8a) (w 0x3b1c3fd886901c6 0x196440d886b1246 0x28b2577c17f0b6e 0x213406c80e30202)) (q (w 0x20362db853f101a 0xc4437c8ff90245 0x21bc29f880d0ff6 0x219449a873115de) (w 0x6845ce41238a3a 0xc443998aa68a3b 0xc443998910901b 0x25147f38e249223)))) (q (q (q (w 0x36740914935820e 0x28b6136867a8247 0x3f0a4cbc6c5132d 0x2bbe4098aa78fee) (w 0x237c42589231121 0x48c5aacaef192a 0xb644884d5781ca 0x325446f884b101a)) (q (w 0x355c406c2af15de 0x355e072812309ae 0x201c40087252001 0x20345aa4d839026) (w 0x1b3c39282fa901b 0x135c6ab88c51172 0xbee072812302fe 0x12cc30885570031))) (q (q (w 0x1b8c3678d1d1982 0x2d567ea8813100e 0x218c3f985df1435 0x2764425807100da) (w 0x48c07282fb16aa 0x18442ab8bce9437 0x347466084b31a32 0x3f5450d86e30d9e)) (q (w 0x286e1e8812305f6 0x3fb26abcc9511bd 0x22d43d78305037e 0x10543d741bf9096) (w 0x18442ab8013179e 0x347466084b31a32 0x286c0df86e30d9e 0x39426b8b551aae))))) (q (q (q (q (w 0x6fe09182fb1faa 0x220450dcf3112f5 0x14cc2ab8d4b117e 0x56466084b3063a) (w 0x200c45c86e30d9e 0x3f540df882b118a 0x394091817f05f6 0x1f2469d8638837f)) (q (w 0x1cf43a384e1139e 0x2cfc6ed803b023e 0x133c26a84a706da 0x135c1e884750a12) (w 0xee2b480db01d2 0x48401f84691c11 0x36c448485731b7e 0x16dc26b8d950202))) (q (q (w 0x1afc47d803b11f6 0xee0df81230b6e 0x3ff217dc0e5154d 0x12ce27084e30a76) (w 0x3cca31cc38b0a11 0x325417d4aa7850a 0xfc58b403b8076 0x311c09085731b7e)) (q (w 0x40429f89091b62 0x5fc01d88c10d7e 0x302201dc1bf01d2 0x36fc01f82fb8872) (w 0x36c462381210ae6 0x135c6ca81011212 0x2c5c1998158962f 0x1afc01d81bf01d2)))) (q (q (q (w 0x249c64a87fc96ab 0x2d5458b8159063a 0x6fc07480e50d7e 0x102c2b1403b8076) (w 0x206c7e141bf880e 0x48e01d812310f6 0x2de018802d016d 0x151c58bc4af09c1)) (q (w 0x199c30185fa96ab 0x1e6412a846f0cd2 0x1cfc0888b1c84ab 0x436258810c8223) (w 0x36fc2b98b8717f5 0x1c2c54784dc8bf7 0x11440094603920e 0x4545b04a8f8852))) (q (q (w 0x2d8617b8892822b 0x28fe0b88a3f165d 0x314c37a88d50bfa 0x355e59a889297f7) (w 0x2cba3d4c7730f51 0x1b4c7e04dc9850a 0x3acc0df889e9bb7 0x12dc2664e258dc6)) (q (w 0x3cce77288489d8f 0x32547d5c0e5101d 0x3dae7168f6a9f83 0x20242fe829f17b9) (w 0x1b8c17b8ab31726 0xc7c0ba8c389f8f 0x16346a582a11d02 0x3a406d8d191012)))))))) (q (q (q (q (q (q (q (w 0x1afc072853f1f8e 0x3f1e64a82850d6a 0x3f1c7e4c0e51015 0x3943fb4fc7992a) (w 0x3f561428b369f97 0x1b4c7f1c0e50ff9 0x291c7504fe79afa 0x291e0b18161103e)) (q (w 0x24ec18789051fcd 0x291e26b8a47192a 0x17f4750c36d17e9 0x177422a83c89fcf) (w 0x5840b28acf0baa 0x175c7d74fe98022 0x1ab41634faf8c16 0x3f1c5234feb8d3e))) (q (q (w 0x291e64a80e5101e 0x3f1e3f684771159 0x3dac31d8fe91981 0x3dae36786e30dfe) (w 0x291c7b588431f85 0x41c7ea4a4789ae 0x3fb607288129fd3 0x2cd440c4fef8622)) (q (w 0x129c3498aae9ff7 0x3ff61f5867a955f 0x386c42685e909a6 0x1b4c4328e3d10d2) (w 0x14fc6be86430d3e 0x21cc4828b750412 0xc2c18783011036 0x38f649d84d71ed6)))) (q (q (q (w 0x24a42668b291fcd 0x35f434f8d191d5a 0xc3c40d8873120a 0x38f449d8f6b0616) (w 0xb5c1ad4e3d89ae 0x1a6c7444ead84f6 0x25ac69b8fb51732 0xc746a54e898616)) (q (w 0x386c4318ead1fcf 0xe747444fff8616 0x212c4a284df0336 0x44c7ff88f110f6) (w 0x41c4f44fff90f6 0xb5c0c082a4a003 0x14242f48ffca007 0xcea7fec4d3099e))) (q (q (w 0x35f2802c1f903fa 0x134a803c30f120a 0x246175009985e 0x403614d84d32017) (w 0x5c00680131fed 0x403e30b8ff5082a 0x3fd2808cd591169 0x3c266298f090dca)) (q (w 0x24a444f842f09a9 0x1ae446b50138dc6 0x3944918812a02b 0x355c3528bfaa02f) (w 0x1a942fe8ffa97f7 0x406617b86f90dfa 0xcc47e64bfb97f6 0x3943fc814f060a))))) (q (q (q (q (w 0x314280dc81705b2 0x2cbc35286951df6 0x3bee80c81711aae 0xc4480cc0e51011) (w 0xd7c0a79018a03b 0x184c3738ef516ea 0x20dc80e86fd0df2 0x2f3a80fcb291df6)) (q (w 0x16246bf89190922 0x1e125e7c34d1b0e 0x21cc53e8d2b1832 0x21a4438884d0bde) (w 0x408635284cc9833 0x2444811c0e50ff1 0x3bec80c5025902e 0x3bec41b50278622))) (q (q (w 0x3bec4938886a053 0x2dd41ad831d1dea 0x1bf437c86130dce 0x40945949029204e) (w 0x409607288069df7 0x40a6437860b1996 0x19e43228fcb1609 0x3f2c5ba502b890e)) (q (w 0x3c72815c3012056 0x3c761808b0516ea 0x121c78e902b1035 0x3302816c4d31fea) (w 0xdb44f6502f8aae 0x22d41d284d32063 0x3efc68c886311e2 0x3efe62986a5194a)))) (q (q (q (w 0x1ac1f68a2d0fd1 0x134c090850907d6 0x221426b8107099e 0x20cc0998643189e) (w 0x288c2998fe687d7 0x22141f5869f122e 0x4cc4d68643189e 0x73e42c81cf1066)) (q (w 0xfae0898329123d 0x134a516c30b12bd 0x25ac352876718de 0xc2c59a84c6989f) (w 0x1ac4263c96b0d4a 0x3f9e3408aae98df 0x40ce0b983770b3d 0x3a1a7bbcb051eed))) (q (q (w 0xfbc1f682490716 0x133c2698ffd0a12 0x333c81243ed83f2 0x9ec26b83ed0d4a) (w 0xfb643788331eee 0x2d2a743cd9d1109 0xfb61f68ffd85ae 0x28547738d0b0411)) (q (w 0x179430586a30dce 0x331619a8cc4942b 0xa6c00787af2019 0x1b9425b8c510d5e) (w 0x3a747d146db8db6 0x3dfc78147af81ca 0x6c44bf85e914b2 0xb544228ef51e16)))))) (q (q (q (q (q (w 0x206a685c1f904f6 0x153c64a8f7f9f96 0x17a48048c509f47 0x33d47a3869b0d3e) (w 0x33d6005827b05aa 0x206c67a88a3103d 0x3e8e26b8fa31096 0x58c18582d70549)) (q (w 0x34fc15c4fcb82be 0xdb42cd86950b1a 0x38c06c8a2709a6 0x1ac435f81070242) (w 0x285650a8f08a013 0x325440380e51d4d 0xa2c6e2500d91be 0xae46c88aa50c56))) (q (q (w 0x163435f8bdd02e6 0x3fa481141738346 0x391c80e50358d7e 0x2bbc4054e47a046) (w 0x1bfc723903781ca 0x32544aa8d1d0bfa 0x5ca723c9411652 0x3a3c0904173820e)) (q (w 0x219474f81010c4a 0x21cc5ed816d02e6 0x213443888771f86 0x17f435f8e471036) (w 0x5ce4a08b291a3a 0x68c7058d911795 0x40d481b4e47834a 0x3acc64a86ff1fc6)))) (q (q (q (w 0x29f40d18e2a9d1f 0x21347608fc310e6 0x1bfc35f8e8f1036 0x403c25b8ca50aae) (w 0x38aa747c9411a3a 0x26a281ac1a3074a 0x394409880d1246 0x21da406c84b053a)) (q (w 0x21ea4d4c80f01ca 0x333c67e881301ca 0x33163268cc4a06f 0x206c41d8fe9103d) (w 0x376c6628b05102e 0x3cec4aa86bf1282 0xc2c4d44f3b8aba 0x248c4074fe98622))) (q (q (w 0x21dc6ce888d01ca 0x2adc71550399086 0x40e255bc4d70346 0x3fa647d8fe91376) (w 0x21ec67590171121 0x329445a80711096 0x405e43190370d4a 0x1a7c695862518c5)) (q (w 0x2a9406f84d31796 0x13408e503782fe 0x28d42bb85eb079e 0x8163698f0b040a) (w 0xf3e2c690370b35 0x2bbc40584a71571 0x41c07284d31b06 0x31a42578dd8946b))))) (q (q (q (q (w 0x404a634cab91952 0x9c63488690a0a 0x16345ee8aa50b36 0x21c440d8fc310e6) (w 0x1afc08389a9146a 0x2ca42fe8c950dfe 0x227c21784171282 0x3aca51acd1d0dc6)) (q (w 0x227459882d5040a 0x1b8c44f842f1282 0xc044ab8b051a3a 0x8167e1859312aa) (w 0x28d464a84d71fc6 0x58c0b08f8498d3 0x81463488649f0b 0x250426b8a351f0a))) (q (q (w 0x66c61b83da840b 0x16942d583a512ae 0x2bbc40582b906da 0x3942698d830fee) (w 0x169608386bf050a 0x24144398a7d1e65 0x41c2d2881b1f86 0x250464a889d0dfe)) (q (w 0x16947f18ec08b4b 0x3acc4a08c950dfe 0x403c25b8557194a 0x34744aa8301040a) (w 0x22767fe887a8b4b 0x28d64488da31fd9 0x25ac0c486a70549 0x2c12577c30b05ae)))) (q (q (q (w 0x32544a08cc51efe 0x53c409495592aa 0x2d1a61bccd101ca 0x134c34f84a71ace) (w 0x41c35f8927063a 0x212418e8ee4968f 0x15fa634c1071c66 0x359e2828cd18902)) (q (w 0x1be26c1c2d11d21 0x2f3e5e78e919242 0x1be47ce834d0b11 0x1f6a1a6cbcf1242) (w 0x195c33c4bcf8172 0x3dfe20a83689e67 0x2ee2602c2d51809 0x2cbc5ee83711c72))) (q (q (w 0xdc62c681711082 0x1b4c13d90071809 0x3e7636690349c73 0x137a7f6cd371731) (w 0x31a60838c690a66 0x37a252ac1a314a9 0x291c42c4ffd8622 0x291c46b500f8cb2)) (q (w 0x3dae26b8f6b0cb2 0x2c6411d8c2d14e5 0x2f2c39f8d2b1542 0x1a5c0638287004a) (w 0x17f45c982f7165e 0x694420859d0842 0x1bfc0bf858d02e2 0x2352063c6b50d7e))))))) (q (q (q (q (q (q (w 0x403c7b580c7148e 0x73c43741a58cb2 0x19640d28e3d039f 0x292443141a58dfe) (w 0xdc2550c85314e7 0x34ac34b84af0c62 0xdf21b8c6b51632 0x1dac0f88783134e)) (q (w 0x20045c3857117c2 0x16340bf83711996 0x2f7421085fd0d7e 0x2a84808884102e2) (w 0x7c632c84d71b2a 0x22b21b8c12310b9 0xdc414e8d590246 0x21620f8c1f1053a))) (q (q (w 0x6940f889a797f6 0x333c80c41f18d6a 0x3d4483831d1f4a 0x29e44878b190336) (w 0x241e45188870a7a 0x241c53cc12311c1 0x7c446a88ab11d2 0x3ffa0f8c29d034a)) (q (w 0x21ec75784d71b2a 0x7c40d28d9d120f 0x2a865f3884e834b 0x6946ac8b93909a) (w 0x2f9c4344bfb83e2 0x6945fd8c2d90fe 0x1c467541a583e2 0x694454885917f7)))) (q (q (q (w 0x7c40d2886f1dfe 0x7c62968574834b 0x38c2fa452d88da 0x3dae5238e3c9d5f) (w 0x28627ffc65910c6 0x2f743828ba71b62 0x332c66785fd0dba 0x48c42e80e50ff2)) (q (w 0x3ffc426853d1b7e 0x36745c94a198d7e 0x28667ff8a19053a 0x5fc6df8bcb1ea5) (w 0x2e4c5e58b609727 0x2abc6388e9b0186 0x1afc358817f1b7e 0x2abe29f83d102e2))) (q (q (w 0x19645578e3d120d 0x28ea483c1a51432 0xf4432c8aaf8202 0x2d8629e85731b7e) (w 0x241e0d289071432 0x286632c8f6b11d1 0x241c50c8b6110b5 0x31c46b4907834a)) (q (w 0x20cc0d28f79039e 0x269a063c8d510b2 0x69648388d50d62 0x73e4378be71d0d) (w 0x241c06388df034a 0x6961b68b46818f 0x3992483c58d17c1 0x1afc6c449a78d62))))) (q (q (q (q (w 0x2d1e2ee8f6c9433 0x2d8678e83a51e95 0xdb41c48ff510a6 0xc2c7d784d310ba) (w 0x314c4af86a50dca 0x2e4e06388170c16 0xe247fa8b611169 0x3ebc26988f106da)) (q (w 0x212c35286e50616 0x182c68c8c5312be 0x4341908f9896c3 0x3ae26c4c285022a) (w 0x3c7433c881f0696 0x134c7fa8d891b02 0x1a9434d860b0d6a 0x18944af82f70dca))) (q (q (w 0x1b74384831d0e0a 0x2d8429e86bf18a6 0x21a453e8f4a8697 0x2dd42f1836d0cf2) (w 0x3ebc40d8f9709a6 0x257c305830b061e 0xd2c62986e70d4a 0x314c36e87050c4a)) (q (w 0xd2e5b0853d0d7e 0x1a8c187830b1a81 0x2d863058c5312be 0xd2e063834b1725) (w 0xd2c0638a2d2051 0x9b61368208818f 0x15cc5f585271361 0x3ba42998c650ae2)))) (q (q (q (w 0xf3c5f0859b02f2 0x1fe442e858d17ba 0x213418889051f86 0x216c40b885f10c6) (w 0x17f459486bf02fe 0x8a430f842f082e 0xbdc51f901c8697 0x21924d8c5fd079f)) (q (w 0x21cc0bf8e9f1c8e 0x28b643d881b1f86 0x28b431289a70cc9 0x3f0c439858d0b36) (w 0x21dc438881b10f6 0x17f4594834b1362 0xd2e114861f082e 0x26c642683112045))) (q (q (w 0x6be0ec81af03a5 0x1dcc0b6825917b6 0x10143b283eb174e 0x1fec1178b870f2a) (w 0x21c440d8311160a 0x28644d883cf10ee 0x105c2fe8b290ae6 0xd2c29e82290c3e)) (q (w 0x355c43d434b8d7e 0xdc21e7c8e910c6 0x2c7a1b8c85f0896 0x355c80e47958246) (w 0x1c141b8879505ee 0x1a9436e83cf0a7a 0x1afc1a589290dea 0x38c604434b85ee)))))) (q (q (q (q (q (w 0x189c4d343719642 0xc2c1a543cf95d2 0x4024427434b818e 0x76c54d87f905a2) (w 0x112c11e885d0246 0x1a9436e87090e0a 0x1afc37e86f90bfa 0x28cc431885f10b6)) (q (w 0x21ea4d3c4d71276 0x1a943588ffb098e 0x1bf437c88e90bfa 0x29e24d8c9a71276) (w 0x1b7429e88e50896 0x3fec3ca4a2d8df2 0x1a9437e85fd145a 0x1b7429e86bf0e0a))) (q (q (w 0x312428447958df2 0x1d9c26784d3044e 0x1be43528795145b 0x26c44d384d70dfa) (w 0x134a1a5c0c70696 0x208a3caca230d3e 0xe243ca864d18f2 0x205c0ab8c6510a6)) (q (w 0x374a3cac9290c2e 0x189415080df1e5a 0x3ba438e8285154a 0x24a42fe87950a66) (w 0x1fe4426885d0d6a 0xc4418581571c5a 0x205c42f8863160a 0x21da06fc2f70b2a)))) (q (q (q (w 0x31c47d830b1f82 0x3a7c1b888648f2b 0x269e25b8b1086e3 0x2c141b8864d1d92) (w 0x149c07288691036 0x11a46328dbf0ae2 0xdc649486170ae6 0x12bc74e810709c1)) (q (w 0x19943128dc31d3e 0x364a326c6bf02fe 0x1ad414282a10396 0x26c664a80188397) (w 0x3cd417b81cb0c99 0x14344d88ddb1d3a 0x15c40bf83711b86 0x17f42b984691b7e))) (q (q (w 0x72e18589290c2e 0xdc61858fef10f5 0x1b3c40541cb8396 0x3cd2326c3111eb2) (w 0x14fc0e54a3f8616 0x31c1a580df0f2a 0x1be20e5c93f01bf 0x22d43cac3891af2)) (q (w 0x72c47d853f18ca 0x37e1a580c701be 0x72e0728db11b85 0x28646df857102fe) (w 0x29e629e86bf0ae6 0x29e40918b1f1b5d 0x29e606380df0616 0x1df6225868f0ef9))))) (q (q (q (q (w 0x23fe225868f11fd 0x14f4632879510a5 0x14f41f58aa08f2b 0x1e5442f43eb909a) (w 0x2a8628484ce8f2b 0x1a9455083d1155d 0x135c2b98dbf0df2 0x37c53c87950a7a)) (q (w 0x22b23cac0c70696 0x2abe37c86a51622 0x112c5578a2d0245 0x1bf437c86a50dba) (w 0xd2c26b879518ca 0x37e53c80df0a7a 0x1be21a5c1c11a69 0x68c73e4795a042))) (q (q (w 0xc2c072886e945b 0x29e606f8311100e 0x37c53c893f11bd 0x2abc07281ce955f) (w 0x154422541cf81be 0x1be436e812311ae 0x29e406380df11b6 0x189c6f04a79955e)) (q (w 0x201c0ed8a78955f 0x213206fc0df039e 0x218c1f5829d01ca 0x73e2b480df0e4e) (w 0x76e35f80e31939 0x4421f5c47103e1 0x14c2085cb1d0216 0x3abc51d41119b82)))) (q (q (q (w 0x15cc50c81db080a 0x76e29e8b871b7e 0x98251dc1df0df5 0x18c60441db83b6) (w 0x2d9c07185f50242 0x1d1a53cc52708d2 0x17d409080d900c6 0x9841f5840501c6)) (q (w 0x2c7629e853b0a6a 0x15ca5c9cdbf0221 0x12c42714a199432 0x48a5f5c5f50e8e) (w 0x41c42e884f16c6 0x12bc36f84e10896 0x28642b885731b86 0x28cc43186bf02fe))) (q (q (w 0x1cc442f84d70e4e 0x73c3fc856901be 0x135c3938a331b7e 0x18d20e7c56901be) (w 0x76a31ac705047a 0x2c742b8857314f2 0x370c2578c3e83b7 0x5fc13084691467)) (q (w 0x28645194a798d7e 0x5fc2b8857314f2 0x37c0e781db0d7e 0x36fa0e7c53f0ad2) (w 0x17c20e7c1cf0a7e 0x59c2d985b50b22 0x19a40ec836d0bfa 0xf4412d806f15aa))))))))) (q (q (q (q (q (q (q (q (w 0x2e9c085825483b7 0x28ce398885e8be3 0xe943498bd309bd 0x136c7d34a799632) (w 0x149c5b344db873a 0x36b256ac5730ae2 0xcac3854b1d8c4e 0x1d8c72d8798987f)) (q (w 0x2c6453c868f095e 0x29e63988cf68d1f 0x3c2267bcef11121 0x9ec53c867508a2) (w 0x350630585e50e62 0x1d1a6abc3a518d1 0x137a6c4c0e901b6 0x14b46fa857307aa))) (q (q (w 0x10e42938c089b83 0x15cc2b88dbf09be 0x37d423981f09ba7 0x1d346e080731ba6) (w 0x7406c873f0e7a 0x36fc25782fa80e7 0x137c27085730ae2 0x484513801d0a7e)) (q (w 0x3c2a0f8c6bf020e 0x9ec2f48f77132a 0xfe217dcd410e62 0x26b23a6c5e70712) (w 0xa441698315187a 0x13642df4a278da6 0x1c9c52344d98d26 0x12c4074874a948f)))) (q (q (q (w 0x137c1d68c710242 0x291c632847b0202 0x291e0e781c90ae6 0x12dc6328b1110d1) (w 0x38e449788771c4a 0x206c36987270666 0x15a426b8a4710ca 0x370a497c1f1039e)) (q (w 0x3946d889090756 0x15cc2b88dbf0d7e 0xbec4344a4782fe 0x15cc6df84630d1e) (w 0x21940e781c90d7e 0x21da17dc81b03e2 0x21ec16a82fb0efa 0x73c4978a4710ca))) (q (q (w 0x32547e441f183e2 0x286435f81ca85f7 0x15c46df82fb11e2 0x5fc0f888730ae6) (w 0x12c45ce41cb8246 0x137c00e803f00e6 0x724080812109c2 0x72a039c17f0d7e)) (q (w 0x153c44641cb8a7e 0x3c0451386f883e3 0x7c6371872703e2 0x73c0e5829d00e5) (w 0x3df43988eac80e7 0x179c4cf41cb8616 0x1ce29f8072839f 0x16b217dc0270b35))))) (q (q (q (q (w 0x3f12347c42b0852 0x48a133cfed04ce 0x3062497cfd90312 0x31c7bb826b1df6) (w 0x3fc250cc2d90e62 0x133c2be867b0c8a 0x15f613587810d4a 0x208c7668e111da5)) (q (w 0xc74126867b090e 0x1b943c0857d06be 0x3fb4185896b04d6 0x1e0639880c71432) (w 0x35542998c851c4d 0x289e0808a198d7e 0x159a063c731018e 0x250413586e51f12))) (q (q (w 0xca47184a4792d6 0x1e060638780987b 0x286639781071431 0x207c41d8e0b104e) (w 0x1e044198817106e 0x1cc406f478180e6 0x1cbc6378886990b 0x1e0406385ee9b83)) (q (w 0x31c6ce8fbe818f 0x134a3c0cc850e5e 0x2194665902b1fea 0x1b9439786fd0f02) (w 0x31c3058c510d4a 0x1cbc37e830b190a 0x31e64280c70c16 0x408a3c0c3a513d9)))) (q (q (q (w 0x205c426901b139a 0x2dd460c4c518e5e 0xc048138c199036 0x407c60c4dd38e5e) (w 0x2ca46e986f90dce 0x31c6428c510e5e 0x1cbc665902c9833 0x1b943528d150c16)) (q (w 0x2f9c6428c191e3e 0x32143978a27018e 0x289e2828fde818f 0x1e0260cc55111fd) (w 0x235c42c88a91132 0x218a44cc07309ae 0x1ccc42d81731e86 0x32548114c5190be))) (q (q (w 0x2174429884d14e6 0x21ec40688e894e7 0x1cc26b81731492 0x21fc4918800990b) (w 0x21a44558a5501ca 0x29565948c85104e 0x228c40589231111 0x23840b9880d01ca)) (q (w 0x135c52a883b10e6 0x29cc44c80c700e6 0x203679d8e8e82e7 0x203480b8e191fd2) (w 0x36c407485f094ab 0x203447884490aa2 0x295447688ad10e6 0x226406386bf02e6)))))) (q (q (q (q (q (w 0x5ce44c873314e6 0x221a224cc5110a5 0x17c6448888d079e 0x3e740838aaf1169) (w 0xb4422485f1156e 0x17f44a086bf1536 0x31c44c830b0dfa 0x11260b9830b1376)) (q (w 0x11244dd8c6f11c1 0x226439981730616 0x11262fa878a82e7 0x3ada2f8c02f0325) (w 0x31c03988db1c32 0x11f40ec45f581be 0x2bfc3b782170f46 0x2ba4333841d1cc6))) (q (q (w 0x228220ec6271b5a 0x31c2fa81730a0a 0x17d47de85f50e66 0x1ccc450447d82e6) (w 0x31c0b985f58a0a 0x3ef4039847d11ae 0x1cc0b9847d11ae 0x1cc39883ed018f)) (q (w 0x17f40d28bf482e7 0x30da0d2c6b51a3a 0x6941f6c84b1fde 0x1eba0d2c927063a) (w 0x3e1471c8f77198a 0x1e8e4258a3488fb 0x21fa23ec1a508fa 0x3ddc68587af9492)))) (q (q (q (w 0x20366ce829d09ae 0x36744068cf5103d 0x31a4443480d89ae 0x22ac47483a51c72) (w 0x11f6406847d106e 0x20362a78a7d18d1 0x227244ccfcb1035 0x31c23e8d9d101a)) (q (w 0x7c471c8864901b 0x22420f8c8990cb2 0x2192476c87b0396 0x72c3d74a559a16) (w 0x20340f888ed14aa 0x11f444c8f7709ae 0x72e3988173018e 0x80c78586db0acd))) (q (q (w 0x135c7d18f77104a 0x116c063827b0b26 0x3f2c5238fec83e3 0x355476f899503e2) (w 0x72c2f48505092e 0x1cc406384d704f6 0x148c806417382e6 0x235446d88a9074a)) (q (w 0x1ccc0d241cb80e6 0x34ac381890e834b 0x7c470c88b083e3 0x6960838927034a) (w 0x7c643f8f431119 0x26a40728f431001 0x1ccc51a81f11de6 0x3d0c41341f1853a))))) (q (q (q (q (w 0x7c223ec8431096 0x21da0d2c47d034a 0x227426388691e86 0x1cc39982050d62) (w 0x72c3998205034a 0x306447441a580e6 0x8140d288e51156 0x69603981cb0e66)) (q (w 0x72e0398c952049 0x72c0f8ce1911bd 0x12a40f841cb80e6 0x31c03981cb10de) (w 0x72e0b9807311b6 0x31c0e585f50349 0x261455c417382e6 0x72e0348b5a834b))) (q (q (w 0x137a0f8c02507b5 0x3582082c105075a 0x285478f42058962 0x16921d6c6591ea2) (w 0x1cbc1d6447d92aa 0x12c63998aee875b 0x236c70c80732019 0xfb22b3c0731a82)) (q (w 0xfb64938c69063a 0x1cc75b83ad08f9 0x1cc75b83ed0f46 0xfb61d28a490ace) (w 0x16961d6807308f9 0x3adc2d28fbd1169 0xfb46ce85a580e6 0x3bcc4d445f58ace)))) (q (q (q (w 0x17d470c8843111a 0xeb414e83ed0b4a 0x12c443d43ed8ace 0x3adc1d6807308fa) (w 0x5cc1f6856700e6 0x1c0c26f45a5818e 0x17d60838e331092 0xeb42588c1910ed)) (q (w 0x21a236dc3ed0ace 0x169436d84b11f7a 0x31c0b9856707da 0xfb62ae8fb682e7) (w 0x24ec43980e50c99 0x3f222b3c1731282 0x20ec45188891de6 0x169426388728b4b))) (q (q (w 0x31c399856711e2 0x2384358807311ae 0x169447844c782e6 0x1ccc258847d10e6) (w 0x5cc46b84c7075a 0x3bfa063c0c700e6 0x37c75b81231b3a 0x237a06fc073018e)) (q (w 0x3dec4428d9d0952 0x20cc06380df0246 0x48c06340df80e6 0x3d8463788e8875b) (w 0x37c39783ad018e 0x9ac2be835e88fb 0xc74397830b19fa 0x3fb4063847d19de))))))) (q (q (q (q (q (q (w 0x313c1d680df0e5e 0xeb406f872f1a6e 0x12a65f38dc088fb 0x11f61d680df08fa) (w 0xeb423e815f0ecd 0x134a23ec0df0e5e 0x89c352861f1792 0xc2c3b38cfd0dfa)) (q (w 0x37c1d684b18e66 0x251223ec47d098f 0x2bdc5cc45678336 0x2864254457d935a) (w 0x12c406f83ad08fa 0x3fb223ec0df075a 0x212103c2070406 0x3a240a88de500a2))) (q (q (w 0xb5c3ad827b1306 0x34dc10389f91132 0x37c06385df0e5e 0x131c23e83ad053a) (w 0x1cbc24b8266810b 0x2147e584b10bc2 0x11f41d680df018e 0xb4c36b8e34810b)) (q (w 0x356442c4267836e 0x48a23ec0731152 0x20cc04280c713e6 0x26ea039c47d00e6) (w 0x1ccc04283ad0616 0x322c06f407380e6 0x17642d6892f0c32 0x16440398fd90712)))) (q (q (q (w 0x1dd2039c0c7010a 0x115c32940858e86 0x156c28184f2818f 0x172c0ff820881bf) (w 0x1a8c37486eb013a 0x1cac31d8c571c46 0x1a9406f41ff8666 0x78a1d6c6d914ce)) (q (w 0x13fc279447d85a6 0x18f458544a9896a 0x131e39a8ce28963 0x13722d2c19d1cd9) (w 0x10ee21e843b0d26 0x70a326c0a70571 0x1b6e2e685cb00ba 0x1be23bac7251069))) (q (q (w 0x25ac77647a38dca 0x21aa3d7c5830dca 0x2036401896b01ca 0x24642c186e5029e) (w 0x300c1ee47af8f5e 0x227603688258242 0x25fa455c6e5199d 0x39443648ed85aa)) (q (w 0x2556455892f900a 0x1cc4c2cde910d5 0x1b9467e88ab12aa 0x255427f880c92ab) (w 0x20363d786e51156 0x25560b181650d5d 0x1be24cac05d059d 0x1b944d4c12d05d2))))) (q (q (q (q (w 0x3bd44cd82089377 0x53c4f0880c9337 0x1ccc2aa86e512d6 0x184c18786fc93e7) (w 0x13f41e5899b13f3 0x3c066812b01a6 0x102c20884a11376 0xf2a066c4bb0db2)) (q (w 0x3c09580d31336 0xba414740d38822 0x36ec77a80d3025a 0x1b9436c840b09da) (w 0x140c2c280cd1976 0x155439989890f5e 0x13f408b89a8819b 0x1b644c486e5019a))) (q (q (w 0x333c39985550976 0x1b944aa87330dca 0x3364f984bb0db2 0x34e435817f10d9) (w 0x24ba095c0e51009 0x1b9439980cd12d6 0x1cc6f480d2825b 0x25ac09682e982fe)) (q (w 0x33606687330dca 0x2292096c5571d75 0x1ee2250c7e500da 0x26a6039899b82fe) (w 0x540058011105e 0x1b9466780cc9377 0x39d440140cd8e66 0x5c45ee80e50bfa)))) (q (q (q (w 0x25ac09180d3117a 0x27ce03984d70e66 0x285626b829d05d1 0x21aa50cc2d1157d) (w 0x27cc45d4a3580e6 0x1ccc598807310aa 0x28d47fe86f893e7 0x3bd41ae4a478e66)) (q (w 0x2ffc168830b031a 0x29540398a4694ab 0x10724f9c73313e6 0x2d4446087e514be) (w 0x16541af82531776 0x200a20ecb3110aa 0xc74072841d0622 0x28d445e8ab50e0e))) (q (q (w 0xba220ec6c514aa 0x231420e860b1cea 0x15a452a812300e6 0x1b8c36e873309ae) (w 0x2852174c9f30dce 0x5c45ee85fd1cea 0x2cc442a88bb117a 0xba450c8a350246)) (q (w 0x20aa174c0730e66 0x39451a441d80e6 0xba40a7880317ce 0x2aa2174c073083a) (w 0xa043a082c70d36 0x63477a835b1776 0x2ffc148830b0e66 0x107678082d1108a)))))) (q (q (q (q (q (w 0x37a24f9c3b509e5 0x1f9459688c1139a 0x22ec4358171108a 0x24ba422cd8310aa) (w 0xba44228911194e 0x329c41548459b06 0x13fc1a6492f905e 0x248c402434d8e66)) (q (w 0xd34491c86d01ca 0x28562ac8f06869b 0x4fc0ef8433117e 0x200c1888e75029e) (w 0xd3445b886b01ca 0xba46c1892f108a 0xc3c2f841df819a 0x185c21a86fd162a))) (q (q (w 0xd36399848b070a 0x22fc2f8c55919a1 0x3342818733069a 0x12240ed87e4908b) (w 0x3c1c2c288c108c6 0x53c6f44a1990aa 0x28662ac8a18946b 0x22fc30b8ffd0df9)) (q (w 0x21144528a351432 0x22dc43580cd0e66 0x77e0ef82e91b06 0x24bc0ef8ca71245) (w 0x4aa0efc2e91b06 0x77c41787331b46 0x2116174886d05d2 0x20a47be8f711731)))) (q (q (q (w 0x1ccc41788450616 0x329c0ef82d505d2 0x20ac6d1898485d3 0x77c1748be70e66) (w 0xcfc4bf8b0483bf 0x115c12842e985aa 0x21161b98bf49053 0x1ccc6d18be713c1)) (q (w 0x3b440d492383be 0x248e0ef89231e02 0x5fc0768be710d9 0x140c4f9492f83be) (w 0x17e41b449858ab2 0xed44c28c1b1bc6 0x156436c85030902 0x360c4f081de93e7))) (q (q (w 0x28540768ec89433 0x53c09f8a4d0866 0x360c50c83111cea 0x24bc0ef80cd0e66) (w 0x2866622813a942b 0x33420a8ef5051e 0x39d430c8617029e 0x1ccc18886f90dce)) (q (w 0x113450c84fc851f 0x1b9c14785590b0a 0xc440a786f90d4a 0x24bc36c80cd0e66) (w 0x17540b08fd2819b 0x3344f0428f8b22 0x77c4918a15083a 0x77e1958f04819b))))) (q (q (q (q (w 0x312a20ec5030be1 0x86a491c5030ab2 0x23cc769836508fe 0x140c0098017001a) (w 0x1a1c0bf88be925f 0x13cc35485d4942b 0x1aa42794a198daa 0x291e3688b32946b)) (q (w 0x295622680130795 0x297e14286cb166d 0x2982539c2851b15 0x4c00b841506ca) (w 0x29f62498db9117e 0x1eba54dc55919b5 0x1b4406f4aa98aaa 0x33467087d081bf))) (q (q (w 0x140c08d8948956b 0x208c2bd875a956f 0xca427c8e110d36 0x1f443998aa90236) (w 0x13d22bdc30b019a 0x1ffc2bd8abf8236 0x2adc3e98503156a 0x1efc207857b819a)) (q (w 0x1ccc2818aa908fe 0x1acc35a886a956b 0x2bde2f8801295df 0x1ccc2818aa9156a) (w 0x105408d84fa956b 0x3b44624aff8022 0xda258ac87b1617 0x33457f8ab515ee)))) (q (q (q (w 0x2ad639985031552 0x21ac57bcce11101 0xc2c58a8eed15ff 0x33402683f71792) (w 0x1ccc544848b19da 0x2db258ac3bd0a06 0x278457f4b338d36 0x33f4544814f019a)) (q (w 0x140c3998ced1666 0x27844624aff877a 0x2c545998cfd15fe 0x2a240a78ced077a) (w 0x1ffa1dec5030e66 0x1efc0af876719c2 0x2ad41de84090fa2 0x5c00680cd0e66))) (q (q (w 0x156c23f8abe877b 0x10540098017001a 0x1ccc55480cd077a 0x1ccc2f84ab58a06) (w 0x2ad655a8abf8a06 0x13d427c85190ac9 0x1504316870a8a33 0x2c5627683cc95ff)) (q (w 0x2cce32383c11a71 0x2cde08c811706c9 0x16725adc01d0241 0x156c745417782ee) (w 0x54405e4b6d8da2 0x31ec02e8e029807 0x306e35684ce9833 0x2b1e0c88ac71451)))))))) (q (q (q (q (q (q (q (w 0x48401e803f0b85 0x45c06b41d183a2 0x13ca06bc4bd0532 0x220261bc6a10d5a) (w 0x76a622c88302fe 0x1f1430441db88f2 0x11c45b546098ee6 0x312e29e88fe96d7)) (q (w 0xd84627c29716e9 0x151c58c4c519c3e 0x1cc45c4547895e 0x29b45f74c6f82fe) (w 0x5942e84bef85ae 0x1b541dd8c8582c2 0x157c7644c8b905e 0x10e0218cbb8ac2))) (q (q (w 0x34e436807301a5 0x3d1a668c4c50f55 0x84c0e94cdb84f6 0x38ea677c16d17b6) (w 0xacc15a803f0196 0x1b0466b8e811c1e 0x182c64140cb8346 0x33d625a89549907)) (q (w 0x5940b080111501 0x342e20f8f109503 0x291a67ac6e319e9 0x57c2d74a478ab6) (w 0x1b4467a4d2b82ca 0x34de25d841499eb 0x34e637187231565 0x1cfa070c0e101e1)))) (q (q (q (w 0x178c4cf40f18752 0x13f26a0c16502be 0x1a943208d618796 0x360e368871b0e3a) (w 0x28e26c5c44d0795 0x304251cc16502be 0x542ea83c11a6e 0x5940b080110016)) (q (w 0x3d416a8cd09823 0x5436c8d171d72 0x584008800b02c6 0x18945cd85b29a6f) (w 0x1b5c54085d50be6 0xe741d2836d1076 0xb543d589fd1cd2 0x5940b0815f0cb2))) (q (q (w 0x2c417847507a2 0x212a5cdc011002a 0x34d455687d31896 0x440058163002a) (w 0x2e6c69b882f02c2 0x31f44254b9b9a6e 0x543e88b9b0666 0x16ca5cdc0110016)) (q (w 0x268e30b839d1346 0x13f2042c08504b9 0x3d46684c4b8236 0x29d464284fd0bb6) (w 0x80432c86d51822 0x5940af8fdb0a66 0x14f43e684b5108e 0x540058c651096))))) (q (q (q (q (w 0x10944e74cd18022 0x165423a8da50cc6 0x189c63285410a6e 0x2c00a8cd10fa6) (w 0x20ba212c84b0022 0x2da2668ccf500e6 0x18ac3318e4b0642 0x11d43e9858d0c4e)) (q (w 0x150429b8b9b0d8e 0x334421287ad1096 0x2c00a8c65108e 0xc9c7254d378022) (w 0x1b1c38386630642 0x26e401e81ac864f 0xf740e488990eca 0x105c1ce85f317a2))) (q (q (w 0x1c0c60885d50b9a 0x58419386250c5e 0x2e6c363847502ca 0x10943d685410a6e) (w 0x1b544aa86dd0b6e 0x14f43e684b51a6e 0x19641e88cd11096 0x4400a800b18ca)) (q (w 0x746ec4327908e 0x2e044ef84ad1aee 0xfc6328e710d6e 0x1eb41b983df140a) (w 0x20ac008800b002a 0x3022212c475064e 0xfc212852900d2 0x2e045028e7107be)))) (q (q (q (w 0x543d686b706e6 0x319423a80110016 0x3042212c3271056 0x20ec36a85d51346) (w 0x15046d286250c4e 0x5fc3e6893b1096 0x14ac3fb88470622 0x2c00a850f0a52)) (q (w 0x5940b0815f0022 0xc9c4158c6508ea 0xc9e4e784250b2a 0x1f341938b71104d) (w 0x4400a800b1352 0x10966fc8792864f 0x3b47d48d271035 0x16fa3b2c15f02c6))) (q (q (w 0x20aa3fbc5c1186a 0xdf2193c3270eca 0xc9c42348998f16 0x255608d84f6864f) (w 0x57c0b18ba90555 0x1d9442341638402 0x2c4d488469347 0x20aa502c011002a)) (q (w 0x2c0b187ff01da 0x211a5cdc011002a 0x28143e68b9b19ea 0x281600a800b0022) (w 0x255422b83330e39 0x1cb42ad86d10796 0x2814670884a92ab 0x5400581630ffe)))))) (q (q (q (q (q (w 0x33442341638022 0x58e0b187d11737 0x5400583271066 0x36141fb43278022) (w 0x31943db4c1189e6 0x13f427c85330a02 0x3346193836906ce 0x1f42693c0ed0f71)) (q (w 0x35de36c8d378652 0x36b606e80eb0e89 0x34ea2bdc57b0f75 0x36e65f68c670a82) (w 0x1c473485b9014d 0x36e412e8aaf0346 0x1db43b487730eee 0x11d46eb86630426))) (q (q (w 0x142a2dcc6270d76 0xd9c07a84f919a2 0x4842b4832706d2 0x2abe3db80711aee) (w 0x39c3ff8b630031 0x1f446b187b901da 0x1eac55788d90652 0xda41b285d90bb6)) (q (w 0xc9c2048413081e 0x172c12486548033 0x15ec46c4aaf8ba2 0x135c1b487ff0042) (w 0x1eac2f984090826 0x2abc00c8d37036e 0xd9c20786ff1aee 0x358e32c836b064e)))) (q (q (q (w 0x358c0768b390f71 0x2abc00c83650be6 0xd9c20786ff1aee 0x6dc32c836b064e) (w 0x52c04b4b399a6e 0xfc41f980bd0172 0x15ec2b243f18a06 0x2cb43ec83f109e6)) (q (w 0xda43d581710be6 0x7e469684090826 0x2ce42ea8655049e 0x35dc55780190f5a) (w 0xc9c1b3840f0dfe 0x28921f8c65906d6 0x25fc0f083f381ea 0x34b418e83f105aa))) (q (q (w 0x2abc00c829d0332 0x2ce42ea865503f2 0x1bfc1b58d7706ce 0xfc632c8327081e) (w 0x1dcc3bb8db904b9 0x15ee33182130ed2 0x15ea1f8c3f11a6d 0x1f4423a8dd70642)) (q (w 0x1eac2f082670f6e 0x8bc31284d70042 0xfc43ff85d50caa 0x1bfc55780191672) (w 0x35dc32c836b06ce 0x15ee193840f063a 0xfc43ff82671a6d 0xb44163497f863a))))) (q (q (q (q (w 0x25fc2f98ab70522 0xfc43ff857b11b2 0x196455780191672 0x103c1b4836706d6) (w 0x1bfc19384090826 0x1fda00ccd77063a 0x34da1f8c7990f22 0x384c2bdc7bb019a)) (q (w 0xc9c2098409081e 0x2f845ad8c0892ff 0x16fc02485711b7e 0x39f4225868d0dbe) (w 0xd9c27e80f512fe 0x1b0c3138d7706d2 0x15ec46c80190fa6 0xc9c2098409081e))) (q (q (w 0x103c209857b0aca 0xdd200cc6ff064e 0x14cc625437580ca 0xd9c34d86dd0e12) (w 0x1aec00c832706d2 0x15ee3dd80cd19fa 0x236435d8019173d 0x104c20784090af6)) (q (w 0x15ec709497f864e 0xc9c209840f0812 0xa4471887d08af7 0x1b542ea86af0336) (w 0x262c38587d30c4a 0xdac4bf86dd0af6 0xc9c00c836906ce 0x23642dc87b68af7)))) (q (q (q (w 0x18ac5b484ff0a02 0xadc07a84f50d1a 0x1b643e887070d22 0x189c4c5853306ce) (w 0x104c20784090d76 0x6436a87d3064e 0x662bd87ff1a4e 0x15ee2bd80ed0ffd)) (q (w 0x103c1b28a610ac9 0x15ec3dc86ff0826 0x31f43db45b9864e 0x13cc254850111b2) (w 0x642bd87b90b72 0x102420783670826 0x37ca00cc32706d2 0x17c608457b9e2e))) (q (q (w 0x334428080f50242 0x1b441b4836706ca 0x23642998c651f02 0x104c00c87bf0ab6) (w 0x16e61938409081e 0x1ee450b89b10f75 0x14cc2ad88d90b72 0xc9c2048413081e)) (q (w 0x46a2dcc0190f7e 0x16e427e87bb1d66 0x1b44193836906ce 0x1eea00cc0190f7e) (w 0x103c00c86871352 0x16e619384130812 0x4824bfc55519c9 0x1c943d749b19cba))))))) (q (q (q (w 0x2abe24783f88f5f 0xfd455bcd311355 0x64c01583f89673 0x26ac2d682270856) (w 0x2bb636c8aec9897 0xb4416680591559 0x36c39e4cd18522 0x1adc4a184ca9a63)) (q (w 0x12c61e084b09287 0x52c05f84530169 0x34de30685ac88a7 0x822134c26914dd) (w 0x23126b1c867052e 0x319447d4d779aca 0x36ee4b688c49b73 0x37625bcc07116f1))) (q (q (w 0x1194236850d0182 0x280c3df806500d2 0xf041e383db07b2 0xdb436a84fd073a) (w 0x8e461c4dc18066 0x24da6e9c9250572 0xf6c1ce84fd04c2 0x237c2d5836d167e)) (w 0x35dc45a8dbb09fe 0x24de47e88c5096a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,38386715538020300621275180),(2,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,968354193227153521),(16,1026920227353051177),(20,6789194545579405975685),(29,1139537711398051893),(33,5172611205853510612940417385431092),(43,963883583378350223),(57,16980287575),(66,2140043014223769698320),(68,572022030170832951),(69,418874352394715142),(78,8892375605650314944687),(83,218256749289476),(88,69826907979831),(91,7674732831760427630725),(99,1080995317645107374),(101,17115798334821213194556887710734557188),(102,16980385975),(105,139102583685172),(106,117661972979867),(107,118209782169747),(111,9408852905719624179910),(112,218258762801158),(120,14647178705423942434820),(121,609134207365628273693405282454),(130,56631157776391),(133,14647246270964299276292),(134,531476438915145747),(136,3431499767861163425820),(138,4353823444802960957447),(145,139103724535895),(148,1126021967331434643),(149,117658213859381),(150,9445881521098324664503),(151,8043627195132428828812),(153,1148557009375109293),(154,1071983720276877513),(155,14430150725),(156,8043667713235424002181),(160,55528558764037),(161,6375858184),(163,450568),(164,9408924972110828986569),(170,122603130593353),(171,1148557008569884834),(172,1148557009375518910),(173,139104395829405),(174,123709488275666),(177,1013399536155017348),(183,314454301432251563378183651334),(185,1139537163856961623),(187,4280131069392286228485),(189,10773132750418941878276),(190,10773348923201055662084),(191,712789),(201,810742502202318980),(202,1026915284316102788),(203,1026919682362613892),(204,1026919682631049348),(210,35667112099764048738312214),(213,10846928735012546469894),(214,10847144907794660253702),(215,88859811120687052333850660),(223,123160269340877),(225,819750800968704134),(226,1035923583082487942),(227,1035927981531652230),(229,55530236723205),(231,8449626716386238996644),(232,531481387657347079),(237,72543998542330374161506321),(239,572024230805119023),(247,8892362091552025682056),(248,40136872099845),(249,4280131069392286621781),(250,1148550411231887567),(251,274751466194173980),(255,77078097884011944035672226),(258,64877494984723),(259,1153060609002528949),(260,102266259734690),(264,1040449725718405270),(269,72846304040972138493558980),(270,8892402627796626940069),(282,454917444139106381),(288,860289795288826018),(298,980486898678163469707078221865),(299,4132561606655657517102),(304,17248010352),(307,1040435979809628329),(308,851277647225004177),(310,8892168410377017901201),(327,609138438938101360918879723692),(333,837769598330101906),(344,1153060605445709988),(345,34088551759894),(349,6715317457704702353462),(353,105014636109975),(354,855785096552431766),(358,140200014946454),(368,14430150852),(372,76471531784136808924979350),(376,1108009767241474203),(378,5071174397523272421231499501068471),(380,2751643655),(381,4280131069392286162949),(383,9408852888674442166429),(386,9445872508947844579485),(403,1335409),(411,1148522920622260386),(416,108312969494662),(417,4685981958111746252841),(419,9408812373322977894601),(421,8523251547150365376647),(422,76473007712833683865370792),(426,27179327494),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(440,139654956818558),(442,27203967239142594794635273),(445,454917444138770437),(447,77380144641767090962055328),(451,68010047270111171421732997),(454,8560320698774204096645),(458,954875284611965060),(459,1026932878649892996),(460,1026937276696404100),(461,1026937276964839556),(467,4280108551393277263949),(470,9408852905719020175543),(472,98531217871284160220946438),(478,628950012817080541043446350025),(484,963883583378350214),(485,1035941177416278150),(486,1035945575462789254),(487,4685981960860659916841),(496,954878033323925636),(501,62128917159965),(502,9408920465212465315952),(504,2393596711172995715972652478333000),(505,1237129),(513,1022380894336098340),(514,224306412503116),(516,923326993851793540),(518,9408924972109419585698),(519,932334193106534532),(521,986377388634980484),(522,119860593524899),(526,1153045214095073481),(529,53332622827591),(530,21945294854),(541,4353895519991265615942),(542,531481387455881295),(547,1135006622905974812),(548,178676478173188),(549,572024230469492830),(553,7637744766371566289032),(559,72240992499850645983035528),(574,70124449861227770748911780),(575,65894390187793823386845316),(588,572022030170808375),(592,954873081829687305),(593,1080987069898621072),(594,1071984270166769830),(596,9076811516241478590662),(597,36876591452319024235061298),(600,74357830281905344760963279),(601,19608181983793746379245087631119294468),(608,981902380739747986),(610,4899282966),(611,1085491220154286237),(612,302093037177455999925646581810),(620,4353927053985689821267),(621,70125372288514438923477063),(623,51682885550102),(626,108313439240333),(634,999917878962077846),(637,1013428127551529110),(649,35667591764660558150385714),(652,628947897159993720095716720790),(654,207990551248609640027076575236),(655,108313439338637),(657,572019281996062790),(662,53331481927709),(663,3542193746400837730332),(675,572013783632502857),(676,1134989577925607476),(678,572013783364001814),(679,1148557009375109289),(691,752152820656300054),(700,71637415024765417651994760),(701,9076829509197229269154),(702,9445872475962495770786),(711,216060880781411),(713,15436906723),(716,30239858483222),(720,1153060609002537133),(722,17531453724441157293981700),(732,80273342496881),(733,302093037177455999925646409767),(743,55531042119757),(745,9445881510650212442287),(760,9445746394417134690505),(762,572013783363928119),(763,631419243840446821342454792354),(764,8560262142083443769477),(765,14610393316863263711261),(769,4990044759106894469259077324824638),(772,4021840609816753848364),(783,1080994217999302828),(784,1135039063399170220),(785,1135037413527748780),(789,508963389318815791),(794,7423676388583081296061343298338879),(796,8265118743803058495621),(806,14647246249521339219972),(807,1144046262788341966),(808,1144046262788341934),(809,1080995317645164718),(810,1144046262788145326),(811,1144045712428351662),(814,9408924967160140701858),(815,572024230804594735),(816,76774722469722402436710526),(825,633901471333153050184327495884),(835,981902380337037398),(837,69825297104947),(839,1044961022799651021),(860,486445391383273513),(877,609138438975003871658447847592),(887,1144052860663316666),(896,8523427204579471057065),(901,69826371108926),(902,9335115446478148223133),(904,9482775003198496850098),(905,14362787959),(910,1153061708313116862),(911,1135032463845400645),(924,213856219611140),(925,8523276326),(926,216055242866692),(927,218254266122244),(928,1153024871049322663),(929,213858904293420),(930,222652312633348),(931,224851335888900),(932,945855437886111891),(933,21762140573662811898560516),(934,69218862422772157221511304),(935,56631627399206),(936,9445881516150925017278),(938,3350811),(940,3252517),(941,1139534412930949280),(943,3350821),(945,3252519),(946,16979877973),(947,140754468380836),(948,216057927548972),(949,213861052039244),(950,217707194990636),(951,216060075294796),(952,222105241501740),(953,224854020571180),(954,631425893449107672498691563726),(957,220458121805900),(958,55617339782623201728381015),(959,1135006621967040566),(960,463918595274473513),(962,43985364631593),(963,3252549),(964,3318085),(966,69826371133495),(968,3252551),(970,9445872495206566756540),(971,14757823148216879308818),(972,217709342736460),(973,224307217989731),(974,3187055),(975,9408947493957323702462),(976,572024230804987983),(977,140754468692156),(978,3691323409),(979,1107989974220185750),(980,33854018585804027250196524),(981,756685010740740136),(982,1026900988382969956),(983,9408979012007554146520),(984,3099287206958534279172),(985,74357498236005667501957255),(987,900800198816596040),(988,954843394345042004),(989,138548264091780),(990,9445881522748665594029),(991,1143994578694602878),(993,8043627195132428779653),(995,1080944183911415920),(998,963850593599782998),(1000,819735405523927094),(1001,1035908187637710950),(1002,1008886589873487968),(1004,657604719426961424),(1008,8523251547150365327510),(1018,140204713033911),(1019,807172572984494191654445105224),(1023,810728206269186100),(1030,9445872500154973249620),(1034,1026930679424852100),(1036,486444289657053225),(1038,65289853477490068022427795),(1040,572019281996062758),(1041,981897982156013608),(1042,74357129229057795260227592),(1044,62569253824979094161637518),(1046,486444291267928132),(1048,1837521980522930254),(1050,633902378470248625024578281678),(1052,8892393620595224207441),(1054,9408924946269285400736),(1055,9408979020801566482594),(1056,463926291520200745),(1058,4280131070491999510601),(1060,495452589698629654),(1064,47834460635158),(1075,9076626847213796294806),(1082,62129789599789),(1086,4280099526050402705444),(1093,76472970819332340091977885),(1097,454900949786730537),(1098,75868618468384028733915198),(1099,8560329705973257527462),(1100,15052921508301967499268),(1101,1148541615004549255),(1102,74357129229057795260227601),(1103,9445872513900076630220),(1104,9445872508401713086677),(1105,69824827285557),(1109,140754468692125),(1111,53331213451281),(1119,981901280825409620),(1126,633902377326298265033976938658),(1132,1008926177124515936),(1137,9445579743636588200111),(1141,138551887323177),(1142,855784546259771542),(1145,1080983771162443888),(1146,3431499768410919239686),(1147,1144034165945630846),(1151,4685981958111276752969),(1152,846777897163497605),(1153,2751774725),(1154,140200551743650),(1155,531481387657338959),(1156,6510272582),(1157,626454484077928788278213591120),(1158,4353895510643671613462),(1159,463922444504735766),(1160,1139534413132218525),(1161,574474000446755190730780319831),(1162,572019281995743291),(1163,1153061708313116883),(1164,14698610901),(1165,67624126308374),(1166,4686004471159463534614),(1167,423386197889835030),(1168,16846094549),(1169,9445746393866841956512),(1170,531458844581601302),(1171,47832917008437),(1172,140754603188460),(1173,9408839395470833500310),(1174,47834259308599),(1175,4564081967666118052877509807964262),(1176,972894631594893445),(1177,1067452075250319412),(1178,38387158331941710465400836),(1179,42207634087680679671496427909705007112),(1180,531485236082286662),(1181,17114833084),(1182,33854018585810625662386222),(1183,140754603188412),(1184,17114833077),(1185,3726656680789191196708),(1186,423386197419933718),(1187,74357498236005668642955430),(1188,8523368657784919367830),(1189,572017632124526614),(1190,9445818437715709329577),(1191,972894631594926281),(1192,1153061709319864508),(1193,9408852905719019782279),(1194,42373807876991340938732489175645438086),(1195,102266461036706),(1196,954868135906754644),(1197,118761551667401),(1198,463924642386993193),(1199,1153060609002873020),(1200,3320765255823988736044),(1201,9408924976506190790818),(1202,103366442524819),(1203,7933005284632488460420),(1204,9076626847213796114495),(1205,140754468946101),(1206,14497276117),(1207,9408695262688423854230),(1208,77075810226508334890238102),(1209,16912711765),(1210,1153060609606459549),(1211,77380587363624858380664977),(1212,8892235968219517862033),(1213,1153060609002676412),(1214,1139511873076895901),(1215,74357239927539943622721671),(1216,522474188402360356),(1217,8560127020898335375496),(1218,9076811512392852299977),(1219,572022030372397118),(1220,1139534415481462938),(1221,572019281996005438),(1222,1144045712428294318),(1223,8892402627797768077488),(1224,77380144857964063808397509),(1225,1148550408412930208),(1226,74356280566225577106915463),(1227,572008835561537558),(1228,7932928714643804045462),(1229,954843394345042007),(1230,8892235968219517862024),(1231,8560320698775009566884),(1232,9076816018191502762162),(1233,1335381),(1234,9445881522749001547998),(1235,125908779966665),(1236,1139490979067232343),(1237,76171182117838041390874820),(1238,1139514621721690274),(1239,522450545815232548),(1240,3099363781346674671622),(1241,68009936571622983665598632),(1242,572010484829143110),(1243,9335097462319832735945),(1244,531458844581601318),(1245,16980295843),(1246,8523620432),(1247,364833905914200072),(1248,9224412492627606724791),(1249,9076816018191838306487),(1250,3800484172986658979881),(1251,35667591764654508688728102),(1252,9335160511064878760114),(1253,572024230804963383),(1254,8892344054611514245277),(1255,62128917282889),(1256,8523620407),(1257,9445818464106941382829),(1258,1148555905367113890),(1259,572010484829044791),(1260,712712),(1261,1237000),(1262,62128917299217),(1263,454914145604223049),(1264,12080873557),(1265,1153024870445277344),(1266,633901471333153050184327233708),(1267,9445818464106941120593),(1268,2751643665),(1269,9076816018191838306482),(1270,40136872591401),(1271,8412616116498780954676),(1272,8412616117598292582454),(1273,70125999540869394259697826),(1274,522473088353935396),(1275,846777897297813668),(1276,140754468872365),(1277,860257356004376686),(1278,508960089106333737),(1279,508960089106333764),(1280,4353927053983474966566),(1281,981897982156251301),(1282,2089123),(1283,47832446976007),(1284,109961632456776),(1285,131951865233493),(1286,101167217918125),(1287,900799097895395409),(1288,9408979012004332454045),(1289,92368641007625),(1290,981902380739707084),(1291,53332622876701),(1292,71939609662750368669941926),(1293,633902378470253114877692625053),(1294,14966071388),(1295,963849490866184201),(1296,3691053063),(1297,9445881522749001547966),(1298,1122326),(1299,9335137992516583399625),(1300,8560320698775009263749),(1301,103364630290572),(1302,4685981958111276490793),(1303,62870636653085369849487502),(1304,454903698095939622),(1305,1157564203730337832),(1306,9076820523440800456902),(1307,4868332964281059952614886513688712),(1308,127558718431395),(1309,76473782543651417588236445),(1310,118761685950660),(1311,139100904914972),(1312,9445818464106941358256),(1313,13825794191),(1314,40135395975206),(1315,1148557009174143191),(1316,69825901289545),(1317,531485236082139206),(1318,77380587588826831726575773),(1319,77378263046846124922241169),(1320,100066027806774),(1321,77380661141591754940874897),(1322,8486484173537817460935),(1323,4665518777507808689520197888180360),(1324,14362534021),(1325,1080973868241920017),(1326,633897844481691030827545395344),(1327,463901001746030614),(1328,123709488275652),(1329,9076811514592278274246),(1330,972895730301067411),(1331,1148555359034204343),(1332,74357239909522245437104278),(1333,109960826789897),(1334,103915996954786),(1335,103915527094429),(1336,531485236082286630),(1337,30240126844950),(1338,1144046262788087982),(1339,38387490413869084560539692),(1340,9335137998565172445353),(1341,8781695141208258961583),(1342,68010121102127861117100116),(1343,125906632220841),(1344,9076843046386605293731),(1345,77378041681410892001181853),(1346,1153045214564843665),(1347,4686027002355162865734),(1348,9445746394416463552672),(1349,1153060609606516845),(1350,9076870067985174544455),(1351,1076480171736342663),(1352,139654888939607),(1353,139654889914463),(1354,62127306473489),(1355,508946894631018513),(1356,77380661330742390809755808),(1357,77379554463065167384281233),(1358,77380144632757692482732192),(1359,8523251547150365376687),(1360,1008923978571071688),(1361,1076425189040603206),(1362,56630687752199),(1363,752166012648333334),(1364,9445872500154771898583),(1365,77378189259870929595662481),(1366,1148519072331612326),(1367,70125261608051102956265608),(1368,9076843046387410583663),(1369,9445872513900143747260),(1370,1139534415212937417),(1371,76171182117838041390915780),(1372,463918595878494230),(1373,1139548159779184797),(1374,9076843046387410083975),(1375,1139534415212961993),(1376,77380661366797577248817318),(1377,1022420481855627428),(1378,314470623664994976676645617668),(1379,8560320691626237665413),(1380,77380587521266241387331744),(1381,77380144857962415681773744),(1382,1067447680156934276),(1383,1085495069048594558),(1384,9408852906269715513494),(1385,8892371100950437871782),(1386,1837530776884461597),(1387,8523224525002509566087),(1388,65543),(1389,1031425481885761669),(1390,9076874545743393079471),(1391,60480052568102),(1392,8523251547150365401238),(1393,70126220906302428157116551),(1394,9408852906269715611798),(1395,828762946816958503),(1396,572019282331623472),(1397,9076816013242291151026),(1398,64986552030355443052953651),(1399,14228553845),(1400,7969961829224622252167),(1401,7674638256168252833814),(1402,62870636594536924620849285),(1403,954863185084186677),(1404,9408947495607328972962),(1405,9076798001594171441302),(1406,1144030860094988372),(1407,572019281593229374),(1408,8855337954475728314409),(1409,8892375604550803497161),(1410,139100905914530),(1411,1135011022027219100),(1412,9445881518900173586611),(1413,139652204838965),(1414,633902378211998707192077582498),(1415,138550679625751),(1416,125908377288905),(1417,1130533264211607716),(1418,8486479664990051819654),(1419,531476439183843350),(1420,463922444504809545),(1421,77380661380311127124476073),(1422,572019281995980887),(1423,8855473082259450224692),(1424,3691323399),(1425,100617462030469),(1426,16913301621),(1427,56627600588807),(1428,15302295669),(1429,5192923331761425261497769799622866),(1430,62125158727697),(1431,454896551270432809),(1432,9445872477061671829664),(1433,9408884439714182652111),(1434,14295908421),(1435,7932987261437885997188),(1436,5111761501465225093733186543337668),(1437,7047444454062500708488),(1438,9408947495606255190178),(1439,508960089106317320),(1440,26642915369),(1441,62128917225549),(1442,743157716969340996),(1443,9445818460256972906672),(1444,139648446742613),(1445,140754468405429),(1446,92369446412328),(1447,74357719596934553157623974),(1448,102266460979345),(1449,454910296977907753),(1450,572022029969711126),(1451,9408965508355497582782),(1452,8523620444),(1453,180229),(1454,64875347238962),(1455,252556090025577527100190015492),(1456,9445872508951737442472),(1457,12282405021),(1458,13355458647),(1459,1837530776884428881),(1460,572022031244574779),(1461,508967237811183693),(1462,1148557008301646014),(1463,6510215247),(1464,14430150857),(1465,6510305365),(1466,132503634845858),(1467,968378385771700374),(1468,463910897484898340),(1469,62871559003799854209179781),(1470,64874877435942),(1471,572024230805094497),(1472,522470889196527684),(1473,118211795820677),(1474,64875347238931),(1475,69825498669085),(1476,572022030170726447),(1477,69825498669141),(1478,1148557009710989502),(1479,12617965749),(1480,9445881522747390746814),(1481,29319919532424863888818204),(1482,103366375415972),(1483,62129655373895),(1484,9445872475962495828130),(1485,15100993699),(1486,3099287206958198734852),(1487,572024230804987966),(1488,77380661380308376600780976),(1489,33853243727977340482420752),(1490,118211795894473),(1491,69826907979835),(1492,12685058222),(1493,69826908004411),(1494,1040455223679312073),(1495,1135025315879510148),(1496,9224480048822248685746),(1497,1040453574143418569),(1498,999917878961684551),(1499,72846304000439192561197192),(1500,4132561614353581309996),(1501,77380587593330981109899426),(1502,139654888955999),(1503,4132331908230449299472),(1504,522476937181208581),(1505,633901773896662832675353378978),(1506,108306794856456),(1507,1639371844329504817),(1508,1153060606586691772),(1509,3099395317541934088198),(1510,9408979023553701462238),(1511,515036255277526834930159779856),(1512,1824027674583752780),(1513,727944410211952903635519995927),(1514,4899397673),(1515,9408979020803647135934),(1516,1148556459619770470),(1517,522476937315917860),(1518,59380540940324),(1519,5838807047),(1520,531481387456012367),(1521,1783495277937418316),(1522,12685058076),(1523,16980041909),(1524,9335137992514435580061),(1525,15089968124883896418308),(1526,53332622778385),(1527,99517480640674),(1528,860252403705200678),(1529,77380661380308928101482672),(1530,522476937315917892),(1531,40134926188580),(1532,138001058799780),(1533,47833655205929),(1534,1153061709319864501),(1535,139100503318692),(1536,100064014286900),(1537,8301971678658546483336),(1538,9445881487010645278889),(1539,141299458900022),(1540,3431499764562493751300),(1541,70126220933327874010955926),(1542,1148538315999994054),(1543,70125667467949770584162437),(1544,4990007617582793550699446297231457),(1545,609136625549358428175966994566),(1546,574473094970082798742581878982),(1547,633902378359595187678180262094),(1548,1148550411634647175),(1549,14497259699),(1550,69823657410009289765077124),(1551,923341288442667153),(1552,77380661420849022000152751),(1553,1153061709319905485),(1554,53331616145476),(1555,8412548563055132721192),(1556,4899127303),(1557,9335097462319832539309),(1558,1139520661719793716),(1559,1067478469435760772),(1560,6510207049),(1561,98531217821736868141146180),(1562,12027664488512367419431),(1563,999917878962077875),(1564,255033179546539802133392408580),(1565,7674638256168252850309),(1566,69825297047590),(1567,69826371108911),(1568,722992045518114597826852093956),(1569,1076486768202145926),(1570,117661972742198),(1571,6510313559),(1572,7859218307238809895077),(1573,343044507402265591544174252189366915236005),(1574,1035950524204638342),(1575,1085468127524167842),(1576,348490022376541597078476894943386935771296),(1577,1153060609606951141),(1578,9335137969974581412000),(1579,1148550411634221218),(1580,454910296508121096),(1581,1035941177416278153),(1582,77380144830940816776732848),(1583,1067416890140016708),(1584,531478088182808598),(1585,1148557009711120574),(1586,62128917299273),(1587,62128917282833),(1588,9445881440274957778999),(1589,70124486732196270763475077),(1590,69825498619933),(1591,139103254085719),(1592,51682885648406),(1593,8412544059460740776068),(1594,1139514620848177180),(1595,1139548160047677613),(1596,14698586308),(1597,1148550411634647238),(1598,69826572460105),(1599,8892375604550803300525),(1600,6510272592),(1601,1139543212379906212),(1602,1108013067185733795),(1603,9076770979996407218326),(1604,4280153587390423343172),(1605,1044962120633180246),(1606,633902378211985178800606863526),(1607,9445746392766927339665),(1608,74357424264358147300638888),(1609,508966138030923824),(1610,17114833053),(1611,130304007086190),(1612,572019281391935567),(1613,2353036845539348962563239633846340),(1614,292182262348916477983153790980),(1615,77380661434329030999867565),(1616,1144006670839177256),(1617,1031443076219551945),(1618,1031448024021876937),(1619,15101255893),(1620,56630687899667),(1621,1035925232349929606),(1622,77380144848956865694474416),(1623,34088551882774),(1624,9224480049372071608498),(1625,887312493034512518),(1626,9445881516150320775343),(1627,9445818456959444771017),(1628,118761551634565),(1629,9408843898519966613556),(1630,9076883578784056991945),(1631,9408884439714182586569),(1632,9445881521099398504670),(1633,8781695141208057897161),(1634,1153061707440578735),(1635,9445881516150522241214),(1636,70126147096801536703266948),(1637,140754468831389),(1638,77078097838972647616594086),(1639,140754468946077),(1640,140200014946439),(1641,490917101146767368),(1642,8892235966570250420388),(1643,56628540219439),(1644,105011279749170),(1645,1085495065894527139),(1646,9076770979996205965462),(1647,64875347238965),(1648,8523276341),(1649,1153045214564843677),(1650,9076798002144061571207),(1651,574473397570472581674774593668),(1652,4899127313),(1653,5838921736),(1654,118211795853513),(1655,4280108551390592573478),(1656,1130525566757953671),(1657,8302034751047589240992),(1658,1148557007630540963),(1659,76775239046120354976940086),(1660,125908578640073),(1661,14497259667),(1662,139104999973045),(1663,1153061706366836926),(1664,8781695141207319584934),(1665,1135039063399170237),(1666,9076798003793396162695),(1667,62871706577752443885592712),(1668,9335137994716411764893),(1669,51132458672198),(1670,1049465172316979241),(1671,4990042282019735149658621567631494),(1672,9076622340864584368191),(1673,9076798003793396162710),(1674,1139543212245655740),(1675,7932955736241568268438),(1676,140204713058533),(1677,13503584177088541343783),(1678,140204713017569),(1679,8523224525002509721750),(1680,1144037465621381325),(1681,101167352160420),(1682,125906363785385),(1683,954843394345041973),(1684,65289853509024612403519621),(1685,129757943210147),(1686,1144046262788145329),(1687,846779546632364196),(1688,216057591676932),(1689,9408979012556504359090),(1690,8523251547150365376678),(1691,8892375604550803497156),(1692,1148557009375502524),(1693,1837528577726980174),(1694,9408924972660920205478),(1695,30829305680793252013326340),(1696,1085493418573504675),(1697,982961570015440598760631369734),(1698,1040457421293019305),(1699,139104396083357),(1700,1013429776953188487),(1701,51682885484599),(1702,9445872513896787853474),(1703,619027450555899340452879679642),(1704,131957436235919),(1705,77380513828847945061359776),(1706,9445818456959444754633),(1707,9445881440274957803575),(1708,5839069225),(1709,9076626847213796319401),(1710,140204713017501),(1711,22542538801169),(1712,4990042282019698233650276585357446),(1713,74355727132373220223893654),(1714,125908511531209),(1715,9445746397715535356105),(1716,1153045214162190493),(1717,27204004159657838140555282),(1718,70126147164364328548991108),(1719,631423777755100336306609701014),(1720,9076653871010986516646),(1721,70126220762173494038503560),(1722,1085491219550249117),(1723,9371977431970109964372),(1724,16846069956),(1725,117112082866375),(1726,77078356160951919157158050),(1727,1153045214162182304),(1728,14026547294),(1729,42540468476322859470383818767812706438),(1730,14966988897),(1731,9445818456958840676512),(1732,27447959558),(1733,1035942826683719814),(1734,34088551882790),(1735,1148538315932745878),(1736,47832447107091),(1737,51682885427238),(1738,139652338819167),(1739,17047142519),(1740,9298059795204005199880),(1741,139652338819164),(1742,8523538487),(1743,9408852905719624155286),(1744,62127776063527),(1745,9445746376272105455773),(1746,34156213138218936416452684),(1747,2353039319001465177594693394219044),(1748,1040432131384615062),(1749,572013783363805225),(1750,27179786246),(1751,8523726935),(1752,7919591511),(1753,572017629976780822),(1754,30830486416546749686530052),(1755,100067638419510),(1756,9372026922630764019785),(1757,1144033067037343828),(1758,15235457220),(1759,6510329933),(1760,2832509098010862207207955946405806444343205961),(1761,28110846098320300186370076),(1762,2140029502323630850052),(1763,277332120254906584634660798468),(1764,454896551404675113),(1765,1013429776953188485),(1766,8412679160296561352741),(1767,1135017066924613713),(1768,8043627195132965789829),(1769,19608202169634354490088709730781511684),(1770,17531416839961858464342022),(1771,508967237542551600),(1774,9445588753034396278929),(1775,4353927053983005065238),(1777,999917878961954963),(1779,17047535735),(1780,116558702215221),(1781,14228357173),(1782,130303739035805),(1783,1153051809486839968),(1784,218254601764868),(1785,1031427681043259561),(1786,1783478785128718412),(1787,77078245444448234050519202),(1788,27448221702),(1789,9076870067985173766183),(1790,8523538514),(1791,9076870067985174806567),(1792,1044962114592628775),(1793,1148550411634647206),(1794,454892702644117512),(1795,9076870068535266394247),(1796,30830929165428868883472390),(1798,463904850171043881),(1799,463901001410486280),(1800,56629010030633),(1802,53332018855965),(1803,69825498677328),(1804,69826572509271),(1805,463922444504588329),(1806,342313158729703430),(1807,609136019573626447386241253544),(1808,1153045214162190481),(1809,9445881521099197178046),(1812,609138439011897359808215982246),(1813,531472589483597862),(1814,1148557008704086178),(1815,819750800968704151),(1816,572008833883758630),(1817,47833453936695),(1819,1315079681447624741),(1823,40135395975204),(1824,62870046285209169761992837),(1825,1035941177416278183),(1826,8191327264457341083665),(1828,162179173105668),(1829,34156176249234388490338350),(1830,1035941177416278159),(1831,43985364631569),(1832,105010273116201),(1833,255033179546553315131432206340),(1834,4899397649),(1835,14026793057),(1836,3320765255823652864004),(1839,53331481927688),(1840,4280099542545560346697),(1843,405370700942639145),(1844,43985364615209),(1845,26391030824967),(1847,53332018856013),(1849,61662153550824910076641412),(1850,139104060448925),(1851,77380144857966263972266129),(1852,522446697188958253),(1853,554007632735428646),(1854,572019281996005414),(1855,508950742586228783),(1857,609138438938087863865838977175),(1858,508950742452011053),(1862,141304358772848),(1864,1153060607325020348),(1865,9261310487124506099878),(1866,5756059760214342533148),(1867,88859811120683203371794438),(1868,9408695262138332397718),(1869,4353823459645763911687),(1870,1139514621787815964),(1871,1153061709319880887),(1872,887272905514999909),(1873,9445872480910432272541),(1874,140202765713460),(1875,123153758814260),(1876,35667591764654508957196338),(1877,9298059789705776087062),(1878,9445818437715709305001),(1880,138553498263639),(1881,140204712902839),(1882,9408979013656820613174),(1884,1107989974287311011),(1886,495452588557656105),(1887,9482765963555997745204),(1888,9335052399378812026932),(1889,9445872504003733594313),(1890,1085497268072390852),(1891,120411020501188),(1892,981897982156111924),(1893,999898081778909236),(1895,138553096519884),(1896,1135030815786934473),(1897,1035947774888738918),(1898,141304357847136),(1899,1148522921024987298),(1900,9445881483161414942880),(1901,1476534279),(1902,16912908373),(1903,77380144857960215047700649),(1904,12349513891),(1905,626473226597592412882832957585),(1906,1153061707239112815),(1907,1085469776657326242),(1909,77380144848953015792959657),(1911,140204712927389),(1914,105015642783906),(1915,1085494517682479270),(1916,10847144917140509089798),(1918,8523251547150365376681),(1919,123157449801782),(1920,12282405027),(1921,4888516330822665503396764843049092),(1922,4686022498755535159343),(1923,9335137992517187395744),(1926,162184005533772),(1927,76775681952659249403863214),(1929,628947897750361596845895303334),(1930,1107986675685302422),(1932,74357830281905344559308966),(1933,9445800442560935207072),(1935,1139548160853319905),(1936,9335137994716478775460),(1937,9445872502350774812829),(1938,7010609525906457469073),(1939,29319956398883712532529156),(1940,9076843046387410321519),(1941,405370700942639110),(1942,508967238280519717),(1943,572022031244574771),(1944,77078356138405333248000157),(1945,5192925804921273132636621099106478),(1947,279805279438555332391464910852),(1948,30829305680793252013350916),(1950,810727102663262230),(1951,68008718906355283084607510),(1952,1122391),(1954,77380144848956864352297136),(1956,31133160660864922755940356),(1958,76473450488725301366169762),(1959,436889300727111688),(1962,436889300593090577),(1963,633902378470293669817414828194),(1965,9445881522749001294014),(1966,5192905994554401272992831171346600),(1967,8818399452329718177942),(1969,4706083592785844875715963922743428),(1970,69826572460049),(1971,77078356138431724748464290),(1972,851279296895164548),(1975,74357498236005667501695111),(1977,77380587593330981982404770),(1978,631419546256495266526410383522),(1979,1153060609002422434),(1983,65894242622850078675615876),(1985,810736453343936540),(1987,77380587593332631719747760),(1988,77380144830928721678827695),(1989,119687825560921992612921417),(1990,1139511872942481555),(1991,139104060399804),(1992,5132071149981424160061995609325730),(1993,9335183018066892357672),(1994,1153060609606852813),(1997,30829600855720029130375172),(1998,463918595274367017),(1999,1153060606586618029),(2000,9408884439714383716527),(2002,1130507972356915350),(2004,10940022869),(2005,131951865233461),(2006,126454307012693),(2008,1026935627428962436),(2009,124809201172684),(2010,140754468757692),(2012,277327888719444089044803846160),(2013,140754468831451),(2014,125909182619849),(2017,140204712976546),(2019,8486403073003550941265),(2020,126454307012661),(2022,77380587593309538888188061),(2023,1107986675685154966),(2024,33551454954395203388096516),(2026,4353895502397200211990),(2027,846764701413154949),(2028,1040457422299799716),(2030,62127776047141),(2032,4685692235692474026296764409765910),(2033,100066027552821),(2034,8560329651540653170743),(2035,117104767033380),(2037,950363987329343654),(2038,9445872508948314439842),(2041,9335137992517186986129),(2042,1031444175731146949),(2043,7859195769997474447492),(2044,77380587593332080285900957),(2048,47832447131665),(2049,846776247694762153),(2050,139650796011693),(2051,9408979023553701060770),(2053,1067478469435760787),(2058,69521499255630490960830505),(2060,125354795368501),(2065,92369446150184),(2066,123155772080181),(2071,77380661420846272550281435),(2072,108306794856489),(2073,4280099542543949438981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755308 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284132882909f9 0x3e3c386869b1fea 0x204c37d831d0336 0x39417b89250572) (w 0x212c14289af023e 0x3c32050c6b5096a 0x280c11781ab0a1a 0x189422b898d0b8a)) (q (w 0x11b447d827d0cee 0xf64231846508ea 0x224436c84fd073a 0x28443188f106da) (w 0x218c0c4818510f6 0x23f449b807100ca 0x22bc3f985ab02ce 0xe3c6e08de706da))) (q (q (w 0x22d46dd84ff11be 0x28646284b51aee 0x36e433b821d04d9 0x1b947fa845b089e) (w 0x212c1b886fb0dce 0x13fc46f8d77116a 0x36ec29988c50b56 0x22bc3f980a111fa)) (q (w 0x13fc46f8d77116a 0x2866dd88c506da 0x48210ec06515b1 0xb82132c065008a) (w 0xb82050c8c50142 0x28646280a10b52 0x1312136c0711049 0x22d4050837181ea)))) (q (q (q (w 0x45c33045a99aee 0xd7c64982608b57 0x86410782790296 0xb7419282f71872) (w 0x337c14289af063a 0x36c3f985ab1122 0x484409806d00d2 0x62c43d86b501ca)) (q (w 0x1af42d488630312 0x237c6bb88b502ce 0x3d44628dbb09fe 0x1b0455345a98142) (w 0x176c67b887b0ba2 0x13b427780f50312 0x23c42c88dbb0142 0x3dbc60945a98b52))) (q (q (w 0x16a426288628b8b 0x35dc45a80a101ea 0x16a601081968143 0x16a2330c98111e1) (w 0x16a6050886309ae 0x23142d4803305c1 0x16a40ae88de8b53 0x3baa2d4c8c5096a)) (q (w 0x93c32a470d8c46 0x174413c85df0172 0x2df4478819b0baa 0x1fcc34a858b0b1a) (w 0x48402f806d0b3e 0x13bc27688911b2e 0x1ac442580f5166e 0x3043df424f86da))))) (q (q (q (q (w 0x99411c83c71a7e 0x2df45ae84fd16b6 0x23c436a856501fe 0x1b042cf86950b1a) (w 0x72435884b502ce 0x1982276c03306da 0xb5468f44ef8d62 0x13f41e387bf0532)) (q (w 0x224436c84ef0aca 0x10c4214824f09da 0x22d41cb84070816 0x59c4b6850109fe) (w 0xcc1b688e9096a 0x28646280a10b52 0xb82127c4290cf1 0x2882050c8c50142))) (q (q (w 0xc74492442980ca 0x13be2c8889689db 0x34fa2d4c4b909a1 0x1dc1fc4661940e) (w 0x1cc47e4829877e 0x231405088d3126f 0xe0620c83808143 0x78a4c6c5551a25)) (q (w 0x86a501c2d704f6 0x1ca45f94a078776 0x2a9e30a8f449443 0x11fe23f83b50019) (w 0x112a52eca5d0e31 0x1dbc5f18ad98dbe 0xfc23c8c78f0f22 0x369a61ccb4317c2)))) (q (q (q (w 0x12547c34c9382da 0x121c2488ec899ef 0x347e0d1873a9a27 0x1f726bbc5f11d91) (w 0x219442681510f4a 0x8345ed4db9819a 0x36ee358860115d2 0xe741dd852310e5)) (q (w 0x169614585a49b83 0x2aaa627cc4f06b5 0x10a134ca8304d2 0x10e40d8c571742) (w 0x32ec43c8d7d12f5 0x5fc43686d11036 0x3b2c541c87b0666 0x35f443c4aab855e))) (q (q (w 0x219416c8e5106b6 0x21ec368881b1556 0x21cc0e4817f10da 0x1ac70788649557) (w 0x9fc59e87dd1506 0x21cc555825304ee 0x21b443d86d11036 0x56c43c4a8382fe)) (q (w 0x21ec65d80e70ff6 0x2192555c17f10da 0x2aac38e8333028e 0x18ec021886900e2) (w 0x21b40e4887b1506 0x123462e404382fe 0x9ac5828bba9507 0x146e28d86ae9557)))))) (q (q (q (q (q (w 0x3b12258c6d50961 0x32ec4954ba18c1a 0x303468283ca9257 0x8345c48dc49777) (w 0x240e0ea81d71206 0x1a603480650e7d 0xf220e7c18b039d 0x3b2262ecc7b1832)) (q (w 0x3be2682c481175a 0x35f615c82b70ec2 0x3b126e2c72b1981 0x2d044264dd98c1e) (w 0xca435d80889683 0x21ac530886e8113 0x107c20c83790ada 0x376e1b6887901a6))) (q (q (w 0x37863988b051ee5 0x19ae37d866b0df1 0x21bc75f85031551 0x1cc45554de581a6) (w 0x382e6b280d29557 0x21ba555c81b1555 0x3eec7644e138a8a 0x1cc46f08a831f12)) (q (w 0x206c30585e31556 0x1ccc70a886e9557 0x1b9437d86f5147e 0x2c7c43d4de188c6) (w 0x1fec6ae8e259b4a 0x15d429485250a56 0x1144240813510de 0x21dc2ca8ec9086e)))) (q (q (q (w 0x359443584631556 0x385451f4d5d81a6 0x122c351886f0df6 0x118c6f08d5d136e) (w 0x35760698d6510d6 0x14ac3fd8c951c49 0x21bc2ba85290a4a 0x10dc2288481026a)) (q (w 0x2aac43b85951d92 0x34c6b2886b08c6 0x189409a8b1e9bc3 0x1aec2a2890b1c4b) (w 0x1fec51f8c9510f6 0x242e555887701a6 0x1af443d8fc310e5 0x242a713c81b0d76))) (q (q (w 0x34c6b2886b1c2a 0x140c3998aa89217 0x10ac6f0890b10de 0x357606984631aba) (w 0x1ccc5548ec31aed 0x3d6a6f0c0d30a06 0x219270ac6d102ae 0x1b745bf4e3593a2)) (q (w 0x28fa71cce270df2 0x21ec7128e3918da 0x21bc555881b1c2a 0x34c6b2886b1bc2) (w 0x1c0412c884c9c73 0x25842fe88730cca 0xcac51f86fb1872 0x285c43286dd0d1a))))) (q (q (q (q (w 0x2e9c3c687050e16 0x135c5a18b8b0a8a 0x1c9c43d8e2507a2 0x2aac43b84371c72) (w 0x21ac6f0886f1c4e 0x38e676480d31aca 0x24c0cd80811305 0xd3c18086270b82)) (q (w 0x3da40c2887b0622 0x1c9c01786fb10e6 0x1a8c2c585910b6a 0x26dc1c28ec3086a) (w 0x389c55588770c2e 0x1c9c5ac887a8127 0x21ec7e188348603 0xc0450b85330a8a))) (q (q (w 0x2aac40d8a3f0a56 0xc060698d6510d6 0x96443987011099 0x219434689610fee) (w 0x1e343828ba71712 0x1e3c1e884d70a8a 0x199423884690ede 0x21ec2fe8e251216)) (q (w 0x21dc180893b0df6 0x14342088e271556 0x24c71c86e501a6 0x24e6ae8de110de) (w 0xc0639386d11ead 0x248a1a7c9e110d5 0xd345548ec91b72 0x179c06985030e66)))) (q (q (q (w 0x1a3461c434d8126 0x385221ac7051716 0x3e5465d45c18e4e 0x206c39386e30602) (w 0x10d4435490b81a6 0x1af41e880d309ae 0x17644398e0b0a8a 0x21dc1a6886f0126)) (q (w 0x2aac485887b1c4a 0xb0427e409381a6 0x40c15c434d8d5a 0x176412485d0886b) (w 0x195436a83bb0b22 0x4c44f0464f8c9e 0x1404676892a9217 0x1dd2495c0d3096a))) (q (q (w 0x12d41a747758ab6 0x151443d4aab81a6 0x3b8a6aecaab192a 0x35744ee87dd0296) (w 0x19640498aab0622 0x28fc37c4aab8d4a 0x2aac437873301ce 0x34c35284b510d6)) (q (w 0x17c45448ec89557 0x140c3998aa9029e 0x33b41a745f181a6 0x2ad42f8c5f101a6) (w 0x2e2c61c4ab581a6 0x36e64e8887a9abb 0x21bc5558ec9068e 0x2da6f0c0d3156a))))))) (q (q (q (q (q (q (w 0x21ac1fb8a171f06 0x27743ee8cb900fa 0x13cc2dc844f08ba 0x1b645788a650a8a) (w 0x2ad44378de110ca 0xd1c43d881b08fe 0x2de55580d31d92 0x21ea22ec6e5113d)) (q (w 0x117405b4de1906a 0x3e7a05bc0930cb2 0x288c482845d861e 0x24e443d86250da2) (w 0xeec43986bd1b82 0x24c438881b073a 0x15146f04e0b81a6 0x1f726f0c0d30a66))) (q (q (w 0xfdc2f6808113ba 0x2f2437e842b07ea 0x19646f08a17147e 0x21ac0498e0b080e) (w 0x21bc06980b719da 0x37743ee4de1956a 0x198c332847b04a6 0x18744828c630c4a)) (q (w 0x38b43fd86fd0bfa 0x13cc2998565142e 0x2aac40d8de10daa 0x33b4435840b080e) (w 0x382c55a886f01a6 0x28fc51540b7816e 0xc44358a170ff6 0x16e403e8c110716)))) (q (q (q (w 0x1f7436c8af114ca 0x37040448f6510ca 0x2aac049887101a6 0x2dc393887b0a8a) (w 0x32ea05bcab510de 0x318c4d2890508ba 0x2c7c43d87270da2 0x16345b98c390c4a)) (q (w 0x135c40d88730d7a 0x1964049887107a2 0x14044358ab510de 0x293230ec0d3016e) (w 0x1fec23d87dd0296 0x1c9c32c8a170ae6 0x24c40d861d1c5a 0x14044358ab510de))) (q (q (w 0x37e2515c0d3016e 0xc7409082b3007a 0x3b045c6840501fe 0x2dcc51585330a86) (w 0x1b54280886b1686 0x21bc06980b70c3a 0x348201ec87b156a 0xb545a04a2b880e)) (q (w 0x17840408d729557 0x1f743cc8aab1682 0x2dcc2b98f6508d2 0x15144e888651686) (w 0x21ac55a886f007a 0x187406980b70a02 0x2de3688bcc807b 0x34c4378ebf196d))))) (q (q (q (q (w 0x21aa30ec03d10ee 0x21aa555ca1716e2 0x2ad63fd8a171232 0x26e04d81250289) (w 0x170c0d58bd30002 0x16742fe8d468003 0x2ad4098800102da 0x1dec3cc87530ec6)) (q (w 0x2e9c6df863314ee 0x143449c8be10112 0x21dc59485690aca 0x1af41da839d007a) (w 0x21c41dd88730b1a 0x13a429987dd0126 0x11fa000c6ff01a6 0x44378de50be2))) (q (q (w 0x6069803d1036 0x21ac50b815b0ff5 0x156c65d892b10de 0x14cc278800110f6) (w 0x601e887701a6 0x28fc0ad87a308fd 0x1cc4069881b0262 0x2aaa092c03d10ee)) (q (w 0x189405b887b0a8a 0x21dc04988711272 0x21cc35e839d007a 0x34c000861d0776) (w 0x29e2000c1250ff6 0x1e62092c84d0bd2 0x21ac1bc81ab9682 0x2fd423f8ec70a1a)))) (q (q (q (w 0x18442f483e707ca 0x9fc33c867b0bfa 0x424d881b0e62 0x189405b887b0c62) (w 0x2ca449c803d10ee 0x1af41ce809310e2 0xf9e06983bb10e6 0x9f42f48b4503c9)) (q (w 0x66c3a7461d8102 0xffc1b6858d0c3a 0x2ca443885e90102 0xeec439839d0126) (w 0xf443b80010936 0x13a606983e709d2 0x401e827f10ed 0xf439888768c3b))) (q (q (w 0x14345d38a768c67 0x167423f8ddb02da 0x19e42fe861117ea 0x2ca440d89390c4a) (w 0x21cc2c686bd073a 0x24c43880d30776 0xf443b80010936 0x13a442683e70a66)) (q (w 0x19e20b6c6330c3a 0x21ec65d86111546 0xe7430e863302da 0xeec439858d0d7a) (w 0x424d809310e2 0x34c1f3803d10ee 0x35dc2f8886e8003 0x140c01e8ebf1bca)))))) (q (q (q (q (q (w 0x35320b6c0d310de 0x2dc5eb824d1036 0x21dc39186e301a6 0x4921f3c87b007a) (w 0x21dc43d87230086 0x1844676886b007a 0x21ec1f38cbb091a 0x10e01e887701a6)) (q (w 0x4965c589071f71 0x37e21f3c54502d9 0x173c70b44e9806e 0x21cc4f481248be3) (w 0x21ac2f485dd109a 0x36fc2318cb90bf2 0x3d408c87ff0ae6 0x219436c8a650a32))) (q (q (w 0x21c41e880d30112 0x15a4000803d10ee 0x1aec049816d0dfe 0x9fc6ee41258086) (w 0x1e6423587dd0a33 0x21947a68ef51682 0x28fc6a386130112 0x36fc50b8b8b0ff6)) (q (w 0x494280886b0ae6 0x21dc39880d31036 0x1514021816d007a 0x2da021c16d0086) (w 0xf9c43d41258c82 0xf443b8043024a 0x4946dc43e781a6 0xf443b804308d7)))) (q (q (q (w 0x37e230ec16d01a6 0x2e8c3aa80dd0136 0x36fc50b8b8b1062 0x21ac5d385710ae6) (w 0x13cc27e850101ea 0xf9c30e88650db2 0x34c092887b0d76 0x10dc0b6800107a2)) (q (w 0x26e01e88770086 0xba61748f4d1a8d 0x1ffc03f813907f1 0x184c3798e728273) (w 0x49c77386770cf6 0xba409c800901ae 0x2a45a085e909d2 0x20c43fd8ba30f32))) (q (q (w 0x13ac4358a171716 0x41e8881b0a02 0x120c21b8411080e 0x15cc22d803d10ee) (w 0x158443d85711b7e 0x5b4299804301a6 0x2d045c5879881af 0x17e465c85e910d6)) (q (w 0x35c5328af10ffe 0x120c21b80011b7e 0x21ec299803d10ee 0x10c069809b0ac2) (w 0x158443d8e3502da 0x10c0b680d30136 0x32c5a0876c8137 0xdec67789c70e9e))))) (q (q (q (q (w 0xf4426b884d0346 0x1af459484a70b1a 0x21dc3548cbd10e6 0x21ac432869f007a) (w 0x10dc069809b096a 0x32e04988710086 0x17a460a84e708d5 0x404988650196)) (q (w 0x34c25a8483080e 0x10c01e887702da 0x326c5fa40cb8136 0x1ffc03f83f906da) (w 0x2d042c6840509d2 0x21ec1d38b8b0f32 0x2ca460a80d7024a 0x120c21b84070002))) (q (q (w 0x12d443584bd094e 0x32f4439816d01a6 0x10c01e88770d52 0x24c438809b0d3e) (w 0x10dc0d540018196 0x17a443884a7074e 0x34c25a886b0002 0x32f443980931652)) (q (w 0x10c01e88770d52 0x2da000c09b0d3e 0x2049c6410ac2 0x21dc049887b1716) (w 0x12d44358043007a 0x60b680d30136 0x1c2201ec5d70961 0x11041ec40438c6a)))) (q (q (q (w 0x26e2a084650e0a 0x2de2a084650ad9 0x2192065c07b15e9 0x3246b540d78652) (w 0x1cac32b41258a2e 0x2cf209cc6770cfa 0x401c3de416d8da2 0x6ae39886d102da)) (q (w 0xba62a2873f0bf5 0x24cc2cd83771811 0x189439886790bfa 0x1c2c43c867f0d1a) (w 0x21dc23186bb0e12 0x1d1c0718dc286ef 0x10140908df90186 0x6d416a8f0286f7))) (q (q (w 0xdec02f8071109a 0xca44b088650416 0x1c43b83770656 0xe9e35d8ba7006e) (w 0xc740a587311f99 0x149c4c387fb10f2 0x151435d881b074e 0x11d443b846504fe)) (q (w 0x2fb43ee8dbf0ae2 0xb2a1d3c9bd0a8a 0xf9e36c8299022e 0x1fec29582e110d5) (w 0x78405f83410296 0xf9c3ff807b0052 0x11ae3988f768053 0x1d32258c81b10f2)))))))) (q (q (q (q (q (q (q (w 0x134a1dcc0790772 0x13a61c484e78972 0x145e13f87351ced 0x168a2b6c00110f1) (w 0x15647644215842a 0x6c425846138aaa 0x38d413e82d50052 0x118c43b87dd109a)) (q (w 0x2d646328bed098a 0x3d42a283a7137a 0xacc5c2851c8053 0x187618887368a3b) (w 0x21bc280802910d1 0x3902014c96d09fe 0x5143ff84630132 0x17c2a283a7137a))) (q (q (w 0x2e7406280c10ff6 0x2d6c09080650986 0x14044348ce90fba 0x52c4b684ff10de) (w 0x21a467487dd0ff6 0x17ea04cc96d0a02 0x36417440c597c6 0x2d6c09080650132)) (q (w 0x13fc437850110d2 0x13fc709409992da 0x2f1417042e992da 0x21a42fd873f008e) (w 0x25b427f886f0a02 0x47c06180e305d2 0x3fc43242e98132 0xe7427e86d9074f)))) (q (q (q (w 0xba407e89b107b6 0x130c0148099023e 0x25b42808869096a 0x262c5738e7c8053) (w 0xba653783588133 0xdda258c3310961 0x319435d8987043a 0x3e94667421d88ca)) (q (w 0x240c5c3819b0ff6 0x131407e80c306f6 0x3ddc476884d00e2 0x1aec5d3881b0e62) (w 0x119463288770962 0x21e44de8b591b7e 0x21dc13f821d01ae 0x26f45ac8dbf18ca))) (q (q (w 0x14cc2758bed0fba 0x21a427f886f0052 0x2e42014c96d0a02 0xc3c43b890502aa) (w 0x24ec3938869200e 0x1b4440d88790002 0x21a206bc02910f6 0x1f74231839d1c9e)) (q (w 0x8763748c1682ab 0x122c68284971d92 0x15fc226815102aa 0x156c39684a90b06) (w 0xa443d86d109fe 0xdde1c982e082ab 0x21ba1bdc72b0ea1 0x308a06bc15501ae))))) (q (q (q (q (w 0x9344d241558e46 0x12c6371871b1a9a 0x1952319c9631bed 0x2cdc1084635849a) (w 0x10c41ca467f8716 0x3a469844318062 0x1c8435382c68de7 0x10e421d47378da6)) (q (w 0xb9410f82408877 0x2b4425e811a8483 0x1d36368855b09e6 0x337427c83e918b5) (w 0x1d4e0cd8f288ea3 0x234207bc0f71be1 0x1eca3aac8c302fe 0x1eea3b1c6d7077e))) (q (q (w 0x16443b1838d09d2 0x16bc11482aa8ef7 0xa442c887a3831a 0x26823ffc5d90f7b) (w 0x2747678209097e 0x1b5c4238621197a 0xcdc31a85cc909b 0x1b5c17a82a7057a)) (q (w 0xb943f046358522 0x12f406886350546 0x240e14886d70d5e 0xa4415382bf0e91) (w 0xbcc32a85cd057f 0x240c35282eb13aa 0xb3a3a4c6d70412 0x1bbc12686af01a2)))) (q (q (q (w 0x80c0de8fa114f6 0xe1430685b10e92 0x211c42684070816 0x1eec3bd82910dae) (w 0x17642c88763071a 0x1ffc6b647498ffe 0xb3a3bdc591031a 0x1b5c0de8a7b049a)) (q (w 0xf2458186348fff 0xb3c22b82e5002e 0xa442c886d7112e 0x1a940fe8015001e) (w 0x12fc06884bd0972 0xb9415e82a68c6b 0x32f400b42bd8522 0x16bc21783950c42))) (q (q (w 0x2b8418182a30b62 0x242c886d705ea 0x12f425c86a503fa 0x1732151c4bf01a2) (w 0x1b5c15182bd0c6a 0x2c0c1e442a38b22 0x115c53a8117002e 0x3c44b85cd059e)) (q (w 0x1abc4ea82ef0dda 0x1b5c2c882910546 0xafc0fe8203002a 0xa8c35782f105d6) (w 0x7f614885910dae 0x16440de87a30411 0xa8e0fe80150522 0xaf64db86e5002d)))))) (q (q (q (q (q (w 0x35ec461885111a1 0x3441e486af057a 0x8243ff80f5022e 0x17341ce84570f46) (w 0x540fe82a3112e 0xa442c886d7001e 0x8242608aea81a3 0xf2430784110556)) (q (w 0x1c0c8838d0b5e 0x26b47c8866a83fb 0x16c1e287ff0caa 0x1b5c0e088970b9a) (w 0xa8e2c88c2b0522 0xa8c3dc817f0f99 0x26b415542a381a2 0xa8c0c88a590ffe))) (q (q (w 0x320c42142a38522 0xa8c15ec15f064e 0xafe0bf88c48547 0x1dec3dd8ef50695) (w 0xb4456d80d11e02 0x211a172c2a30522 0xc0c10442bd857a 0xe443d182ab0c42)) (q (w 0x6440fe85b10b5e 0x29ec0b081c106ce 0x164436b85cd0b96 0x353a0fec0d10522) (w 0x192419b80d5135a 0x30ac1518d330dc6 0x3560fe82910b22 0x6441a087630729)))) (q (q (q (w 0x102c31089ab0b5e 0x1b5c4ea86af0982 0x35406882910b22 0x1ef417281fd0c76) (w 0xd9c1c683c881ab 0x192c3ff889700b6 0xa442c880d5037a 0x35615e81fd01a2)) (q (w 0xc9c4218d411501 0x3fd469b801283fb 0xb3c17786af096e 0xa442e483c900b6) (w 0x164404e8c7f0412 0x18f436b80d503fa 0x1edc5fb87aa8547 0x7040cd81670322))) (q (q (w 0x16c4514836485cb 0xbbc6a282e485df 0x34415185d10382 0x1b5c06a81fd0b22) (w 0xd9c0c882ee8547 0x16442e685cb0382 0x1b5c06a81fd01a2 0xbc62dc87c685cb)) (q (w 0xcda17ac2ef0322 0x1ffc1678a750f46 0xbd40e0889700b6 0x7f406882910b22) (w 0x7f617286d701aa 0xe242d6860b0e91 0x35417281fd0546 0x86c2b240d58b22))))) (q (q (q (q (w 0xbd4209840f18f6 0xe2464585011766 0x16443b1838d0776 0x7f606a84d701a2) (w 0x2b4c10dc19b17ed 0x6443d583670f6e 0xbbc17a81670312 0x7f42c880d501a2)) (q (w 0x27b423e87aa8547 0x1734336839d06da 0x34ac64288270b62 0x57c0b083271086) (w 0x164406882a30016 0x1eca0fec1fd0dae 0x1882151c6d7078e 0x16bc00683030c7a))) (q (q (w 0xd941a083910556 0x182c3dd42e58b22 0x16b40c880190f8e 0x8244f582e50b62) (w 0x172c64281bd0f7a 0x34414886d70ba2 0x662c880d50546 0x6f478c86f10c41)) (q (w 0x27ac25d82090d5e 0x16bc1c882ab001a 0x1ef41b381910b62 0xa8c06882910dae) (w 0x35400c83c10b22 0x57c51c8ce681a3 0x641dd80d10016 0x164406a82a303fa)))) (q (q (q (w 0x34619388428033 0x35600c85d711f1 0x3bd20fec4bb1391 0xa441688d35141a) (w 0x642e385d701a2 0xbbe0bf88ce85cb 0x2b7414743039182 0x2e3c50682fd14da)) (q (w 0x34414886d705a2 0x6617280190bae 0x2e52147c6eb0bed 0xb9677a8a6d031a) (w 0x215a1cac11915ad 0x12fe42a847d82fe 0x70436b83c51999 0x13061b9882c878b))) (q (q (w 0x2a6a2b2c3891bb1 0x1bac7ba45c782a2 0xa542dc45c98d46 0x18d61568191054e) (w 0x384440d8cd5102d 0x210c0b0815f124a 0x52441d80ff064e 0x1b04193884302ca)) (q (w 0x205c16b8ee08cd7 0x1b044928e111036 0x131440b466d81fe 0x19b441d8acf0bbe) (w 0x210c37f866b104e 0x38ca335c0ff064e 0x1b3c31d85d5073a 0x5940b0866d1076))))))) (q (q (q (q (q (q (w 0x19ac41783271086 0xccc482881f063a 0x182c2f185ae8cd7 0xc9c421816502be) (w 0x1d3c68d893882cb 0x36b43ae43278d7a 0xb546ad466d80ca 0x1d2639284b08de3)) (q (w 0x21e23a7c58b1519 0x91c0e1477b81a6 0x129423086d700aa 0x2b3c06847a38b96) (w 0x1ef66a080d08f67 0x5ca3e3c72d1989 0x336c06841738b6e 0x207e02d8b148fff))) (q (q (w 0x23b23d7c5570f5d 0xc1c80148278662 0x436366810c9087 0x253a2bec15f0af9) (w 0x1ba4096484d8a0a 0x12663638498825b 0x2a0a428c4bb12fd 0x140c50348978bc6)) (q (w 0xb9619882e491db 0x452481c7311ee5 0x1a2426c41158d9a 0x1a2635b884489b3) (w 0x29f20ffc6d303fd 0x1a8c14746cd8912 0x21163988b60851f 0x10ea495c415125d)))) (q (q (q (w 0xdcc4a1443b8d92 0x24ce3658dde925f 0x370a4a1c6c91c55 0x1b14489494f8836) (w 0x69636581a49227 0xf32362c6c51fc1 0x7240ed43cd92aa 0x25561ce8c7a83b7)) (q (w 0x258e77a82d51df9 0x25fe13d82d503c5 0x1b6a4d0c3851741 0x19de33b85cd047e) (w 0x26b639486e9205d 0x35c24d8c3371619 0x367444749c7866e 0x26c636989b09393))) (q (q (w 0x27ae30782731959 0x19ca502ca05066d 0xcec6f746739322 0x275411f85cc8677) (w 0x338a4c8c6cf0d46 0x341784a078e5a 0x2eb41c2892a9473 0x19642db88ed007a)) (q (w 0x29e60bf88ba9257 0x358253ec46d1cdd 0x3e36c800f022e 0xb1a540c317027d) (w 0xada541c2d11dea 0x251a16fc2df05ba 0x251e36a85910bb2 0x3392546c7331d45))))) (q (q (q (q (w 0x3b4a54dc6d10ab6 0x1cc45e44938926 0x25b445e4aa382fe 0x22224b6caa31196) (w 0x12242494aab8db2 0x3b454088728927 0x1612540c14d0122 0x2a0476985590e66)) (q (w 0x5fc465814d0926 0x22246708872829b 0x1dd447880cd1576 0x10442aa86e51fe6) (w 0x5360bf88cb029a 0x53445e84ff12d9 0x124c03988ca8927 0x232a0a6c14d117a))) (q (q (w 0x53c56444939546 0x53c2c148738622 0x22b452a8e4492db 0x3b4c2ac841d0afe) (w 0x5343f68aa910e6 0x2222439c7330926 0x22b403680cd028e 0x1fb443984930a06)) (q (w 0x5cc408414d829a 0x1cc42a41739006 0xe041ed487390c2 0x19244ea438187ba) (w 0x2a063518dfe94ab 0x2432212c4250765 0x2e12551c6bd0346 0x1ce414580c91d52)))) (q (q (q (w 0x85c62087570e86 0x16344c08bf50046 0x1d0e25b8ca48193 0x1c0c47e872d18d1) (w 0x2ad6719884909be 0x2b3e4688107073a 0x198a55ac1071569 0x189418f8ad79c96)) (q (w 0x2b8618e872d0e3a 0x23f4313832115ad 0x16f456b4ae195c2 0x2b8415b82b30516) (w 0x163447c862b0a1a 0x352c19488fc95af 0x125c56b85330aae 0x239c08384631da2))) (q (q (w 0x2b5e55a83ab0d92 0x230c48cc5051231 0x1cd46aa4ae182fe 0x322573c17f1186) (w 0xff41b685ed0392 0x484072805f07ee 0x53c40840c98b6e 0x23e431585810192)) (q (w 0x230c282810715ce 0x2a94473858d02fe 0x32656b86c9164a 0x3d241fb85ff1d41) (w 0x14140908b5b00be 0x2b5c55a817f1186 0x41c27084af021a 0x32429986c9164a)))))) (q (q (q (q (q (w 0x116c767458191ce 0x17a41fa83830ce6 0x21842c088f90e6a 0x2b8406485331c36) (w 0x5fc461850515ae 0xfdc02f8cea8193 0x3241c487431da2 0x5fc4618505159e)) (q (w 0x1b2415c40c991a2 0x255c0f145818d06 0x179c53f82d70bdb 0x66c0d188610312) (w 0x1ad459288790b02 0x29fc2f64581908e 0x252a2f6c2d70312 0x2c4447345ff8b7a))) (q (q (w 0x3d24239856f13ea 0x22cc0908b5b0e96 0x137c25384af074a 0x230c29f810d09c2) (w 0x1b04552810702fe 0x1a042c08eaa88e7 0x364a239c473020e 0x1ad44d7456f8a7e)) (q (w 0x19c40658dce8b03 0x260c4ce8f03137a 0x23f4184812100be 0xb544c9835906c2) (w 0x6c410181f904f6 0x32e41380f50662 0x33a402f899d1165 0x52c065462b8242)))) (q (q (q (w 0x18ac07287f11022 0x32e41380f50362 0x2ab436986431611 0xcc432c88fd04c2) (w 0xa4406588788c57 0x28944ce40cb85aa 0x14f448788b30d03 0xb1c47786d911a2)) (q (w 0x3d419880cb1dfa 0xb540d8862b104e 0x31c47f388c28197 0x17b40b388e702fe) (w 0x243c45985e903c6 0x23bc36c88d10a7a 0x211c14882671506 0xb5416280f504f6))) (q (q (w 0x1cd446e865904c2 0x1cd406588dc84cf 0xa4442182668197 0x20440a582e884cf) (w 0x22cc67487f101ca 0x32c13388790d02 0xb1407a827b108e 0x39440840cb85aa)) (q (w 0xd840a88aa084cf 0x1df447c80cb12f2 0x9e40bf8a931186 0x23f434f8efd11de) (w 0xb1c36c88d1155a 0x18ae03f8c6a85d3 0x7aa340cd9d11f9 0x2c1c3a0474b8316))))) (q (q (q (q (w 0x209e1c28aae8e83 0x87c52e8d530501 0xa06199836106ba 0x32c24c1c72b17e5) (w 0x3b3c14b86ed096e 0x1b5c04e8cbd0412 0x26842b28591108e 0x1bb676e88c28acb)) (q (w 0x35632c80d50aca 0x24ac312878d11b9 0x223c63d88fd026a 0x14cc4a2456581aa) (w 0x120c31e87a30336 0x3f9446e463d9dee 0x41c31e8ecf0e86 0x23440bf88c31342))) (q (q (w 0x23f406a888f0aca 0x3b3a06ac59118f6 0x5fc46189a1134e 0x3541dd83b711a2) (w 0x3a6c07d8f2681ab 0x3ef446e84e309ba 0x129c25c87bb0036 0x26ac0b384171622)) (q (w 0x1afc4618fd90712 0xeec1df88d102fe 0x3542c88861073a 0x3f641c48c4a8037) (w 0x35400d86ed0b22 0x363c4138ece81f7 0x27a447e87f1197e 0x66c2c8873b01fe)))) (q (q (q (w 0x15e42d643b7928e 0xedc43043bf870a 0x17146098947009e 0x16440bf88d10daa) (w 0x3ec00c888f0036 0x23f43678c12876f 0x2cb43f88fe500ee 0x141428088dd11a2)) (q (w 0x59c4d58b39077e 0xedc4618fd90712 0x6c07d8019111e 0x21842c880d511f2) (w 0x1d1c6fa8ad48037 0x247a06acb9d0e7e 0xa444cc40fb961e 0xefe194891c876f))) (q (q (w 0x66c0d18e0311dd 0x15e63588bf48acb 0x327a31ec32916b9 0x222c468430f861e) (w 0x72401088c7029e 0x2014076886d0b2a 0x10cc31146ed81ce 0xe9448447438456)) (q (w 0x1a44df83dc8f47 0x18dc3e487cb0ede 0x24765ef8bca904f 0x303a4a2cadd1c3d) (w 0x11942b9499380fe 0x194c4ea87209333 0x268606688788ca7 0x4b24d3c5d703fd))))))))) (q (q (q (q (q (q (q (q (w 0x27544e049ab8e5a 0x3f46fc49bf8412 0x10143cc80690242 0x30c453e8b7301ba) (w 0x29762b688691383 0x3d041fb4aa190de 0x8145ad8f48955f 0x2ad629f89090202)) (q (w 0x21aa567c4d70ef5 0x2b3c43680d714ba 0xdfe398837e94bb 0xa023a5c07f0e95) (w 0xa0639682ff04d2 0xbfe52e89a110dd 0x15ba437caa110d5 0x68c677456f8346))) (q (q (w 0x34a001c003127a 0x21bc49ec87901ae 0x8ae1158acc90df 0x268613d85df1305) (w 0x330a52ecd9d10d9 0x291c0694a35946a 0x13c0e34aa190de 0x17940c281e303d6)) (q (w 0x12ec44e4acd84e6 0x118c24e8d130fba 0x2276368886f0ab6 0x21a444e8a0713c1) (w 0x5fc436855b196e 0x1cd443d893d10d6 0x131c4f0486d90de 0x145c79e489d90de)))) (q (q (q (w 0x21e438786110c4a 0xca407f8b5d0d22 0x21ac44e85330c26 0x219443786c10052) (w 0x219452e886d05fe 0x297228bc86d05fe 0x21bc17f88650aaa 0x1b9478f89ee8c27)) (q (w 0x21e44378735101a 0x1f74036861307be 0x145c231849d1a26 0x15b4436886f10d2) (w 0x876208821c8a2f 0x28443bd80d7069d 0x21e45b68aa1049a 0x1dec43d886f1036))) (q (q (w 0xd3e17f83a681af 0x198c33382130109 0xa4485886a810b 0xe9e43c80d701a6) (w 0xc7473a8c971519 0x35c43b886f1b66 0x15b628b82ff10ca 0x1a5443889ef0b35)) (q (w 0x66c4f182b91e46 0x39d47da85fd0baa 0x2bbc40d8a3f0e66 0x15b458f86d50c4a) (w 0xbfc43286c11e7e 0x21a4014886b10de 0x145c1d387fb0002 0xd3c43c80d301ae))))) (q (q (q (q (w 0x219419480d6869f 0xdd41ec43a785fe 0x5442c2846307ba 0x18b43ee85330a96) (w 0x2d746d98ce90d16 0xd3c1ce873301fe 0x21ac1d38b8510de 0x21dc06b80d30052)) (q (w 0x21e400088690a2e 0x617f88650d82 0x25a014c4591c99 0x92c59d80bd085a) (w 0x25e53683070482 0x35fc21587af0d0d 0x34e68e85050b12 0x250406bc0ed0001))) (q (q (w 0x34e46380d3116e 0x232a125c31f1ca5 0x175c36d42ff9c22 0xd3e367863b0b22) (w 0x94c13f8a1f1c1d 0xe9e536800086eb 0x220c42b834f05fd 0xc2c559802085ff)) (q (w 0x145e188812a869f 0x35e4667456d9a2a 0x1b6e07688b68c27 0x17f440c836d0c26) (w 0x15b4464812b1cea 0x3384441456d90ae 0x17542f7470f819a 0x121c783867b08aa)))) (q (q (q (w 0x278c1bf8687049a 0x184434d86e504d6 0x257c7da8fed040e 0x20bc37e8d8719fa) (w 0x22da1bfc75b0616 0x23243ad88570dda 0xd3c000437f86fe 0x1bb653f8000869f)) (q (w 0x23bdc5571019 0x1fee28b87dd8616 0x20362ab855d0d0d 0x189447e86a10e41) (w 0x13642fa82a917f2 0x243c1d2831d0a66 0x22cc47781a51572 0x41c2f685e70bb6))) (q (q (w 0x696423818905ae 0x66c15c82830551 0x1cc08386bf034a 0x2fba0d2c18905ae) (w 0x29b469744d9908e 0x59c0f0826312ae 0x32446e8473144a 0x211c0e484d7020e)) (q (w 0x1c32239c2d700e6 0x17b41b08153109a 0x2d8c2f4827b0196 0x3bd4541869f05d2) (w 0xb5c42382911086 0x32c3be88f88197 0xa4455688fd1526 0xb5c26b8473111e)))))) (q (q (q (q (q (w 0x223a065c07311de 0x69603981a51a4a 0xb1407a8a93121d 0xa4455688431dea) (w 0x22cc16b884709ae 0xba603988ef0196 0x12bc39f8f8b104d 0x32a422281cb0e06)) (q (w 0x38cc42484df09c6 0x41c5528943034e 0x69447382e9111e 0x23bc06588b3074a) (w 0x3ac2065c0730d7e 0x1cc54841a582a2 0x6ce0d984d88397 0x258a174c07309b1))) (q (q (w 0x34fa239c2911086 0x364c086804916b6 0x41c2db81c909be 0x11642f0805689c7) (w 0x1c8412885c9051e 0x72c36783350c92 0x8bc13184e30a66 0x11cc44782e903f2)) (q (w 0x1cc42384d70366 0x22cc0648eb080af 0x135c4a183a51b26 0x32c039819b11de) (w 0x6c426c41b380ae 0x15c06581b3111e 0x29b45c7405780e6 0x2ae2065c88f108e)))) (q (q (q (w 0x10842028bcb095e 0x153459389810e8e 0x6ce4738b2517ba 0x4840388b111165) (w 0x38c15481670366 0x23f434f80f501b2 0x130c5568a83058a 0x204414882d1108e)) (q (w 0x7520e5c88f16c6 0x13a4639428f823e 0x1dfc26b8a59023a 0x6ec0ea80711166) (w 0x2a7c47781cb0336 0x59c06581f90662 0x223c16882910552 0x139c3dd411d90c2))) (q (q (w 0x312408e81b315b6 0x754038811f1166 0x36407182a902ce 0x66c5b188110986) (w 0x2a7c47781cb0376 0x223c19882d10522 0x32e065886103f2 0x840198a6111b9)) (q (w 0xa445d78adb0552 0x234436c8f1511a2 0x218444782d10196 0x2cec01780968197) (w 0x27a409087f100be 0xcfc5d48309108e 0x218415382a901fe 0x1b045ae402f8196))))) (q (q (q (q (w 0xbc1418cd8812f 0x2372017c0cb0d82 0x1ab426b802102ba 0x14146ac88b2823b) (w 0x18e4269415d899e 0x474468815d099e 0x47635682950f76 0x1eec08e839309a5)) (q (w 0x247208ec6ad052a 0x5762cf859d0842 0x6ce08386c118c1 0x32a00dc5d90035) (w 0x6cc46841cb828e 0x237426982e1094e 0x1c445989b31892 0x47450682a90396))) (q (q (w 0x31208ec8610196 0x359447540c59cbe 0x329c46e80210367 0x72e065886109ae) (w 0x572174c56f11b9 0xa0c34982b9039a 0x19c06c8c730966 0x6c4738b250242)) (q (w 0x2fec45982e911de 0x41c360886111ba 0x293c3968680867f 0x211c03587f102a2) (w 0xcfc017886113b2 0x47400381cb11a2 0x95208ec4c30196 0x2cb43f8433f8e7e)))) (q (q (q (w 0xd645ba8b5111f2 0x27a43f84393908e 0xa4c0b383930296 0x2f9440882a7055a) (w 0x72c4688107023a 0xbe0658861005e 0x52c08ec7a50fe1 0x1ec40128f548727)) (q (w 0x40c4688d651166 0x237414e84c3020e 0x33ac010445993d2 0x1fc422c806b08e7) (w 0x35946cc445991ba 0x41c3d888d1004a 0x12ce47c84c30242 0x23bc0d18d911739))) (q (q (w 0x22cc6b2801b11a2 0x2c84259807100ce 0x237414e88610986 0x11cc43044b38196) (w 0x10041be447391ba 0x1d1c6da859f0f16 0x43426f81cd0d26 0x1b046c98e1b09c2)) (q (w 0x19c0318071020e 0x84239853f039b 0x130c25988e7164a 0x100643080cb11ba) (w 0x2e743d486051781 0x67425784410006 0x4344a584990342 0x364c70d891f09c2))))))) (q (q (q (q (q (q (w 0x8408389d70a7a 0x1b0414e88e7164a 0x23bc2eb84a48007 0xe740cd81a30c4a) (w 0x41c4eb8d931296 0x13c33780bc821b 0x2b4c60985cb00aa 0x1562eb85910daa)) (q (w 0x19c02a839d03e1 0x2e245df41f190c2 0x2de4707816b08e7 0xabc03381f111de) (w 0x234424c80a90d82 0x218432c8261021a 0x383c106847282d7 0x1c424c86c116f2))) (q (q (w 0x11ce36f804283e3 0x11b4232879d0ed6 0xe741c087850f06 0x1c40f888ef00aa) (w 0x23446b288b302d6 0x1b0415784c3021a 0x218432c82610152 0x9840018bbd0b2a)) (q (w 0x196413f835f0e56 0x2f9426184590802 0x32c40888dd0726 0x2d6c28e400390c2) (w 0xc18e86c101fe 0x2184065829d0986 0x8944828a928007 0x352c15b82830556)))) (q (q (q (w 0xc744688107108e 0x329c0a7813f0d82 0x161444d87ba80ab 0x367446840a9824e) (w 0x4360658003194e 0x2445a880b30151 0xd7c4f487f11fae 0x211c08688fd0e5a)) (q (w 0x41c0a7813f0276 0xc02a8ca711a2 0x21840658be51022 0x1560d189328007) (w 0x1ac4598c8f0fe1 0x82054c12100e2 0x982059c4d71aca 0x23446ce853f15aa))) (q (q (w 0x13143a388b30166 0x3fc06c80e31642 0x1a0465388d0821b 0x43608688dd0e5a) (w 0x6c4738b250399 0x14fc5fd81211166 0xba20b5c0ff10c2 0x23447ce88b30192)) (q (w 0x131405988b28193 0x2a605488dc8167 0x2a2059c0ff0166 0x234406488ef02d6) (w 0x130c07f810d0166 0xe00180cb10c2 0xd7a054c4c51165 0x1312059c30704ea))))) (q (q (q (q (w 0x1c406280e3014e 0x23740a8811c818b 0x6940e6410d8042 0x41c090806b0fe2) (w 0x130c0868b2511ce 0x23bc00d80a880d7 0x72c46880c9020e 0x2184065800300d6)) (q (w 0x1ae29588c28037 0x1b541dd85031469 0x436397857e8193 0x8220b5c07314f1) (w 0xc9479c41a585d6 0x736543844a8397 0x8720f8c28d0b49 0x3c3c33a421d8abe))) (q (q (w 0x3fc52f42258cfa 0x40c0b7828e84eb 0x26e452f832101f2 0x23ca07cc1a30d82) (w 0x140c55489231592 0x1cc0bf88c08207 0x3b45b888c082df 0x259a147c16f119e)) (q (w 0x4a6374855f0252 0xa3e458828f11f1 0xba614286c11ba5 0x40a175c16f11f1) (w 0x233c47c830b0e66 0x22c4147800105d6 0xc8617588ce8207 0x256c1f68d6711e5)))) (q (q (q (w 0x233c6ce88fb1daa 0x133c2b484b5096e 0xe4c50588c08727 0x40e4588103029e) (w 0x40c28185050605 0xc2c47c41039162 0xc0c49d88f88607 0x40c46d89d111f6)) (q (w 0x51a081c28f0002 0xa64178430380be 0xe4e07688c08617 0x40c4468be711f1) (w 0x2081c28f0002 0x394000428f85a2 0x17402783f687db 0x46408b82f080bb))) (q (q (w 0x264c315862287ef 0x9ec2f48cad0e96 0x125c39a80cd05aa 0x11662ad89b08803) (w 0x2ddc16287411ac5 0x387a24ccef50db2 0xb9e583831b05ce 0xe1a18dcc4f1eb9)) (q (w 0x1554278800d144a 0x126407a85030ab2 0x33439a800b139a 0x251414882e6870f) (w 0xd4465686790bba 0xb9e24b8735019a 0x12ce2ee83bb0bf1 0x125c4f986570cf5)))))) (q (q (q (q (q (w 0x138e20e865689c3 0x139e1da855908c1 0x298c1f283e90069 0x1d0c11384e7001a) (w 0x138427186790c2a 0x3bd419983310146 0x2a7418d8151068a 0x2c39a86d9000e)) (q (w 0x100424b84b3019a 0x138c33c40358a06 0x3bd4198833d0452 0x3142051c4970e6a) (w 0x138a19ec26b06a2 0x125c33c82e703f2 0xb9e39a83610db2 0x1cd41148387196d))) (q (q (w 0x28c19e82e68453 0xb9e4e686d90e6a 0x299c38e86a71289 0xcf636c83330ab6) (w 0x1b6418d822905cd 0x125c259833d0016 0x8a639a85030802 0x2dd427085e30069)) (q (w 0x8a419683310146 0x10040058735067a 0xd624b85030966 0x2051c7351ad1) (w 0x125c28180a304ce 0xd601a82d1019a 0x28e35f86bd1195 0x1d52114c277154d)))) (q (q (q (w 0x32e201ac0cd006a 0x234a01ac0350a0a 0xd408142e7857e 0x20140bf8802806b) (w 0xd1606687548637 0x5c1b28367155d 0x141424b84150026 0x141424b8aae86a3)) (q (w 0x239c4208000870f 0x1774001886111de 0xdb41c486730bd2 0x161c22d8455070e) (w 0x141424b8735019a 0xb441488c728007 0x4044f487f8870f 0x13416243e58fae))) (q (q (w 0x3bd40f783e9809e 0x3b845068387081e 0x14141688291103a 0x35d40a883e507da) (w 0x3b7c22d8d5483df 0xd4439a81ef04f6 0xe1a283510006 0x89c32b81b712fd)) (q (w 0x3b7c775862303f2 0x1cd4066827b0bd2 0xd1448c800283df 0xd1606688d08007) (w 0xe01a81030006 0x11641ad8b070cad 0x15ec38089eb1dea 0x7bc096847e86a3))))) (q (q (q (q (w 0x140c24b8735182a 0xd4416a87ff13e6 0x1ffc6d18edf13e6 0x1cd406682d504f6) (w 0xd9c1fa412d8db2 0x7be08c8117166e 0x4c00b836507e9 0x27cc0f7898d08fe)) (q (w 0x20a1a8c6d90a06 0x298c1fe84150b8e 0x3ea21c3c0110a06 0xed420a8555098e) (w 0x4b41a8882b070e 0x4b636c84970e6a 0xed407a898d0829 0x20c3ec8a5713d2))) (q (q (w 0x5400888171c42 0x20e1cd85030db2 0xda452b83f309f1 0x11fa1c3c50306ce) (w 0x140c08b8a65131a 0x13ec00943b58db2 0x1b64281811910a2 0x178c2ee838687cb)) (q (w 0xd441da83650bd2 0xd461f286d9092e 0x261420a8555196d 0x17740414387896a) (w 0xe1c09685e30bd2 0x1cd400186d906a2 0xe01a8103092e 0x1ffa041c5dd1915)))) (q (q (q (w 0x19e2096c2d50bd2 0x195c217858906a6 0x345c16481bb00ba 0x1b6420384970e6a) (w 0x2bc4356811912a6 0x1854799405d8a06 0xcb477a833116ea 0x4644a9805d065b)) (q (w 0x17620384970e6a 0x2ec2196c4070659 0x32ac10188970dde 0x345c20580cd038a) (w 0x12f42818ae5065a 0xa6408b8735092e 0x2e6c2db805d0812 0xcb416482d50db2))) (q (q (w 0xa6408b84bd15ca 0x1cd42db805d0812 0x2e6c36c8503092e 0x8a40f7849886a3) (w 0x33416a85e91b46 0x7be28184970e6a 0x177433c833d0cad 0x7e413b8aa70c2a)) (q (w 0x1cd406689cd0932 0x1fb219ec407092e 0x32ac1238c031abe 0xcb468b819b038a) (w 0xa6425e8ae50ea2 0x17442e81710812 0x1cd42f185dd11c2 0x436c8503092e)))))))) (q (q (q (q (q (q (w 0x2e6c0f7833d05a2 0x7be06688ee80bb 0x1ab41b2804f1a2d 0x25244768bb714ca) (w 0x8a477a81ef0776 0x140c24b873500ba 0x45c204405d9736 0xd4402e81190453)) (q (w 0x14144ad405d9736 0x232c0bf88bc865b 0xd4632e8000867b 0x174066832d0ea9) (w 0x22cc08180350006 0x3344594003819a 0x17618e8b9e806b 0x21a9cb630001))) (q (q (w 0x1cc44fc43879786 0x1cc41688b4a87cb 0x30bc01887c287db 0x184c37386e50c16) (w 0xfce6678ccb0622 0x3b407288a51002 0x100639883ed0002 0xbcc269900b025d)) (q (w 0x4be09e86a50a42 0x22ca09ec2d51299 0x2582179c1030802 0x15c01744018656) (w 0x230a017c8d10eaa 0x1bc426c4057942e 0xb4401786d90522 0x10540658056882b)))) (q (q (q (w 0x2ebc5bb4057855e 0xa4416882e515b6 0x60422340cb908e 0x1bc44808baf1ac6) (w 0x2f94065802110c2 0x135c36c8bbd00ae 0xb441578847005e 0x15e37f80010522)) (q (w 0x2372065c17f1171 0x32aa02bc00300ae 0x10561ad8ead18ae 0x8a2065c0cb118d) (w 0x188c05c81bf00fa 0x19ec33c85e30e86 0x197416681530936 0xc24168872b107a))) (q (q (w 0x6ec17e8b75060e 0x5845368249048e 0x2ab447e407d91fa 0x1f614882d100fa) (w 0x33445568eb90829 0x23f436983330e56 0xc081805700fa 0x414882d105e6)) (q (w 0x15e081800107da 0x3bd203ec49b02a5 0x6ee08187310b42 0x2d646df89071811) (w 0x1f4c59380e9130e 0x5c435d85450106 0x205c41b884b1352 0x440b28833025a))))) (q (q (q (q (w 0x6fe18e80150016 0xcc40df8b050375 0x15c17980030206 0x6fe23581028377) (w 0x3872114cc6f118d 0x21045938bdb0842 0x1ad442b88c91b9a 0x5c406d815c85a3)) (q (w 0x5fc0b588730b1a 0x57635a849305a2 0xb3c029849b0149 0x2d1c35582510cf6) (w 0x1b5c04e863f037a 0x2dc445d409d8bba 0x1e1c418837c814b 0x107c5d3876d0ee6))) (q (q (w 0x218c5ac854517c2 0x2fd4074817102ea 0x1ad46f3858d17ba 0x3b45b888bc84a3) (w 0x2162128c251059f 0x292128c251202a 0x17f40ae825101da 0x8bc135809d0dfa)) (q (w 0xc09e8903037e 0x40c398805705e6 0x2c9c5e5409d8376 0x3942ce880b0842) (w 0x224c34a828901da 0x1ad48118171165e 0x29618882f72032 0x48c25283bb0255)))) (q (q (q (w 0x2942ee863f037a 0x2965828311053a 0x4f64648dcd17b5 0xbca0aec16b1191) (w 0x15c081809d014a 0x2942f18844814b 0x54a052c10305e6 0xb5459881b112f2)) (q (w 0x2741888b05014a 0x40c39882f30006 0x2d6406d808a813b 0x20c41d8b271082) (w 0x20dc42589a902e2 0x594419812d102e 0x27400a800b0022 0x15c17980030206))) (q (q (w 0x2762108bca8117 0x1ad40b88bdd1302 0x29606d8171164e 0x3962096c16903a9) (w 0x114424f416b81d2 0x53c14041bb885a 0x9461988a9e837f 0x2140c333061d)) (q (w 0x48c45342898042 0x9945af42f39166 0xbf629a8b1684cb 0xfec2528a8f07f9) (w 0xadc0f882b2861f 0x294c76b8a4e83e3 0xfee55e8ae286fb 0xdce429837310a9)))))) (q (q (q (w 0xff62b9850f0221 0x7c2223cdcb0bf1 0x347bf449981d6 0x13402c830e8937) (w 0x860108856861f 0x231a24fc0131471 0x5c24f44a58042 0x12ce3728a14893f)) (q (w 0x126a26cca5b0fdd 0x1b342c4449b8026 0x128409044e182a2 0x138e606849e8943) (w 0x15fa273c48b093d 0x13a660b871708a2 0x122c27cc5551045 0x248c28185890b06))) (q (q (w 0x1f6c5098f4e89f7 0xc2618480008a3b 0x14862958c750df9 0x6360c683070549) (w 0x39429ac9410001 0x337a2a6c86310c2 0x9fc6834555863a 0x3254430456f8296)) (q (w 0x218c2a687f90af7 0x161e2cc8e7e8a9b 0x22ccc5431cb1 0x23c09f42a7854e) (w 0x171e0bf88728b4b 0x5c990ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,123707339964488),(2,220453289377796),(6,119860593524869),(7,569519521387309359252769267859),(9,119860593524871),(11,119860593524883),(12,127008962437301),(13,138552760770728),(16,8412679167448890220630),(20,126457260597391),(23,138552827904181),(26,123708481396808),(29,1139537711398051893),(30,1085494519158989007),(33,906210496653208166023113195598),(42,495452587550908438),(43,100612830724148),(46,860257356004376673),(52,218257957208073),(53,1135023660840230941),(57,16980287575),(62,8892339564756990173340),(65,1085494517279514710),(66,34156213048129349400985616),(68,8523595831),(69,1144053405854859336),(73,1148557009375387855),(75,4161200178),(76,55617339886213690410459230),(77,38387896309796549073379396),(78,4021768550024430632966),(80,139649050722388),(81,15436791927),(82,3800484188930852692009),(83,218256749289476),(84,138551887208470),(88,69826907979831),(89,9445588749185904279697),(91,572010485164662857),(98,4685909884021946785821),(99,1080995317645107374),(100,71939646596775861007605961),(101,123159665344608),(102,16980385975),(104,1966243),(105,633902378470131515487186321494),(106,2292152471877496093604097770438660),(107,1474645),(111,9408852905719624179910),(112,218258762801158),(120,14647178705423942434820),(121,609134207365628273693405282454),(123,26642407428),(124,572013781216305193),(125,9297978719964680929335),(129,16107044936),(130,56631157776391),(133,14647246270964299276292),(134,9335137992517187469520),(136,3431499767861163425820),(138,391843407506776071),(142,138548129226793),(145,139103724535895),(146,3505268729757827711052),(148,631415616657173125778357067908),(149,117658213859381),(150,238715522014035976),(151,621517536988747739073927684236),(153,1148557009375109293),(154,1071983720276877513),(155,14430150725),(156,596758434119235748101247860910),(158,564565341644111273718572564533),(160,55528558764037),(161,6375858184),(163,450568),(164,9408924972110828986569),(166,1139537164662710374),(170,140204713058509),(171,1148557008569884834),(172,1148557009375518910),(173,139104395829405),(174,139103523487844),(177,1013399536155017348),(178,139103590490275),(181,405366852517535750),(182,9408924967162288111778),(183,139104327958615),(185,702618172557787164),(187,4280131069392286228485),(189,10773132750418941878276),(190,10773348923201055662084),(191,712789),(198,1031425481885761709),(201,810742502202318980),(202,1026915284316102788),(203,1026919682362613892),(204,1026919682631049348),(210,1130507421997170850),(213,9408979020803647135906),(214,10847144907794660253702),(215,88859811120687052333850660),(217,9298190455676076482601),(221,8855513638850856026253),(223,631423777828900806356892926109),(225,819750800968704134),(226,1035923583082487942),(227,1035927981531652230),(229,252558810625198520023753236484),(230,4686004481607575781446),(231,8449626716386238996613),(232,531481387657347079),(237,8855468541822558871569),(239,572024230805119023),(247,126458938187878),(248,35665599322618872151064580),(249,4280131069392286621781),(250,1148550411231887567),(251,274751466194173980),(254,9335160511064878801074),(255,9408924972660920082594),(258,64877494984723),(259,1153060609002528949),(260,102266259734690),(264,1040449725718405270),(266,4280131069390273093677),(269,91814120202276),(270,77380661402831324217827543),(274,5192925804921273141655914646208686),(276,139103255052384),(277,130302598029444),(282,454917444139106381),(288,105016045478050),(293,255034690703827833417900589060),(295,77380144857966262630260912),(296,1040432681274720431),(298,980486898678163469707078221865),(299,4132561606655657517102),(304,17248010352),(306,2068986535140217422234470829850628),(307,16912711733),(308,77378041681403195285545105),(310,74357129229057795260227625),(314,56628540252201),(320,9445881522744840347821),(324,1026874047126208553),(327,12416639028),(333,837769598330101906),(337,8560329705974398378119),(339,103366442500148),(344,1153060605445709988),(345,34088551759894),(349,6715317457704702353462),(350,15504023715),(351,139652204838999),(353,105014636109975),(354,855785096552431766),(358,140200014946454),(359,1035946125284917301),(360,68916667681158778665369653),(367,531458295094239254),(368,14430150852),(370,1031429330310701218),(371,139652339761278),(372,255033179546553311831286497284),(373,16107044951),(375,131955757547605),(376,131951194325124),(377,1040449175090004040),(378,4868352778273971378819967776604294),(380,2751643655),(381,4280131069392286162949),(382,531478088451285014),(383,5172611205249010710550919363870782),(384,77078356178959722744570018),(385,1122359),(386,9445872508947844579485),(388,12684861492),(389,1080964527896445060),(391,574474001738252496559116836999),(397,117661972529180),(400,16107880560),(403,110621361578704934185582662),(406,123709353992393),(411,1148522920622260386),(413,633902075648254690237200310432),(414,126458200227942),(415,21103786568223535939442643953273323524),(416,108312969494662),(417,4685981958111746252841),(418,123709420920918),(419,9408812373322977894601),(421,8523251547150365376647),(422,74357129229051205103542439),(423,633901773896662783740709601321),(424,9408924967160140546100),(425,12282208308),(426,27179327494),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(440,10134036521),(441,7822320299544079278120),(442,72845676635438720129359913),(443,125908511531141),(445,1148550411634589886),(446,77380661123575707163951249),(447,5192923329040899391456190668210262),(448,97926681115942210632744964),(451,633901773896662832674883518516),(454,8560320698774204096645),(457,131955623329845),(458,8523364137141049639047),(459,1026932878649892996),(460,1026937276696404100),(461,1026937276964839556),(467,103915527094324),(470,9408852905719020175543),(472,98531217871284160220946438),(474,68010010372119423368839315),(475,7932928714644005372054),(476,69218862422775455957721223),(478,628950012817080541043446350025),(479,572022030170775574),(482,9408879933364500881543),(484,963883583378350214),(485,1035941177416278150),(486,5172583969359294525661622545039494),(487,4685981960860659916841),(496,954878033323925636),(498,16980517037),(499,968375087236694163),(500,855785096552194183),(501,62128917159965),(502,139104395649205),(504,2393596711172995715972652478333000),(505,9445872508950462136477),(507,1080982120351064196),(509,609136625549358438073316745351),(510,29319882598398821862572060),(512,38386715538020300621299756),(513,1022380894336098340),(514,224306412503116),(516,923326993851793540),(518,9408924972109419585698),(519,932334193106534532),(521,986377388634980484),(522,42540468476310768957669453428463779974),(526,1153045214095073481),(529,53332622827591),(530,3763523147339181645830),(532,4899397639),(536,116561655931021),(538,531454995955236871),(541,56630687965263),(542,531481387455881295),(547,70125999554385140944257157),(548,178676478173188),(549,572024230469492830),(553,7637744766371566289032),(556,633902378027459205012183679138),(558,140754468577453),(559,72240992499850645983035528),(565,139104395575458),(569,906210496505607186337577525326),(574,117659019157544),(575,8043748802220925706402),(585,139103657705574),(588,35666447904377507697467414),(589,981900731069595794),(591,131956026753228),(592,954873081829687318),(593,1080987069898621072),(594,8412724221587978780758),(596,9076811516241478590662),(597,36876591452319024235061298),(600,9445881522749001416866),(601,9335183022465476051148),(607,117661972627496),(608,486444291267928137),(610,4899282966),(611,1085491220154286237),(612,302093037177455999925646581810),(620,8855337954478413062225),(621,70125372288514438923477063),(623,51682885550102),(624,77379554472072916931584084),(625,77077876410483721310404806),(626,108313439240333),(627,8855450585157538005193),(628,5192928283521803777459652908531928),(630,860252403705225238),(631,8560329707622524969126),(634,999917878962077846),(636,68010305569566948811145256),(637,77379554458553868558270504),(649,35667591764660558150385714),(651,1139528366153187381),(652,9445818437715709108369),(653,9076816020391130185906),(654,6198754580443964162088),(655,108313439338637),(656,633901773379825186904514142248),(657,572019281996062790),(662,53331481927709),(663,3542193746400837730332),(666,17114832948),(675,572013783632502857),(676,1134989577925607476),(678,11275321384),(679,1148557009375109289),(682,105011279749173),(690,77078319244939167470526503),(691,752152820656300054),(694,633901773564549397146833174581),(695,8892267504960976068744),(700,59380540940356),(701,140199008116776),(702,1153060604975890597),(704,32989040255012),(707,4169324483266855952406),(711,216060880781411),(713,15436906723),(716,29319956412394513763450884),(720,1153060609002537133),(722,846771848440160401),(724,118761551593619),(725,9371914363979785339006),(732,80273342496881),(733,302093037177455999925646409767),(736,9408979014206107541666),(738,609136625549358428175966994583),(739,11275001896),(740,14362673192),(743,55531042119757),(745,9445881510650212442287),(760,4685927911617079189581),(762,572013783363928119),(763,631419243840446821342454792354),(764,8560262142083443769477),(765,14610393316863263711261),(767,38387195225429858958237718),(769,4990044759106894469259077324824638),(772,4021840609816753848364),(777,1153060607123554461),(782,9482770500148490903709),(783,1080994217999302828),(784,1135039063399170220),(793,631424986791600399434116333730),(794,8449455563656137850993),(798,69826907660338),(806,14647246249521339219972),(807,76775645059170552631640265),(808,1144046262788341934),(809,42374132432687432042625728914939805858),(810,1144046262788145326),(811,1144045712428351662),(815,572024230804594735),(816,2069021197763733339731811557851140),(821,17114325164),(822,161084158320649),(827,40878649520431437027892218338399928488),(831,69823399142073764716929186),(832,139654888874039),(835,981902380337037398),(836,486445391383535689),(837,69825297104947),(839,1044961022799651021),(860,486445391383273513),(866,571983915489803958286568579094),(877,117661971955765),(886,125906632122420),(888,1107986125593895081),(889,26374217734),(901,69826371108926),(903,9335065928869459181621),(904,9482775003198496850098),(905,14362787959),(910,1153061708313116862),(911,1135032463845400645),(923,77077802650515278864507046),(924,213856219611140),(925,8523276326),(926,216055242866692),(927,218254266122244),(930,222652312633348),(931,224851335888900),(932,9408979023552627589282),(934,77077323008161509486805126),(935,9076870067981147463751),(937,9076843046387409870887),(938,16913187028),(940,3252517),(941,1139534412930949280),(943,3350821),(945,8560329705973458854023),(946,16979877973),(947,140754468380836),(948,216057927548972),(950,217707194990636),(951,216060075294796),(952,222105241501740),(953,224854020571180),(954,77078356133924276428005582),(957,9445881522747592106068),(958,55617339782623201728381015),(960,463918595274473513),(962,43985364631593),(964,3318085),(966,69826371133495),(968,98834371735454046510235724),(970,9445872495206566756540),(971,14757823148216879308818),(972,217709342736460),(973,224307217989731),(975,9408947493957323702462),(976,572024230804987983),(977,56631359103049),(978,3691323409),(979,1107989974220185750),(981,756685010740740136),(982,1026900988382969956),(983,1148557008301678808),(985,127558852305022),(987,900800198816596040),(988,954843394345042004),(989,138548264091780),(990,125908377215139),(991,1143994578694602878),(995,140202833731759),(998,963850593599782998),(1000,819735405523927094),(1001,1035908187637710950),(1002,1008886589873487968),(1004,657604719426961424),(1006,16980090932),(1008,8523251547150365327510),(1018,140204713033911),(1019,807172572984494191654445105224),(1021,139102583758934),(1030,9408852910117939150934),(1034,1026930679424852100),(1039,1035947224730230935),(1040,572019281996062758),(1041,981897982156013608),(1042,74357129229057795260227592),(1043,2555860942179922658159066190561298),(1044,70126220870269782511984775),(1046,486444291267928132),(1048,1837521980522930254),(1050,633902378470248625024578281678),(1052,8892393620595224207441),(1054,9408924946269285400736),(1055,9408979020801566482594),(1056,463926291520200745),(1060,495452589698629654),(1064,9076811514592278274183),(1075,9076626847213796294806),(1081,92364815892520),(1082,62129789599789),(1086,4280099526050402705444),(1093,76472970819332340091977885),(1097,454900949786730537),(1098,75868618468384028733915198),(1099,9445818459157327061168),(1100,15052921508301967499268),(1103,9445872513900076630220),(1104,9445872508401713086677),(1105,69824827285557),(1109,140754468692125),(1111,53331213451281),(1119,981901280825409620),(1126,633902377326298265033976938658),(1132,1008926177124515936),(1137,9445579743636588200111),(1141,138551887323177),(1146,3431499768410919239686),(1147,1144034165945630846),(1151,4685981958111276752969),(1153,9335137994714801209506),(1154,140200551743650),(1156,6510272582),(1158,4353895510643671613462),(1159,463922444504735766),(1160,1139534413132218525),(1161,70126220757660545743331415),(1162,572019281995743291),(1163,1153061708313116883),(1165,67624126308374),(1167,423386197889835030),(1168,16846094549),(1169,9445746393866841956512),(1170,531458844581601302),(1171,47832917008437),(1172,140754603188460),(1173,8892371100951109099721),(1174,47834259308599),(1175,454914145604149284),(1176,972894631594893445),(1177,495452587550883862),(1178,38387158331941710465400836),(1179,139652271947863),(1180,531485236082286662),(1181,17114833084),(1183,140754603188412),(1184,17114833077),(1187,1040457422434017446),(1189,572017632124526614),(1191,3431499767861364768796),(1192,1153061709319864508),(1194,1148550411634647111),(1196,954868135906754644),(1197,118761551667401),(1198,463924642386993193),(1199,1153060609002873020),(1200,3320765255823988736044),(1202,103366442524819),(1203,7933005284632488460420),(1204,9076626847213796114495),(1205,140754468946101),(1206,1153045214564909213),(1207,9408695262688423854230),(1208,77075810226508334890238102),(1209,16912711765),(1210,1153060609606459549),(1211,77380587363624858380664977),(1213,1153060609002676412),(1214,1139511873076895901),(1216,522474188402360356),(1217,9408924972660920287408),(1218,9076811512392852299977),(1219,572022030372397118),(1220,1139534415481462938),(1221,572019281996005438),(1222,9076811514592278274198),(1223,8892402627797768077488),(1224,631425288912419899384035377314),(1226,74356280566225577106915463),(1227,572008835561537558),(1228,53332622827593),(1229,954843394345042007),(1230,8892235968219517862024),(1231,8560320698775009566884),(1232,1148550411634475177),(1233,1335381),(1234,9445881522749001547998),(1235,9408924972111030050978),(1237,140202833830071),(1238,1148550411634614491),(1239,522450545815232548),(1240,77380661380303427321823394),(1242,572010484829143110),(1243,9335097462319832735945),(1244,531458844581601318),(1245,16980295843),(1246,8523620432),(1247,631419243840500862888850063522),(1248,6510256201),(1249,9076816018191838306487),(1250,3800484172986658979881),(1251,631423775873361286408464285858),(1252,138550679953495),(1253,572024230804963383),(1254,8892344054611514245277),(1255,62128917282889),(1256,8523620407),(1257,9445818464106941382829),(1258,1148555905367113890),(1259,572010484829044791),(1260,712712),(1261,1237000),(1262,62128917299217),(1263,454914145604223049),(1265,1153024870445277344),(1266,633901471333153050184327233708),(1267,9445818464106941120593),(1268,2751643665),(1270,40136872591401),(1272,8412616117598292582454),(1274,522473088353935396),(1275,846777897297813668),(1276,140754468872365),(1277,860257356004376686),(1278,508960089106333737),(1279,508960089106333764),(1280,4353927053983474966566),(1281,8892375578158698905764),(1282,140200551833772),(1283,1148541614937473181),(1284,109961632456776),(1285,131951865233493),(1286,101167217918125),(1287,900799097895395409),(1290,981902380739707084),(1291,53332622876701),(1292,71939609662750368669941926),(1293,633902378470253114877692625053),(1294,14966071388),(1296,77077913376038260135559344),(1297,9445881522749001547966),(1298,1122326),(1299,9335137992516583399625),(1300,8560320698775009263749),(1301,139653010940109),(1302,4685981958111276490793),(1303,62870636653085369849487502),(1304,454903698095939622),(1305,1157564203730337832),(1307,4868332964281059952614886513688712),(1309,76473782543651417588236445),(1310,118761685950660),(1312,9445818464106941358256),(1313,13825794191),(1314,40135395975206),(1315,1148557009174143191),(1316,69825901289545),(1317,531485236082139206),(1318,77380587588826831726575773),(1320,100066027806774),(1322,9408970012505484394658),(1327,463901001746030614),(1328,123709488275652),(1331,1148555359034204343),(1332,74357239909522245437104278),(1333,109960826789897),(1335,103915527094429),(1336,531485236082286630),(1337,30240126844950),(1338,1144046262788087982),(1339,38387490413869084560539692),(1341,8781695141208258961583),(1342,53332018831433),(1344,9261373541367915528231),(1345,74355690229880072573337762),(1346,1153045214564843665),(1348,9445746394416463552672),(1349,1153060609606516845),(1353,139654889914463),(1354,62127306473489),(1355,508946894631018513),(1356,77380661330742390809755808),(1357,9408852906269715611783),(1359,8523251547150365376687),(1361,463909248217456662),(1363,77380144830927622167199917),(1364,9445872500154771898583),(1365,1112515566226948150),(1366,1148519072331612326),(1368,9076843046387410583663),(1369,9445872513900143747260),(1370,4353895525489427800140),(1371,76171182117838041390915780),(1372,463918595878494230),(1373,1139548159779184797),(1374,9076843046387410083975),(1375,1139534415212961993),(1376,77380661366797577248817318),(1377,1022420481855627428),(1378,314470623664994976676645617668),(1379,8560320691626237665413),(1380,77380587521266241387331744),(1381,77380144857962415681773744),(1382,596756620619618681836570779817),(1384,9408852906269715513494),(1385,8892371100950437871782),(1388,572019281996005467),(1389,1031425481885761669),(1391,60480052568102),(1396,572019282331623472),(1398,64986552030355443052953651),(1400,7969961829224622252167),(1401,7674638256168252833814),(1403,954863185084186677),(1404,9408947495607328972962),(1405,9076798001594171441302),(1406,1144030860094988372),(1407,572019281593229374),(1408,8855337954475728314409),(1410,139100905914530),(1412,9445881518900173586611),(1413,139652204838965),(1414,633902378211998707192077582498),(1415,138550679625751),(1416,125908377288905),(1417,1130533264211607716),(1420,463922444504809545),(1421,77380661380311127124476073),(1422,572019281995980887),(1424,3691323399),(1425,100617462030469),(1426,16913301621),(1427,56627600588807),(1429,5192923331761425261497769799622866),(1430,62125158727697),(1433,9408884439714182652111),(1434,14295908421),(1435,7932987261437885997188),(1438,9408947495606255190178),(1439,508960089106317320),(1441,62128917225549),(1444,139648446742613),(1445,140754468405429),(1446,92369446412328),(1447,74357719596934553157623974),(1449,454910296977907753),(1450,572022029969711126),(1451,9408965508355497582782),(1452,8523620444),(1453,180229),(1454,64875347238962),(1458,13355458647),(1459,1837530776884428881),(1460,572022031244574779),(1461,508967237811183693),(1462,1148557008301646014),(1463,6510215247),(1464,14430150857),(1465,6510305365),(1466,132503634845858),(1467,968378385771700374),(1468,463910897484898340),(1469,62871559003799854209179781),(1470,64874877435942),(1471,572024230805094497),(1472,522470889196527684),(1473,118211795820677),(1474,64875347238931),(1475,69825498669085),(1477,69825498669141),(1478,1148557009710989502),(1480,9445881522747390746814),(1481,29319919532424863888818204),(1482,103366375415972),(1483,62129655373895),(1484,9445872475962495828130),(1486,3099287206958198734852),(1490,118211795894473),(1491,69826907979835),(1493,69826908004411),(1494,1040455223679312073),(1495,1135025315879510148),(1497,1040453574143418569),(1498,999917878961684551),(1500,4132561614353581309996),(1501,5172623584951930333818784113606856),(1502,139654888955999),(1507,1639371844329504817),(1508,1153060606586691772),(1511,515036255277526834930159779856),(1512,1824027674583752780),(1514,4899397673),(1515,9408979020803647135934),(1516,1148556459619770470),(1517,522476937315917860),(1518,59380540940324),(1519,5838807047),(1520,531481387456012367),(1521,1783495277937418316),(1522,12685058076),(1523,16980041909),(1524,9335137992514435580061),(1525,15089968124883896418308),(1526,53332622778385),(1527,99517480640674),(1528,860252403705200678),(1530,522476937315917892),(1533,47833655205929),(1534,1153061709319864501),(1535,139100503318692),(1536,100064014286900),(1538,9445881487010645278889),(1539,141299458900022),(1540,3431499764562493751300),(1541,70126220933327874010955926),(1542,1148538315999994054),(1545,609136625549358428175966994566),(1548,1148550411634647175),(1549,14497259699),(1550,69823657410009289765077124),(1551,923341288442667153),(1552,77380661420849022000152751),(1553,1153061709319905485),(1554,53331616145476),(1555,8412548563055132721192),(1556,4899127303),(1557,9335097462319832539309),(1558,1139520661719793716),(1559,1067478469435760772),(1560,6510207049),(1561,98531217821736868141146180),(1562,12027664488512367419431),(1563,999917878962077875),(1565,7674638256168252850309),(1566,69825297047590),(1567,69826371108911),(1568,722992045518114597826852093956),(1569,1076486768202145926),(1570,117661972742198),(1571,6510313559),(1574,1035950524204638342),(1577,1153060609606951141),(1578,9335137969974581412000),(1579,1148550411634221218),(1580,454910296508121096),(1582,77077913371533560258347208),(1583,1067416890140016708),(1585,1148557009711120574),(1586,62128917299273),(1587,62128917282833),(1588,9445881440274957778999),(1590,69825498619933),(1591,139103254085719),(1595,1139548160047677613),(1596,14698586308),(1597,1148550411634647238),(1598,69826572460105),(1600,6510272592),(1601,1139543212379906212),(1603,9076770979996407218326),(1604,4280153587390423343172),(1606,633902378211985178800606863526),(1608,74357424264358147300638888),(1609,19276098101260002734855728285442482217),(1610,17114833053),(1612,572019281391935567),(1614,292182262348916477983153790980),(1616,1144006670839177256),(1617,1031443076219551945),(1619,15101255893),(1620,56630687899667),(1623,34088551882774),(1625,887312493034512518),(1626,9445881516150320775343),(1627,9445818456959444771017),(1628,118761551634565),(1630,9076883578784056991945),(1631,9408884439714182586569),(1632,9445881521099398504670),(1635,9445881516150522241214),(1636,70126147096801536703266948),(1637,140754468831389),(1639,140754468946077),(1640,140200014946439),(1641,490917101146767368),(1643,56628540219439),(1644,105011279749170),(1646,9076770979996205965462),(1647,64875347238965),(1648,8523276341),(1650,9076798002144061571207),(1652,4899127313),(1654,118211795853513),(1656,1130525566757953671),(1657,8302034751047589240992),(1658,1148557007630540963),(1659,77380587593332631518183569),(1660,125908578640073),(1661,14497259667),(1662,139104999973045),(1663,1153061706366836926),(1664,8781695141207319584934),(1665,1135039063399170237),(1668,9335137994716411764893),(1669,51132458672198),(1670,1049465172316979241),(1671,4990042282019735149658621567631494),(1672,9076622340864584368191),(1674,1139543212245655740),(1676,140204713058533),(1679,69825901027369),(1681,101167352160420),(1683,954843394345041973),(1684,65289853509024612403519621),(1686,1144046262788145329),(1690,8523251547150365376678),(1692,1148557009375502524),(1693,1837528577726980174),(1694,9408924972660920205478),(1695,30829305680793252013326340),(1697,982961570015440598760631369734),(1699,139104396083357),(1700,1013429776953188487),(1701,51682885484599),(1704,131957436235919),(1706,9445818456959444754633),(1707,9445881440274957803575),(1708,5839069225),(1710,21103888037226468518463992566844661832),(1713,74355727132373220223893654),(1714,125908511531209),(1715,9445746397715535356105),(1719,631423777755100336306609701014),(1722,1085491219550249117),(1724,16846069956),(1725,117112082866375),(1726,970580657874800283588296359942),(1727,1153045214162182304),(1728,14026547294),(1729,42540468476322859470383818767812706438),(1730,14966988897),(1732,27447959558),(1733,1035942826683719814),(1734,34088551882790),(1735,1148538315932745878),(1737,51682885427238),(1738,139652338819167),(1739,17047142519),(1741,139652338819164),(1742,8523538487),(1743,9408852905719624155286),(1744,62127776063527),(1746,34156213138218936416452684),(1747,2353039319001465177594693394219044),(1748,1040432131384615062),(1749,572013783363805225),(1750,27179786246),(1751,8523726935),(1752,7919591511),(1753,572017629976780822),(1755,100067638419510),(1757,572019281996062765),(1758,15235457220),(1759,6510329933),(1762,1148555360108077278),(1763,277332120254906584634660798468),(1764,454896551404675113),(1767,1135017066924613713),(1768,8043627195132965789829),(1770,17531416839961858464342022),(1771,508967237542551600),(1777,999917878961954963),(1780,116558702215221),(1781,14228357173),(1782,130303739035805),(1785,1031427681043259561),(1787,77078245444448234050519202),(1789,9076870067985173766183),(1790,8523538514),(1792,1044962114592628775),(1793,1148550411634647206),(1794,454892702644117512),(1795,9076870068535266394247),(1796,30830929165428868883472390),(1798,463904850171043881),(1799,463901001410486280),(1800,56629010030633),(1804,69826572509271),(1809,9445881521099197178046),(1812,609138439011897359808215982246),(1814,1148557008704086178),(1815,819750800968704151),(1816,572008833883758630),(1817,47833453936695),(1819,1315079681447624741),(1823,40135395975204),(1825,1035941177416278183),(1828,162179173105668),(1829,34156176249234388490338350),(1834,4899397649),(1835,14026793057),(1839,53331481927688),(1840,4280099542545560346697),(1843,405370700942639145),(1844,43985364615209),(1845,26391030824967),(1850,139104060448925),(1852,522446697188958253),(1853,554007632735428646),(1854,572019281996005414),(1857,609138438938087863865838977175),(1858,508950742452011053),(1862,141304358772848),(1864,1153060607325020348),(1865,9261310487124506099878),(1866,5756059760214342533148),(1867,88859811120683203371794438),(1868,9408695262138332397718),(1870,1139514621787815964),(1871,1153061709319880887),(1874,140202765713460),(1875,123153758814260),(1881,140204712902839),(1882,9408979013656820613174),(1886,495452588557656105),(1890,1085497268072390852),(1895,138553096519884),(1900,9445881483161414942880),(1901,1476534279),(1903,77380144857960215047700649),(1906,1153061707239112815),(1911,140204712927389),(1914,105015642783906),(1919,123157449801782),(1922,4686022498755535159343),(1923,9335137992517187395744),(1929,628947897750361596845895303334),(1930,1107986675685302422),(1933,9445800442560935207072),(1935,1139548160853319905),(1936,9335137994716478775460),(1937,9445872502350774812829),(1938,7010609525906457469073),(1941,405370700942639110),(1942,508967238280519717),(1943,572022031244574771),(1944,77078356138405333248000157),(1945,5192925804921273132636621099106478),(1947,279805279438555332391464910852),(1959,436889300727111688),(1967,8818399452329718177942),(1969,4706083592785844875715963922743428),(1970,69826572460049),(1971,77078356138431724748464290),(1990,1139511872942481555),(1993,9335183018066892357672),(1997,30829600855720029130375172),(1998,463918595274367017),(2000,9408884439714383716527),(2002,1130507972356915350),(2005,131951865233461),(2006,126454307012693),(2008,1026935627428962436),(2009,124809201172684),(2010,140754468757692),(2014,125909182619849),(2017,140204712976546),(2019,8486403073003550941265),(2020,126454307012661),(2023,1107986675685154966),(2024,33551454954395203388096516),(2026,4353895502397200211990),(2027,846764701413154949),(2028,1040457422299799716),(2030,62127776047141),(2033,100066027552821),(2034,8560329651540653170743),(2037,950363987329343654),(2042,1031444175731146949),(2043,7859195769997474447492),(2044,77380587593332080285900957),(2048,47832447131665),(2050,139650796011693),(2051,9408979023553701060770),(2066,123155772080181),(2072,108306794856489),(2073,4280099542543949438981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755308 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1622156c2ad0001 0x1cd424b85898a06 0x289c43045ed8b92 0x17b40a78b4d10aa) (w 0x181427c8d548c0b 0x17b40a78b4d10aa 0x1cd420e85c90e6a 0x31b43fc441d8b92)) (q (w 0x216a27cc54d0296 0x5de3a385fd02ee 0x17b64398b7110ad 0x1774680460590aa) (w 0x314c0bb8a768c47 0x15c429488310a42 0x424311885d0c62 0x1a3448d819b008a))) (q (q (w 0x261c71886250dba 0x213c194878d0e12 0x11f44308a330116 0x151430286b3174e) (w 0x19641e886bb0dfe 0x5de2a6841d10b2 0x35a20ec4c30bd9 0x107442a886117ce)) (q (w 0x1804796859c81af 0x334670884e8bdb 0x26f42a646058a9a 0x216420e885308ea) (w 0x218407688550c0a 0x30240538c288c0b 0x30ec043462381c6 0x182c2f7462b817a)))) (q (q (q (w 0x218439886790cf6 0x9fc0bb8457089a 0xd5c11586f48c63 0xb1443080bd0172) (w 0x26f442784631f4a 0x14402d800713a2 0x9fc3188e430796 0x5dc42980290a3a)) (q (w 0x188c6a140b9873a 0x15c42fd870908ca 0x14b45c386bb0ae6 0xc741e580370a8a) (w 0x21743fc80b90c62 0x15340bb88530a3a 0x1446c540b9873a 0xa40478a2f016a))) (q (q (w 0xa46c5862a8457 0x14472b80bc86af 0x9fc05c814b06ae 0x5dc42980290a3a) (w 0x732014c54d073a 0x2174014885f0a8a 0xa62a686bb073a 0x2e620e83bb097d)) (q (w 0xa405c89c110a5 0x1dbc3e480428053 0x15fa021c4650ad6 0x2d3205cc8511a92) (w 0x131c5a6435782b6 0x266220ec559090e 0x157c5dd44c78a76 0xa5400044118822))))) (q (q (q (q (w 0x18bc32f8666852b 0x23144a081228a3b 0xe942fa41239b3a 0xc4e18980008ad7) (w 0xa6a0c0c1810001 0xa94000429b853a 0xaa61548000854b 0x2183c3070001)) (q (w 0xb5c00042ab8556 0x61e0c3800085af 0x2169c2d30001 0xa4c00042918522) (w 0x6260c480008527 0xb620c8c1910001 0xa740c942d9853a 0x65e14e81968327))) (q (q (w 0x20ccc29d0331 0xc540004317862e 0x17d64be8000862b 0x22fdc9750001) (w 0xb34000462393ee 0x18ae55d8000859b 0x2318ca0d0001 0x2b0c000463995b6)) (q (w 0x19be59180008cbb 0x2339c7a70001 0x2f9c00046cd96ee 0x1c065ff80008ddf) (w 0x2099c1330001 0x2f940004703972a 0x1d063b380008e1b 0x2158c2b10001)))) (q (q (q (w 0x20f40004743984e 0x1d4641f80008e97 0x23b3ccb30001 0x33f4000476b92d6) (w 0x1e0e14e8cc88eff 0x23c3cd230001 0x3244000478d9a12 0x1e9e5f480008f3b)) (q (w 0x23d4cf150001 0x2a6400047b19dfe 0x1fbe6d480008f87 0x23ffcdf30001) (w 0x1d6c00048039db2 0x20665a580008eb7 0x22a7c54f0001 0x222c000481b92ca))) (q (q (w 0x20de6158000903b 0x241dcf8d0001 0xa7401d438d871a 0x20f65cc80008077) (w 0x22bec57d0001 0x2b1c0004207840e 0x210e5f78000907f 0x2422ca030001)) (q (w 0xb94000484b99a2 0xbd617a800085cb 0x231ac6350001 0x2a0c00040198032) (w 0xede1db8000909b 0x2428c29d1b6d 0x2cc000402f805e 0x105620a80008167)))))) (q (q (q (q (q (w 0x21f6c3ed0001 0xa74179486597fa 0xbce1bf8000853b 0x200dc01b0001) (w 0x84000437d86fa 0xdfe25280008043 0x1be2000c18d0001 0x31120c6cd7f0966)) (q (w 0xb9a252c0cd19c2 0x1ccc2b484a501a6 0x1ccc68a82f281a7 0x175446542f38fba) (w 0x14cc22a845b145a 0x20f424089e30b0a 0x20bc30b8619142a 0x1d6c42b80cd188a))) (q (q (w 0x1a6c3ee8fb50dfa 0x116e399876b0dca 0x1c143128e290b99 0x122c4f185850a66) (w 0x1bf430f883d1512 0x1b7434d87dd1f6a 0xcea252c7330ed6 0xd0c46584a503f2)) (q (w 0xbcc467845b02ba 0x215c37e86e705ce 0x1d6c3ee876b0a6a 0x3114399882f01a6) (w 0x632069c0cd0e26 0x1ccc3ee85071592 0x203438782e6831b 0x34c0c687330b06)))) (q (q (q (w 0x2b22179c0d30a0e 0x34c39982f30a0e 0xc44077831a85e7 0x22dc069818d05e6) (w 0x53c073831a81a7 0x34e3aa88b701a6 0x232a0c6c0ff1105 0x76a179cc5706ea)) (q (w 0x92442141db8cb2 0x229c02f8edf133a 0x20bc674812101ca 0x201407f827b0e6a) (w 0x233c0a8814f0fce 0x2342124c3451106 0x9241b1831b8ff6 0x926467827b0e6a))) (q (q (w 0x220c124855505ad 0xd7a19dc3450e26 0x9ec39a833b0636 0x4aa18dc857119e) (w 0x92416b831b029e 0x15b4468424990ae 0x9240e488cf0e6a 0xcee72a87e68637)) (q (w 0x229a1bac0ff03e1 0x17f4344445b97aa 0xa4c35744a58dee 0x120427344b38dd6) (w 0xbd43548ca28903 0x16a41fa83ff00a2 0xffe3428e7a85eb 0x1c82273c6d115f5))))) (q (q (q (q (w 0x191c2f08a190586 0x1aa435284f5197e 0xb0e1dd86d509e6 0x141e25a8501068d) (w 0x155625a8503099d 0x25722b6cd9d116d 0x22f2323c2b50d2a 0x1c82091c8b70246)) (q (w 0x95a1a4c7170692 0x383435c823305b6 0x219445d89c50412 0x184455988bd0c86) (w 0x1b8c0ac90071446 0x2304395882b1186 0x157c2b088bf082e 0x2304415816d12b2))) (q (q (w 0x1c5a119c8c50da2 0x95e36886e90abe 0xb6e3ee873112bd 0x3a439f8dbf0f31) (w 0x33744c68ff48d0b 0x1ae625a84ff14c2 0x4d237bc0190511 0x3b400c46f98c9e)) (q (w 0x1fee35d8f048e1f 0x191a421c6bb03bd 0xa02323c1a30d96 0x68421a42818e4e) (w 0x21960b48cd2886b 0xe1430685e30b59 0x9ec3958c0490d3 0x1cac135835a90d7)))) (q (q (q (w 0x288c120867484d7 0x8ec11e89b88483 0x52c19d486d8d82 0x234219dc8830256) (w 0xcec1af886f8a2e 0x1c4c441828519b2 0x153e2a788d08677 0x9ec39588a70676)) (q (w 0x604335433b919e 0xb5c1d3884506b6 0x272422c27b0e56 0x3b42ce898101b6) (w 0x2ba438c58d0d62 0x97c3fb843d0886 0x1d143a387790f26 0x1e43f387cd0182))) (q (q (w 0x79402f807f0102 0x21c40b3817502f2 0xcec1e885e9108a 0x24e40cd81a70352) (w 0x1c4c417858d15be 0x189413d81c91106 0x233c31d88cb0c86 0x5e669c88d0815f)) (q (w 0x8220d3c8cf10de 0x69c16b86ed159a 0x18ec32180af1192 0x233a057c8cf105e) (w 0x360433d41a78a9e 0x97a19dc5e904bf 0x1f2a12fc71d0a66 0xf5c1938121014e))))))) (q (q (q (q (q (q (w 0x2f740138be107a6 0x1c4c37f858d0af2 0x361433c85fd1106 0x1c742998573119e) (w 0x9c2f288c8804f 0x229c12f85df1196 0x336438e85330676 0x92446381a7050a)) (q (w 0x1cac0e4827b015e 0x9e4418713119e 0x2be16c886f06b5 0x1cac057853511a1) (w 0x183c1428020815f 0x1c4c057866b19b2 0x8639588830cf2 0x27a43f3815115e5))) (q (q (w 0x1c7440680ff0866 0x1cac441867910ae 0x1672010c021118e 0x3fc0f888c905f6) (w 0x82c30786830d2a 0x8418e866b19b2 0x17f442b88830e26 0x2032010c72b0cf2)) (q (w 0x1c746c288c70922 0x337c17f837e815f 0x3fc4f487e7093a 0x1cac057831d066a) (w 0x2be42b88830e26 0x215c441882f05e5 0x69c0578020834f 0x68c07f89328043)))) (q (q (q (w 0x84312863b1196 0x233c441802710ae 0x20bc58288d08043 0x1662057c179004f) (w 0x11dc5f685750a1e 0x108407487e705a2 0x232442086b5027a 0x1464095413d90ae)) (q (w 0x23242c681d1027a 0x28c3ce8027015e 0xccc395863b1196 0x318c46840a38da6) (w 0x231c36983330146 0x190c74f88d08147 0xd14467872b0146 0x2c2437840a38042))) (q (q (w 0x28c43580270c86 0x1cac01083330da6 0x27444634021919e 0x28e441831b004f) (w 0x1e0c1b484830771 0xe243de84b90936 0x4040c640af8bc6 0x120c2468ece827b)) (q (w 0x2c420bcc38918f2 0x182c2d6818d8d52 0x5e62f1838902f2 0x69e25c84b70935) (w 0x1404124c22911b9 0x1ba443488d884bf 0x16c4ca42d18d46 0x33e4282825e85e7))))) (q (q (q (q (w 0x24d217dc9d104bf 0x41c6c989d70bfe 0x24b217fc0e90a7a 0x364c15c869709b6) (w 0x297c00d433b820e 0x1cc083886111de 0x380c0cd833a8037 0x130c00d8fd90142)) (q (w 0x1b040bc85e30712 0x1a743cf401b85f6 0x234c68c88d08677 0xbec67c85010036) (w 0x2be25b80ae8037 0x178c4cf81891622 0x634434801b039e 0x220c039888e8037))) (q (q (w 0x6e00d8cf90a02 0x23420c6c72b1841 0x115c6fb80a1136a 0xac1fc839d189a) (w 0x182c3078cbd000e 0x1a9425381a7015e 0x267c2d688690d3e 0x1ef42618dbd1622)) (q (w 0x33e428085e30712 0x2be00d825f02f2 0x2bc1e8865900ad 0xcdc38c401b8036) (w 0x5e61fb86cc815f 0x2ad20e7cbdf1b11 0x292c26e425f9b62 0xbee29d86290756)))) (q (q (q (w 0x331a1a2c53d1295 0x329c2e4437f8e52 0xeac63e88588757 0xf4e01f87468773) (w 0x3f5a1ebc0f70241 0x1f6c1fcc3110296 0x12d4269836d115e 0x21841d5885910a6)) (q (w 0x218a219c5c710ae 0xee6429857b0772 0x351c4af8c2f0c25 0xc441dc885f1466) (w 0xfb21dcc8610866 0x31f4427885f01ca 0x214c430854d13a2 0xeac42c83b90ff2))) (q (q (w 0x171c42b84b5174a 0xee6240857e8757 0xeac42a80ed0efd 0xebe3c883ae8867) (w 0x198c5cb847508e2 0x3bc3fc443d8c4e 0x17f437d87dd0622 0x1242198859087a)) (q (w 0x39f422581cd0dba 0x218436183ab10aa 0x10f61d5885502fe 0x3c7c1ab841d1f25) (w 0x21841abc3ab10aa 0xeac21e885f097e 0x28cc2908b58883b 0x215442f88610c16)))))) (q (q (q (q (q (w 0x10f420e88590756 0x185c411441d8a9a 0x1b442ad84b0887b 0xeac40b84bf0e4a) (w 0x1c3c42a444390c2 0x11de42e844b8756 0x123636e843310c1 0x1aec23b80b1109d)) (q (w 0x2c620e844310c6 0x216223bc31d195d 0x215442980b11382 0x1cbc2c240b18756) (w 0x66c61e884e8937 0xeac25f894701ae 0x2c420e885d0a9a 0x304c1c283b48163))) (q (q (w 0x111c1fd83f50f56 0x2eb4281892b0902 0x1b542ec8591102e 0x1ba435740d78776) (w 0x1714160854510c6 0x164429984bb09fa 0xeec4a385d90daa 0x3282160c0d710b2)) (q (w 0x16444db88231666 0xb0406b88590bb2 0x2c206bc8610162 0x15142a642c18a8a) (w 0x218a1fac0b1076b 0x2164427873b0886 0x270c411441d8336 0x205c30c86170412)))) (q (q (q (w 0x29ec43086d50b22 0xf042e683f5083a 0x107636a85910b96 0xf6c23c805f179d) (w 0x8fc123885f07b2 0x381c42981c30cee 0x1c3c2e5839d0b9a 0xdb4218803307c2)) (q (w 0x35c20e85ad0b5e 0x16442e583ab10aa 0xca4427423f8daa 0xeac0768854848f) (w 0x1b94325843c87c3 0x1ccc219883d0dfa 0x164440b88370fba 0xf8411f83f510b2))) (q (q (w 0x10f437e423f90c2 0x21843ee873303fa 0xa0c0cd85d50782 0x36cc15b82b30c4a) (w 0x15141948859195e 0x1aec36a85910162 0x3d4225884f0a9a 0x163c255876e83fb)) (q (w 0xadc02281ad0ec2 0x1ccc28541ad856a 0x169c0c886fd183a 0x14cc40b87dd0556) (w 0x8fc43081fd0162 0x3ca155c3ab01ae 0xaac35386ad0efe 0x1b5405885330756))))) (q (q (q (q (w 0x35e43081fd01ae 0x111441184170359 0x225438387fb0782 0x2164219848d0dca) (w 0xa144dc819b0a8a 0x2c42ca886101ae 0x175c42f86b30b6e 0x1aec1d58855047e)) (q (w 0xca4225884f0a9a 0x35e225884f0a9a 0x3692079c78f1865 0x11d429b854114fa) (w 0x217431383ab10aa 0x1f6c3998a84835b 0x199c0fec46308f2 0x3c2109c6270426))) (q (q (w 0xf7c1ec801d095a 0x34ec1b7846f0996 0x84c3b687730c12 0x2154359853310c2) (w 0x7f443040f18756 0x189c29980f10cc6 0x165405881ad10b2 0x2c42a980d710ba)) (q (w 0xc8c48a885c81e3 0x14746d083fe835b 0x217431386c308ea 0x1b0c246870683fb) (w 0x7f442c885d0c4e 0x35c0d680f10656 0xdbc23683d881e3 0xb041ab8858835b)))) (q (q (q (w 0x3c643080f110be 0x7f62a585530809 0x1b0c32f823107fd 0x8fe3978cb68427) (w 0x123406682470e0d 0x216411f885f0c4e 0x2c429988610a8a 0x214c06b885d0d86)) (q (w 0x2152058c54d01e2 0x11f206bc3ab169a 0x2c61d588550162 0x1b6425e811709f9) (w 0x26e4022892481e3 0x8fe37f854c808b 0x163436186271ab9 0x11a43708400848f))) (q (q (w 0x1aec2b987050e16 0x1adc2f68b431716 0xeac42a80b110b6 0x217c11f88630a8a) (w 0x196c0f942ab82ee 0xaac1da85710ae6 0x217c058885b0d6e 0x7ce1d5885502ee)) (q (w 0x3ac0bc864d109d 0x1f6c18e84f91fae 0xc2434a89dd0e12 0x1a343d0879901da) (w 0x66c5a18b8b0d76 0xa436a86250baa 0x91c42e81f30b16 0x5dc42f823f10c6)))))))) (q (q (q (q (q (q (q (w 0x2c442d84d707a2 0x8fc65083ab10aa 0x1aec0f9868d16fe 0x2182014c23f10c6) (w 0x21640a784fb0e66 0x1dbc07940298052 0xac4399885881e7 0x19a4184847510c2)) (q (w 0x168c0b3820d02ea 0x21541b986b70c02 0x2c442d88530756 0x12402382b882ef) (w 0xa3c6d68c59109e 0x5ec156875d0cda 0x2154058885b0612 0x3b401181670756))) (q (q (w 0x1adc2cd85a30d2a 0x214c1d5885506e6 0x5dc35d80b110b6 0x26c21241778052) (w 0x1adc2cf89810d1a 0x2c442d837309ae 0xeac42a802910a6 0x19b462041f38d76)) (q (w 0x18140f98597003e 0x11d459f83d9007e 0x17f44308e7510b2 0x21541b986b702ee) (w 0x216c01488530756 0x1ce200fc54d0162 0x6b43ab83df007e 0x2ee40bd803f8b9e)))) (q (q (q (w 0x277c10c8023095a 0x2e0441680b7125e 0x38dc2d141778d6e 0x1adc4188bb90ebe) (w 0x317c37d417b8a52 0x8520d6c6dd0d1a 0x26c0bd41f38432 0x7cc17b8b81035a)) (q (w 0x24ba0bbc1770d6e 0x1a3404d417b853e 0xa7c2d1859f1772 0x7cc0bb817b0a52) (w 0x30ca0bbc6b71702 0x166c3c7868d0086 0x1adc5dc876f0d12 0x3843e0417b8a52))) (q (q (w 0xf642cd83a30c0e 0x5ec04d84650d1a 0x2ee20f9c5290d6e 0x7cc41680b70be2) (w 0x1aec26b887d02ea 0x2c442d86b71702 0x31020f9c3ab10aa 0x2ee401184ad007e)) (q (w 0x20b405b89df0b2e 0x26a01fc6b71702 0x2e0401f817b035a 0x10c079403f8d6e) (w 0x1a3429480438136 0x1aec344859b0982 0xfa04dc6b71702 0x1a34021403f842e))))) (q (q (q (q (w 0x167c4c0892f13ea 0x7cc18b809b007e 0x1adc35d8b8102ee 0x2c442d837309ae) (w 0xeac42a8853003e 0xa411f886310c2 0x59c3d38860807f 0xfc42c801f10be)) (q (w 0x1cbc18b86fc8087 0x10c2d185fd10c2 0xeac1b988550d6e 0x7c42f80b110b6) (w 0x3b4014803f10b2 0x215423e83ab10aa 0xee200fc0d70756 0x140c2ad87250f5e))) (q (q (w 0x248c54488f68053 0x2d2201fc5031552 0xfe462803f029e 0x432021c5550e66) (w 0x140c24b80430ab6 0x10c014803e8087 0x2312014c7330aaa 0xfe469817f00e6)) (q (w 0x5fc06940438052 0x14d2058c4c30137 0x37aa05bcc950256 0x2dc0398535192a) (w 0x224014c0290086 0x122c281857f0a66 0x1b1c31e40438e66 0x140c55483bc81af)))) (q (q (q (w 0x10c55f80f38e66 0x34a021c0290dfe 0x10c014810d9b3a 0x14cc09e83be82ef) (w 0xabc03986871ace 0x1b9402180290d8e 0x1f743ca83830ed6 0x5ee0bb85050e66)) (q (w 0xabc32c80730145 0x5ec0bb80430052 0x5dc28287331142 0x4aa014c1771f7a) (w 0x133c25a804380e6 0x28e3998d7f029e 0x28c27f814f0085 0x4f4276897682ef))) (q (q (w 0xc41cb860b01a2 0xc446f6813f09ca 0x5dc02186131996 0xabc05184ff0e26) (w 0x10e39984070052 0x33846f58eef1189 0x338446240438086 0x10e07680428147)) (q (w 0x1ccc2ad89051721 0x5de0ad8dea827b 0x5ee45f877b0145 0x10c399817701da) (w 0x1cc653831a82ef 0x234a0bbc65902ee 0x1cc65380b719c2 0x6b678d86fc816f)))))) (q (q (q (q (q (w 0x5ec22e813d0145 0x344021873301da 0x2c4021c0b702ee 0x31a42b588c48147) (w 0x22dc4528123074a 0x1ccc05b80430146 0x131400f40438052 0x54425040a3914a)) (q (w 0xa402180a30eb6 0xb5c40c40a381fe 0x116a05bc7330086 0x2dc00f80730052) (w 0x28e0518ca70146 0x1f5a091ca6b028d 0x118209ec0ff19d2 0x185c24f41778c4a))) (q (q (w 0x340ca874082f7 0x1b9468a83e50c22 0x1f7439986fd0ed6 0x8360a7881c83e7) (w 0x48a10ac5331395 0x8540d6812382a2 0x127c30b820d1692 0x1bf429a802903e6)) (q (w 0x1dac37286dd0fba 0x7c05187330086 0x29a20d6c6c1016e 0x19ec08d85ef0782) (w 0x2dd43228009000e 0x187c0ca8f07090e 0x57c2ac84070e66 0xa40914007844e)))) (q (q (q (w 0x3eb2004c0b7003e 0x2542e58b79027e 0x16142448451089a 0x1c0c885a70012) (w 0x1d040b3857d044e 0x3ed437e8029055e 0x1b9c352869b0fba 0x28c39980430ed6)) (q (w 0x156420380b7003e 0x53c5044007835a 0x25440e8a08812b 0x12245808668812b) (w 0x242ac858508c6 0x182c30b849f0206 0x1b942fe8007012a 0x2dc00f876b0dfa))) (q (q (w 0x10c3ee80290e66 0x1e05180b10146 0x7a004c7471131 0x741e940298ffe) (w 0x2042021c3df07b2 0x2704459406b80d6 0x28e15d8880812b 0x220a058c3bb01bd)) (q (w 0x24ea05bc007019a 0x7ac00f41238a2e 0x6b63ee82a682bf 0x7a0f5c2e502f1) (w 0xa5415441898312 0x83650784d883e7 0x22e210ac6a7054d 0x200c3e142198a7e))))) (q (q (q (q (w 0x2cac37a423f8e5a 0x79e0f3801e848f 0x317462b844d0cf5 0x175c3958c7b0c76) (w 0x175c52088d8852b 0x1a8c6e2429f807a 0x2364155c5611666 0x2c6c4d085df0856)) (q (w 0x1cac12b883318ae 0x38bc2ea42b18c76 0xcd419986a309fa 0xf041bd8dc5122e) (w 0x1cac367863b0ac2 0x125472a87e8856b 0xccc30a88850cf2 0x1b3c1bd8b3d056f))) (q (q (w 0x236420688a918ae 0x1cac12b82b1056a 0x221215dc8330c76 0xe9a160c01f17aa) (w 0xc6e147835b04a2 0x54a1abc30d2049 0xd7c11681971ba2 0x19e4216849506ae)) (q (w 0x3a0c74c41538c2a 0xc6c0a989bf037a 0x1a8c35286a70dd6 0xa7c36787190582) (w 0x236420688a918ae 0x1cac12b82b1056a 0x54e15d88330c76 0x22a40a982b70cd5)))) (q (q (q (w 0x95c15a88d9081a 0x315c395863b0562 0x2a0415941539066 0x38cc299839d1b8a) (w 0xc74367863b123e 0x22140a988c70226 0x32fc16841138666 0x54c41985d7052a)) (q (w 0x1b3c08987190d46 0x23620cbc72b0c76 0x315c520898319fe 0x44c38c86e91066) (w 0xa7e395863b0d9e 0x364c4428a310635 0x315c22a8ac10336 0x1a9c1bd85331066))) (q (q (w 0x18ec36781130e32 0x177445488d50e56 0x7c0a988c7053e 0x1ba41bd8563032e) (w 0x18ec36781130e32 0xa7c2ef81530e56 0x65e16e8b688227 0x169214fc61111b1)) (q (w 0xfdc3f742b18626 0xa7a15ac01f0cde 0x25445b6855f0512 0x28143918bd71a72) (w 0x4ce26b81330126 0x311214fc72f12f5 0x220215bc88300e6 0x1d943dc42bb9382))))))) (q (q (q (q (q (q (w 0x58e0b183648583 0xa22168c0730f75 0x2f845dc42dd9082 0x2fd410b86bd0b1a) (w 0x20c3e98b811302 0xd941b685b905e2 0x105c3d686b70732 0x1ee40b187d50736)) (q (w 0x9ec17842179336 0x8962f482248627 0xe5c7d884071e65 0x8041788313044a) (w 0xd943e985790bfa 0xbc439887ad06da 0xb7400f8365108e 0x33d43d6836d0fa6))) (q (q (w 0x58c3ea87cd042e 0x7a112c365108e 0xbdc3ee85df1126 0x1cc413f8bc919ee) (w 0xe5c45787d906da 0xbc411280830f6e 0x58c3ea87ad06da 0x85c1688365108e)) (q (w 0x1ee44d183648107 0x89636c8d10842f 0x19e428f845f0cad 0x118c398827f1996) (w 0x21c4578e690fb2 0x182c4dd801f19ea 0xbc442382bd1e42 0x7ec1a0836d06d6)))) (q (q (q (w 0x85c3de87b70402 0x58c3ea808306ca 0xb044dd82e10107 0x20c7fb80878f76) (w 0x7a0b1cd270107 0x125c24041fb8bd2 0x5600a80868403 0x240a043c55b1019)) (q (w 0x1a841a6416582ca 0x5ce0bf8172842f 0x2a2210ec6d10439 0x1b44208427f8a0a) (w 0xb0624a856e857b 0x9aa161c5610585 0xcd40c6426b866a 0x9a60a58268831b))) (q (q (w 0x2132168c6e30601 0x12f400742dd8522 0xc067e78d62801f 0x112189c72908b1) (w 0x1b4c05740458d82 0xc6e365890c815f 0xbea19acaa909c1 0x8dc10942fb8d92)) (q (w 0x73636181cc8427 0x90205cc5030171 0x1cc41a742378e46 0x5860b084148483) (w 0x74212fc6c904bd 0x69410a41d18b1a 0x7a0d2c6a70c62 0x9c400f421584de))))) (q (q (q (q (w 0x9c6139801e84df 0x7a0c1c183003d 0x98c00f41818302 0x9ce13c801e84c7) (w 0x7a13cc27b003d 0x176c00f427b8bca 0xd362f3801e8683 0x7a1a7c5df003d)) (q (w 0xb5400f43578bc2 0xb5e16b801e85ab 0x7a13ec27d003d 0x1ec00f40818102) (w 0x1d603a801e80f7 0x7a03cc079003d 0xb4c00f4187830e 0x6c60d8801e85a7))) (q (q (w 0x7a0dcc1b9003d 0x61400f41b7836e 0x62e0c5801e830b 0x7a03fc07f003d) (w 0x6d400f41dd83ba 0x78e0f1801e836b 0x7a0f0c1e1003d 0x79400f41e983d2)) (q (w 0x70e0e481c2803f 0x6520e2c1c90389 0x7240c941958392 0x7960e485f28327) (w 0xe1a0e4c1c905b1 0x1b8c39184b3031a 0xdac4e887bf0da2 0x28541b4816305e2)))) (q (q (q (w 0x1024041840f0826 0x1f52041c7bb002a 0x20e3dd8083000e 0xbc404183ed0fa1) (w 0x19ca041c1630f76 0x6242d8416385ca 0x16b41138192831b 0x9e40f442d98b62)) (q (w 0xdbe0db85d086cb 0x70a1b9c6d31919 0x1b5c1b74245848a 0x1ecc1b385ca86df) (w 0x1efc1b582f10c76 0x6dc16a82c486cf 0xbc41a7836686d7 0x156c1e684a886cf))) (q (q (w 0x13fc2aa84b50da2 0x1efc3678366870f 0xe6616b802e86cf 0x34fa1cdcbfb1165) (w 0xe8e02483a501d2 0x9f40db834f003d 0x7741f38082803f 0xb541b2402b8056)) (q (w 0x34d40c18ef483bb 0xd3a1b2c2d503ce 0x1a8c2e585d50386 0x13da1d5ccc10c76) (w 0xd6a1dac4fd07c6 0x1c8c50d43b985ae 0x6dc16a8aac877b 0xf3616a82c6877f)))))) (q (q (q (q (q (w 0xb541e4805b0fc1 0x2ea02dc36f1dea 0x1c6a025c0bf0096 0x3bd205dc71d14aa) (w 0x49c04143c9811e 0x49e0de81c10412 0x42c5628c9904a9 0x2d542a88dfd174e)) (q (w 0x4042a886c48217 0x234447f88ee837b 0x70647c88b31526 0x95626b803b0925) (w 0x42c16a81b70379 0x954459888f0382 0x4046d7862701d2 0x196435d86ff1146))) (q (q (w 0x1aac301410b89ae 0x3d416282cb063a 0x6f636b81b70d8a 0x5f20e0c0731149) (w 0x62c0f140238046 0x6d408c82c482fb 0xfec2fc80828597 0x17642c8864f08a2)) (q (w 0xf4e1dd86d5026a 0x2671f81410011 0x5065c185a90fa9 0x164c14c851b08fd) (w 0x19fc1da87d5190e 0x20cc1c58383166e 0xe0e25a8af10db2 0x4a665c81291819)))) (q (q (q (w 0xd7c1218f231499 0x2d5a121c3111446 0x2574312869517e2 0xd7e0d186cb1d7a) (w 0x16441dac18b1451 0xccc0bc43df8682 0xca47978b5c82f3 0x5061c1814087c3)) (q (w 0x664104829706c9 0x7a40f3821504c6 0x5020ccc357036e 0x50625a8af11aca) (w 0x8220f3cc6f11b9 0xcdc14b82c50362 0x6243c3433792e2 0xe0e36989c686cb))) (q (q (w 0xf8e0db834109dd 0x235a082c53d0209 0x54e46d88df02a6 0x24fa11bc2370df9) (w 0x401a1f2c8331c5a 0x2c8439e43ed8da2 0xa3431b87c916b6 0xae41598441047a)) (q (w 0x1af432c8aa300aa 0xb1a146c0ff0346 0xa3c148884b02c2 0x1640e241618666) (w 0x2dd413b83830602 0xccc1ad826b04f2 0xe9c0d882dc858f 0x4400a4301860e))))) (q (q (q (q (w 0xb5416340158016 0x541f6893e87eb 0x139c28584f487f7 0x60433544018796) (w 0x183412785b28813 0xccc16a82ca849f 0x104618e8518881f 0x204472a8cdf0fe2)) (q (w 0x1af44d780e505ee 0x5d417444138d6a 0x337c20980db063e 0x3102174c0ff0d7a) (w 0x20441aa875d166a 0x1fc4174874b0296 0x3fc72a8121003a 0xba62c688c3002a))) (q (q (w 0x3ecc2af8d4b0041 0x330418e8533089e 0x2904351888f0e32 0x18ec4c18e0703fe) (w 0xd5600a8c570d9e 0xc7419980fb111d 0x223c587856681f7 0x158c22a83c51582)) (q (w 0x388c1bd86a30dd2 0x18ec010853f01f6 0x66c518828881f7 0xdd21e2c4d711ce) (w 0x223c10586c12066 0x162c18e83330cd6 0xf1c1e285d51582 0x239c367863b01f6)))) (q (q (q (w 0x17744598c19164a 0x356401040fb86aa 0xdd67fa82e086ab 0xe746c784e70ac2) (w 0x3d43a3878b0702 0xdc09080c301d2 0x30e03888e71186 0x212c1e2c8eb111d)) (q (w 0x22cc1aa88b30186 0x30e46188e70036 0x1d1c00487c5178d 0x2f7421080e901b6) (w 0x135c144884102e2 0x3b3a004c595006e 0x5431d840d04ae 0x135c052828886ab))) (q (q (w 0x141c1aa88ef11ce 0x29646188b30036 0x239a209c3d111d5 0xb841b6838f1082) (w 0x360c2b0855f1d9e 0x23bc05480f5059a 0xf44209888f0666 0x86e0b8821a871f)) (q (w 0x269c47382cd1f4a 0x18ec1998e23002a 0x2b0410d86f6882b 0xdec473841509e2) (w 0x135c00a8333134e 0x104c447421b8c76 0x230c052838f0436 0x75403787f0814b))))))))) (q (q (q (q (q (q (q (q (w 0x22cc33c8167092a 0x3b3c44b860d049e 0x1c6438e86a30ac2 0x1b4400a8af904ae) (w 0x584073870c80df 0x130c3aa86d101da 0x190c0d8837282c3 0xee420482ac849f)) (q (w 0xc4097437385ae 0xfcc409412f985e 0x5ec494438f81ca 0x5ee2e082d10abe) (w 0xa0419b84eb048d 0x5ec25a86e31d66 0x10bc269424785aa 0xcde371889f1252))) (q (q (w 0x20a1f9c1a31401 0x360068013002e 0x2222009c0071d69 0x33443f4017819a) (w 0x3344404413800e 0x16844d84415800e 0x9ec0c485b4883b 0x156c54d8d0e884b)) (q (w 0x1834212442b8da2 0x3b446144259fea 0x28844e98990885b 0x384444744318c76) (w 0x1af466f443391de 0xdf221ec8ef111e 0x544059444182a2 0x110e07f84988167)))) (q (q (q (w 0x186c0c783911625 0x1f1c0d28348831f 0x12a421584570b06 0x156c36884b509fe) (w 0x23bc7ce888e834b 0xd842bb8c1a8693 0xa5c104871b042a 0xb541df85d30d4e)) (q (w 0xd8619986cf01a2 0x260c52084870019 0x18ec4d6834f04f2 0x175402c8d9e8723) (w 0x18ec48b86cf0756 0xeae2ad8cc10d46 0x112e24886150cf1 0xeae1d583c1001a))) (q (q (w 0x2e00580110105 0x20c08c82f31b3d 0x185409c8d0d031e 0x1a94353800b0626) (w 0x156c5338cb5001e 0xdfc00684910da6 0x1fc2005c9ab0666 0x2734133400f9caa)) (q (w 0x3272008c01505aa 0x4e658c84af01d2 0x160a0c7c3e903c1 0x155c00642f38a0a) (w 0x9fe13f82f30aba 0x2e2179ca511101 0x2d205cc6d10ab6 0x199c12980bd0376))))) (q (q (q (q (w 0x8b205ac6251aa2 0x6ee0c2808f04de 0x886110822702bd 0x21fa113c1810c45) (w 0x22da116c8850576 0xeda137c8a71382 0xaee16981b50232 0x89e1698315044d)) (q (w 0x17aa189c20f1d09 0xc560f081e90312 0x1a946788c4309e5 0xdfe368871b0e3a) (w 0x24c15e8c230019 0x144428943e98e46 0x3d45da8f4e889b 0x2fb4674806d0a66))) (q (q (w 0x291c2288584889f 0x11562ad87250eea 0x1166477814d1015 0x2f4048809f093d) (w 0xb4c1b240918096 0x2f639485a0813f 0x3410482ed1311 0x24c14f80bd0c86)) (q (w 0xd7205ecb6d148e 0xc6a169c2150cd6 0x43e1d4810f0352 0xbb607689c11d49) (w 0x1b8c40080ed0bf5 0xbb445980e70e4e 0xc6e29a809485db 0xc040bc81870559)))) (q (q (q (w 0x5e616a80d10da2 0xd9628583e90129 0x33416a81bf12e5 0xfa600a86d110a2) (w 0x4a0dfc2d5037d 0x2db40ab87dd094a 0x5e444788890dc6 0x4e39680150ab6)) (q (w 0x53c18482d306c5 0x4a0abc2d70e5a 0x39c09e401387d2 0x3b416b81570882) (w 0xbb439680150026 0x21fc00388b28027 0x4e1768013006a 0x2f201ac011111d))) (q (q (w 0xdca05ec01507da 0x9e43968157860e 0x54009816d01da 0x2d5a009c2ed0ab6) (w 0x7459f41798c4a 0x2e344614025804a 0x1b441998c650a66 0x4c46088a51172)) (q (w 0xd8e2998b8c85a7 0x1b445ae8c65063a 0xb4c44082851186 0x1af445288b91182) (w 0x230a169c013117a 0x20ac36883f507da 0x158400643e98e56 0x37ac02f837f0582)))))) (q (q (q (q (q (w 0x2d743f28121063a 0x142c15e8e5501fe 0x1cac1f48881050a 0x229445e86bd05a6) (w 0x30dc15242bd8026 0x19ac38a822b0302 0xc240a5835906fa 0x273a169c27305ae)) (q (w 0x113c3f282d300d6 0x142c45c85351182 0x4c452882b057a 0x1cac18083f486b3) (w 0x1ac50e8b3c86fb 0x1f941b982d3060e 0x1cac1be88811caa 0x142c29a835904f2))) (q (q (w 0x20ac36888b9057a 0x230a15ec013114a 0x4c15e82d3882a 0x22dc3d188b88027) (w 0x4c17688a5117a 0x34c0bf82d2857b 0x21d2009c013057a 0x11a45b742bd8c4a)) (q (w 0x342af841c85db 0x1c8c04983bd1e62 0xdce0cd81e086b3 0x6ea1becedb0e7d) (w 0x106c12f41bb8c32 0x22e41decc81188e 0x2f845b98f2a87d3 0xde464443f583a2)))) (q (q (q (w 0xfbc110862086f3 0xd340c685af070a 0x1b8c2fd43ef8312 0x10762af800c8837) (w 0x138a227c2731e49 0x1ab41c28967068e 0xa940c6838d07de 0x344184865d1036)) (q (w 0xd1e0c4834d05ae 0x206139808102bd 0xe1663380e70fad 0xe3635e86c11111) (w 0x20446e806b0709 0xd340c48535068e 0xb5c00983d10206 0xde41fa434781da))) (q (q (w 0xe3447788e70b1a 0x19ac22743798d66 0xde408143858302 0x14d446e801307a2) (w 0xa9a1a3c0ed068e 0xd1c1bcc2910602 0x1b4407682d701a2 0x23bc49c88e681a3)) (q (w 0x874100857e868f 0x344396855b0a06 0x24ec1cc40d18026 0x5fc07388050612) (w 0x346068821d81da 0x37a40688c951185 0x3dc1be43ef81a2 0x25a1bec2ed0f32))))) (q (q (q (q (w 0x230a04bc2850496 0x3441f7824b8a6a 0x97e6df825e81a3 0x230a1f7c3e9116d) (w 0x1e40e343f58fea 0x7ec135815f03c6 0x1cac1fd41c784f2 0xfbc07680d11186)) (q (w 0x3b416980ed117a 0xee420481c684d7 0x15c16b872b04f2 0x1f20e3c3d10cb2) (w 0x190c4f2867b1596 0x1f74395874b074e 0xb5c0e383070612 0x34413581fb04f2))) (q (q (w 0x231a009c0150026 0xc3c1b4407d84de 0x2c45688447097a 0x2c62818bad0776) (w 0x34643f89c11109 0x1b3c3918f67046d 0x124400641c78c76 0x330435184311666)) (q (w 0x8de4d687290ab6 0x2bc04382710895 0x6dc2e686a30e2e 0x1ca41a7863b0d9e) (w 0x9423a8f36810f 0x1146578109015f 0x547e140459b1a 0x9ae39383e48213)))) (q (q (q (w 0x3fac3558281137d 0xb540db83bf0ba6 0x32140c7270666 0x18ec39582570556) (w 0x2c61ab80b08557 0xc3e03c807f06cd 0xc6a1b3c291077d 0x1bfc600431b81da)) (q (w 0xab41c287f086d3 0x3fc06e8b5b06fa 0x14a429a870d1022 0x37616b85250a56) (w 0x1fc418483850101 0x319c29a82d712e6 0x3b41b3836901ba 0xf44081801306ae))) (q (q (w 0x290415540dd8636 0x9e4395863b069e 0x9ae13588dc8557 0x87400982ab01ba) (w 0x156c367874881bb 0x1fc472a88b2843b 0x1104058821d111e 0xb5c1b3872d0136)) (q (w 0x4c00a80ed01ba 0x3984312874e8163 0x72a06ecb6b1a16 0x2df45ad812101b6) (w 0xa143608cdf01fe 0x29cc11c86608397 0x249c08380e901b6 0x230c08480128473))))))) (q (q (q (q (q (q (w 0x28940f040138162 0xce47af8df68163 0x31c10b41e183f2 0x784162896f16ae) (w 0xe741af40c78d4e 0x1b4427b84f50d4a 0x85e7ea80f503c3 0x23ba077c0ef08b1)) (q (w 0xc740bc431b800e 0x5e60d182b300aa 0x2d0c1768b731ccd 0x23721afc0130673) (w 0xd7c75343678672 0x17da1afc0ed0dfe 0xa4c5be819b0562 0x27c21b4c2830d56))) (q (q (w 0xdf643f8a9703b6 0x5e41ce86a501bd 0x78407a855b1546 0x8fc44740df8ab6) (w 0xd7c22a80ed002a 0x2d4c2318a0682f3 0x223c459801911ce 0x19ac05d41e18ab6)) (q (w 0x8740f080128177 0x54076835f02f2 0x2eb4161849e83c3 0x78411fc50319e6) (w 0x25cc1af855b02f2 0x541af8179043a 0xc74772805482f3 0x3fc157843311de)))) (q (q (q (w 0x4c0bc855b0e5a 0x383a0f0c35f08aa 0xb0e47788b300e2 0xe1654a81db0e3d) (w 0xac61c282b10fe1 0x1e1433381e51c01 0x96c23c81db148a 0x7c418e80b284b7)) (q (w 0x3fc4f480eb0fc6 0x1cb405d820b0562 0x5e4360855b0da2 0xd7c0f0821d0026) (w 0x156c11f801501da 0x25ca059c1e106be 0x7840598015043a 0x1c9420d40b386be))) (q (q (w 0x282409e8e948177 0x29ac09080f501ce 0x3b437f814f02a2 0x4f6059801306be) (w 0x71205cc0b90e99 0xa3c55688cd03f2 0x13a417986a719e2 0x156c00986d1002a)) (q (w 0x2e20bcc72d0a06 0x1cb428183bb075a 0x5e406f8fac8173 0x4f4281814f0172) (w 0x3b4009835f0166 0x236c4e081028167 0x2ec47c40b98166 0x2cc07680b91416))))) (q (q (q (q (w 0x2e628180de8167 0x231a05dc3090c69 0x5fc05980df8672 0xbbc059809b0026) (w 0x18c39f40b38166 0x37ac0a58242827b 0x1f940bcc727002a 0xccc05988c113ba)) (q (w 0x1b4429a8eb30a66 0x220405988b91186 0x71605982d30166 0x14d466f831d02f1) (w 0x1b0436887a50fca 0x230c0598013038a 0xfa412a41798166 0x230c0598179116e))) (q (q (w 0x5e6059824b0166 0x11c45b38e0917d5 0xb4c0bc41c588d2 0x58444740b38166) (w 0xa2468c816082f3 0x5fc32c86ff04c2 0x4ca0b0c0130166 0x30040b088dd07da)) (q (w 0x5fc0108013002a 0x3b405986590dfe 0x24c611841c8267 0x1db20b0c72317ae) (w 0xc9418f843501c2 0x38600986c1050a 0x25cc38685190239 0x84076816101ce)))) (q (q (q (w 0x196437f817f04c2 0x4cc009831d0166 0x23740b088c6823b 0x2a0f0c0b302fe) (w 0x223c001827707a2 0x2cc39486590026 0x2c34005c71d0c76 0x1ca436880150ab6)) (q (w 0x1964010831d16da 0x87608e817f0166 0x4c47780b90585 0x2db42ad871d0c76) (w 0x5fc32c821d0042 0xc74059811d0e52 0x1b442ad8b0c8173 0x9840bc411d8e52))) (q (q (w 0x5e605986590dfe 0x3430890070df9 0x5e45eb80930abe 0x196400a86ff04c2) (w 0x35ba0bcc6d10166 0xacc312839d01ea 0x1b440d183f30c8e 0x8745ec871c843b)) (q (w 0xd5404a421d97ae 0x8742b081610866 0x196437f81e104c2 0x1b0400982af0166) (w 0x5e605c817902c3 0x8fe05980150355 0x1ff2121c333111d 0x34199815b142e)))))) (q (q (q (q (q (w 0x24c11f85330abe 0x2212049c0b30486 0x24e0bc80930666 0x8fe7018c190489) (w 0xabc1448d190865 0xa22122c0b30026 0x4c0768245047e 0x8fe157817f0166)) (q (w 0x91604981790172 0x2374125ce0d0ea1 0x5e4049824502a6 0x196400980150dfe) (w 0x196401080b90166 0x582049c17f0166 0x2cc32c8021047e 0x2c08e415382fe))) (q (q (w 0x2cc394801517ae 0x2cc05e82430ab6 0x2cc0bf86590042 0x87208ec0930017) (w 0x5fc32c80210ab6 0x2cc39480130d82 0x19ac105844282c3 0x4740b086c10026)) (q (w 0x2022049c0b90126 0x38205cc8e706b2 0x38635980931cf2 0x363c006889706c9) (w 0x3af402a839d01ea 0x159403786250c82 0x24c1298d1911de 0x9840bf80210026)))) (q (q (q (w 0xc7405986590dfe 0x382037c13302a6 0x1bc1448133050a 0x5fc009813302a6) (w 0x237418e824a80df 0x5403788d703c2 0x1be00981330166 0x388c35181490129)) (q (w 0x54c010831d02b2 0x18ec32c86ff04c2 0x4cc0bf80b300de 0x1be03780b30226) (w 0x1bfc146400b8016 0x4c00580958166 0x18ec4d683aa81c3 0x23ba089c1f90e52))) (q (q (w 0x2f40b6811301c2 0x2c15780210ab6 0x94c0598659002a 0x2e037817f0126) (w 0x2cc00a83591bd5 0xb32037c00b1186 0x1964037805706e2 0x22f41f780130166)) (q (w 0x254009406f8016 0x2c45e806f1102 0x2fb424a87e480df 0x103430a88a50cf2) (w 0x315c2998561001a 0x1cac31d8257002a 0x5245ea88a48127 0x22043958cc10d46))))) (q (q (q (q (w 0x1bfc44082330126 0x1bc45c80130cb2 0x2c1fa800b0166 0x4e059806f0c76) (w 0x41c18e8219123d 0x2c4408013116e 0x364c6fd84de8127 0xdec71185330d46)) (q (w 0x1cac44081070126 0x2cc037863b0d9e 0xfd40058013116e 0x2c059806f0c76) (w 0x4c00582d28027 0x13dc07a84768017 0x2c25a86d106fe 0x25c15e87208027))) (q (q (w 0x3fc66f8587063a 0xf544ed84e680df 0x1ec1784093873a 0x2dc4005407580ea) (w 0x390c02c84fc812b 0x3863938834817b 0x1a9c164881f0999 0x115c4ff8b5706da)) (q (w 0x44e25a86d1073a 0x854131866b0ca5 0x14418a411d802a 0xc52028c3cb1c86) (w 0x14427e80bd009a 0x375c2518176817b 0x13418a825304e6 0xf0c27e805900a6)))) (q (q (q (w 0xb5c00584b50da2 0x5439681a4809b 0x150c6858c0880a7 0xdc63289cf0a1e) (w 0x2374012839d0796 0x143cb85ba80b3 0x319406d88750dba 0x2c261809700de)) (q (w 0x9414284750d6a 0x29cc2c3806f8352 0x16427e80f5124a 0x237444788ef08ea) (w 0xe3400584b509ae 0x28da02cc6d101c2 0x16445941338296 0x16607088f901c2))) (q (q (w 0x223c0a4c7270961 0xa6a0a9c0150da2 0x115c35784fd019e 0x2e344d28593065e) (w 0x1b4437185c10e4e 0x1ba067c015096a 0xe3421e8b7d064a 0x54c46e828511de)) (q (w 0x16406786d109ae 0x16406788f90016 0x16406788b30016 0x25b47f140598016) (w 0x16427f872d0026 0x290c39b40138016 0x17c0a58133016a 0x39409087f11022)))))))) (q (q (q (q (q (q (w 0xccc46e847519d2 0x47420080f51d66 0x4c20782d50da2 0x9cc046845280df) (w 0x4843f8881100be 0xbc407a8ce901ca 0x237408980f109fa 0xccc00584b50da2)) (q (w 0x4c759840f05aa 0x31c164406f80de 0x23e205ac0150da2 0x22cc0098eb300de) (w 0x45c1c380131d66 0xccc16a840f016a 0x3022009c00b0026 0x150c00e8b9d07d6))) (q (q (w 0x304412810f0a1e 0x13f408d8c650aea 0x14405e888f11de 0x130c36880e1023a) (w 0x4c16b800b096a 0x14b4386405188ea 0xb840268c090ece 0x2094287801d00ca)) (q (w 0x14421b8c650aea 0xb5c02984b50da2 0x7623a800b0026 0x13600a86d10291) (w 0x134029801d11b9 0x76005801305ae 0x5416b86d106f1 0x13400e88f880a3)))) (q (q (q (w 0x134459801300a2 0xd1a009c00b16e2 0x62c0af401d871a 0x223a026c07f069a) (w 0x16dc0e580130212 0xa6404140538026 0xfdc27e8e99078e 0x15d2037c1b70da2)) (q (w 0x60c05840b587fa 0x192407a89bf042a 0x1bc39b82c50d56 0x12d419982d5077e) (w 0x2c0298013036e 0x52c1b44053802a 0xe743868811054e 0x30243f88d0b0a5a))) (q (q (w 0x33a45ad850f00ca 0xbb46328575104a 0xb5c25a86d101fe 0x4c360810900a6) (w 0x22cc00a84750016 0x2c00981091766 0x4c084888f11ba 0x329c009810911f2)) (q (w 0x2c0098053056a 0x4a44ad847e8027 0x10f2029c0150a02 0x223c459800f0822) (w 0x2cf439581ab061a 0x99c00a80130da2 0x3e00a80130356 0xe7412b86250039))))) (q (q (q (q (w 0x6c55384f308fe 0x2cf400781fb0a02 0x12d436882790e56 0x5400580130356) (w 0x3c1558012801f 0x14046bd84f2801f 0x2cf200ec4b50da2 0x1b4413c872b02ae)) (q (w 0x3e00a800f0026 0xcec7d283b5175d 0x80c32181b10c66 0x1be00a827b0356) (w 0xe7427e8377175d 0x2c600584b50da2 0x1894388858b0b7d 0x27541048721052e))) (q (q (w 0x1b4450289b100de 0x2c35e8013096a 0x20e41ec406f802a 0x16d42c5836d0b7e) (w 0x9c430781850b5e 0x1af413d80b100de 0x1be00a80130356 0x1bcc04987c9064d)) (q (w 0x16340e88e61016a 0x1bfc072806f0172 0x30c435a86590986 0x5400580130d7a) (w 0x4c0d588ef1166 0x6ac46e800f002a 0x2a037c0150026 0x378c041838b09aa)))) (q (q (q (w 0x1b44037850119ca 0xaac007800b096a 0x4c00783510026 0xd3c11b400f802a) (w 0x7d4215406f802a 0x3c2aa84ff00de 0x3e00584b50026 0x21fc009c47504d9)) (q (w 0x14c133406f911a 0x2dc402c405389e6 0x1b4403740598016 0x424475406f896a) (w 0x3c0058bb300de 0x16602c826b00b2 0x1b4475980131165 0x3c0058059096a))) (q (q (w 0x24c81882e08027 0x12d436888b104da 0x4e009800f0016 0x4c037ceb311b9) (w 0x3a009c059012a 0x5400981ab078a 0x223c10b88ee80b3 0x3c00981ab071a)) (q (w 0x1642808bb3002a 0x2406140598016 0x86c052800991de 0x3c26188b30e56) (w 0x16400981ab0cb2 0x14a02cc0150016 0x12d436880590a02 0x5400580130356)))))) (q (q (q (q (q (w 0x5400981ab11ba 0xa2416888ea8027 0x54009800f09ae 0xa4431c83f680a7) (w 0x223c2a4828f06a2 0x135c14482d100a6 0x54009800f0dfe 0x14c6b2828880a7)) (q (w 0x4c007800b09ae 0x14e5ea88a88027 0x3c0058885003a 0x329c009806f0026) (w 0x3194446400f8016 0x14cc442888f02aa 0x15842af800d0ab6 0x5ec19b4013801e))) (q (q (w 0x5425a81550e4e 0x204402f82c0803b 0x1fc4072812111f2 0x23745f680ff18ca) (w 0x14cc0058013003a 0x15842af800d0ab6 0x1c9c1234013801e 0x340058155002a)) (q (w 0x16600785610abe 0x93c1638a6f04cd 0x319447c82610556 0x16446e824305aa) (w 0x1b4437f8013055e 0x54007855b0a66 0x1cac17488ee8027 0x239c21482d70556)))) (q (q (q (w 0x319447c8425164a 0x130c29a88dd111e 0x156c299800b096a 0x3c2b0855f001a) (w 0x4e00980510026 0x48406d80fd0d09 0x23e464a880e80a3 0x3c2998c6501ca)) (q (w 0x15841ba800a80b3 0x135c144800f0abe 0x2202cc01300b2 0x130c13080a501f6) (w 0x340aa86590ab6 0x2c00785610abe 0x2600980590dfe 0x5c474b8b351081))) (q (q (w 0x1bcc3b0837511aa 0x12d409080ff01fa 0x1c42b0855f0016 0x3c2ad80090026) (w 0x3fc166888480b3 0x4c038812101ea 0x164007855b0012 0x1660db8d3c8013)) (q (w 0x157c006801d1165 0x3c00580090ac2 0x15842af800d19da 0x2312004c00b001e) (w 0x3e63e80091382 0x3e00789c11181 0x3c00ec0ed1149 0x244e08afc801f))))) (q (q (q (q (w 0xb5462a88c280df 0x24e00a8ce11102 0x25639883110a31 0x2fb43f2814b0125) (w 0x244e088c500de 0x3e6f5801d001e 0x7da037c29912d1 0x8943454093832e)) (q (w 0x1a3c00640a58506 0x19f433a86a30c8a 0xecc379878e8163 0x2f61a085ae8173) (w 0xbb4028813d0f31 0x3060a688d680a3 0x2c2061c3190375 0x3bd2058cc530c16))) (q (q (w 0x540a5844f0b4a 0xe841d4816a818f 0x98c16a88e2819f 0x2c637280b081c3) (w 0x2fc0d8867103b9 0x3f5c046807b14de 0xb5413c814b04d2 0xf24025407b802a)) (q (w 0x5413982d50596 0x20c696817c8097 0xa8c1f385cd0782 0x1b642c881b706de) (w 0x540df408d8682 0x3ee00a8208817f 0x11fa084c015074d 0x5477a410f802a)))) (q (q (q (w 0x46e00a89cc8227 0xc1208ec0151e45 0x542354129802a 0x4f600a89108267) (w 0x7fa0a4c01512ed 0x5459b414d802a 0x55600a826882a7 0x19fa0abc01505c9)) (q (w 0x5416e4159802a 0x5ae00a89be82c3 0x58a0b6c01505e9 0x5414a4163802a) (w 0x16e00a805a82ef 0x71a0bcc01503d5 0x540cc417b802a 0x49e00a812682fb))) (w 0xc020c1c0150501 0x18b802a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1031425481684394036),(1,123707339964488),(2,220453289377796),(3,16980385847),(4,2089175),(5,2089172),(6,14631420108),(7,7933054824773782511656),(8,9298244504367149785128),(9,140202161545256),(10,163),(11,1139537164662259766),(12,127008962437172),(13,132506520821961),(14,116561654906933),(15,72846303851792363083071528),(16,140202094755926),(17,1315106069726691365),(18,62128917127173),(19,1008923972798693431),(20,1031427681042202664),(21,64986515060305552884154408),(23,138552827904052),(26,9298244504358492741672),(29,139103723774005),(30,1085494519158989007),(31,139654957023358),(33,1842016232959148050),(34,279805280065893262332160024616),(37,532377087787562472163177979944),(38,8449514110450958114856),(40,2292152473993337638859134640209924),(41,1008916274136670249),(42,495452587550908438),(43,100612830724148),(44,77077913376038258323415080),(45,4706091024657542326584348436168744),(46,860257356004376673),(52,218257957208073),(53,1135023664799686749),(55,9076626847211917041727),(57,16980287575),(58,1080944184649654312),(60,110510113611816),(61,8892154888581207334952),(62,1008923978503880790),(63,110510113595432),(64,8560194574892410216488),(65,9798992004),(66,34156213048129349400985616),(67,631422266339584894192486891560),(68,8523595831),(69,1144053405854859336),(70,628946084029577261977567682600),(72,4868318109604165922084120947654791),(73,38387748699795368953872412),(74,1139543209627852945),(75,3800277006303818514436),(76,55617339886213690410459230),(77,123709421158485),(78,4021768550024430632966),(79,125906362728488),(80,139649050722388),(81,7822239228153448603702),(82,64986515060297305875529779),(83,218256749289476),(84,138551887208470),(87,279805280065893250236458090502),(88,633901773933556346114761162927),(89,17114726612),(90,3579046696654052360220),(91,139103322161238),(92,3763523143490421039110),(93,8449437534411067105332),(94,8707903660214080274472),(95,77078097879504492896165928),(96,1139537160098857056),(97,9335083920729994043432),(98,4685909884021946785821),(99,6936804534662078799912),(100,71939646596775861007605961),(101,123159665344608),(102,16980385975),(103,3800434644936972361781),(104,1008916279908278326),(105,123709421158486),(106,2292152471877496093604097770438660),(107,8523276338),(110,40878446518035762688594151984522174537),(111,8265105177470315438121),(112,1153024870982213672),(119,1035951616199139381),(120,999917328065290387),(121,76776124611458377111404745),(123,26642407428),(124,572013781216305193),(125,12483674284),(129,16107044936),(130,572013784035155975),(132,12685000756),(133,900789752046477365),(134,1013427578130653239),(135,981902929958609095),(136,3431499767861163425820),(137,12819292332),(138,391843407506776071),(141,1085491217603944605),(142,1153060608197116061),(145,1148557007562391605),(146,3505268729757827711052),(147,69822218365786768201179268),(148,1153060609002422429),(149,117658213859381),(150,238715522014035976),(151,621517536988747739074531917981),(153,16980517038),(154,1071983720276877513),(155,14430150725),(156,292184982579584563488473292853),(158,139103321915549),(160,67707815860250107673239648),(161,6375858184),(163,450568),(164,9445872480911237578897),(166,1148550411701772471),(169,968382234062151812),(170,1153022671958810769),(171,125906900672564),(172,8523364153085176357047),(173,139104395829405),(174,139103523487844),(175,8560118009300698333224),(176,1107986125191168052),(177,1108011414696673332),(178,1139543212245459132),(181,77077544414123640489361580),(182,4868352778273602443953339610202164),(183,139104327958615),(185,85768819892252),(187,9408924972111030304968),(188,8855468597905034608692),(189,9408979020804318355639),(190,571997214337983601443470745640),(191,712789),(192,95118829191208),(193,1148557008704036904),(194,125905692565544),(195,90718635196456),(196,125905154768936),(197,1107989424463314984),(198,8560320698773867495464),(199,470472832268447833186288853032),(200,125905155432500),(201,774709854475821097),(202,1026915284114505769),(211,117112150016204),(214,139100570402868),(215,88859811120687052333850660),(216,100617059360808),(217,9298190455676076482601),(218,100616522227752),(219,127005875298344),(220,127004801294376),(222,571983915489628312953298804776),(224,1139520662726672456),(225,819750800901324841),(226,19608405102681809550238081985791705092),(228,101717039816745),(229,56078784438312),(230,572019281996005446),(231,224855966785577),(232,64878099079175),(237,1031386441974095889),(238,8892375579258008961064),(239,572024230805119023),(241,8560118009300832780328),(242,1080992018976014377),(243,15033172055),(244,8560118009300832550952),(247,126458938187878),(248,35665599322618872151064580),(249,101166076813364),(250,1148550411231887567),(251,274751466194173980),(253,132506789158952),(254,224308895670348),(256,123709689569481),(258,64877494984723),(259,1153060609002528820),(262,1080973871396167761),(264,1040449725718405270),(265,69825900978223),(266,11879686184),(268,1008922871139590228),(272,8744801627218558124072),(275,1139511322648936488),(276,139103255052384),(277,569512871704852527901645709457),(278,1008922878186799158),(282,454917444139106381),(284,459414994439020584),(288,76473782548082992357998633),(289,140204645539894),(292,15034138720),(296,1040432681274720431),(298,139095066730549),(301,72544072473421857075568657),(303,56631359160407),(304,17248010352),(305,11879702568),(306,2068986535140217422234470829850628),(307,16912711733),(311,963886881912397910),(313,11879456808),(314,56628540252201),(316,16174686248),(317,132506789388328),(318,132503030603816),(319,9445881507353623863456),(324,1026874047126208553),(327,12416639028),(328,12282388532),(329,12550823988),(334,1040449175089119285),(335,1139543211977056444),(337,8560329705974398378119),(338,846777896962129972),(339,103366442500148),(340,101167016476724),(342,103366442385460),(345,34088551759894),(347,139102583701558),(349,968374534258720808),(351,139652204838999),(359,1035946125284917301),(361,15101231188),(362,12416639016),(363,12415565864),(364,70126147164355527891656745),(365,139104396025908),(367,531458295094239254),(368,14430150852),(371,139652339761278),(373,16107044951),(374,7584096335),(380,2751643655),(381,508963389251969103),(382,531478088451285014),(383,4685909891718528278568),(385,1122359),(387,12684992564),(388,12684861492),(389,1080964527896445060),(391,8523301065852458090536),(393,62127776178221),(395,139100905775156),(397,126458937524279),(400,16107880560),(406,123709353992393),(410,77380587521266242058068052),(412,62128917225513),(414,126458200227942),(415,21103786568223535939442643953273323524),(416,128108608659496),(417,4685981958111746252841),(418,572017632325853206),(420,9298194941125306425385),(421,8523251547150365376647),(422,128108474212392),(423,132506789404712),(425,12282208308),(427,128108608430120),(432,633902377990592743962100293672),(433,1148557009710727263),(435,1135030258983673897),(437,1040435979809374248),(439,8560329705973257527336),(441,6789194542828612812839),(443,125908511531141),(446,60453006104527779773358097),(448,97926681115942210632744964),(449,77075920911479125554020514),(455,633902076238798215619586015285),(456,9445881516150925041704),(457,131955623329845),(458,8523364137141049639047),(459,1026932878649892996),(460,138552826822696),(461,1135017063099064361),(465,215423632351540509353345081362),(471,21103786600415719838211137743304056838),(472,98531217871284160220946438),(475,7932928714642998607924),(476,9445588753034395418664),(478,6913007703),(479,1148544910854864936),(486,9076653868811560468520),(487,4685981960860659916841),(489,628946084029577262529404018834),(491,26642284548),(495,1040457422299242536),(496,69826908110903),(497,1040457421293019176),(499,968375087236694163),(501,62128917159965),(504,2393596711172995715972652478333000),(507,1080982120351064196),(508,139098758193285),(511,67627347927078),(513,1022380894336098340),(514,224306412503116),(521,139103322046536),(522,139103322144852),(529,53332622827591),(532,4899397639),(534,16913170485),(541,56630687965263),(548,178676478173188),(550,4353954072834540789810),(551,7010609525905182302248),(569,906210496505607186337577525326),(585,139103657705574),(589,9335137992517187403936),(610,4899282966),(611,53332153065545),(612,302093037177455999925646581810),(657,572019281996062790),(663,3542193746400837730332),(666,17114832948),(675,572013783632502857),(682,123709488275657),(693,572013783363952695),(694,963886877013344311),(704,32989040255012),(707,4169324483266855952406),(708,9445746393866909065376),(725,9371914363979785339006),(762,1139511873076699188),(772,4021840609816753848364),(777,1153060607123554461),(782,9482770500148490903709),(783,1080994217999302828),(784,1135039063399170220),(789,1139548159778988084),(796,1031425481684066356),(808,1144046262788341934),(810,1144046262788145326),(811,1144045712428351662),(814,1022420481855488052),(816,2069021197763733339731811557851140),(825,1107989974219931700),(832,139654888874039),(834,29319919518907465856073734),(837,69825297104947),(860,9076829532289255514262),(877,117661971955765),(887,16980041780),(889,26374217734),(892,76775645023141755612676297),(896,139100503179316),(897,103366375276596),(901,69826371108926),(905,14362787959),(910,1153061708313116862),(911,1135032463845400645),(925,8523276326),(927,218254266122244),(928,140754468241460),(929,8412548518521824772136),(930,222652312633348),(931,224851335888900),(937,9076843046387409870887),(938,16913187028),(940,3252517),(945,8560329705973458854023),(948,216057927548972),(949,140754468945972),(950,217707194990636),(952,222105241501740),(953,224854020571180),(958,55617339782623201728381015),(960,463918595274473513),(962,43985364631593),(964,3318085),(966,9335137994716411568180),(968,98834371735454046510235724),(971,14757823148216879308818),(973,224307217989731),(977,56631359103049),(979,9335137992513294671924),(980,1107986675685048372),(984,123151745204276),(1006,16980090932),(1034,1026930679424852100),(1037,103366442246196),(1040,572019281996062758),(1043,2555860942179922658159066190561298),(1044,70126220870269782511984775),(1053,1139511871331786804),(1055,8560320691626237272116),(1056,463926291520200745),(1057,69827176570927),(1060,495452589698629654),(1074,490921499461754888),(1075,9076626847213796294806),(1078,61026586763311),(1109,140754468692125),(1111,53331213451281),(1146,3431499768410919239686),(1156,6510272582),(1159,463922444504735766),(1161,70126220757660545743331415),(1165,67624126308374),(1168,16846094549),(1169,9445746393866841956512),(1171,47832917008437),(1176,972894631594893445),(1179,139652271947863),(1187,1040457422434017446),(1191,3431499767861364768796),(1194,1148550411634647111),(1200,3320765255823988736044),(1204,9076626847213796114495),(1209,16912711765),(1218,9076811512392852299977),(1219,572022030372397118),(1221,572019281996005438),(1223,8892402627797768077488),(1227,572008835561537558),(1239,522450545815232548),(1246,8523620432),(1248,6510256201),(1252,138550679953495),(1255,62128917282889),(1256,8523620407),(1259,572010484829044791),(1260,712712),(1261,1237000),(1262,62128917299217),(1263,454914145604223049),(1265,1153024870445277344),(1267,9445818464106941120593),(1268,2751643665),(1270,40136872591401),(1272,8412616117598292582454),(1276,140754468872365),(1277,860257356004376686),(1278,508960089106333737),(1283,1148541614937473181),(1287,900799097895395409),(1301,139653010940109),(1304,454903698095939622),(1309,76473782543651417588236445),(1310,118761685950660),(1316,69825901289545),(1320,100066027806774),(1328,123709488275652),(1336,531485236082286630),(1337,30240126844950),(1338,1144046262788087982),(1348,9445746394416463552672),(1349,1153060609606516845),(1353,139654889914463),(1354,62127306473489),(1359,8523251547150365376687),(1365,1112515566226948150),(1368,9076843046387410583663),(1371,76171182117838041390915780),(1372,463918595878494230),(1374,9076843046387410083975),(1378,314470623664994976676645617668),(1385,8892371100950437871782),(1388,572019281996005467),(1396,572019282331623472),(1398,64986552030355443052953651),(1400,7969961829224622252167),(1403,954863185084186677),(1407,572019281593229374),(1413,139652204838965),(1416,125908377288905),(1422,572019281995980887),(1427,56627600588807),(1430,62125158727697),(1439,508960089106317320),(1447,74357719596934553157623974),(1449,454910296977907753),(1450,572022029969711126),(1452,8523620444),(1453,180229),(1454,64875347238962),(1458,13355458647),(1459,1837530776884428881),(1460,572022031244574779),(1461,508967237811183693),(1464,14430150857),(1469,62871559003799854209179781),(1470,64874877435942),(1474,64875347238931),(1475,69825498669085),(1481,29319919532424863888818204),(1486,3099287206958198734852),(1491,69826907979835),(1493,69826908004411),(1494,1040455223679312073),(1495,1135025315879510148),(1497,1040453574143418569),(1502,139654888955999),(1512,1824027674583752780),(1514,4899397673),(1517,522476937315917860),(1519,5838807047),(1520,531481387456012367),(1521,1783495277937418316),(1526,53332622778385),(1539,141299458900022),(1541,70126220933327874010955926),(1551,923341288442667153),(1554,53331616145476),(1558,1139520661719793716),(1560,6510207049),(1561,98531217821736868141146180),(1562,12027664488512367419431),(1567,69826371108911),(1568,722992045518114597826852093956),(1570,117661972742198),(1577,1153060609606951141),(1586,62128917299273),(1587,62128917282833),(1591,139103254085719),(1595,1139548160047677613),(1598,69826572460105),(1601,1139543212379906212),(1609,19276098101260002734855728285442482217),(1610,17114833053),(1619,15101255893),(1620,56630687899667),(1628,118761551634565),(1637,140754468831389),(1639,140754468946077),(1643,56628540219439),(1648,8523276341),(1652,4899127313),(1661,14497259667),(1665,1135039063399170237),(1669,51132458672198),(1670,1049465172316979241),(1679,69825901027369),(1684,65289853509024612403519621),(1699,139104396083357),(1707,9445881440274957803575),(1708,5839069225),(1714,125908511531209),(1722,1085491219550249117),(1724,16846069956),(1726,970580657874800283588296359942),(1732,27447959558),(1737,51682885427238),(1738,139652338819167),(1739,17047142519),(1741,139652338819164),(1742,8523538487),(1747,2353039319001465177594693394219044),(1749,572013783363805225),(1751,8523726935),(1752,7919591511),(1753,572017629976780822),(1757,572019281996062765),(1759,6510329933),(1763,277332120254906584634660798468),(1764,454896551404675113),(1767,1135017066924613713),(1768,8043627195132965789829),(1770,17531416839961858464342022),(1771,508967237542551600),(1790,8523538514),(1794,454892702644117512),(1795,9076870068535266394247),(1800,56629010030633),(1804,69826572509271),(1823,40135395975204),(1828,162179173105668),(1829,34156176249234388490338350),(1839,53331481927688),(1844,43985364615209),(1845,26391030824967),(1850,139104060448925),(1854,572019281996005414),(1862,141304358772848),(1864,1153060607325020348),(1865,9261310487124506099878),(1870,1139514621787815964),(1890,1085497268072390852),(1901,1476534279),(1922,4686022498755535159343),(1929,628947897750361596845895303334),(1969,4706083592785844875715963922743428),(1970,69826572460049),(1997,30829600855720029130375172),(2000,9408884439714383716527),(2005,131951865233461),(2010,140754468757692),(2014,125909182619849),(2019,8486403073003550941265),(2020,126454307012661),(2024,33551454954395203388096516),(2028,1040457422299799716),(2030,62127776047141),(2034,8560329651540653170743),(2037,950363987329343654),(2042,1031444175731146949),(2044,77380587593332080285900957),(2048,47832447131665),(2050,139650796011693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755308 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0a043c015010d 0x25a43454015802a 0x6e40f441978506 0x67c10981d68333) (w 0x6960768880833f 0x17340fc864b00b5 0xd0436b81b71e26 0x134185405b8b22)) (q (w 0x3c4c1988263153e 0x6dc1ab85910ec6 0xc3c0be404d8dae 0xefc14c81a985aa) (w 0x164405e41ab8dfe 0x6dc1a085cc817b 0x6140b541b98b22 0xc44070812882d7))) (q (q (w 0x61618981f68253 0xf7c0188d791475 0x1cb413f4031827e 0x16bc10a86208377) (w 0x121400641bf82be 0x75e5c98570838f 0x1fe03f80790105 0x170a058c0b118a5)) (q (w 0x338446f41e18476 0x23444908cce83d7 0x205409f41f98256 0x8a425a803109a6) (w 0x7fe01280968063 0x80e4368cd71bad 0x1ad44d78fdd03fd 0x25a0ffc20308ea)))) (q (q (q (w 0x9410181ff0626 0x7ac4e888fb08ea 0x150438240258396 0x1b5c0dc40978c5a) (w 0x202c40487fd0373 0x16c16a808c83d7 0x19603283dc80b7 0x3eac16a8311018d)) (q (w 0x223447c89bd041a 0x1fca046c3d118fa 0x2d420f8a95018e 0x204c1888c31139e) (w 0xf4400784c301ca 0x23f416a88fb08ea 0x23444888fd007e 0x2a543f4403f804a))) (q (q (w 0xc4170814b06da 0x236c1e880ed1172 0x39440383110452 0x22141e8805b11ba) (w 0xfc46b803f004a 0x33c2a580988063 0x198c1ee80f50842 0x11e40368a9519d2)) (q (w 0x1d40f4406d8c4e 0xffc2f580f10336 0x1c1c061822b0a66 0x113c18e81131316) (w 0x39440383110296 0x8a403687e904e6 0x189c2db86bb07a2 0xc446e82d511b6))))) (q (q (q (q (w 0x9401f888511be 0x143c21f8110804b 0x273c72f80ed01ca 0xc64fe807118ca) (w 0x1194239403f804a 0x2f8c2b885730a62 0x362405387b50f9e 0x13142148e5f01da)) (q (w 0x3a406286bb00e2 0x11e02380b880db 0xb841b689ed184a 0x5bc4678393098a) (w 0x1d6012803f11f2 0xcac2de812d0ed9 0x1b7c4c38bab0e0a 0xea4067873f0a72))) (q (q (w 0x36c170836d13da 0x1af403880e91cbe 0x23e40b788cf0726 0x9403a803f11f6) (w 0x39a421c8046807f 0x22e4170836d13da 0x31bc038812101da 0x237401280478452)) (q (w 0x14cc56c4075807e 0x11bc27e8d89080a 0x39a41ce83a90742 0x12d4170836d13da) (w 0x48407680f51172 0x3e444286d900e2 0x9446e80750452 0x9601f88df11b6)))) (q (q (q (w 0x124c367836318c9 0xadc022831d0012 0xe8c032403f8012 0x36c15c8587015e) (w 0x23441428045020e 0x24389803f111e 0x10c3c9403f88ea 0x36c05a841f1866)) (q (w 0x1cc4e780e505da 0x10e05984750986 0x3741ce83e311cd 0x131c07280b51a16) (w 0x6dc23a86b5139e 0x1b4c02188ef11a2 0x2405984c3007e 0x95447c403f804a))) (q (q (w 0x2401f8043919e 0x124c477403f804a 0x20440398804808b 0x24039812280cb) (w 0x10c018803e80eb 0x48a018c0250012 0x2401fc8d10012 0x39468580b48087)) (q (w 0x273c23a83a505f6 0x9405984c30086 0x325446840318062 0x233c03988f88087) (w 0x9400480b30062 0x10a43798d7c8063 0x23635f8285020e 0x2661cf84670f09)))))) (q (q (q (q (q (w 0x9400480310491 0xc636a8aaa804b 0x1ccc06683350fbd 0x2a52053c4ff0986) (w 0x29e53080a706da 0x1052057cca70049 0x2bc216802501da 0x2d605b88d0815f)) (q (w 0x231205cc025015e 0x30e46980ed194e 0x31600380cd1121 0x2d4063cca705a5) (w 0x3763968360819f 0x23f205fc6d3017d 0x2e41e882550216 0x1c2b588fc81e3))) (q (q (w 0x135c49b82e68217 0x2e40788a49025b 0x5be224838081e3 0x1cb46ab80bf111d) (w 0x23406e888e817f 0x135c02280b300e6 0x9407880b91ab2 0x2cc03980be81bb)) (q (w 0x4e42998a06817f 0x2643c2846308de 0x19406e83a5017e 0x1afc26b802501ca) (w 0x9605c80f10166 0x223204cc11f02dd 0xc82059c007019a 0x23e2012c025015e)))) (q (q (q (w 0x4bc66740af8166 0x1cc466586130622 0x18fc09940b99906 0x1cc44de84630cf6) (w 0x22bc3ef827d069e 0x222400782e106da 0x33844428883111e 0x232a05fc02507a2)) (q (w 0x3bc45e40dd994e 0x3c607682d281df 0x33844418ca70349 0x4c46540bf817e) (w 0x84469412f91e2 0x4e60058b0a8043 0x72c44180131121 0x220c00488908027))) (q (q (w 0x4e05f801282df 0x26f47e381551f91 0x23bc1e882d50e62 0x1aac1ca40bf91ae) (w 0x7740f1802b0546 0x6dc1a7827905aa 0x4c01280bf0057 0x234439881f8817f)) (q (w 0x1424463826f004a 0x3c205fc3d1017e 0x2d405f80f1994e 0x28ac60540bf817e) (w 0xf6c2d58397073a 0x1fcc00f805f005a 0x320c269836d115e 0x12d447e88df0142))))) (q (q (q (q (w 0x6dc1a783d10012 0x5ec469401f8986 0x4e41a7801f11a2 0x24465401f825e) (w 0x21c061402d91e2 0x4c05f801f005a 0x33844474013804a 0x23f400488d0803f)) (q (w 0x223c0db8912810f 0x2fe26b804505fe 0x2fc46e80111391 0x135c022834f04aa) (w 0x162008c013004a 0x23f4046888f16ca 0x16626b8045069e 0x16446e8e8d0721))) (q (q (w 0x954022801111fa 0x9432c801309ae 0x4e67088888023 0x182c0728d471015) (w 0x19144f389bc80b3 0x22ac0ad8133001a 0x343470282530e62 0x394405805911c2)) (q (w 0x4403883d1004a 0x235c06e80ee80b3 0xe74569405980b2 0xdb40ea89ed0336) (w 0x182c6418ec502ce 0x1b7402e408d80e2 0x301c74e8ccf06b6 0x381412987fd0cb2)))) (q (q (q (w 0x1aec0388ce1110e 0x940e4804701ca 0x18fc5a740478022 0x4cc7da8ff9001a) (w 0x1cc4455815b0622 0x99202ec6d51012 0x36c518807101d2 0x23402e80bf82e2)) (q (w 0x11c07282af004a 0x1640088025011a 0x31dc1ce8e92808f 0x64c4f6819b0446) (w 0x59c019836d03aa 0x182c64185d71d8a 0x2fa02ec0710b22 0x11c02e88c919c2))) (q (q (w 0x11e02c8011004a 0x11e02380f1016d 0x10e4236811116b1 0x3fd44f68e690a1a) (w 0x175c1bb82d906da 0x23bc012803d0b22 0x237421684c301ca 0xf6008804711a2)) (q (w 0x9432c806d111d 0xabc05f40598022 0x237401e88e700b2 0x1ae201ec0470022) (w 0x10b4468807113b6 0x239a02cc8d10daa 0x7c1578059017e 0x4402388ef007a))))))) (q (q (q (q (q (q (w 0xf6130838e803f 0x9400483d10cb2 0x11e00f8139010e 0x11c02cc12311a5) (w 0x2b1200fc01f010e 0x19640808a9301d2 0x95401284d70dfe 0xe6c4474047803e)) (q (w 0x2554473405d87a2 0x3a426280bf0132 0x44012805d055e 0x23f426b804502fe) (w 0x4600f8255008e 0x7e463800911bd 0x19f422880b10cad 0x11e13d860b0cea))) (q (q (w 0x163434c8aed0255 0x6c440486df0a22 0x1ff4023811105aa 0x1af42db86b501ca) (w 0x36fc6188ce10dfe 0x130c39882790a8a 0x940088b590266 0x1c2418e8094808f)) (q (w 0x333c07086dd0fbe 0x1af409980470622 0x442a28bed19c2 0x9ba023c0250e62) (w 0x1bc041400f801e 0x253c5d7804b130e 0x99c098807b0296 0x223c6e786d905aa)))) (q (q (q (w 0x1af4012804711a2 0x26f42318b591862 0x44670800f0986 0x4a4403400f87a2) (w 0x2374398888501ca 0x3e0128ce1001e 0x3e00780ed019d 0x984004838f0271)) (q (w 0xf4400780870042 0xe02007c0250cb2 0x1d1403483a903a2 0x1af43b8876d0f12) (w 0xb4c0398034808f 0xadc447403583ce 0x79c6ab810a8097 0x5fc32c8261006a))) (q (q (w 0x209a01aca490f46 0x1a4c257844503c2 0x1af44878ab91092 0x3a02ecca9074a) (w 0x3e0088025006a 0x2e9c5b487970991 0x1ad41d480050646 0x1637082870d7a)) (q (w 0x3f45d38d8903f9 0x143c289ed0832 0x3b435e8121008e 0x1c40cf80db01d2) (w 0x1c1c0a18704800b 0x1e2c34883810b7a 0x2f6c1078d890542 0x219471f8b2703aa))))) (q (q (q (q (w 0x1af435a800502d2 0x1603880e901da 0x24462803d010d 0xf4407686590042) (w 0x3c0088025000a 0x151c0e78404800b 0x1e1421d87810832 0x40402e4035874a)) (q (w 0x3c0028659006a 0x219a002c0250022 0x3e36c81170532 0x221a008c0230b01) (w 0x21fc4448883026a 0x1fb409a87ea8047 0x552012c7e30fce 0x8c16a844f0c3a))) (q (q (w 0x15a437f8b8703d6 0x11342b84035863a 0x261c0128035050a 0x19a43328b670c4a) (w 0x18245e889dd04ba 0x1dc435d86590d6a 0x1da43bb87730f36 0x9423889bc804b)) (q (w 0x7da012c6bb1756 0x1db43ac801101ca 0x235406688e68023 0x6e406088ee806b) (w 0xf601181eb006a 0x97405580e907ad 0x1db430486630cca 0x248a023c7690eee)))) (q (q (q (w 0x1ff40798733029e 0x21fc44788851106 0x23bc060880a80bb 0x1a4026805a80d3) (w 0x105c02e82d5006a 0x196401e8625008e 0x4601280110dfe 0x6e447780cd11ad)) (q (w 0x42011c023006a 0xc8c5b4401181ca 0x33840118625007b 0x4635d80250022) (w 0x963178545187d 0xf8c01a40478022 0x29d420380e500ba 0x338401186510caa))) (q (q (w 0x1964008822f008e 0x2d9c33440118dfe 0x10405640239c96 0x319c0308edb084e) (w 0x25845b3802304ba 0x8e3b487770ee6 0x48428a80390289 0x8c29b8b5901fa)) (q (w 0x2eac011c7710e8a 0x1aec31680e901b6 0x199201cc0050022 0x1a64633825d0b2e) (w 0x2f4409281110ef2 0x1b8415087050a6e 0x2dac35a8023050e 0x24c06d80e901da)))))) (q (q (q (q (q (w 0x212011c6bb01ca 0x2bfc04b89dd05c6 0xe4011854108d2 0x4600280110d76) (w 0x231a011c0cf1151 0xb4c45c4039816a 0x3b40118b710083 0x4600280110072)) (q (w 0x8c0208bb300d1 0x1c2c29980ed01ca 0x18bc012832b0072 0x23a2008c0050022) (w 0x6dc46988b5128e 0x72c0b740238306 0x21c0168023004b 0x22d41f381a88047))) (q (q (w 0xb540c181b711a6 0x22d45b888c4808f 0x31446f405b91a6 0x18604380390012) (w 0x8c2ca80470049 0x140088087005a 0x23bc04580128023 0x2002009c6ff000a)) (q (w 0xac43f40238172 0x220a034c211008f 0xcc0a9406d8116 0x2dc4170887f0046) (w 0x3384036806901ca 0x4c37f80050206 0xac57b40238022 0x140818023116e)))) (q (q (q (w 0x223a011c0110026 0x2ecc01585330112 0x8c45988d11186 0x4400980050206) (w 0x22c444401381da 0xac012402391de 0x40c009802d0042 0x23ea008c011000a)) (q (w 0x2c2a009c8cf0012 0x1554460402596e2 0x1c00b402b9162 0xce1f18880802f) (w 0x22ea034c08b1101 0x2a4c0de40338066 0x1afc6ce804b05aa 0x1be26b80450dfe))) (q (q (w 0x3f6203dc2390021 0x3fac2c88fa102d6 0x90c0db82d50356 0xd5c3aa807b0096) (w 0x11414e806f11fa 0x4412a800509ae 0x1ee16788ac8023 0x140048ce11169)) (q (w 0x283c1fc8800810b 0xdac1fb89bd01ca 0x334089808b1152 0x2445a887f008e) (w 0x4403d80850416 0x338402d4047800a 0x2426b800501da 0x23608983cc810b))))) (q (q (q (q (w 0x1ccc0a782010b11 0x24e44287fd175a 0x18040ba840306dd 0x3b403480331102) (w 0xeec1ab80090d6a 0x440238b7100f6 0x21a019c085000a 0x232023c4d719c2)) (q (w 0x223c0db836f0d56 0x22cc1ab83bb008e 0x1403d86d50066 0x234a019c0110416) (w 0xec0958ce10086 0x5f2021c033008a 0x1964026829900fe 0x6dc03682d5011a))) (q (q (w 0x1437f88830dae 0x234a026c03b0416 0x10c441804d0306 0x1414e80110076) (w 0x29ca021c033008a 0x41c07480db0cc2 0x3ea026c8d103da 0xb540d580151f42)) (q (w 0x13402581b706ae 0x10c468806f11fa 0x82c0198045053a 0x22a2008c0050022) (w 0x22d400ac00713a2 0x92019c0050012 0x960198ce10012 0xce0028b711159)))) (q (q (q (w 0x235c01983391179 0x240088023002e 0x113200bc005004a 0x1dcc05285950f36) (w 0x210c0478127072e 0x4fc09d8c1f07ee 0x75c0a583f90dbe 0x26f42a282ed141e)) (q (w 0xc441708bab16b2 0x1aec26180e51002 0x33445480170d6a 0x9443f808b0cb2) (w 0x1400e80050012 0x7624781c6802f 0x1db43a280f705f1 0x8e36f88430ee2))) (q (q (w 0x2d644de82ed129e 0x3b407480db1756 0x1aec00480050116 0x102019c0e5034a) (w 0x2dc4019804381da 0x5e0128011002e 0x12d4280815909a1 0xb445a816f1616)) (q (w 0x1400b84d70012 0x19c7244017804a 0x9640ec81af1cd6 0x22c016c16903da) (w 0x36c004800510fe 0x13604588868067 0xb4037c0ed00d1 0xcc06d800916e2)))))))) (q (q (q (q (q (q (q (w 0x5c0128011000a 0x19c0318f9a802f 0x9640ec81d301b6 0x34a2012c16903da) (w 0x27a44de87f108c6 0x140407a8baf11ba 0x21c1dd82110aaa 0x10b4023888f09ae)) (q (w 0x1400b88b311de 0x8c08840178022 0x2d645d582ed1b7e 0x3a407280db1b2a) (w 0x1b401280390d76 0x11401d80050dfe 0xce40088ce1002e 0x14008803900da))) (q (q (w 0x11401d8ce10dfe 0xec02c4023802e 0x8e00b80450046 0x275c0748fd10689) (w 0x8141428115020e 0x2e4a012c6bf0a7a 0x5fc6cd8db105da 0x1ed4298402d91a2)) (q (w 0x36245aa85711b7e 0x5c40ea8063023e 0x6c48988e70336 0x39401688f90bba) (w 0x4429e80250096 0x1d540028045053a 0x5c46886bf02fe 0x369a012c0230dfe)))) (q (q (q (w 0x265c11e862d0d26 0x36bc6fe8ba702e2 0x2a4c4738db10202 0x338402580031f7a) (w 0x4435a802503ce 0x1d540028045053a 0x5c01188d10d7e 0x3f6447340258dfe)) (q (w 0x1ad44d78dc902ce 0x1afc0e28184805b 0xcc130835c8067 0x52c01682f705be) (w 0xc743f8819d00ca 0x3a453982fd01ca 0x41c49390010392 0x441578285022a))) (q (q (w 0x1d540028045053a 0x9400b88d10d7e 0x36fc028402d8046 0x3a406d8db10a7e) (w 0x8c46886bf0022 0x17740a64011802e 0xb4025801111f2 0x1400b8045053a)) (q (w 0x46011802511fa 0x1cb413f814f04cd 0x11414e801103ce 0x5c4688755000a) (w 0x46011802511fa 0x39f46df87911869 0x22c2a282ed039a 0x2445a8ce110fe))))) (q (q (q (q (w 0x140088b71114e 0x246708b0a802f 0x2b644a74023802e 0x2d642a289bd05da) (w 0x4407280ed004b 0x24002802d80de 0x5c5858023002e 0xfc46940178012)) (q (w 0x92019c9d10047 0x130c37f806d01ca 0x5c00280110066 0x5c36d80170046) (w 0x1a416a877c802f 0xb9c29e8d9d0096 0x135c0bf80730016 0x5e0088005002e))) (q (q (w 0x4407284c30049 0x96045887e8047 0x2c9c06d809d17b5 0x134019c1711082) (w 0x8c08180250036 0x1d413a84c30d6a 0x16c0028011002e 0x1403a80730986)) (q (w 0x2c07c8b0a8047 0x94005802c804b 0x1400880170046 0x2c741028684805b) (w 0x1b6c29e810505f6 0xce4045403b8d7a 0x135c016816f118a 0x5c01180250016)))) (q (q (q (w 0x22a016c0050022 0xb402582e70076 0x5c011800b004a 0x20a00bc011000a) (w 0x14044988af119f6 0x2c1734023896a 0xb620988a8804b 0x155467080231109)) (q (w 0xb4a011c043005a 0x8a401c817f00e6 0x135c03080230077 0x70445340238076) (w 0x1400b8022807f 0x237c2aa88c4802f 0x22ca011c009116a 0x2ebc0cb40439aca))) (q (q (w 0x2d640eb844d1972 0x1b640728be1177a 0x16344e8888f05aa 0x1bfc35a804311ce) (w 0x22cc28080110d7a 0x11e00b88c3000a 0x11c021803311cd 0x230c00880050d6a)) (q (w 0x14f412f4033802e 0x4400b803311a2 0x3864081403381da 0x234407288111aea) (w 0x230c46e88b30aaa 0x5c01980050022 0xef4043403381da 0x10e00880170066)))))) (q (q (q (q (q (w 0x9fc0a780e502e5 0x10c46e800b0e5a 0x21c47e80051166 0x1600880170066) (w 0x2dec04180770121 0x229c00488b48023 0xce00588c4802f 0x263a021c00310fd)) (q (w 0x2c15f404784f2 0x4600e8010809b 0x1be41e984bd1309 0x5b200ec5030daa) (w 0xe2428285d9156e 0x20a028c0050b22 0x78c0af804f03e6 0x62413d8279107e))) (q (q (w 0xf82027c00505ae 0x16e35d80598c4e 0x18e02788f9010e 0x6fc40d8abd0105) (w 0xf7c0c6842f1a06 0x1b542c88341017a 0x19600282d70312 0x223c36c818b0051)) (q (w 0x13c03288ef00c6 0x2342014c00511a2 0x2eba014c0290366 0xa440b1828f0c72) (w 0x2344014888f0db2 0x5dc3404029800a 0xe6400d88b30692 0x135c017828f111e)))) (q (q (q (w 0x79a00dc0050052 0x1142ec80511fca 0xbc147888f1b56 0xa426b83990036) (w 0xef40f3404f800a 0x14cc18e871d0e5a 0x1546c982b30c4a 0xa3c44781070346)) (q (w 0x23f426b8399005e 0x12e40414051800a 0x2cb43f88b111052 0x17640b38191156e) (w 0x14402285911fb2 0x6c47c8389009e 0x1401484d70732 0xbc14789c88037))) (q (q (w 0x2a2022c00509ae 0xa3c44781070036 0xa426b8399005e 0x5400b401b800a) (w 0x566b2801b00e6 0x6243ee82d70559 0x98c07d4017800a 0x13e00b801a8053)) (q (w 0x30b2028c005013d 0x1400d80151aca 0x15600282da802b 0x31f444640638036) (w 0x19600289d10dde 0x1940098137167d 0x1c400d807300c6 0x52009c04f002a))))) (q (q (q (q (w 0x1ec2027c04f17aa 0x29c0594065800a 0x54009804f00ca 0x6a009c0630036) (w 0x12a00ac0050dde 0x56009801513a2 0x1cc00a853511a5 0xe400280130036)) (q (w 0x4e00d80730026 0x14380819102f1 0x6e32e85ae802b 0x233a027c30302bd) (w 0xdcc5be402b8056 0xaa4084828304c6 0x1b040a3805f055a 0x7ca02fc00505ae))) (q (q (w 0x15540a04063800a 0x88400d40678a02 0x140c4815f043e 0x2c4e888c48037) (w 0x2c47e40698026 0x144e882db0026 0x21fa037c88f00db 0x1bc3ee81651382)) (q (w 0x14009806d1102 0x2c4e888fc80db 0x143a0406f8026 0x274419c88fa80eb) (w 0x2c034806f002e 0xa2034c06d0026 0x1e4149815f0036 0x62418480bb054a)))) (q (q (q (w 0x6e00282d7069a 0x11ec00d80a30ae9 0xd3416b80810fbe 0x1b4116888d0312) (w 0x1400980690ad2 0x2204036888d0672 0xaa200dc0690026 0x141534029800a)) (q (w 0x1b6002828e80d3 0xab2037c005060d 0x141484077800a 0x1ee00287dc80f3) (w 0x17d2040c005062d 0x140844085800a 0x22e002862a810f 0x19ca046c0050c71))) (q (q (w 0x14377408f800a 0x25600287008123 0x14d204bc0050e05 0x145ce4099800a) (w 0x27e0028288813b 0x1daa052c0050e85 0x143c640a7800a 0x2ae00287a68153)) (q (w 0x20ea056c0050f51 0x1410340b1800a 0x2de002881a8167 0x310205cc00502ad) (w 0x1400c40bb800a 0x2f600281608033 0x35205fc005076d 0x1412040c1800a))))))) (q (q (q (q (q (q (w 0xbe002802e8187 0xd4a02bc00500ad 0x1400040d5800a 0x36e00283088003) (w 0xb5a06ec0050311 0x140b140e1800a 0x3a600281ac81cb 0x602076c005030d)) (q (w 0x141dc40ef800a 0x3ce002822681e3 0x62a07bc0050575 0x278c0e14005800a) (w 0x237207cc5cd1c0e 0x15600d88db00aa 0x3740708279009d 0x154c6e3404f84f6))) (q (q (w 0x36cc5c281a1033a 0xca439d808901d6 0x18407dcd1f01fe 0x13c26b801b0082) (w 0x13e009800b1b2e 0x4c005810d05cd 0x23e2027c055009e 0x13e0278055000e)) (q (w 0x4c44080a914a1 0x6c0278885111a 0x235a027c04f111e 0x1cec0cd81a3128e) (w 0x15600d88dd002e 0x684222828b067d 0xf842a580eb170a 0xca439d808916ba)))) (q (q (q (w 0x4c45c80a98d8e 0x5c02780551152 0x4c065801b11ba 0x16c02740178036) (w 0x1cea02ac0170636 0x1b5436383e10ea6 0x15602a85910682 0x5c02a8d1f0635)) (q (w 0xb601688b280b7 0x4c02080a900a9 0x1bfc02d801d005a 0x6c0278659002e) (w 0x26c009856c803b 0x5e00e80170026 0x5c00ec01b00c1 0x2e00588d280ab))) (q (q (w 0x5c019817f00a9 0x1ec03b40178026 0x37400b80e1111e 0x7626b801c80ab) (w 0x4c40a78a8900b9 0x2214447873307a2 0x140c26b805b94a2 0x4c440801d0dfe)) (q (w 0x7600d8017110a 0x333c0a486dd13f5 0x176399807b02a2 0x76c44787df14a2) (w 0x21fc00d888500aa 0x4c00b8881003a 0x5bc02786270d86 0x1d204dc01709ae))))) (q (q (q (q (w 0x22143998e750b4e 0x3e203ac01b002e 0x47403a8149049a 0x5442c8807b0e66) (w 0x2214018825b0fbe 0x294402786590036 0x7443f809b1112 0x5c009888100aa)) (q (w 0x5c6228017111e 0x6e02880178026 0x20a00ec0130099 0x23c026c119011a) (w 0x1b4000800f0db2 0x1e400988b70172 0x30c3aa404f802e 0x1a6c36c88c7119e))) (q (q (w 0x14600d80170026 0x4007804d01c9 0x600b807900da 0x15c00083d100f9) (w 0x13600b801300a2 0x196406f801506cd 0x13c00b801b009a 0x5c36c8000802b)) (q (w 0x600a801301a6 0x1b46ac877d00ad 0x6400988bd0432 0x40bf801b002e) (w 0x1df44878002802b 0x6419e85510202 0x4c26b801700da 0x2009c001002a)))) (q (q (q (w 0x223a000c013003a 0x2744440401393a2 0x5e0768028802b 0x29c37d87310c3d) (w 0x3c200cc00100f6 0x6e03d82790e62 0x7604180ed00ed 0x1e436c800500d1)) (q (w 0x1b74053400581c2 0x301c00d831d0e12 0x21fc2a28c7d111a 0x1aec0098b7113a2) (w 0x2f841d74013800a 0xa635d858d0a46 0x4c46180910029 0x5605b801c8027))) (q (q (w 0x3bc076800f0105 0x3a2007c0f701c2 0x221407080d70506 0x1600988dd000a) (w 0x14a009c001013e 0x384429988d71766 0x4c45c83290112 0x3d4056404d800a)) (q (w 0x19c45480710242 0x13444286d900da 0x1600280131172 0x1da009c06b16b1) (w 0x38406d888f001e 0x3d8a009c4c30026 0x43c00680ed0906 0x7ec0ad88ab02be)))))) (q (q (q (q (q (w 0x2c403f82790e62 0x662026c00101c2 0x1f7c444827306ae 0xdc6df8f650052) (w 0x1fc026888d003a 0x244443807b07a2 0x407080b10a8a 0xa405185708053)) (q (w 0x4c048854501a2 0x4e00289d10986 0x2d7414180e911b9 0x4c07086bb0652) (w 0x3c04a88dc8053 0x4e0098029110a 0x3ea014c001013d 0xa2c649404f8d76))) (q (q (w 0x3c14316854b0d2a 0x2d7407581f11236 0x3fc19483e10112 0x13c028c6bb0d66) (w 0x14009802911aa 0x4c01480650002 0xfc2009c027000b 0x2d6423484710a4e)) (q (w 0x163431389bd18fa 0xd2c00d88cb119e 0x1ec07980150226 0x1aec06a880511a2) (w 0x1e404f80e11192 0x231c00988830002 0x5744734005800a 0x1cc02240138002)))) (q (q (q (w 0x24415b4015800a 0x1426b87551b3a 0x560038005802a 0x29404280e71011) (w 0x2ac6e881948037 0x221c00d88e6804f 0x22ac013401b8002 0x20244fc80b30102)) (q (w 0x329c45d801b01ce 0x232400a80050e5e 0x5600088e511ce 0x4e00a84d70025) (w 0x189424b81fb008d 0x1aec00283e1009e 0x56002855505a6 0x28f43ae836d0175))) (q (q (w 0x2e1434a80710e8a 0xca406b8b5b0242 0x1427f86bb01fe 0x15a402086b10852) (w 0x8d4297401b800a 0x1a5c2a9854b13be 0x35c04480e70d2a 0xb400d80050ad2)) (q (w 0x5400980050ad2 0xb42aa8040802b 0x31c002401b8ad2 0x223c09e8a50804f) (w 0x33408d89728053 0x16a014c0e10052 0x1bfc1e885030006 0x5401380050ad2))))) (q (q (q (q (w 0x126c2ac800c8007 0x1ec14f814f1156 0x2042006c88f0ffa 0x34066806d0236) (w 0x10c5a9846301ce 0x1439a80290006 0xe0138013002a 0xe2006c07900d1)) (q (w 0x2bc00285690006 0xec0174003800a 0x2722009c4d70ad2 0x15a4009803b00da) (w 0xc00ac00509ae 0xd400388868007 0x9e000856911ce 0x2ba2014c0590005))) (q (q (w 0x77c11886dd1516 0x1ec399803d1baa 0x29c40248029111e 0x9c3138dbb0a46) (w 0x322014c003000a 0x329c169871f06ae 0x14cc2a58e4b0b36 0x18bc31686950516)) (q (w 0xf8406b80890c4a 0x23bc01386b10006 0x2d40008005000e 0x3a42003c0050052) (w 0x2d42b4804109fe 0xa6447873300f6 0x223c070813d14a2 0x1e00286bb000e)))) (q (q (q (w 0x196405f801707ed 0xd616a80790006 0x7bc01dc8210005 0x1c01a819b036e) (w 0x1e00280b5004e 0x17f403d87330df9 0x1c1a183cf111e 0xd600280270006)) (q (w 0x14405a8bd50035 0x140138003000e 0x15a407380928037 0x1a8c558403d800a) (w 0x2944002808b00ba 0xdf44f687df073a 0xf401681e513e2 0x223c01880291112))) (q (q (w 0x15a435d80350036 0xc00380b50cb2 0x1a2001c001000a 0x66c03680bd00de) (w 0xc36c80790076 0x1e0028027016a 0x23bc12880870019 0x1e400380cd00da)) (q (w 0xe00a80050006 0x17a002c0d90181 0x1e00188910142 0x130c012804d11f9) (w 0x23ec07388130006 0x270445a400d8006 0x36001800d002b 0x149429482ed11e9))))))))) (q (q (q (q (q (w 0x23f4058801d006e 0x204c06d800d01c2 0x6200dc00301ce 0x44802840b0dca) (w 0x1fcc139814b089e 0x23f4058801b18ce 0x39c40980db01c2 0x54001800d0cb2)) (q (w 0x23f2003c003000e 0xc00388df018a 0x98c198818e800f 0x18c0418087036a) (w 0x3840508017012e 0x36001800700f2 0x2c007809511f9 0x34261800702fe))) (q (q (w 0x26401740078006 0x1e07080070012 0xe2005c1e7003d 0x24dc04f400d8026) (w 0x3e00080070006 0x22d42aa812d11a5 0xc00788df0006 0x242421181d6801f)) (q (w 0x4608382fd0a7e 0x14fc1de83b11211 0x1d1c3c9800717be 0x81404e401381b2) (w 0x2f7c080853f16b6 0x4c404f86bf000e 0x4a00ac0070002 0x1cc5ef881101c6)))) (q (q (q (w 0x40038015013e 0x22ca005c0030016 0x4e0078009007e 0x69a00ac2eb0055) (w 0x1414267832d03ea 0x2c00a800f0016 0x2e00180330026 0x7a007cd59013d)) (q (w 0x3c00180071ab2 0x3e00380010016 0x1c6538d5911a5 0x3c00588c50006) (w 0x2764010400f8006 0xc00380710012 0x7a004c00b001e 0xc0038001013e))) (q (q (w 0x1c4c008804a8017 0x2f7c002400f89ae 0x79c00780e307d6 0x16003800b0012) (w 0x135c03680e9005d 0x1600280790016 0xb2004c9e9000d 0x1fc40a881bb1ab2)) (q (w 0x4b402581070012 0xcc03084d700e6 0xc00380050ad2 0x15a4036800c8013) (w 0x1400485690046 0x33c00240098006 0x2403881210202 0x27c0304005800e))))) (w 0xc003800502fe 0x2 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h15 h16 h28 h33 h44 h52 h53 h60 h62 h64 h76 h96 h110 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2755308 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3949,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1065 85),(R u37 Z1873 37),Z2766⟩,⟨⟨Z186,Z4054,Z186,Z186⟩,Z1231,Z2042,(R u57 Z2917 57)⟩,⟨(R u15 (R u12 Z519 12) 15),(R u96 Z1530 96),Z2251,Z3227⟩,⟨Z920,(R Z1737 u33 33),(R Z2483 u110 110),Z3613⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3990,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1106 85),(R u37 Z1911 37),Z2803⟩,⟨⟨Z336,(R Z4100 u62 62),Z336,Z336⟩,(R (R Z1310 u28 28) u154 154),Z2060,(R u121 Z2938 121)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1566,(R u101 Z2322 101),Z3263⟩,⟨Z944,Z1771,(R Z2566 u178 178),Z3689⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4009,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1157 85),(R u37 Z1970 37),Z2840⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,Z1381,Z2112,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u15 Z740 15),(R u96 Z1637 96),Z2390,Z3322⟩,⟨Z982,Z1808,(R (R Z2616 u52 52) u179 179),Z3813⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4032 u62 62),(R u12 Z146 12),(R u12 Z146 12)⟩,(R Z1206 u32 32),Z2009,Z2875⟩,⟨⟨(R u10 Z469 10),Z4141,(R u10 Z469 10),(R u10 Z469 10)⟩,(R u21 Z1458 21),(R (R Z2193 u44 44) u171 171),(R u57 Z3118 57)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u96 Z1657 96),Z2425,Z3500⟩,⟨Z1036,Z1845,Z2683,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z247,Z4058,Z247,Z247⟩,(R u57 Z1245 57),Z2046,(R u57 Z2921 57)⟩,⟨(R u15 Z524 15),(R u96 Z1538 96),(R (R Z2274 u76 76) u124 124),(R (R Z3234 u64 64) u191 191)⟩,⟨Z924,Z1752,(R Z2487 u110 110),Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3995,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R u101 Z1932 101),Z2812⟩,⟨⟨Z353,Z4105,Z353,Z353⟩,(R (R Z1338 u74 74) u122 122),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨Z651,(R u15 Z1572 15),Z2340,Z3298⟩,⟨Z956,Z1775,Z2583,Z3696⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4015,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R u37 Z1974 37),Z2850⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4125,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,Z1390,(R u10 Z2135 10),(R u57 Z3013 57)⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u96 Z1642 96),(R u15 Z2395 15),Z3328⟩,⟨Z989,Z1813,Z2639,Z3820⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4038,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u96 Z1216 96),Z2019,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4147,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R u85 Z1481 85),Z2201,(R u121 Z3143 121)⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),Z2435,Z3517⟩,⟨Z1040,Z1854,Z2692,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3959 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1079 21),(R u101 Z1895 101),Z2793⟩,⟨⟨Z288,Z4064,Z288,Z288⟩,(R u121 Z1265 121),Z2051,(R u57 Z2925 57)⟩,⟨(R u15 Z530 15),(R u96 Z1542 96),(R u37 Z2281 37),Z3239⟩,⟨Z929,Z1757,(R u121 Z2516 121),Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3999,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R u101 Z1938 101),Z2823⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4110,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,Z1358,(R u57 Z2080 57),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z671,(R u96 Z1584 96),(R Z2354 u62 62),(R u96 Z3305 96)⟩,⟨Z967,(R Z1788 u33 33),(R Z2591 u122 122),Z3745⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,(R u101 Z1987 101),Z2854⟩,⟨⟨(R u65 Z447 65),(R Z4131 u62 62),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1421 96),(R (R Z2167 u74 74) u122 122),(R u121 Z3037 121)⟩,⟨(R u96 Z823 96),(R u96 Z1646 96),(R u15 Z2401 15),Z3417⟩,⟨Z1001,Z1818,Z2644,Z3854⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4042,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1220,Z2025,Z2902⟩,⟨⟨(R u10 Z479 10),Z4153,(R u10 Z479 10),(R u10 Z479 10)⟩,(R u85 Z1490 85),Z2214,Z3193⟩,⟨Z898,Z1724,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3524⟩,⟨(R u21 Z1046 21),Z1861,(R Z2698 u124 124),(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3983,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),(R u37 Z1906 37),Z2797⟩,⟨⟨Z300,Z4086,Z300,Z300⟩,(R u121 Z1277 121),Z2055,(R (R u57 Z2929 57) u185 185)⟩,⟨Z558,Z1546,(R u101 Z2313 101),Z3259⟩,⟨Z934,Z1762,Z2560,Z3665⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4003,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1140 21),(R u37 Z1959 37),(R Z2832 u53 53)⟩,⟨⟨Z402,Z4115,Z402,Z402⟩,(R (R Z1365 u28 28) u155 155),(R u121 Z2100 121),(R u57 Z2955 57)⟩,⟨(R (R Z719 u74 74) u110 110),Z1597,(R u15 Z2386 15),Z3317⟩,⟨Z972,Z1798,Z2606,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1195,(R u101 Z1997 101),Z2859⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4136,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R (R Z1444 u76 76) u124 124),Z2181,(R u121 Z3041 121)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u96 Z1653 96),Z2413,Z3491⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2676,Z3899⟩⟩,⟨⟨⟨Z177,(R Z4048 u62 62),Z177,Z177⟩,(R u96 Z1225 96),Z2030,Z2909⟩,⟨⟨(R u12 Z515 12),(R Z4163 u62 62),(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R Z1523 u32 32) u62 62),Z2220,(R (R Z3207 u110 110) u122 122)⟩,⟨Z903,Z1729,Z2470,Z3550⟩,⟨(R u85 Z1060 85),Z1867,(R u101 (R u85 Z2745 85) 101),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3950,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1066 85),(R u37 Z1879 37),Z2769⟩,⟨⟨(R Z188 u76 76),Z4055,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1235,Z2043,(R u57 Z2918 57)⟩,⟨(R u12 Z520 12),Z1533,Z2254,Z3231⟩,⟨Z921,Z1749,(R Z2484 u110 110),Z3632⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3992,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1107 85),(R u37 Z1912 37),Z2804⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4102,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1325,Z2062,(R u121 Z2939 121)⟩,⟨Z618,(R u15 Z1569 15),(R Z2325 u110 110),Z3292⟩,⟨Z945,Z1772,(R (R Z2567 u52 52) u178 178),Z3690⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4010,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1159 85),(R u37 Z1971 37),Z2841⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4122 u62 62),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1384,Z2117,(R u57 Z3010 57)⟩,⟨(R u15 Z743 15),(R u96 Z1638 96),(R u15 Z2391 15),Z3323⟩,⟨Z983,Z1809,(R (R Z2618 u52 52) u179 179),Z3816⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4033,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u96 Z1213 96),Z2011,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4143,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R u21 Z1462 21),(R (R Z2194 u44 44) u171 171),(R u121 Z3132 121)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u96 Z1658 96),(R Z2430 u79 79),Z3501⟩,⟨Z1037,Z1846,Z2685,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,(R u101 Z1891 101),Z2790⟩,⟨⟨(R Z272 u5 5),Z4060,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1248 57),Z2048,(R u57 Z2922 57)⟩,⟨(R u15 Z525 15),(R u96 Z1539 96),(R (R Z2275 u76 76) u124 124),(R (R Z3235 u64 64) u191 191)⟩,⟨Z925,Z1753,Z2488,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3996,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z2813⟩,⟨⟨Z372,Z4106,Z372,Z372⟩,(R (R Z1339 u74 74) u122 122),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨Z663,(R u15 Z1573 15),Z2342,(R u96 Z3299 96)⟩,⟨Z957,Z1782,Z2586,Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1169 85),(R Z1983 u167 167),Z2851⟩,⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1391,(R (R Z2138 u44 44) u170 170),(R u57 Z3014 57)⟩,⟨(R u96 Z817 96),(R u96 Z1643 96),(R u15 Z2398 15),Z3351⟩,⟨Z990,Z1814,Z2641,Z3821⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4039,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u96 Z1217 96),Z2020,Z2887⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z4149,(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R u85 Z1482 85),Z2203,(R u121 Z3144 121)⟩,⟨Z895,(R u101 (R u65 Z1704 65) 101),Z2437,Z3519⟩,⟨Z1041,Z1855,(R Z2694 u124 124),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3960,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u101 Z1898 101),Z2794⟩,⟨⟨(R Z294 u69 69),Z4080,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u121 Z1268 121),Z2052,(R u57 Z2926 57)⟩,⟨(R u15 Z531 15),Z1543,(R u37 Z2284 37),Z3242⟩,⟨Z930,Z1758,Z2537,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4000,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R u101 Z1941 101),Z2824⟩,⟨⟨Z395,(R Z4112 u62 62),Z395,Z395⟩,(R (R Z1362 u28 28) u155 155),(R Z2086 u33 33),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u10 Z678 10),(R u96 Z1586 96),Z2382,(R u96 Z3306 96)⟩,⟨Z969,(R Z1791 u33 33),(R Z2592 u122 122),Z3746⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4022,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,(R u101 Z1988 101),Z2855⟩,⟨⟨(R u65 Z449 65),Z4132,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1422,(R (R (R Z2168 u74 74) u110 110) u122 122),(R u121 Z3038 121)⟩,⟨(R (R Z825 u76 76) u79 79),(R u96 Z1649 96),(R u15 Z2402 15),Z3446⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1819,Z2645,Z3866⟩⟩,⟨⟨⟨Z164,Z4043,Z164,Z164⟩,Z1221,Z2026,Z2906⟩,⟨⟨(R u10 Z484 10),Z4155,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u85 Z1493 85),Z2217,Z3199⟩,⟨Z899,Z1726,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3525⟩,⟨(R u21 Z1049 21),Z1864,(R Z2699 u124 124),Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z3984,Z35,Z35⟩,(R Z1102 u150 150),(R u37 Z1907 37),Z2798⟩,⟨⟨(R u15 Z305 15),Z4088,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1282,Z2056,(R u121 Z2935 121)⟩,⟨(R (R Z559 u76 76) u79 79),Z1551,(R u101 Z2316 101),Z3260⟩,⟨Z936,Z1763,(R (R Z2562 u52 52) u178 178),Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),(R u37 Z1960 37),Z2837⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,(R (R Z1366 u28 28) u155 155),(R u121 Z2102 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z720 u74 74) u110 110),(R Z1605 u79 79),Z2387,Z3318⟩,⟨Z979,Z1799,Z2607,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R u101 Z1998 101),Z2862⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4137,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,Z1447,Z2188,(R Z3050 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u96 Z1654 96),Z2414,Z3493⟩,⟨Z1026,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2677,Z3900⟩⟩,⟨⟨⟨Z179,Z4049,Z179,Z179⟩,(R u96 Z1226 96),Z2031,Z2910⟩,⟨⟨(R u12 Z516 12),Z4164,(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R Z1524 u32 32) u62 62),Z2221,(R (R Z3209 u110 110) u122 122)⟩,⟨Z904,Z1732,Z2471,Z3557⟩,⟨(R u85 Z1061 85),Z1868,(R u101 (R u85 Z2746 85) 101),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3951,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1068 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2772⟩,⟨⟨(R Z189 u76 76),Z4056,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u57 Z1239 57),Z2044,(R u57 Z2919 57)⟩,⟨(R u12 Z521 12),Z1536,Z2260,(R (R Z3232 u64 64) u191 191)⟩,⟨Z922,Z1750,(R Z2485 u110 110),Z3633⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3993,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1108 85),(R u37 Z1913 37),Z2806⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4103,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R Z1336 u122 122),Z2063,(R u121 Z2940 121)⟩,⟨(R Z643 u5 5),(R u15 Z1570 15),Z2330,Z3293⟩,⟨Z946,Z1773,Z2579,Z3691⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4013 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),(R u37 Z1972 37),Z2842⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4123,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1388,Z2122,(R u57 Z3011 57)⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u96 Z1640 96),(R u15 Z2392 15),Z3325⟩,⟨Z985,Z1810,(R (R Z2619 u52 52) u179 179),Z3817⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4034,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1214,Z2016,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4144,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R u85 Z1475 85),(R (R Z2195 u44 44) u171 171),(R u121 Z3137 121)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),(R Z2432 u79 79),Z3505⟩,⟨Z1038,Z1847,Z2686,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3956,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u101 Z1892 101),Z2791⟩,⟨⟨Z284,Z4061,Z284,Z284⟩,(R u57 Z1251 57),Z2049,(R u57 Z2923 57)⟩,⟨Z528,(R u96 Z1540 96),Z2276,(R (R Z3236 u64 64) u191 191)⟩,⟨Z927,Z1754,(R u57 Z2490 57),Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3997,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,(R u101 Z1935 101),Z2814⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4107,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,(R (R Z1340 u74 74) u122 122),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨(R (R Z665 u69 69) u79 79),(R u96 Z1580 96),Z2344,(R u96 Z3300 96)⟩,⟨Z959,Z1785,(R Z2588 u122 122),Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4017,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z2852⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1392,(R (R Z2164 u110 110) u122 122),(R u57 Z3015 57)⟩,⟨Z818,(R u96 Z1644 96),Z2399,Z3352⟩,⟨Z992,Z1815,Z2642,Z3823⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4040,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1218,Z2022,Z2889⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z4150,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,(R u85 Z1487 85),Z2205,(R u121 Z3150 121)⟩,⟨Z896,Z1712,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u21 Z1044 21),Z1858,(R Z2695 u124 124),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),Z2795⟩,⟨⟨(R Z296 u69 69),Z4082,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),Z2053,(R u57 Z2927 57)⟩,⟨Z532,Z1544,(R u37 Z2285 37),Z3247⟩,⟨Z932,Z1760,Z2541,Z3661⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4001,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1132 21),(R Z1957 u110 110),(R Z2829 u53 53)⟩,⟨⟨Z400,Z4113,Z400,Z400⟩,(R (R Z1363 u28 28) u155 155),(R u121 Z2093 121),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u10 Z689 10),(R u96 Z1588 96),Z2383,(R u96 Z3310 96)⟩,⟨Z970,Z1796,(R Z2593 u122 122),Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R u101 Z1995 101),Z2856⟩,⟨⟨(R u65 Z450 65),Z4133,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1425 96),(R (R (R Z2169 u74 74) u110 110) u122 122),(R u121 Z3039 121)⟩,⟨Z830,(R u96 Z1650 96),Z2409,Z3449⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1825,Z2646,Z3868⟩⟩,⟨⟨⟨Z173,Z4045,Z173,Z173⟩,(R u96 Z1222 96),Z2028,Z2907⟩,⟨⟨Z512,(R Z4159 u62 62),Z512,Z512⟩,Z1496,Z2218,(R (R Z3205 u110 110) u122 122)⟩,⟨Z901,Z1727,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3545⟩,⟨(R u21 Z1053 21),Z1865,(R u101 (R u85 Z2736 85) 101),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3985,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1103 85),(R u37 Z1908 37),Z2799⟩,⟨⟨Z332,Z4090,Z332,Z332⟩,Z1288,Z2057,(R u121 Z2936 121)⟩,⟨(R (R Z560 u76 76) u79 79),Z1553,(R u101 Z2317 101),Z3261⟩,⟨Z941,Z1765,(R (R Z2563 u52 52) u178 178),Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),(R u37 Z1961 37),Z2838⟩,⟨⟨Z404,Z4117,Z404,Z404⟩,Z1372,(R u121 Z2106 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z722 u74 74) u110 110),(R u96 Z1634 96),Z2388,Z3319⟩,⟨Z980,Z1800,Z2613,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1203 u32 32),(R u101 Z1999 101),Z2863⟩,⟨⟨(R u12 (R u10 Z463 10) 12),(R Z4139 u62 62),(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,(R u21 Z1449 21),(R (R Z2191 u44 44) u171 171),Z3105⟩,⟨(R u21 (R u1 Z849 1) 21),(R u96 Z1655 96),Z2416,Z3495⟩,⟨Z1029,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2679,Z3901⟩⟩,⟨⟨⟨Z180,Z4052,Z180,Z180⟩,Z1227,Z2033,Z2911⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4167 u62 62),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,(R u96 Z1527 96),Z2222,(R (R Z3210 u110 110) u122 122)⟩,⟨Z906,(R Z1734 u33 33),Z2479,Z3598⟩,⟨(R u85 Z1062 85),Z1869,Z2753,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u101 Z1889 101),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R Z191 u76 76),Z4057,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u57 Z1242 57),Z2045,(R u57 Z2920 57)⟩,⟨(R u12 Z522 12),(R u96 Z1537 96),(R (R Z2273 u76 76) u124 124),(R (R Z3233 u64 64) u191 191)⟩,⟨Z923,Z1751,Z2486,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),(R u37 Z1914 37),Z2811⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4104,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1337 u74 74) u122 122),Z2064,(R u121 Z2941 121)⟩,⟨Z650,Z1571,Z2333,(R u96 Z3294 96)⟩,⟨Z954,Z1774,Z2580,Z3694⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4014 u62 62),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),(R u37 Z1973 37),Z2849⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4124,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1389,(R u10 Z2124 10),(R u57 Z3012 57)⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R u96 Z1641 96),Z2394,Z3327⟩,⟨Z988,Z1811,Z2630,Z3818⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4037,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1215,Z2017,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 (R u10 Z472 10) 12),(R Z4146 u62 62),(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,(R u85 Z1478 85),Z2197,(R u121 Z3138 121)⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R Z2434 u79 79),Z3506⟩,⟨Z1039,Z1852,Z2689,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u101 Z1894 101),Z2792⟩,⟨⟨Z287,(R Z4063 u62 62),Z287,Z287⟩,Z1256,Z2050,(R u57 Z2924 57)⟩,⟨(R u15 Z529 15),(R u96 Z1541 96),(R u37 Z2278 37),(R Z3237 u191 191)⟩,⟨Z928,Z1755,(R (R Z2511 u33 33) u53 53),Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3998,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u101 Z1937 101),Z2815⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4109,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1341,(R u57 Z2076 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z670 u69 69) u79 79),(R u96 Z1583 96),(R Z2353 u62 62),Z3304⟩,⟨Z962,(R Z1787 u33 33),(R Z2589 u122 122),Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),(R u101 Z1986 101),Z2853⟩,⟨⟨(R u65 Z446 65),Z4129,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1393,(R (R (R Z2166 u74 74) u110 110) u122 122),(R u121 Z3036 121)⟩,⟨(R u96 Z819 96),(R u96 Z1645 96),(R u15 Z2400 15),Z3380⟩,⟨Z995,Z1817,Z2643,Z3825⟩⟩,⟨⟨⟨Z160,Z4041,Z160,Z160⟩,(R u96 Z1219 96),Z2023,Z2893⟩,⟨⟨(R u10 Z478 10),(R Z4152 u62 62),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u85 Z1488 85),Z2206,Z3155⟩,⟨Z897,Z1723,(R (R (R Z2457 u16 16) u44 44) u176 176),Z3522⟩,⟨(R u21 Z1045 21),Z1859,(R Z2697 u124 124),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),Z1905,Z2796⟩,⟨⟨(R Z298 u69 69),Z4084,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1274 121),Z2054,(R u57 Z2928 57)⟩,⟨Z554,Z1545,(R u37 Z2287 37),Z3258⟩,⟨Z933,Z1761,Z2548,Z3663⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,(R u21 Z1133 21),Z1958,(R Z2830 u53 53)⟩,⟨⟨Z401,Z4114,Z401,Z401⟩,(R (R Z1364 u28 28) u155 155),(R u121 Z2096 121),(R u57 Z2954 57)⟩,⟨(R (R Z695 u16 16) u142 142),Z1592,Z2385,(R Z3311 u124 124)⟩,⟨Z971,Z1797,Z2594,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1194,(R u101 Z1996 101),Z2858⟩,⟨⟨(R Z455 u74 74),Z4134,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u96 Z1431 96),Z2170,(R u121 Z3040 121)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 Z1651 96),Z2411,Z3488⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1831,Z2674,Z3896⟩⟩,⟨⟨⟨Z174,Z4046,Z174,Z174⟩,(R u96 Z1223 96),Z2029,Z2908⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4161,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z1500,Z2219,(R Z3206 u122 122)⟩,⟨Z902,Z1728,Z2468,Z3546⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z1866,(R u101 (R u85 Z2742 85) 101),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3986,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1104 85),(R u37 Z1910 37),Z2802⟩,⟨⟨Z333,Z4096,Z333,Z333⟩,(R u10 Z1305 10),Z2058,(R u121 Z2937 121)⟩,⟨(R u12 (R u10 Z567 10) 12),(R u15 Z1565 15),(R u101 Z2320 101),Z3262⟩,⟨Z943,Z1770,(R (R Z2565 u52 52) u178 178),Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4008,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u37 Z1969 37),Z2839⟩,⟨⟨Z405,Z4119,Z405,Z405⟩,Z1375,(R u121 Z2109 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z723 u74 74) u110 110),(R u96 Z1635 96),(R u15 Z2389 15),Z3321⟩,⟨Z981,Z1801,(R (R Z2615 u52 52) u179 179),Z3811⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,(R Z1204 u32 32),(R u101 Z2000 101),Z2869⟩,⟨⟨(R u10 Z465 10),Z4140,(R u10 Z465 10),(R u10 Z465 10)⟩,(R u21 Z1452 21),(R (R Z2192 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u96 Z1656 96),Z2420,Z3496⟩,⟨Z1030,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2680,Z3902⟩⟩,⟨⟨⟨Z183,Z4053,Z183,Z183⟩,(R u96 Z1228 96),Z2034,(R u57 Z2915 57)⟩,⟨(R u15 (R u12 Z518 12) 15),(R u96 Z1529 96),Z2250,Z3211⟩,⟨Z908,(R Z1735 u33 33),(R Z2482 u110 110),Z3602⟩,⟨(R u85 Z1064 85),Z1870,Z2765,Z3948⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
