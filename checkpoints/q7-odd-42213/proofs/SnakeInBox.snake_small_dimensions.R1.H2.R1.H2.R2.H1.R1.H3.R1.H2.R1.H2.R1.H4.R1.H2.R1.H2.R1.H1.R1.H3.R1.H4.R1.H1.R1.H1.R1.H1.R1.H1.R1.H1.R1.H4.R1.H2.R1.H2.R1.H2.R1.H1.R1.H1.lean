import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640227) (lf 57349) (lf 57349)) (lf 1035923583082487942) (lf 127007486173319) (lf 1071983720075411622)) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 6510223439) (lf 15906709681)) (node (lf 5838659603) (lf 1098981675319459988) (lf 16711950553) (lf 69827176546398)) (node (lf 4362346513) (lf 140200686117051) (lf 140202833862871) (lf 3293521))) (node (node (node (lf 2483101701) (lf 11275165736) (lf 2483101701) (lf 2483101701)) (lf 128104984289445) (lf 876621) (lf 15638257833)) (node (node (lf 44533509398543) (lf 16913186902) (lf 44533509398543) (lf 44533509398543)) (lf 26941055115281) (lf 5704933395) (lf 2007267)) (node (lf 14563844233) (lf 12819341499) (lf 53332555816989) (lf 3260675)) (node (lf 15101075617) (lf 35738154827808) (lf 53332488618016) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 16912908340) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 6241787981) (lf 1941613)) (node (node (lf 12013707411) (lf 15772467302) (lf 12013707411) (lf 12013707411)) (lf 11879686289) (lf 117112149942421) (lf 16980549813)) (node (lf 119859250954395) (lf 11658630518499585654812) (lf 123709890928797) (lf 3227941)) (node (lf 88255274378863047984037892) (lf 1614019) (lf 1053968771944571074) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 6376005711) (lf 13503516619794991923246)) (node (lf 12147925139) (lf 1482805) (lf 122610110881991) (lf 17114833147)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 53332690001999) (lf 3178813)) (node (lf 1368103) (lf 125908377182341) (lf 9003074085041038983332) (lf 123155772080156)))) (node (node (node (node (lf 548871) (lf 16643981347) (lf 548871) (lf 548871)) (lf 26940786663433) (lf 1035941177349128326) (lf 57731273498665)) (node (node (lf 112710479126669) (lf 126458065109076) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 12396644407632502292496) (lf 1071986469257216176)) (node (lf 1237127) (lf 12752142486) (lf 8255152219) (lf 572024230268092478)) (node (lf 53328528777233) (lf 17114325179) (lf 1008928926708973774) (lf 3293533))) (node (node (node (lf 4630683653) (lf 139649252048936) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 1695949) (lf 136904835899561)) (node (node (lf 7674566190327676371080) (lf 15033262176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215908654132681342992) (lf 14698586323) (lf 2056403)) (node (lf 118757994446996) (lf 12819325083) (lf 53332555702301) (lf 3178761)) (node (lf 319523) (lf 106115557105825) (lf 123709890961617) (lf 3187075))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (lf 128655344124076) (lf 7315628109) (lf 15906676909)) (node (node (lf 7748434236364146507923) (lf 16643981419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460881) (lf 9003002018649834406084) (lf 2039929)) (node (lf 51129505521685) (lf 139101174472891) (lf 139103053717709) (lf 3211559)) (node (lf 125905692598437) (lf 1613893) (lf 468429893160960036) (lf 15771762704))) (node (node (node (lf 2751537159) (lf 15301640259) (lf 2751537159) (lf 2751537159)) (lf 15906349229) (lf 7449862223) (lf 16040911023)) (node (lf 10537312389) (lf 33538661720085) (lf 972895731106496662) (lf 17114816699)) (node (lf 2214780943) (lf 9298023808194401632412) (lf 6510338127) (lf 3350935)) (node (lf 10846892702916925472774) (lf 1630279) (lf 495453140528414790) (lf 15771861020)))) (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 468400752277372936) (lf 4765294601) (lf 8121032805)) (node (node (lf 918828891648401540) (lf 16913170516) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 15101206733) (lf 1007715)) (node (lf 14429642887) (lf 1531963) (lf 4501428942933745877018) (lf 140204511576254)) (node (lf 10805813393) (lf 35738356260913) (lf 1144036915530088654) (lf 3309923))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 1695939) (lf 893035)) (node (node (lf 7674638256168252833928) (lf 139653010145376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 8043744303020015894674) (lf 1728691)) (node (lf 1946378259) (lf 1548349) (lf 123709890978005) (lf 3244303)) (node (lf 29140078370853) (lf 869299194305052832) (lf 1013431976714764448) (lf 85771570872336))) (node (node (node (lf 2582715319200744800263) (lf 126456722931776) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 7315267629) (lf 14832738501) (lf 139104127590605)) (node (node (lf 46732801122323) (lf 17046683755) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 9003002017000365523092) (lf 16712106200)) (node (lf 103914654638235) (lf 106115557138605) (lf 9298167940976811344076) (lf 3162411)) (node (lf 99517413499013) (lf 5704818693) (lf 130307766132901) (lf 10469269532))) (node (node (node (lf 9740061023700435124228) (lf 1925187) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719399) (lf 14027448463) (lf 140203773452495)) (node (lf 14295408773) (lf 270245118056103956) (lf 136903762043093) (lf 1139548161054703836)) (node (lf 4228079639) (lf 69823350956091) (lf 8523604059) (lf 3342663)) (node (lf 127005338443943) (lf 6912925767) (lf 131407277777063) (lf 11274616867)))) (node (node (node (node (lf 1597587) (lf 117659019165736) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 57179302821896) (lf 15638257893)) (node (node (lf 113811198713999) (lf 126458199326806) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622121) (lf 1008921229322190992) (lf 811059)) (node (lf 14563942551) (lf 8254906427) (lf 14967070875) (lf 3187075)) (node (lf 123705863938193) (lf 35738289143856) (lf 436900847076114464) (lf 3309933))) (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (lf 876603) (lf 1925339) (lf 1941739)) (node (node (lf 3422740499) (lf 136354743648356) (lf 3422740499) (lf 3422740499)) (lf 97318390276241) (lf 50583239802948) (lf 16712114389)) (node (lf 102814874558611) (lf 35738221977645) (lf 121510733455517) (lf 3244315)) (node (lf 55528088969221) (lf 565315) (lf 1859683) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 16913006656) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 14832738445) (lf 1957999)) (node (node (lf 46732801122309) (lf 17047715966) (lf 46732801122309) (lf 46732801122309)) (lf 12148170899) (lf 51682885648454) (lf 8523833435)) (node (lf 103914386137229) (lf 139101174472877) (lf 1826911) (lf 3326251)) (node (lf 810742502202318980) (lf 97926681115943859833552900) (lf 9003074085041039229092) (lf 10469531676))) (node (node (node (lf 9731907717) (lf 16644595832) (lf 9731907717) (lf 9731907717)) (lf 4228243495) (lf 16040845519) (lf 16040960233)) (node (lf 117110136348821) (lf 1098981675319574692) (lf 16711885015) (lf 9335178535360133824700)) (node (lf 1318945) (lf 8523341883) (lf 8523604047) (lf 3260747)) (node (lf 11745419399) (lf 56630687883271) (lf 1071984270166999238) (lf 1597475))))) (node (node (node (node (node (lf 155653) (lf 15435874339) (lf 155653) (lf 155653)) (lf 1384489) (lf 127008023044231) (lf 1908841)) (node (node (lf 9887797121271134789636) (lf 117661971955796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819243183) (lf 6510223437) (lf 15906513073)) (node (lf 5838659591) (lf 12819259543) (lf 1117015867454570708) (lf 69827176546366)) (node (lf 6509830161) (lf 12953575599) (lf 140202833862863) (lf 3178845))) (node (node (node (lf 4630585349) (lf 15771959336) (lf 4630585349) (lf 4630585349)) (lf 128104984289417) (lf 745551) (lf 136904835915945)) (node (node (lf 44533509398537) (lf 139652339056726) (lf 44533509398537) (lf 44533509398537)) (lf 35737416605713) (lf 6107619411) (lf 2007251)) (node (lf 14563942537) (lf 12685107379) (lf 51133398294557) (lf 3293443)) (node (lf 123708011454609) (lf 106115691421873) (lf 123710025212121) (lf 3309935))) (node (node (node (lf 1105927) (lf 139650057355316) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 7315529805) (lf 1639370194860736556)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 119311307415701) (lf 16443547861)) (node (lf 119859250946194) (lf 11658617006051033448476) (lf 139103322218701) (lf 3309861)) (node (lf 88255274414894044026257412) (lf 1630403) (lf 1876069) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 7449747535) (lf 13503584176538449985582)) (node (lf 14295408787) (lf 33538661834789) (lf 122609976533143) (lf 16980599003)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 69825498701911) (lf 3244349)) (node (lf 56628003282983) (lf 954875284410613892) (lf 1892455) (lf 125354795368476)))) (node (node (node (node (lf 286739) (lf 2064419) (lf 286739) (lf 286739)) (lf 26940786647049) (lf 1035945575395639430) (lf 8121032807)) (node (node (lf 95118293049477) (lf 14227955796) (lf 95118293049477) (lf 95118293049477)) (lf 11745419407) (lf 15101206735) (lf 130857723101360)) (node (lf 14429642887) (lf 11946737814) (lf 6241869851) (lf 140203773386943)) (node (lf 53330676293661) (lf 17114325167) (lf 1144037465621479638) (lf 3342685))) (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 1679555) (lf 16712016041)) (node (node (lf 7674638247921714299016) (lf 15772418144) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783081) (lf 14295916691) (lf 2056371)) (node (lf 118757323341960) (lf 16845889723) (lf 51132995575837) (lf 3211529)) (node (lf 417827) (lf 869299194305052832) (lf 123709890896033) (lf 3219847))) (node (node (node (lf 2617434119) (lf 117660629778496) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 14027432133) (lf 16980484301)) (node (node (lf 1220629) (lf 16644923512) (lf 1220629) (lf 1220629)) (lf 7084346957107568115856) (lf 8117540287063797563540) (lf 136905641238745)) (node (lf 51131384569877) (lf 103916399665309) (lf 121510330736797) (lf 3227943)) (node (lf 99517145063557) (lf 5704884293) (lf 486444291670442020) (lf 136349106503696))) (node (node (node (lf 1140924421) (lf 15302418532) (lf 1140924421) (lf 1140924421)) (lf 15906218125) (lf 14027448519) (lf 17114718415)) (node (lf 12147990677) (lf 32988906012708) (lf 999917878962077846) (lf 16846119099)) (node (lf 4228128791) (lf 9298010295745849426076) (lf 8523620447) (lf 3227973)) (node (lf 10847144907794593103878) (lf 5839118407) (lf 495453140528414758) (lf 136349911810076)))) (node (node (node (node (lf 1597573) (lf 11274838056) (lf 1597573) (lf 1597573)) (lf 468400752277356552) (lf 7047094343) (lf 66527500738601)) (node (node (lf 918828892453707908) (lf 139652204838996) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 123709085556881) (lf 1007699)) (node (lf 10805764245) (lf 4228358203) (lf 14967087323) (lf 140203706269886)) (node (lf 12953329821) (lf 35738356162593) (lf 1843297) (lf 3342691))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 1794255) (lf 909419)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 1744981) (lf 1126034062429536434)) (node (lf 3959660571) (lf 35738222026805) (lf 139103322218715) (lf 3293455)) (node (lf 55528357437477) (lf 106115624206496) (lf 1013431976714698912) (lf 9663963152))) (node (node (node (lf 9597689991) (lf 12885778496) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 15906480325) (lf 139104127590573)) (node (node (lf 29139004465157) (lf 17047576702) (lf 29139004465157) (lf 29139004465157)) (lf 11289668610479358230546) (lf 9003002018649834291348) (lf 136905574121688)) (node (lf 103914386186381) (lf 106115557138589) (lf 8265136760400524181660) (lf 3195179)) (node (lf 125906229502117) (lf 6778560517) (lf 128108474179749) (lf 92369446043676))) (node (node (node (lf 9731907719) (lf 1597547) (lf 9731907719) (lf 9731907719)) (lf 4228259887) (lf 14966972615) (lf 140203773452463)) (node (lf 14295670933) (lf 32988905898004) (lf 14564384981) (lf 1139548161054703804)) (node (lf 6375858199) (lf 4362592303) (lf 69825364418639) (lf 3162443)) (node (lf 11342766215) (lf 5839052807) (lf 128108608413863) (lf 12080021539)))) (node (node (node (node (lf 106662426886276) (lf 123156577386536) (lf 106662426886276) (lf 106662426886276)) (lf 97318121824393) (lf 57179973926920) (lf 136904835916005)) (node (node (lf 113259362508934) (lf 14362173526) (lf 113259362508934) (lf 113259362508934)) (lf 26941189333009) (lf 1728595) (lf 679987)) (node (lf 14563860617) (lf 3959840795) (lf 9224371956933029675162) (lf 3195139)) (node (lf 123708011454621) (lf 35738289143840) (lf 53332622934048) (lf 3342701))) (node (node (node (lf 11074183301) (lf 12080472116) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 1958123)) (node (node (lf 3025491222364862709779) (lf 16913301604) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879686313) (lf 50583239802900) (lf 16712114357)) (node (lf 120409073885339) (lf 35738221977629) (lf 139103053766813) (lf 3277083)) (node (lf 55528894341157) (lf 581699) (lf 6913040483) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 139650862661696) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 15906480269) (lf 69826438291535)) (node (lf 10182836931262867980292) (lf 1532083) (lf 51682885648406) (lf 8523833403)) (node (lf 121506572181645) (lf 139101174472861) (lf 53332690034775) (lf 3326257)) (node (lf 1026915284316102788) (lf 125908377247941) (lf 8707908163813707907236) (lf 13087506460))) (node (node (node (lf 11342520453) (lf 2064451) (lf 11342520453) (lf 11342520453)) (lf 3154436111) (lf 14966972559) (lf 16040960209)) (node (lf 117110136283269) (lf 1098981675319574676) (lf 136904298930389) (lf 1139544861982818492)) (node (lf 2214830097) (lf 8523341871) (lf 123710025195735) (lf 3293515)) (node (lf 15503581351) (lf 98531217821735768159698950) (lf 1071984270166999206) (lf 14227767331))))) (node (node (node (node (node (lf 548869) (lf 876579) (lf 548869) (lf 548869)) (lf 26940786663461) (lf 1035945575865442498) (lf 66527500755045)) (node (node (lf 86321394720901) (lf 123159530176596) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 5436448785) (lf 130857723298000)) (node (lf 1237139) (lf 12819161239) (lf 1794139) (lf 69827176415294)) (node (lf 6510092321) (lf 17114341567) (lf 140202699612375) (lf 3195229))) (node (node (node (lf 4630618117) (lf 136350717116456) (lf 4630618117) (lf 4630618117)) (lf 792726454291169416) (lf 876635) (lf 16712016101)) (node (node (lf 2951695233922430500872) (lf 125359358771296) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 35737416572945) (lf 5839151123) (lf 2007219)) (node (lf 87970997764232) (lf 12685107355) (lf 53332555767885) (lf 3326211)) (node (lf 1008911880453062800) (lf 106115691421857) (lf 123710025212065) (lf 3342703))) (node (node (node (lf 1543577607) (lf 12885450816) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 6241755205) (lf 16980484325)) (node (node (lf 10403111059) (lf 16913317990) (lf 10403111059) (lf 10403111059)) (lf 12953460905) (lf 134705007206597) (lf 16443547829)) (node (lf 1286173) (lf 106115557187765) (lf 123709890863261) (lf 3326245)) (node (lf 99517413531813) (lf 1728707) (lf 486445941139456068) (lf 125353990062096))) (node (node (node (lf 7305658333200028598407) (lf 15033172035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 6375989319) (lf 17114718439)) (node (lf 99516339626131) (lf 33538661834773) (lf 999917878962176198) (lf 16980598971)) (node (lf 4228128795) (lf 7084401006900703232156) (lf 6510338135) (lf 3326269)) (node (lf 56627600613383) (lf 1026932878448541828) (lf 61029942616135) (lf 126454307012636)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683683) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277372964) (lf 5436399685) (lf 66527500754985)) (node (node (lf 112710479093893) (lf 15772319828) (lf 112710479093893) (lf 112710479093893)) (lf 16040452263) (lf 123709085573265) (lf 130857454665904)) (node (lf 1761431) (lf 12752044182) (lf 6376087635) (lf 140204511707358)) (node (lf 53330676293649) (lf 1144019871287689390) (lf 1144037465621479630) (lf 3318163))) (node (node (node (lf 9463472261) (lf 12080144436) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957384) (lf 1794253) (lf 1117020816129425576)) (node (node (lf 7674638256168252850316) (lf 136354475212896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 14698602707) (lf 1859795)) (node (lf 118757994446984) (lf 16845856923) (lf 12839366271999406604316) (lf 3293449)) (node (lf 811043) (lf 106115624304816) (lf 1013431976714764496) (lf 3309947))) (node (node (node (lf 4764917767) (lf 123158187999296) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 14832771277) (lf 16980484269)) (node (node (lf 29139004465171) (lf 2064491) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 9003002018649834406036) (lf 136905574121688)) (node (lf 2213753419977885646860) (lf 139100906021045) (lf 139103053717661) (lf 3309863)) (node (lf 125906229469349) (lf 6778626117) (lf 486445941139210276) (lf 16912613392))) (node (node (node (lf 2751537157) (lf 15435874371) (lf 2751537157) (lf 2751537157)) (lf 8707709976289488437388) (lf 14966989007) (lf 17114718383)) (node (lf 14295474325) (lf 32988906012692) (lf 999917328870719638) (lf 139105067180221)) (node (lf 6375612439) (lf 1564735) (lf 69825364451415) (lf 3211591)) (node (lf 11745435815) (lf 6912860231) (lf 468430992672604198) (lf 16912711708)))) (node (node (node (node (lf 1204359) (lf 13087604776) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 5436383241) (lf 7047258153)) (node (node (lf 1140973575) (lf 123159664394326) (lf 1140973575) (lf 1140973575)) (lf 8781505959783715618958) (lf 14027432081) (lf 1007667)) (node (lf 14563860629) (lf 4094124083) (lf 14832853203) (lf 1148555359906676926)) (node (lf 15100813469) (lf 35738221944865) (lf 53332690051153) (lf 3178861))) (node (node (node (lf 10000375941) (lf 123157382692916) (lf 10000375941) (lf 10000375941)) (lf 483375) (lf 1925327) (lf 876643)) (node (node (lf 1543675923) (lf 15301697636) (lf 1543675923) (lf 1543675923)) (lf 11879702673) (lf 51132995624981) (lf 16980582645)) (node (lf 6107144219) (lf 35738222026781) (lf 123709890977949) (lf 3178773)) (node (lf 29139809902597) (lf 106115489988768) (lf 1013431976446263456) (lf 92368640737296))) (node (node (node (lf 10134560903) (lf 15772155968) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 13758931085) (lf 130307497500845)) (node (node (lf 46731190509573) (lf 16913465464) (lf 46731190509573) (lf 46731190509573)) (lf 1482931) (lf 1761367) (lf 16712007896)) (node (lf 103914654638229) (lf 139101174472885) (lf 9298167940976811278492) (lf 3244331)) (node (lf 125905692565637) (lf 55531042086981) (lf 130307497435301) (lf 98966515908636))) (node (node (node (lf 92918464454791) (lf 1925315) (lf 92918464454791) (lf 92918464454791)) (lf 3288719375) (lf 16040714439) (lf 131407143362735)) (node (lf 99516339626117) (lf 103915996881045) (lf 136904298930391) (lf 1139548161054572732)) (node (lf 279240770828025870) (lf 69823350956079) (lf 6376054863) (lf 3195211)) (node (lf 15503532199) (lf 6912794631) (lf 127008828350631) (lf 12885426211)))) (node (node (node (node (lf 1089541) (lf 125355600674856) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 57179973910536) (lf 128108608659625)) (node (node (lf 927837190414786694) (lf 15772336214) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622097) (lf 5839167571) (lf 67076786634802)) (node (lf 10805747849) (lf 8254873627) (lf 1810525) (lf 3227907)) (node (lf 12953329809) (lf 292768064666468384) (lf 436900847076114464) (lf 3211631))) (node (node (node (lf 13221666949) (lf 15772057652) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 1679437) (lf 1925347)) (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 46734747664404) (lf 16980549861)) (node (lf 102265051635858) (lf 35738221912093) (lf 123709890928845) (lf 3244321)) (node (lf 55528894275589) (lf 680003) (lf 106993846205060452603936802) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 14227767363) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 1695823) (lf 69826438291503)) (node (lf 10182981046450943836164) (lf 1466515) (lf 47834259308566) (lf 8255135803)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 69825498701915) (lf 3277107)) (node (lf 1026919682362613892) (lf 117111747289221) (lf 9003056068993060733092) (lf 116558702215196))) (node (node (node (lf 11342585993) (lf 2064579) (lf 11342585993) (lf 11342585993)) (lf 7449468967) (lf 16040714383) (lf 16040960177)) (node (lf 7822230220957683957892) (lf 1098977826827436180) (lf 15101272277) (lf 2089087)) (node (lf 4362346525) (lf 11732696719620923932718) (lf 140202833862875) (lf 3342667)) (node (lf 127005338427527) (lf 127008023109831) (lf 1044962122311188646) (lf 14362001443))))) (node (node (node (node (node (lf 155655) (lf 1925155) (lf 155655) (lf 155655)) (lf 22542605918217) (lf 963883583311200390) (lf 7047274597)) (node (node (lf 95118293082253) (lf 125358553464916) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 6510223377) (lf 130857723297968)) (node (lf 14429642899) (lf 12752142502) (lf 6376104027) (lf 69826371108926)) (node (lf 35736342732817) (lf 140200686117039) (lf 140202699579599) (lf 3277149))) (node (node (node (lf 2483200005) (lf 16912810024) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957412) (lf 12175328519692063703106) (lf 15638241449)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11215841098488869093392) (lf 14430150867) (lf 2056419)) (node (lf 972865490509791368) (lf 16845873339) (lf 53332555767837) (lf 3350935)) (node (lf 303139) (lf 106115691323553) (lf 123710025113761) (lf 3252619))) (node (node (node (lf 2617319431) (lf 13087801408) (lf 2617319431) (lf 2617319431)) (lf 1925307) (lf 7315497029) (lf 15906676941)) (node (node (lf 14161207443) (lf 139653412798566) (lf 14161207443) (lf 14161207443)) (lf 11879653521) (lf 121510330671253) (lf 16443416757)) (node (lf 51129237069845) (lf 106115557187741) (lf 139103322218653) (lf 3162407)) (node (lf 95119098552453) (lf 1859779) (lf 486445941139456036) (lf 126453501706256))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 7449731143) (lf 16040911055)) (node (lf 117110136283283) (lf 29140480991253) (lf 999917878962176150) (lf 17114816731)) (node (lf 6375612443) (lf 9298023808194401697964) (lf 69825498701903) (lf 3244351)) (node (lf 56628003266567) (lf 1026937276495052932) (lf 61029808136231) (lf 10469859356)))) (node (node (node (node (lf 1106053) (lf 98967321215016) (lf 1106053) (lf 1106053)) (lf 468396903785332744) (lf 7047012421) (lf 7047274537)) (node (node (lf 918820095555379332) (lf 136353669906516) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226767) (lf 14027448465) (lf 129757943038128)) (node (lf 14429642899) (lf 104465551376534) (lf 8255135771) (lf 140204511707326)) (node (lf 10625756967207516209168) (lf 1581121) (lf 1144037465621446862) (lf 3162467))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 1925325) (lf 1925227)) (node (node (lf 7674638256168252850312) (lf 16913268832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702697) (lf 14430134419) (lf 1859763)) (node (lf 118757994430600) (lf 9224227824150620029082) (lf 12839352759550854397980) (lf 3244301)) (node (lf 1351717) (lf 106115624304800) (lf 8302034753247350751392) (lf 3342715))) (node (node (node (lf 4765048839) (lf 125357211287616) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 15906513101) (lf 15906480301)) (node (node (lf 46731190509587) (lf 2064619) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 9002984002601856041108) (lf 16712106216)) (node (lf 3394471143134332092428) (lf 139100906021021) (lf 139103053652125) (lf 3326247)) (node (lf 125905424130181) (lf 6778691653) (lf 130307766132933) (lf 139647641436176))) (node (node (node (lf 2751602697) (lf 15436636262) (lf 2751602697) (lf 2751602697)) (lf 1433647) (lf 16040730831) (lf 16040714415)) (node (lf 12147925125) (lf 29140413874196) (lf 123709622509781) (lf 139104127525053)) (node (lf 6375612431) (lf 4362592315) (lf 6376087639) (lf 3227975)) (node (lf 96218610196615) (lf 5302181895) (lf 495453140528185382) (lf 139648446742556)))) (node (node (node (node (lf 1597575) (lf 116559507521576) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 57179973926980) (lf 8121032745)) (node (node (lf 9961593105863934074886) (lf 125358687682646) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1450033) (lf 15101206673) (lf 811091)) (node (lf 10805764233) (lf 8254890043) (lf 14832853147) (lf 3162371)) (node (lf 106113677893777) (lf 292768064666468384) (lf 53332622934096) (lf 3244397))) (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (lf 483363) (lf 1794243) (lf 1007723)) (node (node (lf 3422724115) (lf 15772450916) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 51132995510293) (lf 16712114405)) (node (lf 10404369013426366930962) (lf 33539064504349) (lf 139103053766869) (lf 3326229)) (node (lf 55528894308389) (lf 1597507) (lf 1013430876934635680) (lf 98965710602256))) (node (node (node (lf 11208302727) (lf 136352327729216) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 139654620758136) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 52232641372183) (lf 2056315)) (node (lf 121508719763613) (lf 106115557073053) (lf 9298154428528259072156) (lf 3309867)) (node (lf 125906229436549) (lf 55531042021381) (lf 9003074085041039229124) (lf 105563585773596))) (node (node (node (lf 11342520455) (lf 16643981379) (lf 11342520455) (lf 11342520455)) (lf 7449485359) (lf 13893165199) (lf 9372022478413690945710)) (node (lf 117108525670533) (lf 846776247694688404) (lf 15101272279) (lf 1139548160517701820)) (node (lf 423372451980984334) (lf 8523358271) (lf 8523604055) (lf 3244363)) (node (lf 127004935774343) (lf 56630687948871) (lf 131407143297191) (lf 548899)))) (node (node (node (node (lf 1409359877) (lf 126455112319016) (lf 1409359877) (lf 1409359877)) (lf 128104447402121) (lf 647245) (lf 16712016103)) (node (node (lf 113261375774854) (lf 136353804124246) (lf 113261375774854) (lf 113261375774854)) (lf 35737416605737) (lf 6107603027) (lf 2056437)) (node (lf 14563942549) (lf 4501284810151336230938) (lf 53332555817045) (lf 3252619)) (node (lf 15100813457) (lf 35738289045536) (lf 53332622835744) (lf 3244399))) (node (node (node (lf 13221798021) (lf 136351522422836) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 5436448837) (lf 2056427)) (node (node (lf 10403094675) (lf 15435915366) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 50583239688212) (lf 16980549845)) (node (lf 119857237680274) (lf 33538661785629) (lf 139103322218709) (lf 3178789)) (node (lf 88253503491431971867082756) (lf 811075) (lf 15504023779) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 14228676692) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 5436465223) (lf 69826438094895)) (node (lf 10537312403) (lf 12550824083) (lf 51682885550102) (lf 13946306040904549089338)) (node (lf 8117288054694580748428) (lf 139100905971885) (lf 6510338139) (lf 3309875)) (node (lf 1026919682631049348) (lf 125907840311429) (lf 9003074083391570215076) (lf 117658213859356))) (node (node (node (lf 756683911430455428) (lf 17046683715) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449600047) (lf 1712209) (lf 16040927409)) (node (lf 1237015) (lf 9002857884217955877012) (lf 16711885013) (lf 69826438225983)) (node (lf 6509830173) (lf 12953575611) (lf 123710025162959) (lf 3211601)) (node (lf 15503515783) (lf 118211393151111) (lf 1071984270166769830) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136236fc6370dbd 0x15343f548db87e2 0xbdc352830091bb 0x3d40e8835d05ef) (w 0x237e16a830883a3 0x238607a81cb05ed 0x572471c49d09b5 0x922472c26104c6)) (q (w 0x1c121c0c381070e 0x115404848e78d26 0x1bec34f86f68123 0x1bee2b284de8def) (w 0x1392474c35305f5 0x183c20c48eb8b0e 0xa3418748ed87e2 0xd8c124838b0e1e))) (q (q (w 0x1782477c6f7069e 0x17ea2edc5db0d42 0x1aa438645e18d5e 0x191401e83e491e3) (w 0x1b8c37884c9099a 0x4f2479c4a90d7e 0xc940a140bf817e 0x136a09ec15f02c6)) (q (w 0x1a8c26548f58d36 0x1aa426644cb89a6 0x1bc2269c6bf0de2 0x23e635f88f78dc2) (w 0x23da47dc49d0975 0x210442188f78d6a 0x191441b48fd907e 0x191444348ff9082)))) (q (q (q (w 0x1b0446a49019122 0x16ec2f449038d76 0x241e37086f4920b 0x1362484c0f30999) (w 0x191447c490b893a 0x216442d884f121b 0x243440e490f9092 0x243640b8829104e)) (q (w 0x206a488c7ab0ee9 0x241a489c81709fa 0x1ae436649158d82 0x1b841af86f4922f) (w 0x246e34b85c89233 0x17f248ec6450bad 0x1ad4368491f83ea 0x248e34987009243))) (q (q (w 0x1b84379492589b2 0x24a63638908924f 0x922495c6051149 0x3cc3ee492d838a) (w 0x3ac092492f8faa 0x24ce15b82489263 0x1be249ac2c50769 0x210249bc51d0c82)) (q (w 0x223a49cc6bb0d6a 0x172249dc83f01e6 0x191437b493d8d22 0x250635586f2927f) (w 0x1afc44749438d4a 0x1afc41849458d6a 0x25260798892928f 0x1b044a3494b9086))))) (q (q (q (q (w 0x1d5c3c6877a928f 0x20fa4a6c23b084e 0xc2a4a7c6c10d6a 0xb6417d495183e6) (w 0xb141d6495381ce 0x255e0e282f692ab 0xc224acc6bf0de9 0xd5437a495b86da)) (q (w 0xcc437a495d8d82 0x8ec393875892bf 0x258625384cc8eb3 0xc324b1c3850611) (w 0xb74184496583e6 0x25a634c85c892cf 0x25ae1b086c10de9 0x20c24b6c6e50491))) (q (q (w 0x24be49780eb01da 0xbea4b7c6a50615 0x25ce363897185aa 0x6a4bac2590491) (w 0x192c37b487990f2 0x167a4bcc54f12ef 0x1b844b5497b8ac6 0x25fe1b082fa92fb)) (q (w 0xc324c0c0f90d7e 0xb34177498383da 0x261e1c48248930b 0x262641a81a11055) (w 0x262e44281a11091 0x26360ca81931099 0x12f24c7c6410ded 0x1b643824991893a)))) (q (q (q (w 0x265632286849327 0x146a4cbc6b10615 0x150c2d649998dc6 0x267634d84bc9337) (w 0x19da3abc7570475 0x1a94378499f88ea 0x136a477c8ef1343 0x1b044bf49a391ce)) (q (w 0x41400d497f85aa 0xed24d2c8810212 0x4aa4d3c19306b6 0x3a409749a98196) (w 0x1bae37586b29357 0x13624d6c69b05d9 0x6142cd49af8aca 0x109c488879c9363))) (q (q (w 0xddc1cf49118cc2 0x1c324dac1851367 0x1e9c38e49b78dc2 0x26ee00687551373) (w 0x26f61a6835f0491 0x109c00689b90eed 0x24b649682fc9373 0x13624dfc2d505f9)) (q (w 0xf3c25c49c18ac6 0x271624e89c09387 0x9224e3c6510bb1 0x17224e4c34f06c6) (w 0x1c9c39249cb836e 0x1c9e16c80c88e4b 0x12e44e6c6970b89 0x274616d86b2939f)))))) (q (q (q (q (q (w 0x274e25c83c90bad 0x9224eac1b70419 0x1b8c35949d785b6 0x276e06b84ba93b3) (w 0x1aec36749dd8a4e 0x6dc30a85c893bf 0x278e1bf83ae93c3 0x1b524f2c4870b3d)) (q (w 0x1b3c34f870d09c2 0x27a635a86ce93cf 0x175a4f5c3cf109d 0x193c21d49ed8c8e) (w 0xf0c346868708d6 0x1a3412f868493df 0x1ae427886cc93e3 0x27d6374824893e7))) (q (q (w 0x83a4fbc2970741 0x11fc2d049f98c2a 0x1c7c38e800c93f7 0x1c7e34d84ba8e3b) (w 0x213c4fec3cf097d 0xa2414083ac93ff 0x280e24c86849403 0x106238fc71f05dd)) (q (w 0x12b43754a05879e 0x281e1e788368dd7 0xc22504c7590f49 0xf9a505c1fb13ae) (w 0x32c25f4a0d807e 0x284616a82f8941f 0x1c0a509c1f10491 0x26ec11d4a1586da)))) (q (q (q (w 0x285e0e98a109377 0x109a3aac7550475 0xd1412447778eee 0xd741a582489433) (w 0x1aac193892c8697 0x1134342492d8c7e 0x28764ce82ee9437 0xbea50fc03b05f5)) (q (w 0x2140b14a2184c2 0x289632985d89447 0x12e2513c6950e09 0x1c5c0064a298a4a) (w 0x149c25d47178e32 0x149c47d47198fda 0x28b6293859a9457 0x137a517c3850e1d))) (q (q (w 0x18fc4fa4a3181fe 0x28ce370870e93eb 0x9fc33083711411 0x27e2504c7010e0a) (w 0xf842ee49f9836e 0x28de2ac84e6946b 0x2b251cc3c3080d 0xb341844a3b810e)) (q (w 0x28fe16080ac947b 0x290640c85631051 0x290e25582dd0d65 0x167a522c1f51021) (w 0x35c5154a4782f2 0x22844e288d89457 0x1a7c35a870d1122 0x292e29387ec9493))))) (q (q (q (q (w 0xe32526c0790151 0x11cc5244a4f8272 0x1b5436784f9080e 0x17cc03183c307d2) (w 0x13fc48b4a498bee 0x29262f98a4914a3 0x4a2529c54d0999 0x35c1764a558196)) (q (w 0x296606584ba94af 0x166a52dc17f0b35 0x129c2734a5d82f2 0x2986033812494bf) (w 0x29a531c5651361 0x2145264a658516 0x29a6192836694cf 0x137204ec28b0139))) (q (q (w 0xa941d04a6b81fe 0x29be35d86d294db 0x28624d8c56b1361 0x9841b44a1986a2) (w 0x29ce06384b094e3 0x1b5253ac5650b35 0x29e64588a778a02 0x1a7c3868473080d)) (q (w 0x29e41e186cf13ce 0x29242fb85f300c6 0x279e23585ae880f 0x1c1253cc4a7099d) (w 0x29f62bb8a7b86ee 0xbbc53fc6990b8d 0x1a3422786869503 0xa2e145809e9507)))) (q (q (q (w 0x18f443a8a730d65 0x137a539c63f0872 0x17a2542c3f10aee 0x1b3a543c4dd0d2e) (w 0x13d43684a898c4a 0x2a3635785de9517 0x1bcc355825905f1 0xacc1d94a8f84be)) (q (w 0x4cc09a894c9523 0x4d627d86d08267 0x187c3674a938d72 0x8f411f838c952b) (w 0x2a663398248952f 0xb5450fca1f1421 0x12b42bd84e49537 0x43c25784e8953b))) (q (q (w 0xf3c48d84bc953f 0x2a8e08788789543 0x2a961da825905ed 0x2a9e1c285810e21) (w 0x1322554c57711ad 0x233c50c4aab87b6 0xd5c1244aad86aa 0xf242ef4347868e)) (q (w 0x2ac615f8248955f 0x12f2559c2bf0769 0x76c17c4ab593d6 0xc2a55bc23f05ae) (w 0x58a55cc06100c6 0x19744a64abb84c6 0x1a5c2f64abd8cb6 0x2b0601f81da957f))))))) (q (q (q (q (q (q (w 0x17ea561c61f0da9 0xa241004ac58b7e 0x1ac44cb8309158f 0x2b2e02b812c9593) (w 0xc2c1848ab9158d 0xbf2563c10d09d2 0x2b36077812f0062 0xecc1da8383068d)) (q (w 0x9241a389e2959f 0x278e56782bf0566 0x2aca568c2b31431 0x103425c4ab386a2) (w 0x2b5632086f295a7 0x2b5e24e8a070979 0x16d256cc48b0b69 0x80256dc48b0afe))) (q (q (w 0xc241408add8212 0xfa43004adf860e 0x17cc1854ae18cb2 0x2b960868ae389d2) (w 0x2b9e0f080ff0615 0x2ba6096802f0251 0x29c2575c6b70da5 0x29c617e82fb0642)) (q (w 0xeca576c5011585 0x1aac17d4aef8502 0x147406586f515e3 0x1732579c4b9097a) (w 0xbec0d786ab15aa 0xe0c5584ad58602 0x2ac61d783b506fe 0x137a57ac1fb060d)))) (q (q (q (w 0xfa42f64af787e2 0x2bee1c2830695f3 0xbda57ec3c90b91 0x17e257fc02f0062) (w 0x19143794b018cb2 0x2c1637988ce9607 0x1372583c4f70259 0xa0c4ba4b0987e2)) (q (w 0x2c2e02c85fc92eb 0xbec18082d712e9 0x3cc2674301876a 0x2c3e2bb88e2961b) (w 0x2c4630086a70e1d 0xbe2589c3811521 0x1c3258ac6a10d5e 0x1abc17e4b178cca))) (q (q (w 0x129c5864b198d42 0xa1c3874b1b8d8e 0x16da58ec3810766 0x116c0494b1f889e) (w 0x1c96392800c9643 0xacc1d982910d15 0x2c962c084ea9647 0x2c9e2df86190bf9)) (q (w 0xc1a594c06f0839 0x2272577c38315de 0x2cae07f810d161e 0x2862596c1ff0615) (w 0x2cbe1da83b30706 0xe32598c3f10bdd 0x19941004b338642 0x2cd638783070cda))))) (q (q (q (q (w 0xda24c3c38b130d 0x75c17e4b378486 0x19643874b398d8a 0x2cf614683069677) (w 0x2cfe370838b0e1e 0xb5446f82890615 0x2d0e37282491683 0x2cca5a2c5bb0bd5)) (q (w 0xbf25a3c8df1682 0x16042734a219442 0x2d2e1b6830c9693 0xa041864b4d83c2) (w 0x2d464c388de969f 0xfc45a9c5bb0bd9 0xb545a382fa96ab 0x2d5e1c288de968f))) (q (q (w 0x2d6616a8b3f1379 0x1b425adc9f50e1d 0x14fc2664b5d8d76 0x9241c18a9096bf) (w 0x9225b0c3590692 0x2c025b1c3590692 0x90c1b54b0187d2 0xa1c519436b847a)) (q (w 0x1aac3874b6596c6 0x2da62df85f896cf 0x2d3e1c18b4f0765 0x27d25b5c033099d) (w 0x2db638987110cda 0xbf25b7c36d0e21 0x1ac432686451582 0x14fc48484cb09a6)))) (q (q (q (w 0x2ac2484c0f309fa 0x177a560cb2f15a2 0x2dc63788ad18d4e 0xc0435586390de5) (w 0xc061aa83af05f6 0x76a5b9c3cf1175 0x2425bac03704c6 0x17414540918072)) (q (w 0x27602e809c8517 0x101233bc63b0ced 0xf0c20444058786 0x17061e385c08813) (w 0xf8a258c3c50961 0xf041f243e38782 0xf9e1e083e687cb 0x195a205c3c30815))) (q (q (w 0x18ec4cf46578c72 0x28361e08a0c933f 0x2c6a4dfc6bb137d 0x3ac4744b1b89e6) (w 0x190e318864291d3 0x7aa0f4c1a903d1 0x6ac16941eb8352 0xf661dc83d885a7)) (q (w 0x6fa1fdc3bb07f5 0x18cc33141bf834e 0x198631986608cc7 0x7022dec6350b79) (w 0x69c0e141c1834e 0x246636089188387 0x28924e3c6bd138d 0x6445334a258d7a)))))) (q (q (q (q (q (w 0x28d63618a3494cf 0x2d52586c6c71619 0x1af45b84b558c0e 0x2a3e1af8a8e96e3) (w 0x24b24f7c24113dd 0x10dc479492d8d3e 0x2af63198abc91e7 0x2bca477c6e111dd)) (q (w 0x1b0456a4af38d82 0x1c8e391800c95ab 0x3238dc71b0019 0x1d4411d400d8e42) (w 0x8ee3a9823a8e43 0xb4a3a8c75d05a5 0x1dcc21342d38ebe 0x1d763ba84268ea7))) (q (q (w 0x109a3afc779084d 0x1df421347738ef6 0x1dd63c985bc884f 0x16f23bcc7910b79) (w 0x1ebc36f45bd8f1e 0x1b7e3d686de8ef7 0x1c823a3c7a90e8d 0x1ea43a947218f52)) (q (w 0x16f63d485bc8ea7 0x1c6a3bec7ab0f09 0x1eac11d471b8f56 0x1d763d5875c8477) (w 0x1d2a3a0c7a70e81 0x1e9c3b5474b8f4e 0x1dbe3d3876e8ed7 0x1d7a006c7a10019)))) (q (q (q (w 0x1e34396475f8f42 0x1cce3c687328e5b 0x1e223c0c78d0f01 0x1e3439147858f1a) (w 0x1dce3c687728e47 0x1d3a3a2c7690e89 0x1da439b474f8ed2 0x1d963b487648e6f)) (q (w 0x6a3adc7690eb5 0x10c400d476990ea 0xf161e2801a8863 0x6a1e0c3c10035) (w 0x21cc00d47898ff2 0xede1db801a8f1b 0x6a1e1c3c30035 0x10ac00d43c7878e))) (q (q (w 0x10de21b801a8857 0x6a3c7c8150035 0x217c00d479190d6 0x1e86423801a8f27) (w 0x6a3d3c87d0035 0x218c00d47a99102 0x1eb6437801a8f57 0x6a3d7c8670035)) (q (w 0x1ef400d47f9905e 0x6e3ed801a8f7b 0x10ea00cc0190875 0x5c21d40138026) (w 0x10ee35d8a9a802f 0x1de23bac1ad0ee9 0x6b42de4779835a 0x1f6e3608a8e8b7b))))) (q (q (q (q (w 0x23ca40aca0b0619 0xe8c5b2482f885a 0x217e34c82ee908f 0x1e82431c1b71501) (w 0x1732433c109020a 0x25a4175486b836e 0x1fb2439c1b710df 0xb3c4dd48758676)) (q (w 0xbb40da887d85a2 0xc40ed488185e6 0x282e17e8a2111e7 0x4c00b801910f1) (w 0x4141e04a819196 0x41443c4a8f8212 0xaec1b24a9b8212 0x1bdc378868f0dca))) (q (q (w 0x2d9631386bd0c8a 0xda25bbca71060d 0xbf42ec82d70c92 0x7343628b1905ee) (w 0x9a437a4b798c4e 0x28841b482fa96f7 0xbf25bec6ab0dd2 0xc225bfc1cd05b2)) (q (w 0xddc1cd4b81930e 0x2e1619d83a09707 0xc225c3c0d70979 0x3c43c74b898212) (w 0xcec5c14b8b81c6 0x2e3e1f88838971b 0x18845c8c6650d0d 0x12941f9871c9727)))) (q (q (q (w 0x1dca5cac4db09be 0x22f25cbc5750ade 0x72c17e4b99879e 0x1b045cec2d51737) (w 0x2e8630888bc973f 0x2df25d1c611110d 0x7cc1e24b7d8d3e 0x122c2d64ba5932e)) (q (w 0xf025d4c583174f 0x132c4948bab8956 0x2ebe3088836975b 0x25d25d8c6111175) (w 0x8b411583070712 0x7d433286210bc2 0x199431085e09767 0x424082878e976b))) (q (q (w 0x42408287f8976f 0x2eee0fa85fa9773 0x189c2df8bbd8cca 0x211c1c383b2977f) (w 0xe0c1d9484796c6 0x2f0e1e484d09783 0x1c0a423c847075d 0xa3c0534bc58cb2)) (q (w 0xec17c4bc78506 0x92455bcab705ae 0xed41d787db0506 0x2dd40b147db8602) (w 0x127c4dc4bc985ee 0x6bc2e449b98942 0x12e4065869705ee 0x15642764bcb897e)))))))) (q (q (q (q (q (q (q (w 0x2f3e4ce82ec979b 0x1bdc37a825f12d9 0x1ae427886d092db 0x78c0f289ba97a3) (w 0x2f4e37087109377 0x1f6e1aa86c10fb5 0xbec01d826503b5 0x1bdc37a86ab05f2)) (q (w 0xb5c55b82fa97ab 0xaf41588248956f 0x264e2ae8992857b 0x166a5ebc6a909d1) (w 0x15643864bd98abe 0x8325eec65917b7 0x12f25efc1a9034e 0x147c25c4be18196))) (q (q (w 0x2f962ae859a97c7 0x14744c74be78a3e 0x2f6628f8bd897d3 0x2a025f5c51d0b35) (w 0x2f4c23c8bed8b0a 0x1b9437a4bef9466 0x2f962908be497e3 0xf925f9c4550125)) (q (w 0x14dc5404bf5807e 0x1b8449386f508ae 0x2fe607d84cc97ef 0x4c00b80190f41) (w 0x4c00b87a897f7 0x147425d4bfd91a6 0xde61bc870497ff 0x69c0d685c71001)))) (q (q (q (w 0x300e06584cc9803 0x301622a803907c9 0x1c0a551c1111545 0x12e2603c27304ee) (w 0x1c1a604c3bd0772 0xaa4605c27304ee 0x30365ab88d88553 0x303e3a987950c85)) (q (w 0x304631882510886 0x273a609cb990971 0x18c46074c15879e 0x305e01485cc981f) (w 0x171a60cc2510c85 0x43c3d34c1b8c6a 0x69c1074c1d8222 0x1342f64c1f8352))) (q (q (w 0x9dc1388b449843 0x30962dd85c69847 0x12ec25f83d51371 0x11a42f44c279812) (w 0xd4c3f6446988ca 0xd544b84c2986aa 0x12c6104c2b8d82 0x30b6332868c9843)) (q (w 0x305a617c5bb0b89 0x26f417f4c178372 0x12043bb4c318d82 0x1b041aa8a109867) (w 0x111422485cc986b 0xbfc35586f4986f 0x30643ac879a9873 0x18cc3804c3b8c62))))) (q (q (q (q (w 0x1b6c3824c3d8c6e 0x11242e24c3f86e2 0x30e63608c389883 0x2242621c6650e25) (w 0x16ec6104c458d8e 0x312625384d0988f 0x7aa625c3350299 0x1bc23a3c7950e8e)) (q (w 0x118c3804c4d8c82 0x306a627c5670b3e 0xfc1e04c1b8c62 0x314e243841c98a3) (w 0x4c00c80170f21 0x315e240859e98ab 0xe7a62cc6650e29 0x1b046224c5b86e6))) (q (q (w 0x317607d87a6988b 0x1c1262fc1e10421 0x21545fd4c6186da 0x318e0d785cc97f7) (w 0x273a632c56b1125 0x1982633c43f0886 0xe7c4224c698f3e 0x31b63a581ea98d7)) (q (w 0x1722637c6db0e05 0x11442aa45b98b72 0x19ac4db4c71899e 0x31d6326892698e7) (w 0x92263bc6c106be 0x7841874c79956e 0x13b263ec0ff18f7 0x1a3a63fc715060a)))) (q (q (q (w 0xa7c3ab4c818c82 0x7ec2fd4c838532 0x5c3d54c858cd2 0x321e44e80190026) (w 0x1c42644c3830759 0x322e3708c77130e 0x2532646c1e1041d 0x127c25c4c8f987e)) (q (w 0x31e64de8c789923 0x1be2649c3770e0d 0xe045b64c958dca 0xacc1c08b5a992f) (w 0x19643804c99857e 0x327632c87089937 0xf9264fc3310735 0x328626684cf08a2))) (q (q (w 0x1bca651c01101ce 0xe341834ca58dca 0x32a62b588d8994f 0x1aec508843b03b5) (w 0x32ae33485fe8877 0x9244de864d0de5 0x32be00b8c50995b 0x13b2658c01307c9)) (q (w 0x15743b94af995f2 0x127c5f1455d8ace 0x234c00c8bfc97c7 0x129c27884cc97fb) (w 0x317e62f83069967 0x92265ac56b1459 0x234a65bc2bf0566 0x32e631d863f0e1a)))))) (q (q (q (q (q (w 0xe0265dc4870f7d 0x1aac17e4cbd98ee 0x330616483b4997f 0x1702661c2b50159) (w 0x39c26745c18c7a 0x331e25783c4998b 0x1c3a664c08902c5 0x152447c4ccb8cda)) (q (w 0x2d6421d4ccd8c96 0xd2c17d443b98ee 0x131c17f4ccf81f2 0x105c232859e99a3) (w 0xa7462d4cd38902 0x316e604885c853b 0x167a66ac45307c9 0x167a66bc4810ad2))) (q (q (w 0x9341534cd988d2 0x118c22f85e8854f 0xbf266cccd919b7 0xee420b4cdd835e) (w 0x7b41834cdf8776 0x338e2c284e499c3 0x2ef2672c49b0975 0x19642f54bbd8c42)) (q (w 0x17e420385fa99cf 0x138c51c44078dfa 0x50a271c06108e6 0x13e43684ce9818a) (w 0x33b60c58a2c99d7 0xd422c815b0125 0x56e05480af04ba 0x2a961c083511549)))) (q (q (q (w 0x1c12180c6c10601 0x19143784cef8ab2 0x33ce1c6830899e3 0x132a67ac5011241) (w 0x1af46784cf78a7e 0x211e1c2884699f3 0x1b425b0cb611561 0x3ac3e94cfb8a02)) (q (w 0x32663328c9899fb 0x15fc67fc0590811 0x2c2a680c4e709d2 0x191c2ed4b0b80ae) (w 0xc2c02b812a8c8f 0x341632085c49a07 0x249a683c10d09cd 0x19b45b183ad0cfa))) (q (q (w 0x7e41864d099466 0x343632686f69a17 0x18c14685f70401 0x344603c812e9a1f) (w 0x13a2369c61f0da5 0xd1a689c10d132e 0x102258ec357163a 0x13a42738d1588e6)) (q (w 0x1b5268cc4af1a2f 0xe041d74d1b8c4a 0x182c40f4d1d9566 0x4a402a812e9a3f) (w 0x2c6658c85dc9a43 0xbf4691ca2103b5 0x349e1ad87d29a4b 0x1342694c6530df1))))) (q (q (q (q (w 0x1b1c17d4d2b8952 0x34be1ab83aa9a5b 0x176255fcabf11b5 0x2982698c64903a6) (w 0x298625e841d0196 0x17ea699c6790e19 0x167a524c5f91492 0x176269ac1850aca)) (q (w 0x1e40924d378b7e 0xa4459e4d3981d2 0x34ee25384e8967b 0x2d52072c0e50f1d) (w 0x34fe1838d3d83c2 0x1a2a6a0ccbd1a11 0x2d9c57d4d4388fe 0x2a2635b8a889a8b))) (q (q (w 0xeb26a3c255181d 0x1d043bb425f84be 0x35261f8841a8e83 0x1c4c3888b3d13e9) (w 0xf3c2e44b3d930e 0x353629f86f69a97 0x285a6a7c0cb1441 0x44469d4d5186ba)) (q (w 0x27364e684bc9aa7 0x12ea072c0f501c9 0x133207ac5070a1a 0x1ae4286c4c9007a) (w 0x355e2df84089aab 0x31426acc1a10b61 0x356e17b82fb05b2 0x12fa6aec4bd10b9)))) (q (q (q (w 0x158c6764d5f8a4e 0x358e2b28a5a9ac3 0x16ca6b2c4fd1251 0xeec5354d67892e) (w 0x184c2e44d69877a 0x35b60e682f69ad7 0x35be1de83bb1381 0x4f24f3c57f13cd)) (q (w 0xeec26e408d811a 0x160c3894d71877a 0x4c1db4d738cd6 0x1af45814d758032) (w 0x2dfe3628b7e9607 0x106209fc193027d 0x35de1dc83bb0c2e 0xefc1dc81b71ad5))) (q (q (w 0x35e62f4886c9ad7 0x316a6bdc35b0ded 0x64c43287d90a4e 0x18026bec85d0342) (w 0x13744304d7f8ce2 0x360e1ad86f49b03 0x21b26c2c5d509a1 0xd643794d8796a6)) (q (w 0x362632986bd0dc2 0x272a6c5c6bf16bd 0x49a6c6c3bf0772 0x363e0748163005a) (w 0x13a26c8c48d0b69 0x4a26c9c4e708e6 0x365e2808d958342 0x16326ccc4f109cd))))))) (q (q (q (q (q (q (w 0x36762748d9b88e6 0x4926cfc6e50281 0x11442674da180fa 0x31c42664da3899a) (w 0x3696334868898e3 0xbea6d3c2a5073d 0xca43884da98d76 0x14f4265432d865a)) (q (w 0x36b631588129b57 0x36be272806109cd 0xe7a6d8c3ff09d5 0x13c46d74db3830a) (w 0x25e41f14db5894e 0x13d627a86cc9b6f 0x16da6dcc05f09d1 0x19942034dbb8922))) (q (q (w 0x173c36644078d42 0xf922e7c4d319ee 0x8b2366c6450c96 0x3b45294dbd80ee) (w 0x129c2798a538d7e 0xef45f081269b7f 0x147452e4dc18772 0x370e23f859694bb)) (q (w 0x36ba6e2c6a90de9 0x2c7c37b4dc78d52 0x100c0fb8b26963f 0x14742a08c5a83ef) (w 0x3726162868e964f 0x3226e5c3551269 0x41c07082d9095e 0x373e2c085ac9b9b)))) (q (q (q (w 0xeca6bac0171ae9 0x374615782270512 0x35d2652c6451949 0xa0c3454d7590e2) (w 0x37560858db09ba7 0x16fc2ee4dd78afe 0x376e2bd89989bb3 0x10626eec5831ae9)) (q (w 0xed26efc3b90776 0x15fc6ba4de18586 0x13644304de38af6 0x15f4373851a9bcb) (w 0x11b423787129bcf 0x132435486f09bd3 0x37ae35f844b089e 0x1b526f6c1a10b69))) (q (q (w 0x12b46d74def8c56 0x3c407183b69be3 0x37d61b0893e9be7 0x37de37083611605) (w 0x37e6347846f0d0d 0x18b26fdc66f0d0d 0x62c1cd4dfd8406 0x1dc03d83b69bff)) (q (w 0x380e0c2839a9c03 0x258607984f312c1 0x139a702c36d061d 0x3cc6ae4e07895a) (w 0x2194523812c9abb 0x12b427385591bc6 0x13aa704c47f021a 0x38246ba846b08da))))) (q (q (q (q (w 0x299c3ec4e09821a 0x35dc0378b870f76 0x73c0eb8813105a 0x11dc2ee885d076e) (w 0x1ab425384af07fe 0xef427384eb0d46 0x2bac43b810d0772 0x175c322887a94cf)) (q (w 0x11cc27486a30d5a 0x1eea533c10d14ce 0x121c3ec8e0b8322 0xee41dd8417145a) (w 0xb6c4ba4e0d82f2 0x8ac116830b061a 0x185c436881303ea 0x3702707c8710c16))) (q (q (w 0x1b0c2644dc19c1a 0x144c4328dc110ba 0x12b427385591bc6 0x383c7048a671aea) (w 0x299e0868aeb10ee 0x1b0c264854910f5 0x1b845534dc1894e 0x38264d484bc9bc7)) (q (w 0x370442e83b9077a 0xeda533c10d14ce 0xb7402b85dd0062 0xc2418686a50d5e) (w 0x384e16e830a9c23 0x21b440981f51c02 0x377c70ac60b0c2e 0xc2c0fa8d009c2f)))) (q (q (q (w 0x43470082dd095e 0x19c0868e169c33 0x299e575887714ce 0x26ba70bc56510c9) (w 0x21844d7c3bd0776 0x38764328a671c37 0x35de7008d771025 0x3cc416833b0735)) (q (w 0x13640b984bd10ba 0x32c42287d909ba 0x4ac0bc81a1032a 0xef41dd8d69025a) (w 0x387453388610772 0x1af459389069c3f 0xcc419d887b0fb2 0x38441b6816d0736))) (q (q (w 0x2c9c2bb887e964f 0xeec26c84dd1c3a 0x387c1de8a6710c2 0xef40658d5c94cf) (w 0xa943dd4b278772 0x5e40cf83a11026 0xbf40948331039a 0xb543628b2705f6)) (q (w 0x299e70e8a67105a 0x12f442e80e31aed 0x21140d081290196 0x38741dc83bd14ce) (w 0x35da533ce1f00ce 0x387c0338a67020a 0x35760fa822a94cf 0x299e5338aeb10ed)))))) (q (q (q (q (q (w 0x3822681c1091a05 0xee41de8ddf00ce 0x144c2398d749aef 0x370426484e909ce) (w 0x21726e0c10d094e 0x299c3018dc11aee 0x385c26c4d77821a 0x1bc09687bb033e)) (q (w 0xef41dd8ddf00ce 0x299c30186271026 0x21845358d7710c2 0x299e1de83bb1aee) (w 0xeec07f810d1b01 0x1af443d4d77877a 0x18644364a6794ce 0x35a66b488609b03))) (q (q (w 0x21ec48ec6bd1239 0x4926e0c6190b7e 0x38547074e098196 0x38462bb84d89c1f) (w 0x218270ac3bd0776 0x67c7044e179c22 0x31aa70ec7bb097a 0xc340bc8d7d06da)) (q (w 0x1d32635c4b3024a 0x28c0f480710e5a 0x31ac00480050412 0x337c06581e104fa) (w 0x19c25e85ed0bd2 0xee41de83bb1bbe 0x33c2002c60b077e 0x198a004c6bd0dc2)))) (q (q (q (w 0x3184186420984fa 0x33c670d88648e5b 0x217470dc4fd09e6 0x35dc5338e1f800a) (w 0x17b26e0cdc110da 0x13e46784e2183c2 0x299c6e088770a02 0x33c60fa8d8694cf)) (q (w 0x13fc3684d8783c2 0x3132711c6b91b83 0x1a72626c5c50a3a 0x101c3674e2585ce) (w 0x133c35f887a880f 0x26bc43084f3094e 0x4b452e84c89c4f 0x37cc55c80590d4a))) (q (q (w 0x139c27485591c4e 0x218408684f3094e 0xe141864e27935e 0x20b44bf87d89c53) (w 0x35ac29380cb10f6 0xee41de8c5b097a 0x33c44094c5b90ba 0x78430883bb18b6)) (q (w 0x89414b8c6a99e3 0x12f42e480cb035e 0x204c18582dd1c02 0xee41de8c5b19e2) (w 0x389c308885d077e 0x21a44d78861021a 0x248443d4c5b94ce 0x218462d887709f2))))) (q (q (q (q (w 0x33ec4324c5b935e 0x36346d64c6b98b6 0x20b4533860310d2 0x140436a8c6b0d76) (w 0x21a2635cc5b10ca 0x31ac43b8a670c22 0x36366bb812c99e3 0x2e146ef80a319bd)) (q (w 0x65442287bb0fb2 0x21940bc81a1033e 0x19c6c640a398b6 0x363667880a31bbe) (w 0x4926d6c6b10611 0x28c6bb806717c2 0x13f442e86111bbe 0x316c43283b9077a))) (q (q (w 0x299c4348c6b10ee 0x1afc26440a39b1a 0x14fc47c4be18a7e 0x31ae0fa830a98b7) (w 0x363607986c705f9 0x389e17e86c110f5 0xee459385c9035e 0xb545338869077e)) (q (w 0x28e67880a3105a 0x4a45a881a1168d 0x3634510803f151e 0x28c43880f30d8e) (w 0xf40954a6785aa 0x386403f4b278066 0x2c9c0958129033e 0x21fa678c0a3021a)))) (q (q (q (w 0xcec2608b491706 0x65442287d901fa 0x20b409681790342 0x54051810d164e) (w 0x15c02c8d128983 0x38ae216858c9c33 0x361a716c62b14a1 0x2d445a34d878776)) (q (w 0x67403f4e2f9442 0x2c9c09581291c32 0x38ce0d08ab09c63 0x21943dd848719bd) (w 0x180c7074e35833a 0x114c2be8ddc9c1f 0x14fc37088f90e22 0x38de0be8b8c9bbb))) (q (q (w 0x38dc3ec8dbf1c2d 0x21ec70bc3bd0776 0x9a44c38ddc9c73 0x38e443f890711f2) (w 0x21c429f8a67105a 0x21ec70d86bf0146 0x35d42c28de494cf 0x1bc42ac847908a6)) (q (w 0xef41dd8bd30e1e 0x21ec35f86e10146 0x194c2e288689bbb 0xe6c19886f90c82) (w 0x37741b68987030a 0x1afc1df83b910e2 0x21ec3708a6710ca 0x19643388d789bbb))))))))) (q (q (q (q (q (q (q (q (w 0xe6c2ac836d0e2a 0x1f640c5833b0b36 0x152429b854d1aea 0xeec3708ddd0a3a) (w 0x21ec5338865077e 0x299c70b887e94cf 0x3cc7174a6790f6 0x21c4533882d05aa)) (q (w 0x299e43d838f0d7e 0x35d26bcc0f31855 0x13346d184730a6e 0x13cc25384e709d2) (w 0x38d26bac87b0d7e 0x37cc70c812d0982 0x385443084f31aea 0x21ec53388451af2))) (q (q (w 0x97e12f89268983 0xb6c1468b630492 0xe145198309061a 0x299c42284c110fe) (w 0x130643d86bf10e2 0x21da533c4ff1241 0x13043018a511c1e 0x346c1f344c19aee)) (q (w 0x13040518d75964e 0x14044d788649bbb 0x26be6b880ff1bba 0x35d26eec61f13d1) (w 0x26bc430810d09f2 0x9224d7c4c10146 0xc2c18682db0522 0x35d643881f50392)))) (q (q (q (w 0x32c2ca8e0d0249 0x19c25e84b919be 0x21741dc83bd1bbe 0x26bc43b8e0f0982) (w 0x37ce28e86f89bcb 0x38360518a8f1bc9 0x377c033806f1c39 0x21dc1dc83bd1c1e)) (q (w 0x377e260885d135e 0x383443280a3151e 0xb74700822a9c1b 0x7d42fd830b1aea) (w 0x28c5478e0d1026 0x377c4094d758b7e 0xcc01f8d5d1bbf 0x21926bac0a31aea))) (q (q (w 0x35d66bb8d751bca 0x379616a86c505f9 0x26bc43b8e1f0251 0x383615283969c03) (w 0x67c3ec87bb0296 0x382a707c179032a 0x149c1cf87d9054a 0xdb44228e0f10ca)) (q (w 0x380418681791afa 0x12e42f680cb03c2 0xeec3068d77097a 0x21741df83b9077a) (w 0x35de4d788770982 0x1b140e680e105f9 0x8ac3058e209afb 0xefc1dd8033007e))))) (q (q (q (q (w 0x204c4d788770146 0x38066ba886d1aee 0x21b47008a8f0009 0x26bc43b80a31aea) (w 0x189c002c4c110ba 0x204c6bb8d809aeb 0x35a2002c0051aea 0xf40078b2719e2)) (q (w 0x28c260800507ce 0x4646c3830a99e3 0x21a44d788770c22 0x35a600282d519e2) (w 0xef41dd8a6b0249 0x141f3803d0066 0x377a6bac0a30982 0x21846ba81191ad2))) (q (q (w 0x4926b4ccf109ee 0x3fc3ec8d75832a 0x35a44168d71170e 0xef467884f710c2) (w 0xf4019885d0772 0x28c260800507ce 0x121c16387ba8fb3 0x18446c38cdf044a)) (q (w 0x21dc5068d6b1026 0xf9c0198869135e 0x219405184c1000a 0xb5471347bb8fb2) (w 0x283401e87bb105a 0x1304051800507ce 0x28e2c0870c800b 0x1d321f3c58318e5)))) (q (q (q (w 0x1762260c4890f02 0x7346f247818c92 0x4c00c87928f77 0x1e4a3ecc88d002e) (w 0x331a4d7c0e101de 0x283627584e70806 0x2bae31284f915d5 0xb5e0e682d705f1)) (q (w 0x1a1a499c2ab1265 0x1bdc4e48669055e 0x7c4157822c970f 0x331e33285fe98e7) (w 0x76248bc4fb122d 0xd843eb4cdf807e 0x17b413e81e899e3 0x16fc48f4d698bd2))) (q (q (w 0x9244e48c949ae3 0x34406c8724992b 0x12ac07387269aef 0x14cc2568dda9b03) (w 0x376e4c38a329b0f 0x9a46efc3210491 0x26a700c6f50de2 0x16e04e830d00b6)) (q (w 0x26e01d802f0449 0x338a04ec87d05d9 0x60c2cf487d895a 0x3bc5104ce3890e) (w 0x383e28181289c17 0x385608684f709d5 0x2bba6b8c61d1ae1 0xebc1a38b1d0d56)))))) (q (q (q (q (q (w 0x90c1b34aef870a 0x15944714367847a 0x385e2b188e2963b 0xddc09b80a102ed) (w 0x1b7c39d87b31366 0x1f443b9875f0322 0x28b45ec845f0882 0x1a7426c8d350b36)) (q (w 0x6b400581ab093a 0x159440287f7046e 0x15dc1bb89a28017 0x8de24e8b088143) (w 0x1cee4008b551005 0x1e243fbc0ef1671 0x201616a8109020a 0x17b270dc25b0449))) (q (q (w 0xdb41cd4e1d87e2 0x33861c18ce09c3f 0x127430f88db1005 0x33ac3fd87fd0aca) (w 0x388635d89df1c46 0x38726a7cd4f0975 0x1ffa70ec1ad0352 0x388635d8e2119f6)) (q (w 0x2712713c6bb19f5 0x4342744e2f87e2 0x2b965728ac69c6b 0x102271ccb830fe9) (w 0x3ec5cd4e3b8afe 0x5f41cd4b9b8d8e 0x38fe2c08e149c7b 0x39060d681a71a95)))) (q (q (q (w 0x1fec1e48b1b0ff9 0x200c72085c91c3a 0x69c31386211002 0x1f42721c603035a) (w 0x4241854e458a4e 0x391425f4e4783e6 0x10445a380cb01d6 0x201430c88030bda)) (q (w 0x1bf440586c1035a 0x69c0d4820f071e 0x391672187f10c06 0x3914724ce411001) (w 0x15ac4734e458c06 0x42425d88df06da 0x3bc3e887890a4e 0x30ac47480cb01c2))) (q (q (w 0x1b0416a8e450fea 0xcc45c14e459016 0xbec726c18b1c97 0x35e407987d10fea) (w 0xb5472287fb1302 0x31e24c0c80b0d82 0x2d6459f8c771606 0x1b8436082d5100e)) (q (w 0x390c4058981101a 0x201c0d08b609303 0x31e64c087ff1016 0x18644018ce70d15) (w 0x24243fd8e490c8a 0xa5c15287b3092e 0x180c0d681a917be 0x26043ff880b0d82))))) (q (q (q (q (w 0x24261018c790fea 0x24264848e430fe1 0x1e224c0c0ef173d 0x30025cfc109020a) (w 0x26044054c018c82 0x96c6ef4b9f973e 0x72c03d82f7045e 0x1b044054c79900e)) (q (w 0x377e16a82fd19cf 0xca45a386a30191 0x7145a8824906fe 0x201c63c87891bbe) (w 0x7cc46f8b411212 0x31e616a8b9f0616 0x377e07080ef0f11 0x2e7c18581f318f2))) (q (q (w 0xbc1154b9f85aa 0x15dc4d14c798396 0x390e1b6838b101a 0x7ec40181a916a9) (w 0x20144008e43060e 0x2d0407f810d0ffa 0x7ec5624e4385aa 0x391632085c6958b)) (q (w 0x1fc26f9cdf30971 0x38844048b9f0c2e 0x39262b58a5a9c43 0x38cc3ff4e4f8a4e) (w 0x28645ab880d1c9e 0x2ba719ce43100e 0x12fa728c497033e 0x39443ff85270822)))) (q (q (q (w 0x38cc3fa82a50f66 0x1fec3e888030bda 0x3cc07581ff00ba 0xa5c0d680cb1bbe) (w 0x6a4107806717be 0x2e7c3f88e21034e 0xbea719c2d50616 0x1fd41cd833119ce)) (q (w 0x1eca729c179033a 0x38cc0928e5300de 0x19c16a88df06da 0x38840d381a9041e) (w 0x200a719cb9f0fe2 0x2844068e1d1722 0x339c4b84b91852e 0x19045c887f51432))) (q (q (w 0x20046ef87fd0b8e 0x3fc4028109021a 0x6b40d388071c66 0x38845ef8e431212) (w 0x136a402cb9f0fe2 0x169409449099246 0x248e70c812c8b4b 0x25825c8c64b124d)) (q (w 0xbf25cfc6c10a7e 0x643c44bdf8d62 0x377e0098ce7802e 0x28ca710c1d31449) (w 0xcc437c4e338cca 0x394e35d8cea9c87 0x395632c85590e25 0x32aa72bc45307c5))))))) (q (q (q (q (q (q (w 0xd1416b4cab83e2 0x10342cb4e598d8a 0x2acc5898a189cb7 0x11d451c4ab39a3a) (w 0x1dc0924b138bf6 0xb743c44d1d8212 0x3474092830b00f6 0x3fc37d4e5d83ea)) (q (w 0x13541f4840b1cba 0x182c70e440b9a3a 0x387630b820e8df7 0x8ba0cbc1970761) (w 0x1e24124807b038e 0xb6c0f981ed1266 0x201c184830d05ba 0xfa453543b1870a))) (q (q (w 0x189430f873a94d7 0x1844720473b8352 0x33e472fc8011cbb 0x12ec06b87d09cc3) (w 0x20143f9851d0a8e 0x3996198898e9cc7 0x1b5c4058e631cc1 0x12740d681ab0d3a)) (q (w 0x200c6b888009cc3 0x102e37d8e5d0816 0x1bee09280ff1639 0x102e3ff840b1011) (w 0x69c0d480671c39 0x202420587f10df6 0x102e4048e610ffe 0x5e40c9800b0fe9)))) (q (q (q (w 0x69c0d582ee8017 0x32c37dc8050fe6 0x27743e8800b0816 0x1fcc24e8e610ffe) (w 0x1b3a005c809100a 0x202c00586b50e76 0x102e2a386f48017 0xbac06b83310fa2)) (q (w 0x1fcc0d381ab05de 0x15343e8473b900a 0x2c76198833b0dea 0x1fca70ec6a909a1) (w 0x2c7635f8805163a 0x2d7a730c66d16c5 0x1afc27e853f1b8a 0x1fd41c08d089b8b))) (q (q (w 0x1b844938b1d0c9a 0x398e19886bf100e 0x64c2cd814b0fa1 0xcc44038ab102f2) (w 0x19042e588009ccf 0x134437b893f0792 0x2c743e886a90a9a 0x158c73387f50676)) (q (w 0x6b40d38e63101a 0x1afc19888050fe6 0x32c405800b0ff6 0x69c0d582eb05de) (w 0x16da2e5c8050fe6 0x6846ac8b1d88da 0xcec22987f5002e 0x1b8c3c487d117c2))))) (q (q (q (q (w 0x3c407680e30d52 0xcc46e28d4d0dea 0x1afc40287f3100e 0xbac731c53f09fa) (w 0x69c0d585cb0ffe 0x1fcc00587fb1016 0x1b6434e400b900a 0x39a6220852e8b97)) (q (w 0x313c22f86931381 0x45c7098788989f 0x7d41168dbd00f6 0x101a735c2c50c42) (w 0x185472044078c3e 0x39b627c86d49c83 0x39be00587fd0c56 0x39c60058e6d0ff9))) (q (q (w 0x39ce35186a5158d 0x39c43128e411001 0x1fea720ce6f0fe2 0x2c3fe8e4117a2) (w 0x15ec6c78ce69c83 0x1ff44038547032a 0x1af472f4ce78016 0x1afc3fd8e411012)) (q (w 0x39be03d812e9cbf 0x377a738c10d0251 0x39744044ddf900e 0xcc45f44e759c82) (w 0x2c08687fc97d3 0x15fc58f8ce69cef 0x1f442738547032a 0x1fec39d80d70d52)))) (q (q (q (w 0xbbc00587fd1cc6 0x1fcc0d382eb0662 0x19da39dc1ab100a 0x2c7e343868f08de) (w 0xe0c1bf82490c9a 0x7b45b14ce7900e 0xec467383ad061a 0x26a21d8c807058a)) (q (w 0x183460f82ef00ce 0x6ac40183b10fe2 0x202440287f3034e 0x38c426743b19c82) (w 0x32c06b87fb094e 0x2c3fe88050fe6 0x1f441d88e6b05de 0x201c0d58b610326))) (q (q (w 0x397c40287f3034e 0x201e52a86fa8763 0x1e2467184af146d 0x1fc40958e1900f6) (w 0x6441cf87b3054a 0x1ffc3e8880702f2 0x32c175873b0676 0x1fcc0d381ab0df6)) (q (w 0x1fd400587fd100a 0xbaa39dce5f0762 0x377c32589270662 0x69c0d585870b0a) (w 0x20143f9800b0ffa 0x1ece1bb880c8f13 0x1fd439d8e5f0f12 0x2f4c3d947898762)))))) (q (q (q (q (q (w 0x1cec1d887f506da 0xf8a1d8ce770f12 0x175c2a7873b807e 0x1a9c35e86f70bb2) (w 0x1f4417583311606 0x200432286fb01ae 0xec427987fb1cba 0x2c3fe81a70356)) (q (w 0x20143f98e411012 0x19343328dda8763 0x192c248868e8df7 0x1ece14b89a68f13) (w 0x1bca3f8c4af1749 0xcc43548b031802 0x39dc1758e5f09ce 0x2c3fe81a70356))) (q (q (w 0xec430188050fe6 0x1aa457c8802900f 0xcc44008b030c32 0x6a408682eb1cea) (w 0x1fcc0d681a70356 0x1fec1d88603100a 0x201c00587fd09e6 0x67c24b85b48353)) (q (w 0x1afc2778b5e835b 0x2fac49f43b1894e 0x39d440081851007 0xcec3e88dbf0ff6) (w 0x2c3fe88050fe6 0x1f4619881a90ab2 0x15643e88e670fe9 0x202c17582ef0352)))) (q (q (q (w 0x6ac40287f3034e 0x6ae3368a32834f 0x5e40d083311c71 0x192c24885b70dee) (w 0x15ec4068ddf0a86 0x1ffc27b85810afe 0x1ff440581a9034e 0x1b0c602400b8016)) (q (w 0x150436184cc834f 0x1de61df87788353 0x16f23bac3bf0ee9 0x1ad449343bf877e) (w 0x1f4635c8cb28b7b 0x26ba3f9c4a71b31 0x1b1c4b047f581e6 0x1ff63028b528ff7))) (q (q (w 0x311a3ffc6051689 0x1b146a848018c0a 0x201e2268dea900b 0x2fe2404c6bd1949) (w 0x1884639480b8d8e 0xb5e36282d6901b 0x20ba4b0c6211955 0x1b845be482f8a6e)) (q (w 0x26be3028c249353 0x346251bc6c71945 0x60414e4af9802a 0x2d4e0798bac853b) (w 0x333a5afc6bf17ed 0x1b045ea4b7d8d8e 0x2bbe0c98aee975b 0x2e1a5eac6c11959))))) (q (q (q (q (w 0x10cc2c74b878c42 0xb646be458b8b16 0x28de2558a368b1f 0x35025fbc44118cd) (w 0x4347184bf98d82 0x183430988b29803 0x307e0e28c34980b 0x311e28f8525084d)) (q (w 0x37d24e5c5bb1395 0x646574c678a8e 0xd84578896a98e7 0x3e635f854d01f2) (w 0x272a4b5c6171a3d 0x389425e4af18c0a 0x11c60789b90db2 0x106422182550042))) (q (q (w 0x17142e487fd082e 0x8600586050b76 0x21cc4e18be910d5 0x1c325f4c6110887) (w 0x328e34f86710b06 0xbba652c79f0cc5 0x12744e14cab837a 0x1934160868e995b)) (q (w 0x32ce5ff86f0995f 0x27a2667c5470fad 0x24fc5d68ce78c56 0x283c4bf4d1986c2) (w 0x21244ef862513d6 0x283e68c851d0a9a 0x34666568e531095 0x189442788490a3a)))) (q (q (q (w 0x216c32d85e89a3f 0x303c37883ed0dc2 0x17242e281b30c82 0x148c29585bb108a) (w 0x21244f58d1f1a32 0x180c50787d70d6a 0x187c428862b1022 0x1bda507c625109e)) (q (w 0x1ad409a445388a6 0x1ad46e08a0e826b 0x114439d4a0f93be 0x12f46bb8c469a33) (w 0x1b3a68fc00b1386 0x174c1f24d418c56 0xf126a8cda3007e 0x1ac40188a0b00ee))) (q (q (w 0x36661f885e89afb 0x22dc62a4ddf8b76 0x37ae37086b298ab 0x37d6326835f0ded) (w 0x3896299854318a9 0x19b41348e0116d9 0x192c62a857d136e 0xf9c71289070de2)) (q (w 0x6b2712c6e1116e 0x12ea718c58109ee 0x7cc1154e398d2e 0x41c3d44e4180ee) (w 0x184c4144e5d8216 0x5400780fc9cbf 0x399e25684ec9cc7 0x2c38b873501b5)))))))) (q (q (q (q (q (q (q (w 0x39d612681c29cd7 0x4a2688c0ef1a21 0x363273bc10701c2 0x348e07986c71a46) (w 0x39e627e81a1025d 0x89273dc2d51735 0x28644998e7d851a 0x15542684e7f8c76)) (q (w 0x3a0621584370782 0x228a741c3e509a1 0x2aca742c56b0aca 0x3a1e7428565113a) (w 0x1b1c08481051d01 0x3cc73d835306aa 0x23147438af69d13 0xb146de86211142))) (q (q (w 0x3a2425583c500be 0x3fc1aa84f31cf6 0x7bc5564dbd8232 0x1dc09283a9044a) (w 0x73417e86b11d02 0x39ec07986c70b1e 0x3a1e6de835306aa 0x10d431c84990d15)) (q (w 0x8940f78a19085e 0x49473f819d0752 0x1ac416c8e8100ee 0x39ec07986c705fa) (w 0x39fe1a9834506aa 0x2312744c355119d 0x7bc1864e8b95ee 0xd543638ba51d02)))) (q (q (q (w 0x39ec7448a1906a6 0x3cc6de8125074a 0x10b428b8e82974b 0x36062558d810282) (w 0x39ec07986c7174a 0x3a1c6de8353068a 0x36063638d80974b 0x3cc3638d7d1d01)) (q (w 0x39fc5d280771b02 0xd141a98dbd1d0e 0x2e9673d80f306aa 0x25c26bece850b35) (w 0x2e9607986c7174a 0x25ca6c0c5bb114d 0x7bc112497381e6 0x39fe08c830c9b7b))) (q (q (w 0x2cbc741c38303da 0x25cc1a289331432 0x4aa4b9cba51156 0x25cc07980770212) (w 0x24cc6de82489433 0x31c4740843900ee 0xd141a986b105b2 0xbdc17e835106aa)) (q (w 0x25cc73d80f30d8e 0x2e961e28e80965f 0x1b1c17d86b11941 0x7344b98e7b01e6) (w 0x28dc5d24dbd965e 0x36f41aa83531432 0x39ec4b98b2f039a 0x1ec24b9c0f30d8e))))) (q (q (q (q (w 0x2a6250cc17f0306 0x31aa54cc6010c76 0x9543214b2f8d4a 0x2e9634b85c90b8a) (w 0x5c00980190f79 0x2c742d84dbd8f92 0x3a062a386f8963b 0x16ca743c58109d9)) (q (w 0x2f82744c4910a8a 0x2dfc51b4e8d89de 0x18c2754a3781ce 0x1642754b7f80be) (w 0x15fc2734e8f80aa 0x2a7c08784091d23 0x15b43804e93802a 0x194c3784e958db2))) (q (q (w 0x1a8435684d09d2f 0x167c220859a9d33 0x28260058a089d37 0x2af2099c00b0265) (w 0x2c4404abd8016 0x26ee00589ba9103 0x3238bc00b0e2d 0x2c38d400d8016)) (q (w 0x26e600589b88e37 0x1c72392c00b0e49 0x2c391471d8016 0x1d5e00587568e47) (w 0x1d523acc00b0eb1 0x2c39047558016 0x8ee005823a8e43 0x309a5cac00b1729)))) (q (q (q (w 0x2c6474c278016 0x2536005894c991f 0x30ea641c00b1905 0x2c04e4c3b8016) (w 0x2e0058d76813b 0x25326bbc5130b11 0x13cc44f4e9d8902 0x13e44414e9f89fe)) (q (w 0x1ec54d830a9d43 0x35760fa8d5d0bc2 0x1e1a751ca2705d9 0x3a9e7348ea58ebe) (w 0x380a754c5130b19 0x1d340f44eab86ee 0x3ab605a8c210e46 0x3a8204bc09702ed))) (q (q (w 0xc2a750c6c91d3e 0x18742fd4eaf8bc2 0x2062758c5bf03ea 0x1f32759c897036e) (w 0x7b41244eb5890e 0x3ade35586e50616 0x3ae60e087230e85 0x7a275dc6b71a81)) (q (w 0x166a75ec7550e96 0x1eba75fc55b0a3e 0x22ac00c8013002e 0x3b0e39284269d83) (w 0x3b1624083eb082d 0x3b1e257810f09cd 0x154a229c45108a5 0x3b2637986f70dc6)))))) (q (q (q (q (q (w 0x28ca765c1b705dd 0xc41134e619cc2 0x1aac4d04ecd845a 0x68427b85b69343) (w 0x9ac13481629d9f 0x3b4e50985fe9da3 0x3b560858e8f024d 0x1ac476bc10d0611)) (q (w 0x297e0868a5e9db3 0xbac17680271d71 0x15cc1f584d89d73 0xfcc00587748ae7) (w 0x90c1b24edb87e2 0x2d47354edd847a 0x2e040f689d69cd7 0x113c2d749d7861a))) (q (q (w 0xcec52b4edf88ae 0x3b861e58ec294af 0x18f431d861f1491 0x3b8c28088aa9dc7) (w 0x3b9635c8a949dc7 0x2782561cee31585 0x1802771c2ef0d32 0xb144114ee783ea)) (q (w 0x18fc35e86f29dd3 0x1cec2ec4eeb8c72 0x18f431c842f0bae 0x3bbe1c288d29ddb) (w 0x233a778c6171dd1 0x3bce31c851d0dee 0x18e431f86bf0de5 0x3bde02c8a389deb)))) (q (q (q (w 0x17ea77cc5db116d 0x78445b8efb8c32 0x18ec1098211036e 0x6dc1094efd8c7a) (w 0x36f40378efc9dff 0x3bc416288230592 0x10e421a842f052e 0x2c3277ecac31196)) (q (w 0x348417d8d5b0d62 0x17e2586c6c701e6 0x18f431d85fb00c6 0x7fc55c86009e03) (w 0x1da2781c63d0c76 0xbec3598f058186 0x3c1e31e863f143e 0x3c1c784c6c1119d))) (q (q (w 0x3bf441e83a31e06 0x3bf677e883d05aa 0xc2a781c10d190d 0x1b043794f07821a) (w 0x32e2785c6390c7e 0x3c3621c84350b12 0xe8c787cf0b119d 0x3c4e08589229e23)) (q (w 0x3bac10981b718a9 0x4240968067119e 0x10e421a842f0c1a 0x3bd677a88ce9e2b) (w 0xe9c14b8f151dd1 0x20f477e88c10746 0x4147094f119e22 0x4b405e812e9c27))))) (q (q (q (q (w 0xb141008e129e2b 0x3bf41228f110ed2 0x41408487689c27 0x15c11182009e23) (w 0x1a94788812d0616 0x384c46586d50da2 0x88e77e83a7048a 0x15dc57480ff15ed)) (q (w 0xe1408688d3113a 0x88c5748efd1182 0x38444694223874e 0x223424e83f1070a) (w 0xb245014e119dea 0x18e421a842f0c76 0x384464384f71c27 0xe8c21c8435085e))) (q (q (w 0x38461118efd1182 0x233a774c60d1dd1 0x1b243168f179dd6 0x31547798cac9e33) (w 0x13e4312888d113a 0xb1478c88cb09fe 0xe8c21c8435085e 0x88e70882231dfa)) (q (w 0x3b021d1c6a309d9 0x13ec7764e118ad6 0x1adc31286d51c26 0x3bf629385a09c27) (w 0x84c20e81af155d 0x3c0a557c63d0c72 0xf24186841907e2 0x8440d781e10bbe)))) (q (q (q (w 0x10e421a842f0426 0xa5c037863d0c72 0xb246de88230446 0x3ba42178439086a) (w 0x165a781ce131196 0x7841834f198ad6 0x1a940378c5e9e37 0x384c4658ee91e06)) (q (w 0x10bc14b82c91b7a 0x208c1118439086a 0x4b4085876898bf 0x317c45b4e139e2a) (w 0x18ec31f870e98bf 0x3c0e07187689dd3 0x18fc31d82230e1d 0xc3470c82009e3b))) (q (q (w 0x223278fc5e3048a 0x15ac5168f219dea 0x5e40c983a90fd2 0x4341118f1f025a) (w 0x20f278fcf1d11a6 0x22341e789e111be 0x88c0868f1f09e6 0x321c62f88230b76)) (q (w 0x278621784350872 0x6dc41e82d51e35 0x3c6e30482130422 0x68478fc10d0259) (w 0x22ac78d806709ee 0x208c111829713c2 0x10bc21a8439190e 0x2b7418449e198be))))))) (q (q (q (q (q (q (w 0xb5456f4add860e 0x2a1278dc5e30446 0x7841868a8581fe 0x18241118297041a) (w 0x6dc4f08f1d11a6 0x3c6c41e882318be 0x317e0788e7893c3 0x278273cc0f1025d)) (q (w 0x18f42fc49e1858a 0xc3c1f48a309e37 0x20f278ec6011463 0x29247604f23836e) (w 0x1ad43784a7794ee 0x3c2a792c6390c7e 0x3c9e4678245155a 0x186462a806f1dfd))) (q (q (w 0x10e421a842f0c06 0x8440f085fa9dff 0x36f414b8ef100de 0x232c16288230592) (w 0x18f44f088c114ee 0x18ec21784350872 0x176466f85d694ef 0xb2477f8dbc9de3)) (q (w 0x10e421a842f052e 0x234a794c9e11182 0x137c2ac85770e2a 0x3cb607481249e57) (w 0x3cbe3b48f1112cd 0xb1453b8f291045 0x36f4037821094ef 0x10d421782970592)))) (q (q (q (w 0x180c41181e10872 0x20f416a830703ea 0x2784460822314ee 0x17e41f48f2a9b7b) (w 0x3fc086889d1b7a 0x18f431d863f11be 0x20f44f088c10446 0x17c565422394ee)) (q (w 0x29de0be89b293c3 0x2b2e08380e30255 0x22ac6dec4970d09 0x18f431c863b1492) (w 0x1acc363888c9493 0x18f431f849b093a 0x18ec31c8dbc9e53 0x90411182cb1b7b))) (q (q (w 0x18ec78d4f2b848a 0x10d426a8a389e37 0xf241e78ef89e63 0x10d451c4ef98c72) (w 0x22340d78ef89e67 0x11fc279820d082e 0x18e479986170d0a 0x29244658823052e)) (q (w 0xfa411182410596 0x17ec1228f0103c2 0x36ca799c63b0c7a 0x26d44694f3586da) (w 0x215479588ab052e 0x3c047984f378446 0x3a406f83c29e63 0x233a79cc191024e))))) (q (q (q (q (w 0x62c1cf836d1c66 0x19c0868f390fd2 0x3cc444e86170422 0x3cdc2fd8f0103c2) (w 0x3cac4558f1b1e66 0x18f431d8a491196 0xb2c4118855052e 0x292612282230482)) (q (w 0x2e141988f0f1079 0x88c42a82970742 0x3c06111885502fa 0xf0c25782dd15c9) (w 0x3c043f48f3900f2 0x91412082cb021a 0x3c062018a490446 0x20f43f48361119d))) (q (q (w 0x12e468f80cf1de6 0x109c4dc8725097a 0x1a403684830902 0xf3c20c841717c6) (w 0x13dc45584f3111a 0x21c431783e91e02 0x186445b86031046 0x3bcc5e54f019492)) (q (w 0x22341cc83cf0662 0xb541848d8d06da 0x8340d781b7107a 0x88c42a8297021a) (w 0x3c0430081e1116e 0x180c30c863d0c76 0x348a780c8231492 0x20f44468d2385aa)))) (q (q (q (w 0x84c20c81b7079e 0x3bd2787c8b71046 0x15dc65c4ef58662 0xbac34d84d90ab2) (w 0x3c6e691883d1dea 0x110428384611d85 0x136426e8417016a 0x12741e784bd0972)) (q (w 0x3c6a795c8710c5e 0x3cac4468d231e46 0x3c0218f0f00da 0xa5c21a83e91472) (w 0x3c3e44e88b71046 0x12f40658f0905f9 0x3ca46c6888d079e 0x6bc0db883d05aa))) (q (q (w 0x3c3c30081e1041a 0x18f431d8f01113a 0x22dc3018823052e 0x1f22524ca490c32) (w 0x1bc2780c18d058e 0x3c2631c863f0d7e 0x2eee31e863b1775 0x1432746c4a71d19)) (q (w 0x3c3e29f86bf094e 0x2eea4cbc99709cd 0x3b9a524ca490c42 0x3c0a773c63d0c76) (w 0xcc45824f0381e2 0x18e431f8399160b 0x3c6e1118855052e 0xc1a57ecafd09a1)))))) (q (q (q (q (q (w 0x3c8e0d782eb059a 0x1764798c6bd119d 0x18e41cc836d1e46 0x88c42a82970c7a) (w 0x233c35e8eec9e47 0x3c8e7918ef51ddb 0x1bda799c2e9097d 0x172417484bf0a3a)) (q (w 0x23042dd86050c72 0x223446783311492 0x151c37b4f379dea 0x22341e78f369e73) (w 0x3c8e79188b71dea 0x18ec31f85810e29 0x3cec1bb88d29e77 0xe841b681851156))) (q (q (w 0x215414b8f230732 0xddc42a4f238446 0x1c3c4694f3d8446 0x18ec31f836d1e7a) (w 0x1fa479c88ce9e7f 0x3cfc1cc83310676 0x88c42a82970c72 0xa5c780839e9e7f)) (q (w 0x3cfc455822310aa 0x234c2c487149e03 0x3cfc780836d1e7a 0x10d431d863f1e46) (w 0xb541834f018872 0x3ca407f8b089e47 0x292446082d50616 0x9c0df4f29913a)))) (q (q (q (w 0x3c04794883c9e7b 0x94c12b85c69e53 0x3ca416a8f069e7f 0x28a780cf01107a) (w 0x233a051c63b0c7e 0x3c0678088cb13d2 0x1d62794c2971369 0x311c7a0c3330672)) (q (w 0x3d1647388da9e87 0x26ea792cf25119d 0x370a7a3c2cf05a2 0x127446d4dc38a3a) (w 0xb2c6de88aa9e93 0x3c0412282410446 0x88c79488549e97 0xf3c4e54f299e96))) (q (q (w 0x215414b8f349e97 0x4342c44f358446 0x1c541868439086a 0x18ec31f85931e6a) (w 0x2afa794cf2911a6 0x3ca44554abf87e2 0x90478082cb1b7a 0x3c926dec223048a)) (q (w 0x15642cb4f018a3a 0x3ba679a8ee89e4b 0x3c5a794c6271b79 0x215414b83990662) (w 0xdb43874f178446 0x1da279ac63b0c7e 0x290c574812d00e6 0x127444686c309fa))))) (q (q (q (q (w 0x18fc26f84d901fe 0x1c342ac819f0c7a 0x22741f8863b0c7e 0xb2c52488c10146) (w 0x88c12282411e52 0x18b2794cee91156 0x233a7a6c6c91492 0x3caa7a7c63918b6)) (q (w 0x2c24025841900d6 0x1f241f88b55079e 0x3d3c446849d058e 0x22746de86031e9a) (w 0x230477488ab0146 0x1ae79488b71492 0xfc4549890b1119 0x232c3868559113a))) (q (q (w 0x3ba445580a300d6 0x2924460863b0c7e 0x3fc5a588e680d7 0x2d2e086830c9217) (w 0x43418786a51e35 0x88c0358247071a 0x18fc5824ee9848a 0x33fc0934b058c72)) (q (w 0xddc7744f1b89d2 0x1ac469822310aa 0x91c1228ca69dd3 0x2bda653c06b0446) (w 0x17bc38e86ff016a 0xfc420c820700d2 0x22dc3aa85df0792 0x6dc0d8837106ea)))) (q (q (q (w 0xbb41cc81af036a 0xb5441e8b0505d6 0x18f431c862f1046 0x36f4301829710e2) (w 0x88c42a8a491182 0x3ba444e806b11a6 0x1ae65386a5059a 0xa5c6dec1810741)) (q (w 0xb1c3e4822310aa 0x329c3528b0500d6 0x15c10d820080d7 0x8040318d528437) (w 0x329e0318db8960b 0x3cec27783051691 0xe826dcc4a700d6 0x215414b81851dea))) (q (q (w 0x36e66dc88ab0446 0x3ba610e82150bb1 0x3bd60f08565157d 0x1ac31e86391dd1) (w 0x1a5c5ed84d89dd3 0x78431d863f0bda 0x23041f8860b00d6 0x2f6e6dc889d1492)) (q (w 0x17b46dcc69114f9 0x234c03581e107e2 0x182c111885517b6 0x233a5edca491182) (w 0x3a4c0f987691e1e 0x1ac2778b05094e 0x2f6c44e82451492 0x8741638a029d27)))))))))) (q (q (q (q (q (w 0x18e421a842f0c76 0x2c12501ce9300d6 0x2f6c44e8a0309e6 0x280e0358a49048a) (w 0x176a5edc0630811 0x16da749c21d042a 0x125c0cf812702b6 0x1741f18e930596)) (q (w 0x10bc120800f00be 0x1ac10d82230c72 0x56e50182451492 0x56c1008f311dd1) (w 0x29240358245116e 0x13a41c68dac82b7 0x9141118247021a 0x2f6c0ad8b55113a))) (q (q (w 0x78452488c1086a 0x23020adc6fd00d6 0x2272749ca490c16 0x3c5a774c4f707e2) (w 0x127445b84d90dfe 0x3ba444e87fd0bde 0x7840ad8e9309ee 0x223452488c100d6)) (q (w 0x3cd478b415b9406 0x3a4e45b815b11a6 0xfa41f88e3f1139 0x1ac0f08e930ffa) (w 0x56c4698a491182 0x3cc42ef415b9156 0x83400781af07c6 0x91410e88230402)))) (q (q (q (w 0xa5c31e8639085e 0x2304305806b03c2 0x280c7768a031492 0x3a4c79b88b69d27) (w 0x1cac0c680709dd3 0x120c38d83a1083a 0x6f44dc84a11dd2 0xf3c1fa85c91a3e)) (q (w 0xa5c438862f0406 0x119c2dd8a03111a 0x56c30287fd168a 0x3a4c45b822310aa) (w 0x1ac0f08a491182 0x78414b89d51046 0x3a4c45b860500d6 0x56a4eaca491182))) (q (q (w 0x3ba61118855030a 0x147446786c10df1 0x18fc17b80cb13fa 0x22dc501888d0c72) (w 0x8544ea883d1d26 0x3ba41d04eed80d6 0x215414b8eed0662 0x24c43f44ee98446)) (q (w 0x88c42a81790316 0x914524806b0436 0x198c37f859a8437 0xc4c3ac87a5188e) (w 0x86c1d0839f04fe 0x804106805f0366 0x275441e8ee91046 0xa5c438862f048a))))) (q (q (q (w 0x2d142338a03111a 0x21540ad86050ffa 0x230474988b70446 0x56e03581e11492) (w 0x3c0424e8ef90971 0x13fc27c888d113a 0x8740ad88cb0daa 0x22da0d9c06b042a)) (q (w 0x230430186251e96 0x208c0ad88cb1492 0x3c04656421b8366 0x1adc44e88b7043b) (w 0x86c36a86cf09f2 0x12c210dc15b1196 0x18fc16a86b31ca6 0x86c41e86bb0c7a))) (w 0x80400a815b1196 0x292403582450366 0x10dc4b30872 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,140204712960220),(5,15089819494550180372486),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(16,172883549119463450455655067013338538459189),(45,113262449524879),(53,15772033190),(70,544759511306622050728527675525),(72,108313439240333),(75,5476483349289677751891024563798022),(77,792726454291046533),(78,2150098844208105591415719610859524),(80,69824827367446),(81,140203504967895),(95,102265051635861),(114,6678478045741919027240),(122,52232909922324),(124,139102516584605),(153,262466865186185465618499870747),(154,139104932864213),(158,66498963579883003948712076),(159,981890832444645522),(173,15772033145),(203,7121298999746992775313),(211,134704470204557),(212,69219305180665321144688788),(213,140204712640687),(214,123709958062225),(217,15772033193),(223,10773132750418941878276),(224,10773348923201055662084),(225,10773348927599370608644),(232,99517413433477),(244,1324083581899038726),(245,1324114368627269638),(251,1040457422433755271),(260,1648386740299874343),(269,15772033109),(270,1121525506610225237),(283,56630687997974),(285,1769972931565568044),(303,77078356151918331623342253),(325,13825794191),(334,4362461201),(339,11215841098488600633360),(340,91883048187080092137390096),(350,1053948428160475281),(361,1819486138784964626),(363,1031427681311695017),(379,103366241058964),(384,1139516820744831124),(406,140202632241307),(419,1053948428361777309),(421,1053946228801650845),(435,1135012671898681519),(437,1135011022027219100),(444,69827176415291),(448,1148546560793501868),(465,1103503968926482582),(472,1139534415213011092),(475,80273342496835),(479,213861857525859),(480,108311694327940),(481,109411205955716),(482,116008275722372),(483,124804368744580),(492,11953940565911115702276),(497,116561924366468),(498,125358017388676),(499,140204712927439),(509,12027736550504854511622),(514,126458200178887),(515,17114800359),(516,126457663250566),(517,9335178535359395365021),(531,15053020595190753755202),(533,112709740839044),(536,113809252466820),(539,120406322233476),(541,77078356174458872298643624),(545,626429095676337553399695712297),(553,139101979844796),(564,468430992672809039),(608,10884011393588319059984),(613,990910679573102740),(617,9335115471769868869780),(625,14966907031),(634,1121530463204942039),(646,9003002018649834406021),(686,122408425186410819356295234),(697,69824827506767),(709,139653010940118),(711,125906229469331),(722,8302039257396733460628),(732,1022374296796299300),(734,1148557009912430780),(736,15436906723),(741,572011034853392434),(743,5132066197616361355344569905619092),(749,1062977070777794724),(752,1071984270166614182),(801,200118431744044),(803,1044961021390258340),(811,1135037413527748780),(816,1648378493358686254),(817,1648386740299874350),(827,1144045712428351662),(870,139104127328388),(873,136905574113496),(879,1819523526945357882),(885,9003029041897000100018),(891,139104060407996),(893,1148557009107108071),(907,1751936540138848260),(908,9297861628023502684180),(909,1769950938648330244),(910,1787965337157812228),(911,414377898519330836),(912,1751958533056086060),(913,1823994134176776196),(914,1842008532686258180),(915,7748447747163028619411),(918,747680010039410782),(921,3318031),(923,3350805),(925,116561924366501),(928,10810269458237556883522),(930,3350821),(931,1643869942170574854),(933,3252519),(935,3350823),(936,1801471740275482642),(937,14352044320389790793794),(938,1783483730447679532),(939,1819512527466643500),(940,1842030525603495980),(941,3350833),(942,14499618272979467206722),(943,14794766178158820032578),(946,3350845),(948,129202415255684),(949,3252549),(951,3252551),(953,14942340130748496445506),(954,224307217989731),(955,14610298737421724516418),(956,222108194734179),(957,1837537925454839866),(958,3219805),(960,9003056068993060544676),(962,3318109),(964,1139538264174731440),(966,80273342496875),(967,756685010740740136),(968,1026900988382969956),(969,954843394345042004),(976,864771401797632064),(979,138548264091780),(980,1143994578694602878),(981,963850593599782998),(982,1035908187637710950),(983,1008886589873487968),(985,139101174210609),(989,125906229469332),(990,657604719426961424),(1000,1121517267924459668),(1004,981901280825409620),(1005,76473192193778621430956192),(1016,968389929704013956),(1017,1121518367436087446),(1018,99515802632276),(1019,125906229543045),(1020,810728206269186100),(1021,120960709206197),(1022,544992186539229222),(1023,544996034964398118),(1024,544992186538844167),(1025,9335083928972304302112),(1026,125906229502109),(1027,1139529467276435661),(1028,139103590383803),(1029,8117540287063797440645),(1030,127005338443912),(1034,1053969319149797526),(1047,139102919524565),(1059,1148557008905445536),(1071,54429382639636),(1073,3984965149811403989012),(1075,105563250786368),(1077,3984965149812410720297),(1079,3837377668281373466660),(1081,3837377668281373466665),(1082,1134992872366907445),(1084,1116972980930379896),(1086,1148538315999994054),(1088,2150098844208105591415721020260358),(1133,56631157776466),(1134,9335169515514951041052),(1135,12752167062),(1136,846776247090651269),(1137,51682885672982),(1138,6383316631413488566420),(1139,69825297276990),(1140,1098984424098644125),(1141,9408812373322977894598),(1142,463918594938707976),(1143,77078356115912076605759638),(1144,140203706269907),(1145,1026915284316102793),(1146,51682885394454),(1147,1148557009912430812),(1148,1148557009039884501),(1149,50583374045204),(1150,8707854093673433071668),(1151,130304208306228),(1152,130306355789908),(1153,16443154552),(1154,495453140528439366),(1155,1148557009576755388),(1156,572017632124526614),(1157,747667363440779287),(1158,8117324066445545078824),(1159,8117432152836601970752),(1160,274854729019115366590001463342),(1161,977373484559269928),(1162,1148557007965880501),(1163,136904768757973),(1164,1148557007965823149),(1165,468429892154327076),(1166,1139538264443338948),(1167,1044962122311188649),(1168,16980582616),(1169,972895727750660231),(1170,572017632124526662),(1171,1148557009576886460),(1172,990910679573217461),(1173,8412724170455587283040),(1174,9261116804849248575636),(1175,81919253839900),(1177,1053948428160475305),(1178,106115489931424),(1179,9335178535356911689821),(1180,16712114228),(1181,1116974629257904180),(1182,553999935549767716),(1183,139103590645948),(1184,1139544861982556339),(1185,139104060145843),(1186,139104663568468),(1187,139104663273524),(1188,1144013821154672724),(1189,1143996227424780340),(1190,262470492037476332793191841836),(1191,139104663568436),(1192,97867877499015),(1193,1098995419684708499),(1194,106115624304809),(1195,846776247359185044),(1196,1139548159443902652),(1197,11946606655),(1198,1139548159443738805),(1199,1139548161054572605),(1200,127006881996969),(1201,140200686010518),(1202,104464947265671),(1203,12751913107),(1204,468429891147554852),(1205,126455112474729),(1206,76473561155696537263022254),(1207,16443031702),(1208,134153036538004),(1209,1008923427472842921),(1210,1053947328648847525),(1211,139102986543292),(1212,139101979771037),(1213,572010484829126688),(1214,1148557007965823133),(1215,139100368904340),(1216,139100369002629),(1217,104465350074518),(1218,98409847750676),(1219,140203437580460),(1220,810736450055700532),(1221,954851638131720256),(1222,88521222914112),(1223,139102986403949),(1224,47834460618772),(1225,69825498669118),(1226,1139541563179573456),(1227,999917878961815702),(1228,9335052421375286984858),(1229,9335065933273479381197),(1230,46733808001044),(1231,1144045712428294318),(1232,139104060407987),(1233,572008835561537558),(1234,139648111247486),(1235,139101174366365),(1236,9408969986663605567636),(1237,972865490979455109),(1238,45633759518740),(1239,544994935452770340),(1240,69825498677313),(1241,69823350833184),(1242,69825498456112),(1243,140204713033950),(1244,262468981064678267941168398340),(1245,2150190453584585897409895756611588),(1246,1139539361270243502),(1247,136901345706132),(1248,572010484829143110),(1249,55531511914578),(1250,572010484829167686),(1251,9335097462319832735908),(1252,1139539361270186141),(1253,3837386693623106936873),(1254,3984965149813551693844),(1255,3984965149814021595204),(1256,1126034062429536443),(1257,604186074354943536038968729682),(1259,9408893424369824768150),(1260,9335151503865624019122),(1261,414377900465627165),(1262,436895898602479645),(1263,16712007861),(1264,118758464290951),(1265,128655813771421),(1266,53332622442513),(1267,68010194893611054185111712),(1268,16980582632),(1269,1026926273861558336),(1270,9003056068993060806852),(1271,8781695134059420057773),(1272,130857454665901),(1273,136904768676053),(1274,140204578291884),(1275,97311141625888),(1276,454892702174330888),(1277,114905475416096),(1278,55531511914516),(1279,8412580039323250327572),(1280,106115489980583),(1282,468429892288561160),(1283,1026919676791791668),(1284,314473646127153998484904353836),(1285,73752887527039391577047177),(1286,8523395679932774531204),(1287,1139547607808778304),(1288,134153036538020),(1289,8634116660276118233255),(1290,105011884277870),(1291,1099004215777730733),(1292,85771571437601),(1293,1071986469257322701),(1294,382843355278901268),(1295,1098981675319574661),(1296,1098977826827509908),(1297,66497856775238581375606917),(1298,9335097462319832473764),(1299,69825297104947),(1300,436895898602676292),(1301,436896998315434013),(1302,436900846605959197),(1303,140204511707329),(1304,7342659923133277651031),(1305,140204713033918),(1306,8560320698775009263749),(1307,972894629648474259),(1308,117661570228358),(1309,62870636653085369849487502),(1310,12751913011),(1311,7674624745369370738828),(1312,9371909852130196578344),(1313,1126034062429560979),(1314,1040437078246555688),(1315,88517196365904),(1316,15772475569),(1317,1134992874514653269),(1318,7674566190327676371077),(1319,76773873955536453938405523),(1320,16712007893),(1321,1139529467276443805),(1322,118757994446869),(1323,382841706011574301),(1324,81919790981202),(1325,53332622934045),(1326,121506840191070),(1327,122060287959253),(1328,48362567276228375848026180),(1329,53332488675393),(1330,53199193175658590463164552),(1331,16980582613),(1332,9298023808193998979227),(1333,109411541114962),(1334,292766963879641105),(1335,136904768684213),(1336,623995531359238162279860240532),(1337,9003069571544665964695),(1338,53332488675360),(1339,69823350833181),(1340,9002984003701568995476),(1341,69827176415297),(1342,69827176357953),(1343,486445941139071012),(1344,1117012568181407864),(1345,130857454641328),(1346,83021651566679),(1347,4058752127208035762198),(1348,2040037),(1349,136905574064343),(1350,9003074083389556809892),(1351,13221683332),(1352,106115624198304),(1353,16711950549),(1354,16712106215),(1355,139650863194285),(1356,77077544414117043620905126),(1357,136349576364152),(1358,1013430327178879174),(1359,118761685827731),(1360,468429892288282644),(1361,1117010915222388856),(1362,77077654945958849548648596),(1363,1148555359034204353),(1364,1144050652847792215),(1365,73752924596188818204934349),(1366,106115557138606),(1367,604185772012245137718694453256),(1368,128655814000800),(1369,1148546560793419936),(1370,8412580035474758303764),(1371,9003038032051945513128),(1372,13356122247),(1373,66497856833789775383339156),(1374,314470321470415540720478142508),(1375,468430992404308006),(1376,128655813943456),(1377,16712032487),(1378,1071984270167023791),(1379,8486475169637500076200),(1380,1035943924047462534),(1381,972895731307405448),(1382,9002983985007522218117),(1383,1053948427489247389),(1384,9261364533069014925476),(1385,414377900465856583),(1386,76471494881629913486237764),(1387,8412525993378942713876),(1388,1013431976446255264),(1389,1013428677844263072),(1390,1035932379846656168),(1391,1035932379846680744),(1392,1040455769877504071),(1393,70428452361209934345814166),(1394,8597155634079757385896),(1395,11945697303),(1396,118757994446981),(1397,16711983319),(1398,16711999713),(1399,140203437596829),(1400,4464575992129231691817),(1401,9334899277538486009924),(1402,127006345150639),(1403,56631157776406),(1404,1035946675980648595),(1405,140200686010534),(1406,4949452701291341344343972727504932),(1407,103366240837765),(1408,1044962122310475847),(1409,139105000005820),(1410,69521204589672049623236775),(1411,1013428124396994696),(1412,56630687973398),(1413,1044962122310688903),(1414,972894630118334624),(1415,69824827531286),(1416,9408911461310067622054),(1417,70126220951341722831732870),(1418,124807187701924),(1419,140204511650014),(1420,73753035317174659844440212),(1421,118211795779765),(1422,1013430876934627488),(1423,9372008966515296960686),(1424,1067447680156934276),(1425,1062963874222170272),(1426,9408852906269715513494),(1427,118760477474949),(1428,468418346275381265),(1429,129202750742613),(1430,127005539614855),(1431,134705677934742),(1432,495453140528324646),(1433,1144019871287713966),(1434,9408965481964265341062),(1435,9298023808193663434908),(1436,1031423832416747653),(1437,140204511314031),(1438,1148546562739552428),(1439,140204712542383),(1440,12148138134),(1441,9335183033458511675542),(1442,495453140528439334),(1443,9372044973318794821780),(1444,9408852906269715611798),(1445,14429962406),(1446,10066845735),(1447,106114617442454),(1448,1148546559988039830),(1449,8117540287061850898564),(1450,56631627538470),(1451,140200686035094),(1452,1148557008905412789),(1453,1148548759615291564),(1454,16711876789),(1455,77078356169943726322843768),(1456,139103925969056),(1457,1139539361538744494),(1458,626466878999079603339101806748),(1459,140203706007731),(1460,1071984270167023814),(1461,73752444949314401467441285),(1462,140202632265900),(1463,140204511576127),(1464,9335115476717939490980),(1465,138553766617157),(1466,125355601207437),(1467,623995531359193124633513787540),(1468,76170776109298042581254292),(1469,9335178535360200933549),(1470,8634035592734449189021),(1471,999917878961823879),(1472,1148546559786713238),(1473,69823350931488),(1474,292763116058705949),(1475,76473266007797407371567261),(1476,12752142471),(1477,959359089606967336),(1478,571992890360987677),(1479,1035926876180766772),(1480,1148557009576632508),(1481,1148547662855143593),(1482,14647138180723541983236),(1483,14942340133497879494722),(1484,1144039658134085701),(1485,959366238378991749),(1486,1098977826223325317),(1487,1139534415213011125),(1488,1144039658134380649),(1489,1026937271394050132),(1490,13429698115552707969092),(1491,1013431976714764495),(1492,1148541614803321039),(1493,959382732328190084),(1494,9335079442970970595496),(1495,1026919679208005684),(1496,138553766912105),(1497,1148546563343458440),(1498,1148544910586355878),(1499,92369111253032),(1500,98966181019700),(1501,129208187412649),(1502,140203236540585),(1503,140203236565161),(1504,106114684674208),(1505,9003002017000365129797),(1506,131400163344446),(1507,7047444454062500708488),(1508,564567155771003225575670390932),(1509,56826191711672146827321412),(1510,968389381894357087),(1511,382843355748802580),(1512,16711868629),(1513,140204712902846),(1514,9335178529859219923118),(1515,1130522268155822230),(1516,53332421550112),(1517,126457663250599),(1518,140204510666847),(1519,1098994319703179412),(1520,9335065929974743187652),(1521,53332421550148),(1522,572010485097168925),(1523,572010485097603104),(1524,626434233611070915573688213545),(1525,121502545199136),(1526,77078171589914098054824056),(1527,77078356169944825700270200),(1528,1139544860908814523),(1529,887303695062114436),(1530,125358017388709),(1531,468429892288651341),(1532,1148557008905445557),(1533,981897982156210240),(1534,1144034165945630846),(1535,121501739794452),(1536,7969961822077259677844),(1537,9003002018649834405909),(1538,1035953266741813289),(1539,69827176046639),(1540,6174711875),(1541,69825296998447),(1542,1135013221117378686),(1543,4021795574921199894572),(1544,4021795576570601553969),(1545,9371972879434899955794),(1546,486445941139406933),(1547,3984965149810598518789),(1548,200118431744049),(1549,58830852235300),(1550,138552894742660),(1551,1139516820744937641),(1552,468430992672219143),(1553,468430992873758767),(1554,486445941273698340),(1555,262473817100029646078455365636),(1556,106115557138460),(1557,139101174407316),(1558,1148545463832150192),(1559,486445941273698372),(1560,76473191982101192137539732),(1561,119687567288490562035482690),(1562,139101174407332),(1563,468429892825489444),(1564,9335043396581295685780),(1565,4021732513529488326700),(1566,8523702366),(1567,69825297129531),(1568,3837377684776262672452),(1569,140203236507838),(1570,16443154516),(1571,123314344747336099095494722),(1572,9003002018100078477460),(1573,19647221428669554555518988),(1574,626473226744607871285798346820),(1575,4685909891720273322016),(1576,108312969494662),(1577,468427692124020744),(1578,1026940575633997924),(1579,53332622827552),(1580,1148555359436914878),(1581,1148557009039925461),(1582,9298118379386046660742),(1583,1013427027099844741),(1584,105011884277854),(1585,743153319124181060),(1586,1144030860094988372),(1587,1139536614907093149),(1588,1783486482179801134),(1589,127005539770518),(1590,1787985130246430726),(1591,69826370846779),(1592,5111771402567281864138860839272596),(1593,8634058124478226407589),(1594,1148557009576493229),(1595,140204712566957),(1596,8560104494653659848837),(1597,104465551245351),(1598,104465550336023),(1599,631424986680919950936589779111),(1600,127557308907629),(1601,14905446628855839596585),(1602,127558852821167),(1603,981902380337037398),(1604,106115489988783),(1605,1148557008905683125),(1606,752158315127275528),(1607,21103644601263457654040081686669410348),(1608,50583642480708),(1609,69826371108929),(1610,626471413061316077540284399773),(1611,1148546562739675308),(1612,1148546563343655089),(1613,131400163344478),(1614,1076430138117963838),(1615,103908211408928),(1616,73752887684684622807072900),(1617,1148552610657870031),(1618,1783494729120989230),(1619,972895731106242695),(1620,139654888955999),(1621,454892702778163205),(1622,55531511930965),(1623,1139538263033618577),(1624,8634103167071704154309),(1625,76473782561670207231377428),(1626,572010484694515741),(1627,128655813984433),(1628,15772401790),(1629,954842292349993041),(1630,9408979016953410085045),(1631,1130537659036631188),(1632,106115489857681),(1633,7674633752568625479820),(1634,73752444949314404689027219),(1635,1148545463832068262),(1636,66498484090639526938181777),(1637,140204511314095),(1638,140204712829133),(1639,9335065932722111774748),(1640,604181540181999570305777287332),(1641,468427692862636064),(1642,130307430326404),(1643,6510207008),(1644,3837386691975785865248),(1645,468430992672694351),(1646,1098977826827304997),(1647,887308094182588581),(1648,106114818891945),(1649,6510329873),(1650,116004651442196),(1651,16980582569),(1652,119859250946199),(1653,16712106199),(1654,436900846606229533),(1655,122604070322238),(1656,9334917296341484306460),(1657,9371810782839435542678),(1658,16980582625),(1659,9335065929974743072916),(1660,139105000005852),(1661,16712106209),(1662,815243901530341404),(1663,126457663250569),(1664,69521536635570077949935753),(1665,118759202390151),(1666,1067410293070250052),(1667,122060287959250),(1668,9408979022453719703742),(1669,104465349918855),(1670,139102986404013),(1671,131404995559591),(1672,972877036052947077),(1673,118761685827750),(1674,126458804101254),(1675,8486475169637499846790),(1676,121510263562405),(1677,16711983320),(1678,92919471177863),(1679,17614319707706164455336192668613386246),(1680,118757994430599),(1681,1026937825176912004),(1682,73752887527039391577047172),(1683,9334921799940239065116),(1684,76473782561666368001245357),(1685,9003002020299101733012),(1686,959370086871089300),(1687,7121298993149721706653),(1688,9003056068993060610221),(1689,1148555359839658206),(1690,53332153073729),(1691,9003074085041173471396),(1692,720662262109577349),(1693,972895731307823254),(1694,91816133959767),(1695,855781792648306775),(1696,16712106153),(1697,130857722839121),(1698,1148548759816749222),(1699,4021795574921199894565),(1700,468430991934488584),(1701,468429893161099300),(1702,1139540463198052540),(1703,73751153519582910117224530),(1704,604185167070210948325298184340),(1705,972895731307823239),(1706,9187469459386929922181),(1707,1031449123063652486),(1708,1013431976714764481),(1709,9002898420463094104198),(1710,74962182511248213064056952),(1711,436895897662758932),(1712,4685909891720541642781),(1713,53332488675357),(1714,1013430876733325493),(1715,1013431976714305681),(1716,88859885128367218314510342),(1717,544991084745760809),(1718,1031427680908943508),(1719,69825498636355),(1720,127008962560169),(1721,140202833731774),(1722,1013396237888684168),(1723,1008928926910300366),(1724,139102516682933),(1725,1139540462862344349),(1726,1144031959606591520),(1727,9408879933364501004454),(1728,1035951066376331360),(1729,9335178535359059861661),(1730,604186376475677435718452682900),(1731,1139534415481462938),(1732,1148557008569901229),(1733,9335065929974743187604),(1734,117110136520868),(1735,66498889919009148548333701),(1736,8302034751047723122833),(1737,972895731106570390),(1738,1013428676367401108),(1739,1121520015226618004),(1740,495453140528414807),(1741,1144037465621479623),(1742,628941248031101359237451366550),(1743,1139548709065031835),(1744,761196308023378065),(1745,9002984002601856114836),(1746,8707908164912011411631),(1747,292768063391268881),(1748,1121499673456427156),(1749,8302007727800557535380),(1750,14161526934),(1751,999917878962176135),(1752,8191327264457945694343),(1753,53330676531248),(1754,1121518367436087431),(1755,9335007372732548751492),(1756,69825632854081),(1757,1013430876934611104),(1758,35738154827793),(1759,139102651064477),(1760,16712106197),(1761,121510061416542),(1762,1139534415078588564),(1763,1130525566757953671),(1764,1062977069368484009),(1765,1139516820744904864),(1766,118209647952019),(1767,9408852908468806017232),(1768,8560158541147924627616),(1769,1071986467646464175),(1770,999917878962151559),(1771,1013428677844263047),(1772,9003056070092773687460),(1773,1148557009174216876),(1774,16980582631),(1775,495453140528439383),(1776,869298093518225553),(1777,1148557008301646017),(1778,125906229428372),(1779,9408852908469007302810),(1780,140201759989950),(1781,9408979022453182972082),(1782,1013431976446263489),(1783,16711876777),(1784,999919528296767623),(1785,626473226745202394264494555204),(1786,139102986346669),(1787,1148557008569802909),(1788,129757943029936),(1789,1062977069301235887),(1790,1117020816129425449),(1791,436884902144081949),(1792,76473782561669116780339374),(1793,53330676531260),(1794,97867676172351),(1795,999919528296767638),(1796,87970997665813),(1797,1098977826827509893),(1798,2398355985747239239697),(1799,74961665921338909939384468),(1800,8265123243004034801759),(1801,8670942610371239805060),(1802,123709958054086),(1803,572010484829167638),(1804,118761685328007),(1805,6973648475517619568776),(1806,9261364524271848161428),(1807,105007723020320),(1808,9335097462319832539309),(1809,2040021),(1810,9408979022453317312612),(1811,16711950517),(1812,140200685912214),(1813,1144037465621381325),(1814,16711852201),(1815,572013784035156053),(1816,140202833797265),(1817,140204712976574),(1818,118761685926086),(1819,69823350874141),(1820,54432000286740),(1821,8486515706432528638086),(1822,35738289143837),(1823,140202833797318),(1824,127554691563655),(1825,9335178535360133824573),(1826,1067410293070250020),(1827,11946762375),(1828,69825498677277),(1829,103912372183072),(1830,851250155071479837),(1831,69825498619933),(1832,1013406682913554568),(1833,16711868597),(1834,140200484135007),(1835,130306356584580),(1836,1031430430090764457),(1837,436900847076040773),(1838,1144032512986611838),(1839,9371702663459204046949),(1840,9408979016953410076861),(1841,954862087519248519),(1842,139102985756733),(1843,999919528229519510),(1844,12839352759550854438940),(1845,19949194611138482535448580),(1846,16712007895),(1847,972870438983204997),(1848,118761685516436),(1849,1103508367040241832),(1850,10773348927599706152964),(1851,972895729160028307),(1852,972894628238917765),(1853,117110136447109),(1854,8818336396986193051784),(1855,119309763657889),(1856,76473782561670216627486877),(1857,977387233756913825),(1858,139652338819167),(1859,9408852905719624155286),(1860,1013431975707672733),(1861,1135033556243505174),(1862,1139534415213011140),(1863,999917878961578119),(1864,8302007728900404797590),(1866,69826371084375),(1867,9335178535359664062637),(1868,1022438075987951764),(1869,53332622811168),(1870,2150175605558518084890695901233196),(1871,119311306784854),(1872,136903760986196),(1873,4685896367176086364180),(1874,12876304794493026664514),(1875,2150165702038314504837535380291612),(1876,1144037465621504206),(1877,69825498456124),(1878,17282053276049279143041953820531924996),(1879,1071984270166507670),(1880,130857387729065),(1881,8412679160296561352741),(1882,138548129570897),(1883,9335183033457907671190),(1884,2028404386586195586886435954900998),(1885,16711983273),(1886,32038674249289998237229062),(1887,436899197473169440),(1888,1008926177124515936),(1889,262470492037476332790507159556),(1890,468427693399597124),(1891,122060287959187),(1892,626471413061271037147977580700),(1893,454892702778335252),(1894,1044931881915957381),(1895,1013430876867526849),(1896,8744747577974843482260),(1897,589330189420618157237992784041),(1898,8191327264454791561351),(1899,14429962418),(1900,14430134462),(1901,247617931981227830882779701269),(1902,864795044384989340),(1903,8744770122914773704864),(1904,2150158272886700103058918511525892),(1905,3726548576803800514580),(1906,16711999701),(1907,129208120033449),(1909,139103993372860),(1911,129205569839230),(1912,604186074354943536044875022504),(1913,15772123229),(1914,752158319288524887),(1915,117661570228361),(1917,1071983720276967590),(1918,436895898468089885),(1919,71032989125458466867322897),(1920,16712032349),(1921,129206911672454),(1922,1058461920909115524),(1923,14429864102),(1924,139103993299157),(1925,139103993036981),(1926,129207650402430),(1927,9335065929974877429893),(1928,15771820164),(1929,118761685516423),(1930,118757994422408),(1932,69825498677328),(1933,569517707998579937306322583700),(1934,589329282504707858800415850583),(1935,118761685516424),(1936,15772123220),(1937,12752167078),(1938,122602056810576),(1939,15772164277),(1942,720662262109503621),(1943,129205368045700),(1945,3394583752918373408805),(1948,1139540463197847709),(1950,10773132750418941878293),(1951,468429893160902701),(1952,15089914069593136472110),(1953,17614238568164229386743457245607403566),(1954,572013783833829438),(1955,2150190453584401461496005454520324),(1956,56631157776469),(1957,3837386693624247787561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232c10d8a511119 0x13c4582422382b6 0x12c45aa889c8963 0x22341118625116e) (w 0x6cc0f088c10436 0x232c524806b048a 0x18ec343406b82b6 0x1d320adc06b0c72)) (q (w 0x6bc17941b38e46 0x1da40398e128437 0x88e0ce8e771a22 0x388c44e821d1119) (w 0xd4c3f4421d99d6 0x32b4563889c848b 0x3c04561815b0c56 0x1a9435c86cb111a))) (q (q (w 0x8760ad821d0d46 0x12c646d86971b31 0x56c10e8625116d 0x1ac45cd83e482b7) (w 0x1b2e0768128843b 0x4b22d1c5a30de1 0x6dc175476980e6 0x24c61e784bc8f4b)) (q (w 0x275631d863f145d 0xbb2501c03b03b1 0x7843ff4a2f8662 0x159c32d87009493) (w 0x2b1e5dd88c09587 0x1e52582c3cf179d 0xf5c2e44bbb8e42 0xfe43fe4e138372)))) (q (q (q (w 0xdc463743f983ca 0x1b041b08e8098df 0x3c22740c6390c7e 0xcc437b4e938a7e) (w 0x3bb60308a389dd3 0x3be631d863f0e19 0x177a780c5250b41 0x3c2631e86390d7a)) (q (w 0x3c5e1ba83710ead 0x1f24794c1870735 0x1a2c78584970662 0x1fa403586390c76) (w 0x233c42a83771d02 0xfc44604e819e4e 0x1bc77f841b1e17 0x11fc24b87c9054a))) (q (q (w 0x18e431d86870d16 0x179c0104f2b80d6 0x15cc1e78d9916aa 0x22dc24e88c10b76) (w 0x208c313888d0c42 0x18ec79586871d26 0x1ac43886390c5e 0x56c4658e81107a)) (q (w 0x864558855119e 0x1bc31686bd155d 0x56c41182a51dfe 0x38647828d00955f) (w 0x13dc0968ae90252 0xd9437b4eff821a 0x188477f81950b56 0x11fc24b87c9155e))))) (q (q (q (q (w 0x18ec12086870d16 0x21540358639048e 0x8444e8e81107a 0x132a010c8ab119e) (w 0x119c21342418066 0x148c3848725048f 0x136434a802b088a 0x40417682f30976)) (q (w 0x12744718bcf0206 0x35c438862f0aee 0x1af458288b6955f 0x3f425782dd0d66) (w 0x13dc0868ae90252 0xcc406b8aaf113a 0x269c1da836d0fd2 0x1ac31e863f0766))) (q (q (w 0x22340d08e81107a 0x22ac01088cf1d26 0x3c445cd888c8043 0x26da557c2d51656) (w 0x18ec31f86c10b46 0x168e46988cf0c72 0xb5477c8a730b49 0x18fc31c86c10de2)) (q (w 0x127425d80cb1d26 0x1bc4749851d111a 0x135431c863f0d82 0x234c45585a3119e) (w 0x3b9c78545a38042 0x13641f48f2b1046 0x3a4c2ac888d093a 0x125c34545a59df2)))) (q (q (q (w 0x21542d288ce94e7 0x8446988ab107a 0x8446989d50b46 0x168c051889c8b47) (w 0x86455802111a6 0x840ad86171195 0x56c30588ca8147 0x28c4118ac70042)) (q (w 0x3a72010c0210c06 0x264c14f82991d36 0xddc4da81851a6a 0x30fc438862f0147) (w 0x1f220adc0210ac6 0x234a2d1c59f090e 0x34d20adc82302b6 0x3c9c42a45a588fe))) (q (q (w 0x3d120adc15b1157 0x84465c56306ee 0xb545578c6b1182 0x56e455815b11a6) (w 0x2e12455c3cf10e5 0x1a442f548c1854a 0x118e231894c93ab 0x264c19c8c0b1d36)) (q (w 0x26d40c28d350e0e 0x18bc61f83771d56 0x84469856310e2 0x106a0adc15b107a) (w 0x21409e462f80de 0x2abe0ce83b290e3 0x11fc3f4817f0b3d 0x18ec467868b134e)))))) (q (q (q (q (q (w 0x234c2b1806b0c72 0x56e0ad88550042 0x3c32563c07b1e59 0x1bf401084d50b26) (w 0x614010415b82b6 0x3c40954b058736 0x234c75580209657 0x18ec31f870f10aa)) (q (w 0x2c1442a4b9b86da 0xcc1f14b059736 0x10bc094812509e6 0x5e40ce85a2885f) (w 0x6dc45b85df085e 0xbb417580cb035e 0x2274010863d0c72 0xb343528b0502b6))) (q (q (w 0x43446f8309107a 0x168e411815b113a 0x5e40c482450755 0x167a122c02100d6) (w 0x18e431d82451a86 0x28b2122c02100d6 0x22343f4863b82fe 0x88c1d584f306a6)) (q (w 0x1ac12287c9033a 0x88e0ad889d0042 0x88a122c36d0b45 0x2232111cb0506da) (w 0x13cc2cd87e90a4e 0x49409581790326 0x3cbc03d82ed0196 0xc3418481f3059a)))) (q (q (q (w 0x22741b68021021a 0x20f4582824502b6 0x338c3e442238446 0x840bc812500fa) (w 0x6746d042458196 0x167c2438b9b8f92 0x9160658021048a 0x1fa26d0cf271609)) (q (w 0x840bc8193145a 0x10bc1d28eea9d03 0x6bc0db88b71e12 0x289c17682eb0196) (w 0x168c1c288d3119e 0x88c582815b113a 0x10be6d0883d1046 0x10ba2d1c6bd116d))) (q (q (w 0x10be0ad889d021a 0xb345138eef0611 0x2e6e6718b9a9047 0x223445b852713f9) (w 0x3a407885df0fd2 0x7cc3528f2f007a 0x18f431c830d0612 0xd43f8463d8042)) (q (w 0xa2c5ed80a709da 0x67403e822503ea 0xe142c68ce30f92 0x1ac21c84350c7a) (w 0x6bc5cd80210b26 0x208c010824505e2 0x20f4111815b113a 0x434582842f1b42))))) (q (q (q (q (w 0x3b8a111c15b113a 0x190a178c1b7079e 0x3bcc2cd442f8f2e 0x18f60108855030a) (w 0x12fa3e4c62703bd 0xcc431e47e987a2 0x3a041da463d8446 0x18f4111833100d6)) (q (w 0xc341c2858c8fe3 0x164c21c843514be 0x132a21ac4f30042 0x30040bc843997d6) (w 0x10d46538f030252 0x18f427984a70042 0x56c44e87f1111a 0x10d60ad889d021a))) (q (q (w 0x14741e785a30df1 0x239c46784bb097a 0xeac1b6838511a6 0x18e431f82451d02) (w 0x10d4111833100d6 0x64c365406b8c7a 0xcc40358f20848b 0x56c44e810d0446)) (q (w 0x56e1e7891a80d7 0x1ac2ac856b1971 0x6346d340218042 0x295c34d89dc80d7) (w 0xeae06c871c8447 0x10d61d0833d1e2d 0x238c26c804d1cd5 0x84a2d1c005093a)))) (q (q (q (w 0x12e20dcc01f0372 0x1a7231cc3d51882 0x8e631b82390ea2 0x18f63af87870a59) (w 0x8e231fc4230a59 0x147c3bb42398c6a 0x136474d859b08be 0x33c2365c49d0b3e)) (q (w 0x9c40f5475186aa 0x2fea3f8c20f0426 0x24c2411c5350a8a 0x13c107483d893a) (w 0x70c11982d290ab 0x22f463388b08467 0x84411881ea911b 0x70e3f88e750386))) (q (q (w 0x33e41b086e10fdd 0x1b7c34e489d927e 0x1d243a181c28dbf 0x109a45bc71b0e46) (w 0x22343f748cf8796 0x39d4108488d91b2 0x30ac45d48d3841e 0x2c163228b709237)) (q (w 0x30fc6418435073d 0x2e6e19d82f2886b 0x179c3834c01836e 0x319e00c87f89883) (w 0xbcc65cc2570c85 0x1096212852c99e3 0x319e009801718cd 0x1c143838509048d))))))) (q (q (q (q (q (q (w 0x2eb2123c7231e2e 0x36860108b41137a 0x2f2273ac02116a1 0x1d2c0e14e8186ba) (w 0x3a4e3a987770e7e 0x179e10685e703d5 0x25fa74ec74f0385 0x3b8e3eb897f81d6)) (q (w 0xefc3ba873f1d39 0x1a742848e92877f 0xefe45b80b9077e 0x21044218009106d) (w 0xf441f58ec28eeb 0xf441f583be9d27 0x10440268445093a 0x238c24e84d91e92))) (q (q (w 0x3a7616a830a877f 0x3b9e74e8e291085 0xefa775c3550769 0x127425d84bd000a) (w 0x2446643bf907a 0x147461e88d11ddf 0xefc45a849d0976 0x1c9412343bf907a)) (q (w 0x3b8e7718858848f 0xfde1fb81e31299 0x1fba636cc6d0ea9 0xc5c34e4ef392fe) (w 0x3b8e771882a862f 0x2d0a77cc6a512c5 0x7fc2fe4b438042 0x1b5c63083089dff)))) (q (q (q (w 0xdfc1c182489e07 0x318a782c0210612 0x30e637b8c390c82 0x354291852b1d85) (w 0x7c013821298c7 0x1b040658b469e13 0x1bf447183bf01fe 0x1fc41bb8c409e17)) (q (w 0xa6414f87550e96 0x7c0138f09041e 0x9c6464c41809a 0xb542d1830b003e) (w 0x318a646c8e301fe 0x354006823907d6 0x13405a8005191a 0x3236471849d09b2))) (q (q (w 0x3c3631b86350d39 0x3a72788cc8d077d 0xb847884f2181fe 0x10d60be84349e23) (w 0x127426c84110971 0x3c2e1708f0a9e4f 0x1c8c11c843510b1 0x127426c804d001a)) (q (w 0x39ac785800511c6 0x2d478884b90052 0x13400282e1077e 0x3c2e471849d09b2) (w 0x3baa14dc29b0ea9 0x32c6154eeb8342 0x3cae78582e1077e 0x814797c3f10fe1))))) (q (q (q (q (w 0x234c2e18b729e63 0x68409280671e62 0x136402684b901fe 0x3cc645788e3093a) (w 0x84c0d78de516e5 0x3fc0d0812500ce 0x12e41708f31115e 0x1c8c3a1871b0e92)) (q (w 0x238c24e84d9009a 0xa47858f2b000a 0x127447180b50972 0x3c4417083bf0196) (w 0x6c419c82f29e17 0x84c1c88a269e23 0x8c01582ef05e6 0x83413e87549e57))) (q (q (w 0xe6438382e90672 0x1c743918c8306ee 0x3cc600280d901a2 0x3c442228f2b048d) (w 0x1c8c21a4247897a 0x1340028c411cd6 0x20ec4158c3f016a 0x127426c8f0b077e)) (q (w 0x93c179443591c6 0x1b6c1bc4c418362 0x3104605875486f3 0x119c36c84269e57) (w 0x84a79ac7070e0a 0xdec3aa81b10822 0x11141bc8f2b1e6a 0x1c9438e84bb097a)))) (q (q (q (w 0x238c24e84d9009a 0x3cde61e8f2b800a 0x3cd279dc93f109d 0x3d3614c83910eb2) (w 0x1c1c36c84670c79 0x7ac1084f4f8e0a 0x1d543a5841107e2 0x295c7a68f4f06ea)) (q (w 0xcc479d8f4d987e 0xbbc17681b70362 0x1340028f3705a2 0x147461e88e309b2) (w 0x127425d84bd088a 0x3cee198893e9e6f 0xf5c12382f3109e 0x147479b8003036a))) (q (q (w 0x13400284bb097a 0x30f4471849d09b2 0x9bc4e4893e9e6f 0x6dc0d8884f0eaa) (w 0xd027a8c0210a8e 0x3d4e2e6887304ae 0x1d54175837b144d 0x1a2a7aac7630682)) (q (w 0xa843dc84970c8a 0x8c432c85e7052e 0x1a5479d82ea8bcf 0x213c7aa85e70e02) (w 0x12dc1bc8f511ea6 0x238c24e84d9009a 0x1f5c2a38763187a 0x3d4479745e781ae)))))) (q (q (q (q (q (w 0x1f5c2f38f2706f2 0x238c24e84d9009a 0x3cc22f3c0d7187a 0x30f42f38f27987e) (w 0x34438d87490e3a 0x238c24e84d9009a 0x179e0028f3701b2 0xf2c7498edb0b95)) (q (w 0x172e068849d079e 0x3cdc2f38f271099 0x13640268435187a 0x22da21ac8e3093a) (w 0x3c222f3c029079e 0x318c2d187d50f66 0xfac1f885e70972 0x3fc002812500ce))) (q (q (w 0x20ec24e84d9009a 0x262447180b50196 0x10d41c78f0b077e 0x6dc67888628f67) (w 0x33c60108b60916f 0x33c2558c0211561 0x10447974f278342 0x3cee38d87491e6f)) (q (w 0x10d25f4c3cf17d1 0x4047954f519e4e 0x3d5645488e3036a 0x10441078b4d144d) (w 0x136407f8f5505de 0x2d3624e84bd11c6 0x35c3f0898d16c1 0x3d44010838f169a)))) (q (q (q (w 0x210221ac4350f66 0x21623d9c4351e16 0x238c26c804d1e9a 0x127425d84bd088a) (w 0x3cac16882ed187a 0x30f400281b50362 0xb441238858969b 0x1461e8b4d05de)) (q (w 0x12ec47184d9009a 0x4044714b4d893a 0xfdc291834096c3 0x1c843a587610fe2) (w 0x31061388c410eaa 0xbcc1078213059e 0x1340da802305de 0x12f422288e309b2))) (q (q (w 0x3caa785c49d0976 0x2d341c78f0b16c2 0x21625a6c8cd000a 0x13446683791e62) (w 0x110436c877696c3 0x3b6c25c841d0d3a 0x49403383eb0b96 0x32c24e88af0342)) (q (w 0x1406c80d10e3a 0x233407f81b705ce 0x13645a68b61009a 0x3cba798c49d11c6) (w 0x22bc0d0812500ce 0x1c6c3a48b611e62 0x2d3406580d901a2 0x136402680ff000a))))) (q (q (q (q (w 0x10d43d988e3093a 0xfdc3a587f0886b 0x167a1fbc20f0eaa 0x117e79a845f02d6) (w 0x1fc43a4874f0eba 0x12e45f1852511b6 0x168c00f8029004e 0x13461e80050c76)) (q (w 0xefc471849d09b2 0xc4c38247b3886a 0x9f43834b4d8db6 0x302c1a082111e2e) (w 0x1dcc4a687650822 0x149428f8c3d188e 0xb4417683eb169a 0x140da81b11e56))) (q (q (w 0x12ec25e89dd09b2 0x3caa5a6cc3d093a 0xbbc16882471e16 0x30f400284bb169a) (w 0x238c24e84d9009a 0x149422f8c46848f 0x10fc79a445f987a 0x166c2cb816b82d6)) (q (w 0x91c005845f0972 0x13640268c3d000a 0x10d43d988e3093a 0x22cc37d88ee848f) (w 0x2c1401088bd0fc6 0x19945b444358792 0xdcc1cc443f8c32 0xb3c17187551906)))) (q (q (q (w 0x3a4c3bc85090d3a 0x6dc38e872307e2 0x1114002849d036a 0x1479d42e3809a) (w 0x142c04b46fb809a 0xe541fb87330846 0x9c464182a50722 0x1bec011820f0426)) (q (w 0xb8c17782f3059e 0x13422280051e22 0x23644b1885885c7 0x148c34e82cd086a) (w 0xfc474987790a12 0x6bc0da81b70e46 0x111428e8005093a 0x13479d84bc87ef))) (q (q (w 0x108e471849d09b2 0x8c1078c410425 0xbbc17982cf0846 0x3fc00282e307ee) (w 0x13425d84bd088a 0xb8e471849d09b2 0x14b43c183eb0ea5 0x1dcc3bc43f7888a)) (q (w 0x1b7a211c3eb07e2 0x10d61f584230ee6 0xb8e471810105c5 0x218c36fceef1169) (w 0x1474171863111a2 0x91c24e83bf0976 0x142476d869c85c7 0xb9c0db8005093a)))))))) (q (q (q (q (q (q (q (w 0xccc284877a8df7 0x21ca399c2eb0d3a 0x108421247839972 0x109601089868843) (w 0x214a14dc2a10535 0x8446887e715de 0x22942a387e28543 0x261e667884c8f67)) (q (w 0x1d52582c18f012d 0x179a5a6c36f06e6 0x3b8a2f3c3f10822 0x82c20e4b619dce) (w 0x2d3429683990882 0x35c0d882e90df6 0x12dc002800b0f16 0xe641b981ea8df7))) (q (q (w 0xb3c1728c83041a 0x2c24e86fb0e66 0x108476d83f1000a 0x35c002800b0f16) (w 0xb9620f863e83d7 0x1d24391871d03d5 0x2d402680d90e36 0xce432141eb800a)) (q (w 0x6dc4358873186e 0x2c3cd84b703d6 0xe620f5c005009a 0x3a4c5a686dd1906) (w 0xb9c1748f0d0d3a 0x3b6c1e58f370362 0x1d24391871d093a 0x1405a80d90e36)))) (q (q (q (w 0x7ac25c89c3009a 0x1bc58241eb893a 0x8d418c8441083a 0x14243bd831d0a5a) (w 0x9ec0bb43198f16 0x9cc0bb427b84f2 0xc7613d820d04ea 0x25e18e837d012d)) (q (w 0x63c04b850b026d 0xb3c17387f100de 0xfc476d83190d3a 0x2c24e84d907d6) (w 0x1cf439c87310ece 0x36438d87490e3a 0x25e25b80d7000a 0x9d4139818f02ed))) (q (q (w 0x5a405241378536 0x25a052c27b031e 0x13640f5804d016a 0x84204bc8e3093a) (w 0x1b743aa8137014a 0xb9c041869d0a1e 0xf2c79b8e930362 0x1274208840d1db6)) (q (w 0x1c7439e872f01ae 0x13406c871b0e92 0x25c25c8005016a 0x127426c81eb0542) (w 0x2c12041c0d711c6 0x1bc28582350626 0x1fc461b852d1ea6 0xfc41e789c31156))))) (q (q (q (q (w 0x1cf4398849d07d6 0x7ac04181b70ec6 0x1c7438d878b0e92 0x1406b80d90016) (w 0x13417180b5048e 0x20e471849d09b2 0x1fc415284410981 0x7c0138f09083a)) (q (w 0x323441d8c630b46 0xfac1f885e70972 0xe8204bc005093a 0x25a052c29f067a) (w 0x136402682e3016a 0x25e04188e3093a 0xfac2f38c630971 0x168c0068239093a))) (q (q (w 0x136402680b5000a 0x2d82006c8e3093a 0x7c013820f03c2 0xb8c123800d01aa) (w 0x25c04188e301fe 0x1af437785de801b 0x25e46784b88107 0x234209bc40d1a69)) (q (w 0x5a60058c470dbe 0x5de42c8009109d 0x147409b81690979 0xfac0268005093a) (w 0x5a672d84b8826f 0xbb209bc49d026e 0x3a4c1688435062e 0x258a0c7c49d0846)))) (q (q (q (w 0x23447868853059a 0x2c0c784bc83d7 0x127428f8525188e 0x7ac0b4823987d6) (w 0x13407f8005026e 0x4de24e88e309b2 0x4da0f5ccf1109d 0x1dd209bc00d048e)) (q (w 0x9c10781e11e42 0x91c47185a3003e 0xefc00685270a3a 0x142f34247826e) (w 0x12e426c804d016a 0x4dc1df849d11c6 0x1e6c45b4137848e 0x91e1eb82d10e4a))) (q (q (w 0x12ec25e82ef0a4a 0x21aa13ac1b7000a 0x1e6c29284b70f06 0x13413a80050016) (w 0x9d624e84d911c6 0x843f7819313c5 0x3413a89c284f7 0x306213ac137093a)) (q (w 0x16ec138804d0e8e 0x6e47098c17041e 0x149c2d1801f004e 0xefc09b800d0a4a) (w 0x127426c88e304ea 0x20ac6188858801b 0x344e141b98042 0x14b2006c49d026e)))))) (q (q (q (q (q (w 0x1c943c381b51736 0x40408184270ebe 0x147400488b50aea 0x1f3423f862e826f) (w 0x383213acd670b66 0x67c43a87cd02e6 0x22bc13a8179032a 0x156400284d7026e)) (q (w 0xb3c64141378a3a 0xcec52b817d072e 0x1e1c5e9852d06da 0x2445a87730ebe) (w 0xfcc0c7429b8a3a 0x119414d88cd031f 0x1564002813709ba 0x12f425d844501ea))) (q (q (w 0x2dc209bc565093a 0x191449f83310436 0x4dc46c88bd0437 0x12ec25e851d0792) (w 0x359c3e24137893a 0x1f8c20e819500de 0xa6c2208009114a 0x12dc28385650aea)) (q (w 0x35c2ac80050a3a 0x19ec4e486f68537 0x6544db85b30cda 0x8445287e30f66) (w 0x22a42a387e685c7 0x3640818ee08627 0x15d406b831301a2 0xfcc74943178ade)))) (q (q (q (w 0xc5c26e83198796 0xc4c068849d0ade 0xb8c004800501ae 0x12e42b280d70ab2) (w 0x2a14dc49d0536 0xc6421384dd0206 0x15bc068849d0796 0x11fc59443138aea)) (q (w 0x14746b385b30f9a 0x12740ca83130972 0x35c3f688cd0ab2 0xc5c2b288ae862f) (w 0x4dc002829b063b 0x1b8c5fe429b801a 0x3a242d986f10916 0x22c21bec547032a))) (q (q (w 0x19141be83bf9d0a 0x236445e87ef0d7a 0x135409b80d70536 0xb9209bc00d0ab2) (w 0xcec3cc85610f0a 0xbcc61b8643181e 0x12ec43180f51e22 0x215214dc1b7093a)) (q (w 0xb9608184dd0092 0x15d42b784270016 0x6dc00283d5093a 0x6dc60d849d0886) (w 0x3414d831d863a 0x3209bc137000a 0x32209bc1370aee 0x684427429b949e))))) (q (q (q (q (w 0xdf610d81eb114a 0x22bc0d0818f04e9 0x141be88cd10b2 0x147422285650792) (w 0x127425d84bd01ea 0x14189418f8ab2 0xa8606b82a104eb 0xb8a18bc317115d)) (q (w 0x9ec42d42e38012 0x1474171831686fb 0x1424e82a10972 0x159406b837d0ab2) (w 0x91a0c7c577031e 0x12ec25e82ef186e 0x6dc172831d036e 0x140068137031e))) (q (q (w 0xe145e94137893a 0x91e08184dc831f 0x236442c8aef0fd9 0x1a420d42a18042) (w 0xc7672182ec862f 0xcfe0d8833f05e5 0x106a20fc2d10e49 0x119423084dd008a)) (q (w 0x16fc3328efa808b 0x108e1c287108843 0x10d61f980690831 0x137458484110385) (w 0x104639280b90387 0x2692221c8670615 0x110e2218ee715f6 0x14b40a6817d0aee)))) (q (q (q (w 0x784002875f0f0e 0xc6c18a8565041e 0xac011802505a6 0x1d34208801d0006) (w 0x143b984270e86 0x12f422280f5059a 0xe2ba849d0976 0xc5a0a6c7430465)) (q (w 0x5343b9846508c2 0xc003800105ca 0x12ec25e80f5088a 0x1eba001c005093a) (w 0xc006414d8212 0x15dc4684003826e 0x8ce01085591916 0x322c46842d3919a))) (q (q (w 0x34169883a862b 0x2ea001c003026e 0x312a05dc1310202 0x78c14f8c830266) (w 0x943f8820f0426 0x2ec392802b0046 0x109c31e874d02fa 0x142ba84450ee6)) (q (w 0x3407a80031e1a 0x9624e84bb097a 0x1372098c3f3048d 0xfcc03488d30096) (w 0x402287730e86 0x210c0c7882a808b 0x2102099c2d50097 0x784221813305aa))))))) (q (q (q (q (q (q (w 0x740158023041e 0x156400280bb0e4a 0x94213863d0aee 0x3d425d8445008a) (w 0x4dc0018f0d097a 0x15d424e8005001a 0xe0068565001a 0x318a011c51d0ee9)) (q (w 0x12dc31e80cf086a 0x3d6171888c804b 0x3d429582330049 0x141c28e8559000a) (w 0x1e9a011c0230aea 0x3d608280258212 0xb5459c8a2116a2 0x210445d88d90d8a))) (q (q (w 0xf9c63341338042 0x210c3ba85330a86 0x3b0a119c021106a 0x91e2b78575008a) (w 0x70a169c0210629 0x11405a87430e9a 0x15bc0148247172e 0x1424e82d30796)) (q (w 0x8cc06581330ab2 0x32c09980230972 0x1a9c2eb4023893a 0x70e0678c62808b) (w 0x8a123ccdd05c9 0xc09b800d0aee 0x175a001c00d0aca 0x7c20e40238c32)))) (q (q (q (w 0x68455283ae862b 0x5241cd43178042 0x16fc01141498296 0x20e447f86bd0047) (w 0x841c0414b906e 0x92601082488637 0x20521c0c02111dd 0x844e444118042)) (q (w 0xd2e010834a8887 0x2b3a1a3c021068d 0x8456044c18042 0x142e010897489af) (w 0x26f2287c02116c5 0x845ac452d8042 0x179e0108b808b47 0x4a31fc0211765))) (q (q (w 0x843ed40138042 0x1b7e010896c8dbb 0x5a15ec0210579 0x8400c40178042) (w 0x1bee0108c8a8033 0x325a397c02117a9 0x8465847318042 0x1ce60108b7c8e67)) (q (w 0x2fe239ec0211549 0x8468447438042 0x1d360108cb68e8f 0x2aca21dc0210875) (w 0x8465e475f8042 0x1d9e0108c988ec7 0x278a3bdc021108d 0x8459e47838042))))) (q (q (q (q (w 0x1e1e0108e008f0b 0x24ca3c5c0211bb5 0x845c347b38042 0x1f9e0108c948fb7) (w 0x3b4a40ac02118e5 0x8450948478042 0x22360108e6090ab 0x3ada45bc02113ad)) (q (w 0x110418a40218042 0x233e2b2800c862b 0xbda469c1050299 0x359c3db48ef955a) (w 0xecc1438aac9267 0x36a18bc1a1062e 0x109c39b8b09016a 0x1f8239bc029000a))) (q (q (w 0x1c4a4b6c1930342 0x1fe218bc73d062e 0x2e2400d49758026 0xb5436287f714e2) (w 0x32b400149bd8fc6 0x22bc61588349393 0x12e025884093af 0x320a4f1c1c30979)) (q (w 0x359c3e64a1386de 0x1fb45fb81951652 0x12dc21a81c30c7a 0x14740018559000a) (w 0x15d446788af0a0e 0x2dcc25e4a4f801a 0x170c24e8a4f154b 0x3682527c9c90006)))) (q (q (q (w 0x80c23284dd01fe 0x24643c244658b86 0x91c0e14ab385aa 0x24c4002849d0196) (w 0xb542328ab31de6 0xc24e8a4f0d82 0x342ac89c90a3a 0x16ec3328838848f)) (q (w 0x70c56b44658c72 0x119431e8a07086a 0x21044218575136e 0x1409b849d048e) (w 0x233c00185c30ab2 0x15dc00689c90a0e 0x643d34003801a 0x6400b87ac848f))) (q (q (w 0x156416944658026 0x233409b883b001a 0xe00685770006 0x1a32006c1cb11dd) (w 0x188466341378cb2 0x206a3d6c1f505a7 0x206c0d08a59062e 0xc6a18bc003093a)) (q (w 0x233e1d983b506a2 0xadc556831b075d 0xc6a467c8cf0556 0x23be1d983b506ae) (w 0xe141d949c9858a 0x2b0606588fa949f 0x73431386c51631 0x35b41a88730959f)))))) (q (q (q (q (q (w 0x6400b897495df 0xed415b831a92eb 0x7243c043af875e 0x159418b47818c4e) (w 0x9d440743178ab2 0x20a425d84b9062e 0x229213ac003093a 0x15943af81a115de)) (q (w 0x25b218bc0cb0ab2 0x293c4c48aef81ae 0x9d418b82c50aca 0x13547424317995a) (w 0x7346e88aac949f 0x210c06b837c960b 0x22c40d083b5160a 0x22f41628627149e))) (q (q (w 0x12ec13a8cad062e 0xc4c4154275893a 0xf240658845159e 0xc408849d0972) (w 0x12ec13a8cad109e 0x643c74275893a 0x1ecc1d943178026 0xebc1ac83490636)) (q (w 0x143c3d98bc086fb 0x25c21d7c9350692 0x26da567c6c10b46 0x19ee2d986f70cf6) (w 0x3762582cc211ad1 0x5c1234b198c3a 0xce43ab42478026 0x2edc2f34b3d8666)))) (q (q (q (w 0x20746f28b3903a6 0xc24e88291386 0x2d4616a88fb0196 0x1e4418381d10849) (w 0x6544598d1d03ea 0x2cc06789bd0e6e 0x15d43bb81310e3a 0x1eec65688bd114a)) (q (w 0x32c2b2838f16a2 0x127425c80291812 0xb54170827511f6 0x15bc24e84b90796) (w 0xfc43d688c48167 0xc4c25c427587d2 0x2cc42083138976 0x14b2059c49d10f6))) (q (q (w 0x8243fe456f8cda 0x19142ed4209920a 0x16ec2e447378c4e 0x20a46a78784937b) (w 0xb543608003093a 0x12743dd8c1296a3 0x12745a886fb14b2 0x4ba52cc0b30ab2)) (q (w 0x281c25c4b5180fa 0x8cc2e18b59893a 0x1bdc29d8ec08467 0x19ac221864d12f2) (w 0x2d861c587e1084a 0x1424e83130465 0x2ce0598a590aca 0xc4e36281cd1631))))) (q (q (q (q (w 0x7140e588d31ce9 0x29664028e8091a7 0xe2c212834b12ad 0x2c6670d82f692af) (w 0xc1c08b8425038a 0x2c625b1c2d50616 0x209a58cc1c500f6 0x241a5bec0031566)) (q (w 0x23125c0c6c10b46 0x2e1e0f081f516aa 0x1e9a5b1c13316c6 0x384077811312a2) (w 0x2acc5be82d516c6 0x2d8e2ac80b30a3a 0x4142128b190f4d 0x2e1c16a830b060e))) (q (q (w 0x1e9a58cc1331a3a 0x2c6407080ef1c8e 0xb545be8ab316c6 0x2ace059851d0ab2) (w 0x19ea58cc5651069 0x35c45c7467b8886 0x2540ba4b6387d2 0x2b5c0e181470206)) (q (w 0x25642086bd105a 0x6540cf87d50f6e 0x19ea0a3c57502f2 0x5d637087110716) (w 0x12f420b83f30385 0x25449943f3893a 0x51c0ba87d502fa 0x1c441b6838b0f0e)))) (q (q (q (w 0x210402586e10aea 0x15645598565106a 0x253204ac0b30a3a 0x4244b2414786de) (w 0x37c07487ae9267 0xabc15d824892cb 0x18e458b8d809567 0x127431e86e105c6)) (q (w 0x1405985070a3a 0x15642b288af0aea 0x9341b9894c8c73 0xbcc1d0839b059e) (w 0x5f419d80d714ae 0x14ac0c7884d16fb 0x141c2ac85750c72 0x22bc00280950166))) (q (q (w 0x6543eb46398aca 0xadc4fa4b898342 0x24d421183b306d6 0x377c3f2436b870a) (w 0x1e1c35082e3177a 0x26dc5e986590716 0x6543e987ed0dc2 0x164c28e85590006)) (q (w 0x2e5e0ba882685c7 0x2e5c20b817504e9 0x15d431e8441088a 0x141c28e85590006) (w 0x18e417180050b26 0x2c5c3f242e38166 0x1e1c35e87e31bbe 0x26dc5e986590716))))))))) (q (q (q (q (q (q (q (q (w 0x156417187ed0dc2 0x2ad2171c0b30a3a 0x1c441c587870d7a 0x156424e88590dc2) (w 0xb8c04a80d70a3a 0x2e5e31c81a10166 0x2e5c5d9c57516f9 0x14ac04a80050a0e)) (q (w 0x20425cbc0b305c6 0x21625dbc827031e 0x27ac1f9436b86d6 0xe2c23f87870d7a) (w 0x1b840c78bd30b66 0xc2ba8bb706d6 0x18e4170851d0ab2 0xb8c04a8145000a))) (q (q (w 0x14ac5d98b970166 0x2cc283800505c6 0x7345084095812a 0x35c4463418f8d8a) (w 0x40426e8b0907d2 0x21fc1e88b990e3a 0x24d2171c49d0262 0xeba1b5c19b06b6)) (q (w 0x216c2b288b10342 0x18e604a8a4e87e7 0x21fc24e81310385 0x127417184bc949f) (w 0x1ddc52780031052 0x3bcc29585070aea 0x25443f80b311b2 0x293e2958b7c85c7)))) (q (q (q (w 0x141c0ca87ef0aea 0x210c31c88b110fe 0x20a446c83f305c6 0x2df605980950006) (w 0x6041128297072d 0x1c40d782e9169a 0x22f43948c370376 0x7d46b8871d0e2e)) (q (w 0x12f420e88c701a2 0x11042228b090262 0x18e443f85070c7a 0xfa44d2807b003a) (w 0xb8c42180ff09ba 0xc41488d907e6 0x293c24e80b3012a 0xb8c421887f0a0e))) (q (q (w 0xc41488d907e6 0x2982098c0b3012a 0x21fc31e8441088a 0x141c24e8131149e) (w 0xb8c421863910fe 0xc41488d907e6 0x15d45be80b3012a 0x2ce07f88e2812b)) (q (w 0x8e2098c2b71a5d 0x22341d642e3879e 0x21021cbc385058a 0xe5c3f643f3981a) (w 0x15d623a870c89bb 0x166c31cc1791c1d 0x135425988fb0196 0x1622394c5930d92))))) (q (q (q (q (w 0x293e5e98a3308f2 0x2fea45bc425116d 0x3fc3944a618a76 0x64c3bd472991c6) (w 0x2df640888270fa6 0xe1445b81930261 0x64c26e41318fda 0x238c07f813106fa)) (q (w 0xe02098c00316fa 0x2cc45b84dd8c9a 0x2df409888590fae 0xc394851d0a4e) (w 0xb8c68f4131812a 0x8e624e823907d6 0x5a624e816909b1 0x2104075895711bd))) (q (q (w 0x203a171c8270fda 0x1eda5cbc7d312fe 0x20da5d9c19119c6 0x1b2c38e865307ae) (w 0x1a940c281010df2 0x12f43fc81f30616 0x383c06580e901be 0x25f445b83631766)) (q (w 0x164c36484d50966 0x136402680ff000a 0x28421ebc6e1093a 0x39d4360835f038a) (w 0xb8c5cb83d70faa 0x5c00d42e381fe 0xb8a1ebc0130032 0x149c28e88e30006)))) (q (q (q (w 0x4c604a813102d2 0x9245a282db18f5 0x38cc32c866d103e 0x137440e84250f16) (w 0x98437b42e38012 0x238c02682388d97 0x5a4098849d09b2 0x2542098c005012a)) (q (w 0x163c3de423985aa 0x1dc03e807b0f8a 0x234c1af82f892fb 0xd7e36082d51cea) (w 0x206c45788e301fe 0x5c3c74b978006 0x160c2be854301c2 0x1bec48c8a211c16))) (q (q (w 0x209c16a8e750d82 0x1b045b949198006 0xb5473a87bb1442 0x2b0407f849d0972) (w 0x2e5c47180ff1232 0x210248cc0950262 0x8ce09889190466 0x260417e80bd0299)) (q (w 0x1b0416a88d306be 0x2d043c388de829b 0x1b841afc6c101fe 0x234e001882711c6) (w 0x3a7248cc1f30f4d 0x234c5678133170e 0x8cc47180ff0a3a 0x246474e4133812a)))))) (q (q (q (q (q (w 0x4cc07080ef1702 0x147446988e301fe 0x278a099c0950466 0x148c24e83eb0632) (w 0x7845aa883891a7 0x1dd44d08b930616 0x203c45b864d0576 0x238c07f88410006)) (q (w 0x254119851d0266 0x229c6b888a48267 0x24661f883cf0467 0x270a4f1c2d10631) (w 0x13744528ac18a3a 0x35c3f083631606 0x3fc45b86e1093a 0x12f226ec0031036))) (q (q (w 0xc40d84dd1232 0x127426c88af07d2 0x4c4099809511c6 0x2dcc6b888c489bb) (w 0x2e0616e8c6a9233 0x2e1e082808d10cd 0x2e1c1c08ed1116d 0x5d42c1857d17f6)) (q (w 0xa843bd89870fae 0x32c06b8b8916fa 0x137409981310006 0xe1415b83b28543) (w 0x209c0d0877a930f 0x1af474b4b7d9022 0x2e1e25d8ab50a3a 0x216437080b3116e)))) (q (q (q (w 0xc5be849d0342 0x21643708b86972f 0x238c07f88b7130e 0xc24e8b7d172e) (w 0xa8626e80950542 0xe841cd82a31699 0x67c3d849878302 0x151c1714b7d832a)) (q (w 0x1f925c3c8270fa6 0xfa40ca83f10f5a 0xa7459e89868f5b 0x151c7688380930f) (w 0xb7463587e4972f 0x9d45cb801b07e2 0x347445b812500f6 0x3fc0018b870f5a))) (q (q (w 0x1a1a13ac0d70196 0x1eb631086650576 0x238c24e827509b1 0x9d609984dd012a) (w 0x137652b852313c5 0x1f4a18bc017062d 0x12ec28e80ff05c6 0x1274001882704ea)) (q (w 0x404469809511c6 0x9d425d804d000a 0x254471849d09b2 0x1e1c35e88b285c7) (w 0x1b841848b3f18d6 0x1c8c3bc869d059a 0x18f428489190202 0xfc41f583cf07a2))))) (q (q (q (q (w 0x1341f480ff000a 0x12f425d84450a3a 0x1417184dd093a 0x4c404a88e309b2) (w 0x127413a84bd0976 0x922098c1330542 0x149c3f7413386fe 0x1abc310891e84eb)) (q (w 0xfc446382a198d6 0x1364001882907d2 0x25447180ff093a 0x2d3c28740958262) (w 0xb546354131926a 0xdfe5c087a885c7 0x5e40c98a2d0fa5 0x140c47180ff0252))) (q (q (w 0x135425985930ac6 0x25226ec0030d92 0xc04413463d8aee 0x32c26e881b0342) (w 0x33f23bcc0950006 0x137600184dd0a4e 0x137440d81a109ad 0x204440787790976)) (q (w 0x137604a8003093a 0xc1a3bcc1af1c89 0x30ac457491983ea 0x2d3e61587ec93c7) (w 0x25a5c3c1010631 0x35406781c30e4a 0x1ca42938b4e812f 0x33e0d089e30326)))) (q (q (q (w 0x149c06acce30f61 0x70e0c9819d0e52 0x24cc099c3830265 0x70c3d788af183e) (w 0x68406780e101de 0x33e26b863d09ba 0x70e0f780770449 0x21420f7c5270e51)) (q (w 0x238c07f82e311b6 0x33c31e84dd093a 0x64c0f787d4819f 0x21020f7c82b1312) (w 0x20ac47180ff0262 0x33c26e863d03de 0x8943e4822c819f 0x23fc31386868263))) (q (q (w 0xf4477041ef906e 0x1ca60bc8b8289bb 0x1bf441386c1168d 0x148c5c347c9871e) (w 0x3ac47d84bd0fa6 0x136407f87c90196 0x1274409863d11c6 0x1f2604a80cf0006)) (q (w 0x1072330c27f0cc1 0xc547a749e38882 0x137404b84b91cd6 0xeec53e83770db2) (w 0x238c05a84d9009a 0x18f404a849d0ae6 0x24f44be4097819e 0x9c2cf848714fa))))))) (q (q (q (q (q (q (w 0x39ac25b812b02f2 0x35840b485031c1e 0x135425980970b26 0x1341dd80ff0d92) (w 0x1f2431e88e309b2 0x25e04a80cf093a 0xddc08088d31e9d 0x167a0b4c04d0776)) (q (w 0x10340b485930c72 0x25c47d84bd088a 0x136436484d50966 0x18f447180ff093a) (w 0x136204bc095019e 0x12f422288e302d2 0x25406588fb093a 0x32c25e840d1a6a))) (q (q (w 0x127431e84d9012e 0x1a443824097819e 0x9c18685c906da 0x2d8c73581f5106e) (w 0x203c41688d3171e 0x136402680ff012e 0x127425e80b50972 0xc04a863d11c6)) (q (w 0x13645b18a06819f 0x25c001880f093a 0x22ea04bc63d019e 0x122c2d940cf83d6) (w 0x3cd403889e282d3 0x141bb898700e3 0x21441b588c483d7 0xfc418ac1f50fca)))) (q (q (q (w 0x3cd21b5c36d061a 0x494033836b13c6 0x1c9439581eb1712 0x13438d87230e3a) (w 0x32c06880d701b2 0x238c07f84bd09b2 0x25c04a8003093a 0x1f0a0f5c0050c7a)) (q (w 0x1f844c68191130e 0x1c8c38e872508be 0x35c06c804d1c1e 0x12f426c80cb01a2) (w 0x135425988e301fe 0x25c04a86c9093a 0x7ae0f580050c7a 0x364026872508bd))) (q (q (w 0x238c25e84d901a2 0x25c04a849d000a 0xddc7a7436b8c7a 0x117e22283b91c6e) (w 0x18e624e84d90b26 0xfdc18a86d90e59 0x234a18ac5930772 0xee41f883150202)) (q (w 0x136431c804d01fe 0x25c04a849d11c6 0x11218ac1eb0c7a 0x33e431386450d7a) (w 0x136422f809487ef 0x34d404b863d093a 0x18f424e84d9081a 0x8cc28f8b8688bf))))) (q (q (q (q (w 0x7ac1dc83cf07e2 0x127426c83e9062a 0x1c1a0f5c63d11c6 0x1b6453e4233957a) (w 0x18e60c98cf0862b 0x994124472d8fca 0x234e3a587768f93 0x3cd434a81710a21)) (q (w 0xf2c2b985cb09ba 0x13400580d10972 0x5c624e84bb09b2 0x1431e809511c6) (w 0x1c20f5c09703d6 0x1c6c1bb89870e56 0x364005871d0e46 0x25422f84bd01a2))) (q (q (w 0x13640268813012e 0xc0f588e3093a 0x33c441340718c7a 0x1c4408845f8342) (w 0x2540b8800303d6 0x7ac4718813012e 0x702038c63d0006 0x1d1417782ed04a6)) (q (w 0xf3c18c8c4705a2 0x147c24e857307a2 0x204c04a836b096e 0x1c440d863d09b2) (w 0xc0f58097093a 0x165c005816a82e3 0x5c425c84bb0b36 0x25c04a80711036)))) (q (q (q (w 0x127426c804d1026 0x18f400181eb11c6 0x256220841680e3 0x7840fa85eb117d) (w 0x171204bc6350c66 0x22fc6b888b5079e 0x18d431986311b32 0x5ae00180711042)) (q (w 0xb340b58a6b0615 0x127431b869d012e 0x1c400188210c6a 0x130415583468007) (w 0x2dda038c193126a 0x2c4c2fe409785aa 0x339c420416b8c46 0x7ae67a884082e3))) (q (q (w 0x21e412480c5065d 0xbdc470869f038a 0x7b40f9834b12e2 0x235c4ab88df060e) (w 0x2a54463431985aa 0xc1c07f838b046e 0xbec1a581ed1682 0xc16a83190d76)) (q (w 0x20e45c7890486d7 0x15ce55c85fc8883 0x1354220862302d6 0x1c3441b83050cb2) (w 0x1a7c35086b70e22 0x1106001883f1a82 0x172e0ca85010251 0x110435583030e21)))))) (q (q (q (q (q (w 0x20fc42185cb0883 0x1e1a2e5c00306d6 0xe2c1df463d8716 0xbec1a581ed060e) (w 0x2c6416a83190d76 0x156400184d50b96 0x89412d84248633 0xc1438843bf860e)) (q (w 0x1ec0e582f7077e 0x230a2e5c2d51536 0x172c171830b1a7a 0xc46b88b91352) (w 0x32c3dd82d5071e 0x25c10c86ce8b97 0x33d404bc9bf0d76 0x172e1c780cb0b96))) (q (q (w 0x2d1a38dc5651159 0x1e14395c0cb134a 0x1aec4df8a210396 0xc16a85cb0e36) (w 0x172e2ac838f0196 0x4ac36a821f12dd 0x32c28084410da2 0x210c58c8003107e)) (q (w 0x15642bb83190b96 0x260446a421f8196 0x236c46143199536 0x127418c82e30883) (w 0x1c6e10f85cb8006 0x1aec3c2c0b3168d 0x87c1c780cb0e36 0x5c441f421f8dfa)))) (q (q (q (w 0x87e001821f02e3 0x235c38dca9b1ce9 0x25c567872a91c3 0x288417e81cb11c2) (w 0xe3c06580031206 0x62c2cd409785aa 0x32c1b580968e57 0x25c0018170812f)) (q (w 0x14046f74097843e 0x215c61588d482e3 0x3c145a3421f8196 0x2cc1b5c2d51442) (w 0x32c2bb821f0d76 0xadc260421f8dfa 0x1ec3fc82dd1e0a 0x64c68e80b3024a))) (q (q (w 0x2ce41580cb0aee 0x14040d08e6f1771 0x18ec41a42b79b2e 0x2cc3ea8577056e) (w 0x32c10f883f1056 0x2a6c0f6800c8167 0x235c42b8b5715f6 0x39d2006c2d50196)) (q (w 0x2ab210fc85b10ce 0x28840e5821f19c2 0x3435d89bf05f6 0x20aa006c0cb05aa) (w 0x149c6b1421f80e2 0x87c3ea82b7106a 0x2cc006883f1056 0x3600180cb012e))))) (q (q (q (q (w 0x172a04bc57711b5 0xc18c40b38aee 0x22dc4818a20843f 0x87e00182d5043e) (w 0x38454d895110f1 0xb54001821f01de 0x2ce00180b311ae 0x29f210fc6230d9d)) (q (w 0x1aec6a042b78dae 0x3bdc11640b38166 0x13062b288da8633 0x2b5a2e5c9c51069) (w 0x18a436748e18d6e 0x2384001883f15ae 0xc059883f001a 0x2ce0e48a24801b))) (q (q (w 0x16da314c6690bf5 0x19bc34548e1892e 0x14b437782af120b 0x191431385d8926b) (w 0x25465128248927b 0x25424b7c45107c5 0xa0429682d7162a 0x1e9a16bc22b045e)) (q (w 0x17624a8c07b00ee 0xd2c17b497d9cae 0x73416b498781d6 0x176401e8e5685af) (w 0x3c0ef49e38bba 0x8ac116825902d6 0x151400c4a6b8d42 0x313425c4acf8a6a)))) (q (q (q (w 0x1f541ad882a95af 0x2c6632685bc9627 0xf1a49ac48b1269 0xb5c49e807b00ee) (w 0xb5e0e6858f0c4e 0x2d3e2be85831501 0x154a5b1c5bf1279 0xf3c5794b778a26)) (q (w 0x35b458a89e2970f 0x22e40e68627162b 0x2e1e1aa84b3170e 0x110c559866d03dd) (w 0x150c4ba41ef869e 0xb9c2e44b898a66 0xc625cbc69d097a 0xb6c2f084751566))) (q (q (w 0xa860fa8c6b0542 0x5aa5d9c3e909b1 0x2ae41e1416b83ea 0x106402385ec976f) (w 0x2f560e782249783 0x23525fcc2dd10f1 0x27743f54c098006 0x3022609c193181b)) (q (w 0x2c2c5354c1982e2 0x87c35081f502d6 0x142a0b5cebb0c46 0x3bd4185421f8712) (w 0x350411b86a501fe 0x5ac4628c19115e 0x302426a800d05c2 0x188e0c989c882d7)))))))) (q (q (q (q (q (q (w 0x27265638bf918d5 0x8da535cf491185 0x5d45544b0b81fe 0x1fac0ca85470ab2) (w 0x22b40b5800d01ae 0x2aa641e81758006 0x2fe629985431501 0x2aa2604c47f082d)) (q (w 0x30664718aa98aca 0x17fa610c9c90881 0x2a6c2718ecd0cfa 0x27264e486210fb6) (w 0x2aa424e8d1d1841 0x35c3f581950196 0x344568c1901fe 0x2a02610c83d0006))) (q (q (w 0x30c6299854307ce 0x922620c6a50f0d 0x313637b8c4b8c9a 0x18fa5dacbb518d5) (w 0x1d5a31fca9b00f6 0xce41998723053a 0x6443e58eab0206 0x235c6b087eb10ee)) (q (w 0x318e70780d901a2 0x21e403b85030259 0x1fac5638e0f01be 0x164c00188d71ac2) (w 0x17aa563c4b309aa 0x230c0f085bb157a 0x21dc3528b2f0616 0xc2411e838c98cf)))) (q (q (q (w 0x1bd435586e50042 0x166c28e852518ce 0x3aac19883390666 0x235c56381791d7e) (w 0x3fc001816b001a 0x1eb45354ac7871e 0x5ac00188b70c9a 0x3032535cac701fe)) (q (w 0xc038c49d00e2 0x308460c8a6b10ae 0x29ae001800d1552 0xc1432983bf124d) (w 0x235c5e984250606 0x2a6c03d81cf0aee 0xc0e45c85590d7a 0x2f4c11e8bff0f0d))) (q (q (w 0x15dc46b86e1116e 0x29ac45c86bd093a 0xc0c2ac816b0006 0xc0b58a6b02ea) (w 0x33e4353893c82eb 0x72401043038d7a 0x1af432286f10606 0x151c4ed87ea8043)) (q (w 0x12740108aa98a3a 0x22b447180ff0006 0x22e400681750006 0x5d6001816b14d6) (w 0x269c1ad82ab0dbd 0x2b1e2b2817491c7 0x61475583311005 0x5d453588b902d6))))) (q (q (q (q (w 0x2f52401c003158e 0x7b454d828700f6 0xd8c22188b70f16 0x14ec2128a4e958f) (w 0x2b1c49386f50ca6 0x235c60686e10d7a 0x3424e84d51006 0xc53588b902d6)) (q (w 0x37ea401c1750b26 0xd3e1a784431566 0xd3c4048ab31bf1 0x14ec54086270c8a) (w 0x1c442b434f8a9e 0xc00681751006 0x5d6314824880e3 0x1b8c24584911029))) (q (q (w 0x33e41818b6507ee 0x193409983ac8c53 0x121c20d4803858a 0x2b1e67a88a694d7) (w 0x5ae0388ce702d5 0x2b5e5cb86d715ad 0x1bd25cbc63d17a5 0x35c3f74bd58886)) (q (w 0x16ec1e78ad697ff 0x29862a78a6095af 0x306637b864110d5 0x1ad4367861f0e59) (w 0x121c594472d81ae 0x187c31288b29843 0x1ad4367883d18cf 0x31ce717872d8e5a)))) (q (q (q (w 0x1b3c7a586251149 0x1cb46398cf51036 0x2142396cce70d6a 0x21343678e2f0c3e) (w 0x1cb635a872d19ea 0x22f2639cd890635 0x1a044d34c7b9512 0x154c2898d329917)) (q (w 0x1ad44938b91120e 0xc6c3a34c8d8dc2 0x231c7a58c7a992b 0x1ad436788290c3e) (w 0x249c6458c8c98f7 0x322e67a86b50d9e 0x322c1ac86b51929 0x1cb46738c7b0966))) (q (q (w 0x213c4f5886a98f7 0x1c3c23c8bd2991b 0x2a246464c978dc2 0x204435a89270c82) (w 0x10940d54c8d99ce 0x32340d5c3630886 0x2ad2646c0d70fae 0x31ec42d8c8d1512)) (q (w 0x2b52396c49d0e5a 0x319c41c8ad5879e 0xfc42e54c7b8c3e 0x172c56a891a8b97) (w 0x33d435a86cf18f6 0x36a42e889409237 0x246a2e8c6b505ee 0x174445e491b9512)))))) (q (q (q (q (q (w 0x1b3c48d884315aa 0x187c41c45d18d6a 0xd5448dc8430b96 0x1ad43678cf50ba2) (w 0x2a2436e891a8ba3 0x33d408f86b50d9e 0x1cb467385d11242 0x246e2598c8a8ba3)) (q (w 0x174448d83591929 0x283c41545d18d6a 0x174639685d11237 0x1372396c0bd0615) (w 0x74c09943b98772 0xc1c5008adc89bb 0x280619f88809283 0x22f2507c3850e8d))) (q (q (w 0x39944314ad59262 0x193418d486385e6 0x322e30189e898f7 0x1b8c37a45d18ba2) (w 0x32563268424991b 0x9840ec4c999c66 0x32de2898a809963 0x337c1f1835908a5)) (q (w 0x18642eb85d9007e 0x32e62df86bd0c8a 0x303624e86391819 0x21e265ec5d10006) (w 0x44c1858ccf83fe 0x30ac16a80ef01c2 0x1c465e883f0dba 0x170c2e880031186)))) (q (q (q (w 0x32f679388ac9857 0x30ae2e88c2b0006 0x32e266eca9b1e09 0x3372670c4b305c2) (w 0xb5461a87f703a6 0x22e40388ce1107e 0x174400188c31856 0x32f42e88c0c9857)) (q (w 0x114c1f14c0d8ba2 0x17642eb8cbd83ae 0x185445c85bf0c8a 0x2e1c4124cdd8c06) (w 0xd5424e84b319ba 0x230c606894f107e 0x22925c3cc2b0ba2 0xa82606c81b0c26))) (q (q (w 0x33760fa822d022e 0x1ecc1164ce1876a 0x342672f88bc99fb 0x17ea697c6731465) (w 0x7345b14d338ce6 0xd5465e4b638d8a 0x191465c85d90bae 0x25ac40e86bd0b7e)) (q (w 0xb146704cb98c06 0x126265ec60309aa 0x6840ce844d08de 0x24fc1da868f0d0e) (w 0x32f445982c50c8a 0x185c3088cb90c06 0x11ac18c4cbd8966 0x143c334868d108e))))) (q (q (q (w 0xd241ac8855058a 0x4cc08284108633 0xc6626a831899c3 0x33f41d981170619) (w 0x1914343828d0522 0xc6445982c50a1e 0x184465c8cbd0692 0x30ac30184b30c2e)) (q (w 0x11343474319970e 0x1af4322893f1d92 0x147435389d2970f 0x1af4322893f1606) (w 0x68460988ac93a7 0x30ae5588c13893a 0x30aa65cc60f1e95 0x14746564c2b8ba2))) (q (q (w 0x32f610185c3175a 0x1aac1d684dd05f1 0x22e44048b030e9a 0xb5c45c44dd997a) (w 0x1374412800d0c0e 0xc64615894f107e 0x4cc54844dd8ba2 0xd54287883f1826)) (w 0x13762e884dd06b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,67),(4,140204712960220),(5,15089819494550180372486),(6,761165517469425716),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(16,1139536614571450518),(17,1099008066954502340),(18,138548599734404),(34,9261364533069216522436),(37,999898081778991156),(45,113262449524879),(53,436884902143926289),(56,1116985623300464725),(65,76473007717346079250292900),(70,544759511306622050728527675525),(72,108313439240333),(74,468425493705179204),(75,69825901289554),(77,792726454291046533),(78,2150098844208105591415719610859524),(80,69824827367446),(81,2576128492272010149849650237489193),(82,292758717542432797),(89,9335097462319832473769),(93,3210102791484643377171),(95,102265051635861),(103,125355063803968),(106,702640713217327132),(114,6678478045741919027240),(122,16912670852),(124,139102516584605),(152,54408155911284314405404804),(153,12953575596),(154,139104932864213),(155,127557308907631),(158,66498963579883003948712076),(159,981890832444645522),(163,2150158270771006118245676999884844),(164,418870503634346005),(165,9334935305786890158132),(166,9408979011455046459488),(173,468429892288667684),(180,1013431976714690720),(181,92915712581717),(184,16711950505),(186,8560329705972452130982),(187,1148538864144252992),(199,125906699329705),(203,7121298999746992775313),(211,134704470204557),(212,69219305180665321144688788),(213,140204712632477),(214,123709958062225),(217,1328598175166021636),(220,58035007166108946034851892),(223,10773132750418941878276),(224,10773348923201055662084),(225,792729753027379335),(232,99517413433477),(244,1324083581899038726),(245,136904298627124),(247,631425891567314566208260177972),(251,1040457422433755271),(260,906210194384796718875747663942),(269,9335083946571133788180),(270,68916630981380948010377385),(271,140200551784613),(273,436895897461628957),(281,2576121063724932449364843182899244),(283,56630687997974),(284,99517144940679),(285,1769972931565568044),(288,8117540287059636330629),(290,972894630453682326),(291,138553096519884),(292,12483674284),(303,77078356151918331623342253),(314,9371648620262064889941),(317,139650929770524),(325,13825794191),(333,42207248647614553676782130088520089747),(334,4362461201),(336,1044962121505644694),(339,11215841098488600633360),(340,91883048187080092137390096),(347,137997232824385),(350,106115355779217),(361,1148544911861424294),(363,1139544861512736937),(369,127005741097110),(370,3837314625581896466439),(376,454910295165706260),(379,103366241058964),(384,1139516820744831124),(385,1139536614571450532),(393,1040457421158785193),(394,69825095983169),(395,981897982156013608),(396,9334921752106047807552),(397,140200686117036),(398,626473226745202411854532853780),(406,140202632241307),(415,238715522013962260),(419,106115557081245),(421,103915996954781),(423,76473708707131677283164280),(431,1139548159443640343),(435,1135012671898681519),(437,1144048457918627988),(444,8523595835),(446,1148557006153785504),(447,76775312702481815798055038),(448,9408979018054733373590),(459,140204712665257),(465,1103503968926482582),(469,119989023840511190087385094),(471,139101174309024),(472,1139534415213011092),(475,80273342496835),(476,32039855016569794759639046),(479,77075994671426125643939976),(480,108311694327940),(481,109411205955716),(482,116008275722372),(483,124804368744580),(491,981897982155915292),(492,11953940565911115702276),(497,116561924366468),(498,125358017388676),(499,140204712927439),(505,1135013219036807220),(507,1139536614571671721),(508,4464575992130506661895),(509,12027736550504854511622),(514,126458200178887),(515,17114800359),(516,126457663250566),(517,9335178535359395365021),(520,127006345101462),(527,15089733919010300411908),(528,140203236565158),(529,140204511576257),(530,17114325164),(531,15053020595190753755202),(533,112709740839044),(535,217710617788460),(536,113809252466820),(538,468422194566078471),(539,120406322233476),(540,65289853454952273038524448),(541,9408979025202096021672),(543,140203236565190),(544,9150620954451239428178),(545,139100905914525),(553,139101979844796),(559,123708011511848),(561,2251609936497483573855380341899308),(562,1035947774888738918),(564,468430992672809039),(600,495453140528382039),(608,56631359103058),(613,990910679573102740),(617,9335115471769868869780),(619,12953493664),(622,9334921762001652457536),(625,14966907031),(634,1121530463204942039),(645,105015844151461),(646,9003002018649834406021),(647,139101174472878),(662,139100905971886),(686,122408425186410819356295234),(695,1148557009240957109),(697,8560329705971915210887),(698,1148555358832812231),(709,139653010940118),(711,125906229469331),(721,140204712632501),(722,114905475375169),(732,1022374296796299300),(734,1148557009912430780),(736,15436906723),(741,67706487298299552586178612),(743,5132066197616361355344569905619092),(744,1139547600761561152),(749,1062977070777794724),(752,1071984270166614182),(755,140199679328406),(785,140200685936797),(788,626466879183601087271725768860),(791,468418346409598993),(796,16980123805),(797,53332622876701),(798,9408979025752925896895),(799,9408956497304394850424),(801,200118431744044),(803,1044961021390258340),(811,1135037413527748780),(816,1648378493358686271),(817,1648386740299874350),(827,1144045712428351662),(829,631425892895669318738385305757),(869,1139540462862180517),(870,139104127328388),(873,136905574113496),(878,9335079428127093751968),(879,9335151500565008490670),(885,9003029041897000100018),(891,139104060407996),(893,140204712902837),(907,1751936540138848260),(908,9297861628023502684180),(909,9408956469816805326968),(910,1787965337157812228),(911,414377898519330836),(912,1751958533056086060),(913,1823994134176776196),(914,1842008532686258180),(915,7748447747163028619411),(916,88519209394236),(917,436900847075991581),(918,97867676164243),(919,1139548157161939118),(920,140202632290476),(921,1026940575633998021),(923,1139536612960837796),(924,959366238379032733),(925,116561924366501),(926,9408708777335462297748),(928,10810269458237556883522),(929,140204712665269),(930,3350821),(931,1148557009576534206),(933,3252519),(934,12953534641),(935,3350823),(936,1139514621720789020),(937,14352044320389790793794),(938,1783483730447679532),(939,1819512527466643500),(940,1842030525603495980),(941,3350833),(942,14499618272979467206722),(943,140200686035104),(945,1148557006153965749),(946,3350845),(947,140203236270257),(948,972865490509766791),(949,3252549),(951,3252551),(953,14942340130748496445506),(954,990890882524545076),(955,14610298737421724516418),(956,1067443828376248418),(957,140204712665248),(958,3219805),(960,1099004218327802025),(961,12953321629),(962,628947291516334629235603464277),(963,9335178535359059845294),(964,1139538264174731440),(965,140204713033900),(966,80273342496875),(967,756685010740740136),(968,1026900988382969956),(969,954843394345042004),(976,864771401797632064),(978,454896551270432809),(979,138548264091780),(980,1143994578694602878),(981,963850593599782998),(982,1148547662855119017),(983,1008886589873487968),(985,106115355779241),(989,125906229469332),(990,657604719426961424),(996,130304611565733),(1000,1121517267924459668),(1004,981901280825409620),(1005,9335115477817450897565),(1011,76473561164703735578198173),(1012,50583239294981),(1016,88859885123832280323784710),(1017,1121518367436087446),(1018,99515802632276),(1019,125906229543045),(1020,810728206269186100),(1021,120960709206197),(1022,544992186539229222),(1023,544996034964398118),(1024,544992186538844167),(1025,1139541010806177961),(1026,125906229502109),(1027,1139529467276435661),(1028,139103590383803),(1029,8117540287063797440645),(1030,127005338443912),(1034,981897982156251301),(1041,8302030241949530955840),(1047,139102919524565),(1054,55531176370196),(1059,71939646596761015184359593),(1066,1040433780048076967),(1071,54429382639636),(1073,626464154635858883737326747668),(1075,105563250786368),(1077,3984965149812410720297),(1079,3837377668281373466660),(1080,544759509646401568347849367685),(1081,3837377668281373466665),(1082,1134992872366907445),(1084,1116972980930379896),(1086,1148538315999994054),(1088,2150098844208105591415721020260358),(1094,1148557006153957565),(1102,9335083946570127753244),(1109,3837377677627222302761),(1115,140199276650646),(1120,2398315442904628437009),(1125,572013784035156033),(1127,1148524019999645856),(1129,10884056434532395089986),(1133,56631157776466),(1134,9335169515514951041052),(1135,12752167062),(1136,1013430876934242449),(1137,9335151500565343969437),(1138,6383316631413488566420),(1139,69825297276990),(1140,1098984424098644125),(1141,9408812373322977894598),(1142,463918594938707976),(1143,1148524019664027805),(1144,140203706269907),(1145,1026915284316102793),(1146,51682885394454),(1147,1148557009912430812),(1148,1148557009039884501),(1149,50583374045204),(1150,8707854093673433071668),(1151,130304208306228),(1152,130306355789908),(1153,16443154552),(1154,1062963875161702575),(1155,1148557009576755388),(1156,572017632124526614),(1157,747667363440779287),(1158,8117324066445545078824),(1159,8117432152836601970752),(1160,274854729019115366590001463342),(1161,977373484559269928),(1162,1148557007965880501),(1163,136904768757973),(1164,127006345150633),(1165,1139547607807819828),(1166,1139538264443338948),(1167,1044962122311188649),(1168,16980582616),(1169,972895727750660231),(1170,572017632124526662),(1171,1148557009576886460),(1172,990910679573217461),(1173,8412724170455587283040),(1174,9261116804849248575636),(1175,81919253839900),(1176,55531042127892),(1177,12752068743),(1178,76472860120867794385805481),(1179,9335178535356911689821),(1180,16712114228),(1181,1116974629257904180),(1182,9335151505515360886948),(1183,139103590645948),(1184,8486371573100698812584),(1185,139104060145843),(1186,139104663568468),(1187,139104663273524),(1188,1144013821154672724),(1189,1143996227424780340),(1190,262470492037476332793191841836),(1192,138549807693961),(1193,1098995419684708499),(1194,106115624304809),(1195,9408699764637844086932),(1196,1139548159443902652),(1197,11946606655),(1198,1139548159443738805),(1199,1139548161054572605),(1200,127006881996969),(1201,140200686010518),(1202,1008892638194090080),(1203,12751913107),(1204,468429891147554852),(1205,126455112474729),(1206,106113677393948),(1207,121510263562372),(1208,134153036538004),(1209,1008923427472842921),(1210,981897982156111924),(1211,139102986543292),(1212,139101979771037),(1213,572010484829126688),(1214,604184865318429938479120285828),(1215,16980025501),(1216,139100369002629),(1217,104465350074518),(1218,98409847750676),(1219,99517480599709),(1220,810736450055700532),(1221,954851638131720256),(1222,88521222914112),(1223,139102986403949),(1224,47834460618772),(1225,69825498669118),(1226,1139541563179573456),(1227,999917878961815702),(1228,9335052421375286984858),(1229,9335065933273479381197),(1230,46733808001044),(1231,1144045712428294318),(1232,139104060407987),(1233,572008835561537558),(1234,139648111247486),(1235,139101174366365),(1236,9408969986663605567636),(1237,972865490979455109),(1238,45633759518740),(1239,544994935452770340),(1240,69825498677313),(1241,69823350833184),(1242,69825498456112),(1243,140204713033950),(1244,262468981064678267941168398340),(1245,2150190453584585897409895756611588),(1246,468430992873914404),(1247,136901345706132),(1248,572010484829143110),(1249,55531511914578),(1250,572010484829167686),(1251,9335097462319832735908),(1252,344406966077647863615208094261266225348728),(1253,3837386693623106936873),(1254,3984965149813551693844),(1255,3984965149814021595204),(1256,1126034062429536443),(1257,9335097462317281615954),(1258,554003234286264358),(1259,1008912429335969844),(1260,9335151503865624019122),(1261,414377900465627165),(1262,436895898602479645),(1263,16712007861),(1264,118758464290951),(1265,73753035317191154599231637),(1266,53332622442513),(1267,68010194893611054185111712),(1268,16980582632),(1269,1026926273861558336),(1270,9003056068993060806852),(1271,8781695134059420057773),(1272,130857454665901),(1273,136904768676053),(1274,140204578291884),(1275,97311141625888),(1276,454892702174330888),(1277,114905475416096),(1278,55531511914516),(1279,8412580039323250327572),(1280,2150098844208105591414070947512326),(1281,810742502202318997),(1282,468429892288561160),(1283,1026919676791791668),(1284,314473646127153998484904353836),(1285,73752887527039391577047177),(1286,8523395679932774531204),(1287,140204713083073),(1288,134153036538020),(1289,14905446628856175140905),(1290,105011884277870),(1291,1099004215777730733),(1292,85771571437601),(1293,1071986469257322701),(1294,382843355278901268),(1295,1098981675319574661),(1296,1098977826827509908),(1297,66497856775238581375606917),(1298,9335097462319832473764),(1299,69825297104947),(1300,436895898602676292),(1301,436896998315434013),(1302,436900846605959197),(1303,103907406004244),(1304,7342659923133277651031),(1305,140204713033918),(1306,8560320698775009263749),(1307,972894629648474259),(1308,117661570228358),(1309,62870636653085369849487502),(1310,12751913011),(1311,7674624745369370738828),(1312,9371909852130196578344),(1313,1126034062429560979),(1314,1040437078246555688),(1315,88517196365904),(1316,752167665607172197),(1317,1134992874514653269),(1318,7674566190327676371077),(1319,9408979011457529856190),(1320,16712007893),(1321,1139529467276443805),(1322,118757994446869),(1323,382841706011574301),(1324,66497598579374392717058196),(1325,53332622934045),(1326,121506840191070),(1327,122060287959253),(1328,9335047910077265846336),(1329,53332488675393),(1330,53199193175658590463164552),(1331,16980582613),(1332,9298023808193998979227),(1333,468427692258238472),(1334,292766963879641105),(1335,136904768684213),(1336,623995531359238162279860240532),(1337,1071986468787191953),(1338,53332488675360),(1339,69823350833181),(1340,9002984003701568995476),(1341,69827176415297),(1342,69827176357953),(1343,486445941139071012),(1344,1117012568181407864),(1345,130857454641328),(1346,83021651566679),(1347,4058752127208035762198),(1348,2040037),(1349,136905574064343),(1350,9003074083389556809892),(1351,13221683332),(1353,16711950549),(1354,16712106215),(1355,139650863194285),(1356,77077544414117043620905126),(1357,136349576364152),(1358,1013430327178879174),(1359,118761685827731),(1360,468429892288282644),(1361,1117010915222388856),(1362,1135032456127856660),(1363,1148555359034204353),(1364,626472621581248720771138338869),(1365,73752924596188818204934349),(1366,106115557138606),(1367,106115624206481),(1368,12953551008),(1369,12483698857),(1370,8412580035474758303764),(1371,9003038032051945513128),(1372,13356122247),(1373,66497856833789775383339156),(1374,314470321470415540720478142508),(1375,468430992404308006),(1376,121502813560914),(1377,572024229798355023),(1378,1071984270167023791),(1379,1139547610358268000),(1380,1035943924047462534),(1381,972895731307405448),(1382,9002983985007522218117),(1383,1013431426018943123),(1384,9261364533069014925476),(1385,414377900465856583),(1386,9371972879434430169108),(1387,626471408190785605102861959221),(1388,1013431976446255264),(1389,1013428677844263072),(1390,1035932379846656168),(1391,1035932379846680744),(1392,1040455769877504071),(1393,70428452361209934345814166),(1394,8597155634079757385896),(1395,11945697303),(1396,118757994446981),(1397,16711983319),(1398,16711999713),(1399,7121168344774156394517),(1400,4464575992129231691817),(1401,9334899277538486009924),(1402,127006345150639),(1403,56631157776406),(1404,1035946675980648595),(1405,140200686010534),(1406,4949452701291341344343972727504932),(1407,103366240837765),(1408,1044962122310475847),(1409,139105000005820),(1410,88859885128367218314510359),(1411,1013428124396994696),(1412,56630687973398),(1413,83020040822869),(1414,972894630118334624),(1415,69824827531286),(1416,9408911461310067622054),(1417,9334903780586948034588),(1418,604184865318366874889123864740),(1419,140204511650014),(1420,1148557009912037549),(1421,118211795779765),(1422,1013430876934627488),(1423,9372008966515296960686),(1424,1067447680156934276),(1425,1062963874222170272),(1426,9408852906269715513494),(1427,118760477474949),(1428,468418346275381265),(1429,972894627567829125),(1430,127005539614855),(1431,134705677934742),(1432,495453140528324646),(1433,1144019871287713966),(1434,9408965481964265341062),(1435,9298023808193663434908),(1436,1031423832416747653),(1437,140204511314031),(1438,14905446628856040955950),(1439,140204712542383),(1440,12148138134),(1441,1139548706582134934),(1442,495453140528439334),(1443,9372044973318794821780),(1444,9408852906269715611798),(1445,14429962406),(1446,1783483730917580844),(1447,9408956494009484279928),(1448,972870438983205009),(1449,8117540287061850898564),(1450,56631627538470),(1451,140200686035094),(1452,8412525996127856271412),(1453,1148548759615291564),(1454,16711876789),(1455,77078356169943726322843768),(1456,77078356129417375983075356),(1457,1139537714687156393),(1458,626466878999079603339101806748),(1459,140203706007731),(1460,1071984270167023814),(1461,73752444949314401467441285),(1462,140202632265900),(1463,140204511576127),(1464,9335115476717939490980),(1465,138553766617157),(1466,125355601207437),(1467,8265145769249046364316),(1468,76170776109298042581254292),(1469,9335178535360200933549),(1470,123705862881296),(1471,999917878961823879),(1472,127004935635091),(1473,69823350931488),(1474,292763116058705949),(1475,626467786025557776227445899420),(1476,9335065932723052249140),(1477,959359089606967336),(1478,571992890360987677),(1479,1035926876180766772),(1480,1148557009576632508),(1481,1148547662855143593),(1482,14647138180723541983236),(1483,9408979025752925913308),(1484,1144039658134085701),(1485,292763115253374996),(1486,1098977826223325317),(1487,1139534415213011125),(1488,1144039658134380649),(1489,1026937271394050132),(1490,13429698115552707969092),(1491,1013431976714764495),(1492,1148541614803321039),(1493,959382732328190084),(1494,9335079442970970595496),(1495,1026919679208005684),(1496,138553766912105),(1497,109407715909714),(1498,1148544909915242646),(1499,109413353537668),(1500,98966181019700),(1501,1643872141999194156),(1502,140203236540585),(1503,140203236565161),(1504,3837386691973973835783),(1505,9003002017000365129797),(1506,131400163344446),(1507,7047444454062500708488),(1508,564567155771003225575670390932),(1509,56826191711672146827321412),(1510,968389381894357087),(1511,382843355748802580),(1512,16711868629),(1513,140204712902846),(1514,9335178535359059706013),(1515,1130522268155822230),(1516,53332421550112),(1517,126457663250599),(1518,140204510666847),(1519,1098994319703179412),(1520,9335065929974743187652),(1521,53332421550148),(1522,572010485097168925),(1523,572010485097603104),(1524,76469022657601430123618345),(1525,121502545199136),(1526,77078171589914098054824056),(1527,77078356169944825700270200),(1528,1139544860908814523),(1529,887303695062114436),(1530,125358017388709),(1531,468429892288651341),(1532,9335169517714511872120),(1533,981897982156210240),(1534,1144034165945630846),(1535,9371648620261259255829),(1536,3726535066004918345748),(1537,9003002018649834405909),(1538,1035953266741813289),(1539,69827176046639),(1540,114905944997956),(1541,69825296998447),(1542,8412724196295184293984),(1543,4021795574921199894572),(1544,4021795576570601553969),(1546,486445941139406933),(1547,3984965149810598518789),(1548,626464157734925425309504675881),(1549,58830852235300),(1550,138552894742660),(1551,1139516820744937641),(1552,468427692124217361),(1553,468430992873758767),(1554,486445941273698340),(1555,262473817100029646078455365636),(1556,106115557138460),(1558,1148545463832150192),(1559,486445941273698372),(1560,9408979024652139208824),(1561,119687567288490562035482690),(1562,139101174407332),(1563,468429892825489444),(1564,626464157735272228321751769156),(1565,4021732513529488326700),(1566,8523702366),(1567,69825297129531),(1568,9335178522162974056622),(1569,140203236507838),(1570,16443154516),(1571,123314344747336099095494722),(1572,9003002018100078477460),(1573,139104127238318),(1574,1139531664621781166),(1575,4685909891720273322016),(1576,108312969494662),(1577,468427692124020744),(1578,1026940575633997924),(1579,53332622827552),(1580,1148555359436914878),(1581,1148557009039925461),(1582,9298118379386046660742),(1583,1013427027099844741),(1584,105011884277854),(1585,12756591129518524004550895355234781370286783875120847325945877),(1586,1144030860094988372),(1587,136904834859108),(1588,1783486482179801134),(1589,127005539770518),(1590,32040297616812779986280454),(1591,69826370871355),(1592,5111771402567281864138860839272596),(1593,1148557008569901247),(1594,1148557009576493229),(1595,140204712566957),(1596,8560104494653659848837),(1597,1148557009106772159),(1598,104465550336023),(1599,631424986680919950936589779111),(1600,127557308907629),(1601,14905446628855839596585),(1602,127558852821167),(1603,981902380337037398),(1604,106115489988783),(1605,16980582505),(1606,1139544860909068476),(1607,21103644601263457654040081686669410348),(1608,50583642480708),(1609,69826371108929),(1610,140204713025727),(1611,140204712779966),(1612,140204713025767),(1613,131400163344478),(1614,1076430138117963838),(1615,103908211408928),(1616,73752887684684622807072900),(1617,1148552610657870031),(1618,1783494729120989230),(1619,972895731106242695),(1620,139654888955999),(1621,454892702778163205),(1622,55531511930965),(1623,1139538263033618577),(1624,851279296895164548),(1625,76473782561670207231377428),(1626,572010484694515741),(1627,9150589484786702188664),(1628,463926292661051433),(1629,954842292349993041),(1631,1130537659036631188),(1632,106115489857681),(1633,7674633752568625479820),(1634,73752444949314404689027219),(1635,1148545463832068262),(1636,66498484090639526938181777),(1637,140204511314095),(1638,140204712829133),(1639,9150625483892880081016),(1640,604181540181999570305777287332),(1641,468427692862636064),(1642,130307430326404),(1643,6510207008),(1644,3837386691975785865248),(1645,468430992672694351),(1646,8560329699374711251105),(1647,887308094182588581),(1648,127006546428051),(1649,6510329873),(1650,116004651442196),(1651,16980582569),(1652,119859250946199),(1653,16712106199),(1654,436900846606229533),(1655,122604070322238),(1656,16980123808),(1657,9371810782839435542678),(1658,16980582625),(1659,9335065929974743072916),(1660,139105000005852),(1661,16712106209),(1663,126457663250569),(1664,69521536635570077949935753),(1665,118759202390151),(1666,1067410293070250052),(1667,122060287959250),(1668,9371972902526926135401),(1669,104465349918855),(1670,139102986404013),(1671,131404995559591),(1672,972877036052947077),(1673,118761685827750),(1674,126458804101254),(1675,8486475169637499846790),(1676,121510263562405),(1677,16711983320),(1678,92919471177863),(1679,17614319707706164455336192668613386246),(1680,118757994430599),(1681,1026937825176912004),(1682,73752887527039391577047172),(1683,9334921799940239065116),(1684,76473782561666368001245357),(1685,9003002020299101733012),(1686,959370086871089300),(1687,1148557008704094383),(1688,9003056068993060610221),(1689,9408884439714182324390),(1690,53332153073729),(1691,9003074085041173471396),(1692,720662262109577349),(1693,972895731307823254),(1695,855781792648306775),(1697,130857722839121),(1698,1148548759816749222),(1699,4021795574921199894565),(1700,468430991934488584),(1701,468429893161099300),(1702,1139540463198052540),(1704,604185167070210948325298184340),(1705,972895731307823239),(1706,9187469459386929922181),(1707,1031449123063652486),(1708,1013431976714764481),(1709,9002898420463094104198),(1710,74962182511248213064056952),(1711,436895897662758932),(1712,4685909891720541642781),(1714,1013430876733325493),(1716,88859885128367218314510342),(1717,544991084745760809),(1718,1031427680908943508),(1719,69825498636355),(1720,127008962560169),(1721,140202833731774),(1722,1013396237888684168),(1723,1008928926910300366),(1724,139102516682933),(1725,1139540462862344349),(1726,1144031959606591520),(1727,9408879933364501004454),(1729,9335178535359059861661),(1730,604186376475677435718452682900),(1731,1139534415481462938),(1732,1148557008569901229),(1733,9335065929974743187604),(1734,117110136520868),(1735,66498889919009148548333701),(1736,8302034751047723122833),(1737,972895731106570390),(1738,1013428676367401108),(1741,1144037465621479623),(1742,628941248031101359237451366550),(1743,1139548709065031835),(1745,9002984002601856114836),(1746,8707908164912011411631),(1747,292768063391268881),(1749,8302007727800557535380),(1750,14161526934),(1751,999917878962176135),(1752,8191327264457945694343),(1753,53330676531248),(1754,1121518367436087431),(1755,9335007372732548751492),(1756,69825632854081),(1757,1013430876934611104),(1758,35738154827793),(1759,139102651064477),(1760,16712106197),(1761,121510061416542),(1762,1139534415078588564),(1763,1130525566757953671),(1764,1062977069368484009),(1765,1139516820744904864),(1766,118209647952019),(1767,9408852908468806017232),(1769,1071986467646464175),(1770,999917878962151559),(1771,1013428677844263047),(1774,16980582631),(1775,495453140528439383),(1776,869298093518225553),(1777,1148557008301646017),(1778,125906229428372),(1779,9408852908469007302810),(1780,140201759989950),(1781,9408979022453182972082),(1782,1013431976446263489),(1783,16711876777),(1784,999919528296767623),(1785,626473226745202394264494555204),(1786,139102986346669),(1787,1148557008569802909),(1789,1062977069301235887),(1790,1117020816129425449),(1791,436884902144081949),(1793,53330676531260),(1794,97867676172351),(1795,999919528296767638),(1796,87970997665813),(1797,1098977826827509893),(1798,2398355985747239239697),(1799,74961665921338909939384468),(1800,8265123243004034801759),(1802,123709958054086),(1803,572010484829167638),(1804,118761685328007),(1806,9261364524271848161428),(1807,105007723020320),(1808,9335097462319832539309),(1809,2040021),(1810,9408979022453317312612),(1811,16711950517),(1812,140200685912214),(1813,1144037465621381325),(1814,16711852201),(1816,140202833797265),(1817,140204712976574),(1818,118761685926086),(1819,69823350874141),(1820,54432000286740),(1821,8486515706432528638086),(1822,35738289143837),(1823,140202833797318),(1824,127554691563655),(1826,1067410293070250020),(1828,69825498677277),(1829,103912372183072),(1830,851250155071479837),(1831,69825498619933),(1832,1013406682913554568),(1833,16711868597),(1834,140200484135007),(1836,1031430430090764457),(1838,1144032512986611838),(1841,954862087519248519),(1843,999919528229519510),(1844,12839352759550854438940),(1846,16712007895),(1848,118761685516436),(1849,1103508367040241832),(1850,140199880654998),(1851,972895729160028307),(1852,972894628238917765),(1853,117110136447109),(1854,8818336396986193051784),(1855,119309763657889),(1857,977387233756913825),(1858,139652338819167),(1859,9408852905719624155286),(1861,1135033556243505174),(1862,1139534415213011140),(1863,999917878961578119),(1864,8302007728900404797590),(1866,69826371084375),(1868,1022438075987951764),(1869,53332622811168),(1870,12148064406),(1871,119311306784854),(1872,136903760986196),(1873,4685896367176086364180),(1874,12876304794493026664514),(1875,2150165702038314504837535380291612),(1876,1144037465621504206),(1877,69825498456124),(1878,17282053276049279143041953820531924996),(1879,1071984270166507670),(1880,130857387729065),(1881,8412679160296561352741),(1882,138548129570897),(1884,2028404386586195586886435954900998),(1886,32038674249289998237229062),(1888,1008926177124515936),(1890,468427693399597124),(1891,122060287959187),(1892,626471413061271037147977580700),(1893,454892702778335252),(1894,1044931881915957381),(1895,1013430876867526849),(1896,8744747577974843482260),(1898,8191327264454791561351),(1899,14429962418),(1900,14430134462),(1902,864795044384989340),(1903,8744770122914773704864),(1905,105557411659804),(1906,16711999701),(1908,139104060407869),(1909,1139534413736353968),(1910,117661570228375),(1912,604186074354943536044875022504),(1913,1144053405720756252),(1915,117661570228361),(1916,140204175794326),(1918,436895898468089885),(1919,1044962122311188615),(1920,436895898468458528),(1921,1130501373072236638),(1922,106114818867350),(1923,14429864102),(1924,468400752277233669),(1927,9335065929974877429893),(1928,292763115857453076),(1929,118761685516423),(1930,118757994422408),(1931,14905541226988472623148),(1932,69825498677328),(1933,569517707998579937306322583700),(1934,589329282504707858800415850583),(1935,118761685516424),(1937,12752167078),(1938,122602056810576),(1939,16980385985),(1940,292768064666312721),(1942,720662262109503621),(1945,3394583752918373408805),(1948,1139540463197847709),(1950,10773132750418941878293),(1951,468429893160902701),(1952,15089914069593136472110),(1953,17614238568164229386743457245607403566),(1954,572013783833829438),(1955,2150190453584401461496005454520324),(1957,3837386693624247787561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6426e860b0005 0xd6418d8d2e8633 0x1af445c44dd8a1e 0x2a4660f8132929f) (w 0x86a609c6ab1e05 0x19a42874c1f8a3a 0x20243a64c2b8d0e 0x2c560e68b14997b)) (q (w 0x1a1c371866717f5 0x98412c84531606 0x16fc2ec8ef10bae 0x213c42886bd0c8a) (w 0x180c10186130c1a 0x14cc2a18bfa99fb 0xc8c19083069a5f 0x1f6c5b24d3d9566))) (q (q (w 0x73c1f1844b08a2 0x1af42df893d0bae 0x182c42788510c8a 0x33f440886030c22) (w 0x12cc2e888570006 0x19343d64b658632 0x92442a8d328f5b 0x23ee28e88fa9a67)) (q (w 0x215c6a0c6110005 0x21426a7c3190ba2 0x17642df8d638c16 0x191430b8811039a) (w 0xc3018d4f109e 0x1b042e8831910ae 0x19343c5431996ca 0x199c5fe45d1924e)))) (q (q (q (w 0x32146264b658cca 0x313637a86a70dca 0x40c3918c831369 0x3647558e170666) (w 0xcc47554d4f81a2 0x1a7c09d851a9acf 0xa04343413b8d46 0x193433c878a9b03)) (q (w 0x30963048c248cf3 0x36026cbc66f0d09 0x32dc3884d81851a 0x192c3c584250cd6) (w 0x1b8449386f50c9a 0x30c66188008996f 0x366677882590bb1 0x32ca6d0ceab11ad))) (q (q (w 0x24c445e86e10cf2 0x231a659c6b5093a 0x16f26d4c8bd1e96 0x1ad43678dd18cf2) (w 0x6ac65687e29bb3 0x376433c86f10a3a 0x32cc06b8da90dc2 0x1ad4367861f0c06)) (q (w 0x24c446d8c669967 0x353a633c563093a 0x127446d8005117e 0x32cc63385630c3e) (w 0x319e18c86b50d9e 0x210c28e867911f9 0x319c41c85cb16b2 0x164c35a86cf0c3e))))) (q (q (q (q (w 0x187c56b8ac68b97 0x1ad424e861513d2 0x23f664282488cf3 0x2292563c6a70dca) (w 0x22aa33cc67919ea 0x110a455c3310c2a 0x172c33c4b5984de 0x14744c785c48cf3)) (q (w 0x19e467a883498cf 0x207a2e5ca890b96 0x1b3c301861f15ae 0x19e640786b5093a) (w 0x19e456bca891039 0x10d468f45cb8b96 0xf3c30a849d1d8a 0x21ca33cc8771192))) (q (q (w 0x22ac60c4cb38662 0x22b42a383cf0c2a 0x24c406b87eb0cf2 0x36dc5c34679893a) (w 0x17646cc8261007e 0x18642df8ef10bae 0x1302455c6450d7a 0x22ac46188ad093a)) (q (w 0x209425986791172 0x24fa260c5cb107e 0x19e445c849d1552 0x186404b88c29157) (w 0x33e446b86a71de2 0x12742a383630012 0x19e445c86450d7a 0x20fc41284c11156)))) (q (q (q (w 0x186469b40978b96 0x2dc41e48bce9553 0x33e4372836504c2 0x191418c838f11f6) (w 0x22ac19886791172 0x25c41f87eb01ae 0x25e2e588250982 0x3bc2260c6730f15)) (q (w 0x25322e5c6f10d4e 0xc841b24679859e 0x194c3658a249157 0x23ee0748a228d97) (w 0x842511c5190285 0xe45f94a2580d2 0x2fce35a8b90970f 0x297a60cc5851ccd))) (q (q (w 0xb543fb4a5f89e6 0x347e2778f0e8fef 0x2b2a4e5c6091395 0x1ad42054acb89e6) (w 0x24f635e893c8817 0x30ea4dcc3bd1371 0x129405d425184a2 0x12960c2897a8177)) (q (w 0x19ea4bdc6c51629 0x1884150467b8a8e 0x282661e8a088543 0xb5a58ac6071bbd) (w 0xd840f742d78d7a 0x109432985bc83df 0x2cfc56e843b0b46 0x127456a443b85aa)))))) (q (q (q (q (q (w 0x377404b843b1512 0x16f62418c0e8877 0x2b564538d610fc9 0x229261dc1e1157d) (w 0xfc4498849d1382 0xc6424e897f15aa 0x34de67a8ddd1512 0x10ea6a7c2650de5)) (q (w 0x10ee67380971a6e 0x1bd437b86e51895 0xc3a6ccc4431a6f 0xd3c0044da98d56) (w 0xa8423a8eec869f 0x11046dbceb11ae2 0x25c2bb849d09aa 0x10ec46b883d1172))) (q (q (w 0x2c5c2718cc69bb3 0x181c46182a103ea 0x1b84038860309aa 0x331e04b843b1bb2) (w 0x25c24e8bbf0881 0x159466388b91bb2 0x3572663c43b115a 0x38cc54d8ecd043e)) (q (w 0x230c15081f50cca 0x180c61888b90c0e 0x1c46ec8cc7043f 0x30c621d84d5012e) (w 0x14741e480450df1 0x25fc6b087ea808b 0x287c0708cce998f 0x2d042968b470616)))) (q (q (q (w 0x136c46d80ff1186 0x2d0a667c2d50d82 0x1b0458182f903a6 0x2d042964d5d85aa) (w 0x22e43fb8a9b1aba 0x10ee21d8c31107a 0x114c34286690a59 0x175c0eb83e30922)) (q (w 0x1b0430c85bf1552 0x15bc3c5483d8c8a 0x15be63b86c1196e 0xbe44938ab70f91) (w 0x1b0416a8b3f0b46 0x2c0658087068f93 0x1ad418c838f0f09 0x1e1606584d51d0a))) (q (q (w 0x3fc3c28b0f1161 0xc6404b838f168e 0x1e1635a843b0196 0x25c618ccc70631) (w 0x1e163c288ad11ae 0x1e1404b8a890f91 0x1e142b78096998f 0x288438d4785998e)) (q (w 0x49a38dc2d50fee 0x33d43c24cc780f2 0x20e406b87e49abb 0x376e3e480969bb3) (w 0x25c24e8577199d 0x376c46b8319071e 0xa0c3894ccf9aba 0x160c245866b0d16))))) (q (q (q (q (w 0x244938bf90a5a 0x11026edc6450d7a 0x376c46b8577107a 0x333c3c2849d0966) (w 0x339c04bc0971aba 0x135407f8c628883 0x22b446480cb0966 0x1e1645688d71c2e)) (q (w 0x230c26a863f0541 0x1e141a788b90c0e 0x10ec06b87eb0632 0xd3e220809700e2) (w 0xd3c41f8c311159 0x15bc46b463f8882 0x11041a7883f0c7e 0x3b3434185b2869f))) (q (q (w 0xa840fa8a9b1392 0x18fe2a381950fb6 0xfdc181803f1535 0x230c30388b90042) (w 0x151c3018d1d0c7e 0x1fac03884d5032a 0x32c04b834f01ae 0x110441f84410876)) (q (w 0x2c3c07f82e28877 0x1c430388c311ae 0x10ec04b82d71172 0x1c426a821f0882) (w 0x1c6220834f012e 0x301440e8605103d 0x264402284ba812f 0x1c40018603093a)))) (q (q (q (w 0x206c30688a6808b 0x31dc2128e32843f 0x185c308881c869f 0x20a430688c68877) (w 0x191435e8df28883 0x15645d985f88c7f 0x1e1665787c48d07 0x20f6038843b0005)) (q (w 0x38842968ac70c7d 0x191435e85d70792 0xc224c8c5bf190a 0x98477849c98d5e) (w 0x25ac587c5bf1552 0x2ece32286bd0c06 0x274c5d9899112d5 0xc301849d107a))) (q (q (w 0x2c0426c483d80e2 0xa4c8c3770aee 0x1eb421249d39742 0x1a0c58b47ad9c66) (w 0x12744e986e10cca 0x1a0e03880030c06 0x1e1c28e840f0971 0x156426c83e912c2)) (q (w 0x1a844e98e33162e 0xc24e86830d4e 0x231a207c071107a 0x229a341c8bd0c0a) (w 0x3504038492b9256 0x274e30588b292c3 0x1c4001896192c2 0xdb4383440f881e))))))) (q (q (q (q (q (q (w 0x17fc3578659061e 0x136c1f480ff0bfa 0x31aa580c5631382 0x264426d86af01fe) (w 0xc301849d0aee 0x1c418c840f107a 0x2586038800312c2 0x18fc51584430fdd)) (q (w 0x2efc6428ac71162 0xf2441e80b3093a 0x1af432285bf0bae 0x18fe03880030c06) (w 0x2aa421082151725 0x210a10ac6450d7a 0x20f44b082150c7e 0x180c24e8990842b))) (q (q (w 0x16fc18c82150006 0x1f6a10ac07112c2 0xf8a31fc6450a8e 0x85431f86290a86) (w 0x16fc55485d7039e 0xe3c00186030966 0x1af441e80710632 0x231a10ac9610c8a)) (q (w 0x18fe00186298c16 0x298a3edc21500e2 0x1f6c00489918a3a 0x1f823edc31912c2) (w 0x249c0d5851d13b6 0x12743ed88b10012 0x1f6e4b086450d7a 0xe8414b89fb0d1d)))) (q (q (q (w 0xcc43ea818b13b7 0x20d449381ef0a3a 0xc643ed88430eea 0x170c03880030c06) (w 0x20f44b086450d7a 0x27042098d3483df 0x1c418c8003093a 0xbcc0d787368eeb)) (q (w 0x11425e83310792 0x191435e883d093a 0x1c1c2f284d8808b 0x1dd445383770aee) (w 0x1c418c8003093a 0x31420f7c1ef042a 0x841fb8d1d020a 0x37642a381950606))) (q (q (w 0xc022860b0196 0x8544b0883d00e2 0x182c41c402183de 0x1c400182150042) (w 0x1164c089a48043 0xc301849d1601 0x7be41e81f500e2 0xc0f786111149)) (q (w 0x1f8a0f7c071081e 0x35844bf8ad50c0a 0x1c4001892b0632 0xb5c0f7840f0042) (w 0x9220f7c021107a 0x856360852d17e2 0x211a18cc61113a5 0x90c334880d1dee))))) (q (q (q (q (w 0x6400983c6881f 0x2c0c49a85e5802e 0x24f429985430d4e 0x7bc4b081cd0606) (w 0x34ca010c83d0042 0x109418386af05b6 0x1dc1e041ef83ea 0x1cde19d8eaa8607)) (q (w 0x218a3bac3310e51 0x2c3c49f47db836e 0xc5a41ec6190c8a 0x325a423c5370a92) (w 0x15346bd4863870a 0x24f6334868c926b 0xbca4b0c03b0995 0x2dec47c420b8416))) (q (q (w 0x27024c0c6bf0dc2 0xccc64149a58946 0xbb41b68a3c93a7 0x2fac4c049fb8736) (w 0x38cc58b84250ab2 0x6d43f84a2b8dc2 0x21407b81628fe3 0x14cc2a187d881ef)) (q (w 0x2b5635e883c947b 0x89c766826503bd 0x14dc2a48a8096f7 0x2ece14182489727) (w 0x28c25f8c2510b8d 0xdb432c85ff0bc2 0x2c0434988e70e02 0x151c3ee4a318ac6)))) (q (q (q (w 0xf0c48f4b018a7e 0xcf43ab491f878e 0xf4c4b44c05866a 0xf924b4c1bd1956) (w 0x1a5453e4c318896 0x7d43108a3098c7 0x32be16782ec9957 0xdb430086af060d)) (q (w 0x242447383e90cb2 0xe82667c4db09be 0x347619c82f3049a 0x2f52699c5130fb1) (w 0x3c725eac6bf0a9a 0x1a9c35586d71936 0x2492630c6d718c2 0x35c475883e90cb2))) (q (q (w 0x326e1528212924b 0x35060fd80ff199d 0xf6c00b80190781 0xf142684d5d87c2) (w 0x5c00987330032 0x35861e488728e67 0x28c26b8c1fb1b31 0xef426c4a3183ea)) (q (w 0x119c63443bb8776 0xef626f8909172a 0x242426d827f11cd 0x13ec36943bd877a) (w 0xdc464149098d6a 0x327a1b8c3a10736 0x13045ea4c6986da 0x1306370854d1302)))))) (q (q (q (q (q (w 0x25d26ecc1ab12f1 0xd926edc5370a92 0xcc0544ddf864a 0x3726f9c3e50072) (w 0x37600287170e6a 0x37e638e81031729 0x380606e802705d5 0x3a6c2cf8be51865)) (q (w 0x384e34d82ea9867 0x136270dc1851455 0x4145c04ae195c2 0x38be07f80a09703) (w 0x1004300847d00c9 0x239c57087069c87 0x38c07887ae95c3 0x289c36b831c9c8f))) (q (q (w 0x4c48f431d8e0a 0x2c744178491002e 0x188427e853f0b6e 0xcc46264e579702) (w 0x5e466e82970742 0x14fc35f86211cae 0x32c30887da9cb7 0x12443998c55062e)) (q (w 0x1afc2db8b1d105e 0x1f4a72fc4fd0a7e 0xadc37a4e619c6e 0x39960bc8b830662) (w 0x1fbc41488c10f9d 0x5e40cf81951cca 0x135472d883d1cbe 0x337272dc53f0d7e)))) (q (q (q (w 0x7d472b8c4d1a7a 0x313629f86bf0c42 0x33dc6e283c91965 0x213c67e87db0196) (w 0x1afc626883d1022 0x396c79384fd0a7e 0xf045f04cb389aa 0x5c0098019078a)) (q (w 0x16dc58e882f0922 0x1faa69ec4fd0a7e 0x32cc46b8857171a 0x34f40ca81a102f2) (w 0x6dc53f87a49967 0x33e437888a50c82 0x21cc0658bc294ff 0x171a72bc6bf0fb6))) (q (q (w 0x19144528e5b836e 0xcc47004e5f8c82 0x1a4472f86f9063a 0x289c08081030dae) (w 0x15dc71b80a114fa 0x8430b86bf06ee 0x135471782a11036 0x380671b87e0863b)) (q (w 0x337218ec31d0a9a 0x104266ec621058a 0x1bcc3268e5f8266 0x35042084e659826) (w 0x35061d283590a1e 0x4143d7801d0779 0x350473280ff0212 0xc744268cf10aee))))) (q (q (q (q (w 0x22b435f80050bc6 0x203a18eccb31162 0x135453b82a5189a 0x6543ea819f0f6e) (w 0x20d469e89891a7a 0x2f8218ec31d1086 0x13fc3694cb387ca 0x171a18ec6bf063a)) (q (w 0x2e8c32081b71b72 0x2c0449f86f7110e 0x2c0601083310676 0x1cea631cc630f49) (w 0x20f455485d70a86 0x221c35e85bf0c32 0x205c5808c631202 0x221426a8e2f0542))) (q (q (w 0xc74449888f1062 0x1af455449018042 0x240467888489603 0x1f72480c021063a) (w 0x24044c581951c6e 0xc7444288931062 0x140436949018042 0xc7444289010d6a)) (q (w 0x237437a46d38042 0x237635f83310676 0x240628783a51a15 0x143c37783a91209) (w 0x414100830c9317 0xb6c197813f002a 0xacc3a683a70dca 0x218c5af4c6399e2)))) (q (q (q (w 0xe1444644dd89ba 0x2236236868a90c7 0x96c5c9866b136e 0x1b8421287870c9a) (w 0x2d7e1c586bf196e 0x31ee4938c7b0759 0x1bbc65bcd430b31 0x6dc4d74d0b8a3a)) (q (w 0x36e635f8a0e9a83 0x26dc377825b1119 0x293c3358787084a 0x14dc446c6e117f6) (w 0x146c05f84cc9ccb 0x2fe35f86e30952 0x133409880e30605 0x260a098c4c90a1a))) (q (q (w 0x4cc28788c3150a 0x1bc535430386b2 0x6743e583f10c1e 0xc0c28dc82519e2) (w 0x327434543039186 0x29ac23f859894d7 0xeb428e86d706da 0xebc37b86f302f2)) (q (w 0x158c35f82c51006 0x13242868cd494d7 0x35ec37a893f0d52 0x1b7a542c6bf0a9a) (w 0x1afc1598c630a6e 0x32762b18af698c7 0x7742eb8603157d 0x340c04784c704da)))))))) (q (q (q (q (q (q (q (w 0xc2c0f08201001e 0x1a9c3558c9d01fe 0x193437b86f30a92 0x318c1d683830266) (w 0x29ac5428cf1033a 0x158c17086bf0606 0x1802047c8c311ae 0x674357805b08ee)) (q (w 0x7ec6788307052a 0xd243a683590266 0x2c3a02dc50f0cd2 0x32da181c6450c32) (w 0x1bdc28e8b930cce 0x5fc1d681330c9a 0x4fc19744c78ac6 0x1b7c37282db0a6e))) (q (q (w 0xacc3a683a719c2 0x1fac67884c7057e 0x16c46b86bf150a 0x133c358830680b7) (w 0x45c089822518a2 0x7b44998983020a 0xd6428783af0266 0x166209fc2c50d7e)) (q (w 0x200c37b851d090e 0x5fc1da819d0f9e 0xcbe16284d51d0a 0xcbc3f7854d11c5) (w 0x2ff209fc6bf027e 0x14dc2a48d0b0cde 0xbb424d8c028dbf 0x300a4c1c8f509b6)))) (q (q (q (w 0x40c4808a011592 0x33c436f898301fe 0x1fbc3a6826f02fe 0xcc41ad83490a1e) (w 0x20a443f88d10d7e 0x4fe26a8e85027e 0x2154343864516f5 0x123c34546df8c42)) (q (w 0x4cc73f49018f9e 0xd6428783af03da 0x269c3f7832f150b 0x9c7564ac9858a) (w 0x1a6c34b82eb05da 0xfc455f88db09be 0x2dee74183ae961f 0x146e28d8a8514d5))) (q (q (w 0x33c41c181190821 0x29ae46183590a1e 0x131c15f83a70821 0x33c40c981190fd6) (w 0x235c28d8a6b1186 0x126c34b8afc898f 0x3b7473281768a37 0x236c34d81ab0f4a)) (q (w 0xb842c986bf09aa 0x20441988565199a 0x37e4125842e82ef 0xf341e984250b8e) (w 0x6dc439869905a2 0x38cc181884f0f4a 0x211435f817710a2 0x204467e83310aca))))) (q (q (q (q (w 0xc8c6f5417785c2 0x244c085c106ca 0x2234191c5370952 0x1afc26a81ab1dba) (w 0x5dc3d68ccd05c2 0x19ac3c541778b26 0x193429b8bfb085f 0x1afc0bb89270dea)) (q (w 0x293a0bbcccd0dc2 0x218c4838537070a 0x22362c986bf09aa 0x20fa535ccd10bbd) (w 0x2c6418d456f8ade 0xb6c6f5431b90c6 0x38cc1918a4e950b 0x96c34543238d7e))) (q (q (w 0x2f541914afd8c9a 0x28cc29b866d0dea 0xc8e37086bf149e 0x360a527c46d15f9) (w 0x357258cc6bf0a9a 0xfde67c83f70dc6 0x206c4528d41114d 0x2c8a5eac835115a)) (q (w 0x9246398de91316 0x316c29b83491d82 0x33346c48009124e 0x34f2601c6450d7e) (w 0x1aa453f4c638342 0x21aa53fc6bf1cae 0x1aa432084d10792 0xcc437a86f7193b)))) (q (q (q (w 0x1afc3ed80cb14fe 0x1a6472286f094ff 0x1afc72b87a50d52 0x1bd265bc1b70a7e) (w 0x32dc1988d4d193a 0x14fc35f87db0196 0x32de35484c8993b 0x18ba668c6131939)) (q (w 0x11fc24787c307e2 0x1524760866f0d16 0x3fc782462f8a6e 0x26841f8857709be) (w 0xc0c45383590c8a 0x1d34453821f0c5e 0x1afc1a483030a1e 0x229a10fc6451036))) (q (q (w 0x11fc30c806f1a92 0x67434586870f86 0x185c2bb87090cb2 0x1b5c1d683b506da) (w 0x206c10f8b03197a 0x86a10fc645115a 0x18be35f84d10196 0x122c0b484790d15)) (q (w 0x177c50184d082d3 0x143c3a689048e13 0x109419143498692 0x280e26a8981120b) (w 0x19ac3c58a4f136d 0xc940d58364949f 0x12a429f88291bce 0x327471288bc99c3)))))) (q (q (q (q (q (w 0x2c5a670c6bf19c2 0x342404b8cfd8afa 0x25e32686ed19c2 0x1bb662a8cd1062d) (w 0x22f46848c9d1051 0x25c37683e718ab 0x23e462a40978c96 0x3b0204bc0970a7e)) (q (w 0x168c48a8537085e 0xbea217cccd18ee 0x322412446ed81e6 0x1aac5358c5583a6) (w 0x32f4404893f0d4e 0x191435f83551606 0x1afc5e18c3894d7 0x2f0e4ae86a906aa))) (q (q (w 0x1ac4691803f1b19 0x3cc27e8d6519ee 0x2fd417e4c398a7e 0x134c67b86b10c96) (w 0x2fd629f86bf1b16 0x14fc67c86a91ac9 0x229c4958c2e9913 0xf24760866f0dbe)) (q (w 0x132c05f86410c96 0xb144528b7b09a6 0x90c11e86bf11c6 0x2fe6dc84d50b16) (w 0x70a2c5c50f1a6d 0x2fc72380f103be 0x1afc2c5823d058a 0x262a05fc973115a)))) (q (q (q (w 0x4cc4aa829508e2 0x8f416283af03da 0x152429b8ec10cde 0x137c5738b548387) (w 0x1aac2bb829587e2 0x200c66e86f3114e 0x1afc63d88b109aa 0x70c28782c5076a)) (q (w 0x53450141c3914a 0x24145278c74875f 0x53445884d50d7e 0x33341d785371d82) (w 0x1524760414d9162 0x1b7e1fb83af8a6e 0x2cc5598dfb0491 0x189c32286a70dca))) (q (q (w 0xb146fd850e91c7 0x134c32587329257 0x22da399c82f0d7e 0x12442d648b79302) (w 0x2ff42c8c5911317 0x20bc3998113116e 0x135429f84fd1a7a 0x13f407987329407)) (q (w 0x16445fd47338a7e 0x135429f84fd105e 0x1d2c3cf45918dfa 0x35a413e86630f3f) (w 0x16ec1f88b1516aa 0x260c0818c4d118e 0x2e8442185590676 0x16b43f788bd10b6))))) (q (q (q (q (w 0x13f469e81951752 0x14fc10186bf09aa 0x33da331c48b08ba 0x13f46b280f3043a) (w 0x10a4331821d8a7e 0x1bd435481308cc7 0x8f41578edd03da 0x143465941318d7e)) (q (w 0x34fa4c1c53f0d7e 0x260c35486b10f0e 0x65462688510262 0x1afc26a84fd1a7a) (w 0x4c6214884f0a7e 0x12c2471c8e307ed 0x395454344b18cb2 0x2b9e1e28be09307))) (q (q (w 0x379c6b28a531bbd 0x1afc29f89070952 0x35944554b7b89fa 0x6542378de911e2) (w 0x160c27e8b1d0b5a 0x7f4200860097c3 0x318c42841fd8cea 0x14fc35f85ce8ceb)) (q (w 0x2fcc69945cf89f6 0x218c5e98c97120e 0xc6e44789450636 0x26bc1e68f3f181d) (w 0x18440db89cb0f4a 0x15f45b643cd8b76 0x192c13487d9084a 0x28f437086f50de2)))) (q (q (q (w 0x37d410a4bf387ce 0x9f42348ca4989b 0x1c7458a8b5511b6 0xbcc34d80b70052) (w 0x20d205bc3310f4a 0x5dc426442f885e 0x27c43c544699b72 0x2c5469a865908fe)) (q (w 0x2dc4934c7b9036 0x2bc46b589af0c82 0x16ec37e81b707f2 0x2de2f1896b18f6) (w 0x338c212847f0f09 0x135419185651a6a 0x178c31680b7114a 0xb846dc86c90d7e))) (q (q (w 0x15343f240b788d2 0x1e94198833b0dea 0x249a3c2c6bf103e 0x12a43208465149e) (w 0xb3434c8deb0b8e 0x25ac40f8785036e 0x333437086bf0b82 0x329670d881a8f0b)) (q (w 0x174635f83310ba1 0xa464182e50e45 0xbcc34d82cf05a2 0x6dc60d87a510e6) (w 0xe646528cb38c26 0x15641b683bb0ba2 0x1e1458b8e330cca 0x1e1623480b70dc2))))))) (q (q (q (q (q (q (w 0x28ac260818b0fc5 0x2dc3c288a51166 0x1f2441540b788d2 0x2d12234c0b71b72) (w 0xe841028297026e 0x1bd43208331184a 0x166c23f851d11f2 0x1afc2b281851a6a)) (q (w 0x18b463d86050dc2 0x2dc364842f0bc6 0x19b410a413788d2 0x38cc31688390d1a) (w 0xe6c1d0836d052e 0x14744c086f50662 0x61469a859b08fe 0x1b8436486bf0aca))) (q (q (w 0x11a405b842f026e 0x4dc3e48836826f 0x67467840b7816e 0x204467187b5026f) (w 0x1f3a217c4d51d0a 0x216c6718cf1033a 0xf32234c4d51d0a 0x2c5434d84a30cb6)) (q (w 0x11a41dd84c191b6 0x1e1626a8e85085e 0x1f6c06680d31bf1 0x5fc2cd8c330a3a) (w 0x4dc0c987b08f93 0x3a1467187c919e2 0x372515c46909aa 0x136c3208101182e)))) (q (q (q (w 0x318428d86f105ca 0x15346b880ed0fb6 0x28ac42887c90fae 0x3a141dd86bf0042) (w 0x184c0db8c1b09aa 0x10be3c2842f08d2 0x15b4213841f0799 0xfe4260844707a6)) (q (w 0x11744538bd515e2 0x29fc1d788b10da6 0x2194454881b181a 0xb8405b86c9085e) (w 0x236c0f0890a879b 0x158c1fccabf15ee 0x4dc67187c4883f 0x229442788bd0ac6))) (q (q (w 0x1a121e6c0b7079a 0x26bc32c86410b4a 0x10be41481b7162a 0x62c19d8cb31709) (w 0x18b4465842e88d3 0x1802217c6c90bc6 0x34d41f4840d0b72 0x19a426a8e8509b2)) (q (w 0x15346b8851b1b32 0x6dc23487ef01da 0x20a443f8d09118e 0x257a234c42f0d7e) (w 0x15346b88eab18c2 0x207c2b186bf1cc2 0x158c61e80a28a37 0x35bc051c563187e))))) (q (q (q (q (w 0x2dc21784690a36 0x32cc1cc442f879a 0x130458a833b0dfe 0x1b4c2a688a70fc2) (w 0x206c6068a7f1162 0xb8405b842f10ca 0x28c45e442f879a 0x10bc4528869103a)) (q (w 0x210a1e6c0b7079a 0x1b72217c85b1af2 0x11a60798bc314ba 0x13064078d791021) (w 0x146e67181370f6d 0x2e405d456d9056 0x746fc8b95016a 0x3b8c0bf8d231866))) (q (q (w 0x15b46b7856308d2 0x158c2608613187a 0x2e605b83cd085e 0x2e441a8d791099) (w 0x14a42d040b9879a 0xa641cf40bb8906 0x20b40518842885f 0x1a5c4e04469901e)) (q (w 0x9342e685c7081a 0x253460283a104a2 0x1dcc6fa821504de 0x167c2cd84810a3a) (w 0x30fc0c58be50176 0x20844148a410fa6 0x103630884d51026 0x30141cd8a130741)))) (q (q (q (w 0x1dcc6fa821504de 0x166c240851d0a42 0x2ec46880050b3e 0x13543f78e850316) (w 0x1405180f9081a 0x2e423480f9081a 0x1bb2051c0b7079a 0x85616a8b830662)) (q (w 0x852206c06f1935 0x3e43f0821582fa 0x2e405188351162 0x28e1e680b70d7e) (w 0xe8205ccd79106d 0x3134641826f180a 0x2f94240851d0ee6 0x30fc74d859f0b36))) (q (q (w 0x1f8c05c884f0316 0x20dc45e80f90ac6 0x229445a8869103a 0x28e05b83cd0146) (w 0x2de4088db91051 0x1f6c37880cb1c39 0xc5475340b98d7e 0xf361ba842e862b)) (q (w 0x3022217c17d0fc1 0x180c234c34907e2 0x172c40f83c91aba 0xd641aa83030e12) (w 0x24fc35386a90dc6 0x130632286bf19f2 0x158c260851d14b5 0x204449a87d3016e)))))) (q (q (q (q (q (w 0x357205bc0a30c8a 0x231c22083c908d2 0xd641aa83030e12 0x24fc35386a90dc6) (w 0x84487800919f2 0x110632285c30d7e 0x11a6220851d14e9 0x1fba0bbcdb902ed)) (q (w 0x15340bb84c182fe 0x210a0bbc4690882 0x5de0bb882b111a 0x22344938a4f17f5) (w 0x315461a44698d7e 0x216c1aa8809197a 0x15240bb864508d2 0x167a0bbc4410a6e))) (q (q (w 0xd2423f848f1432 0x31f457b4349926a 0x35741a48851157e 0x1afc170862f0606) (w 0x1b8c35486451342 0x1b5c382836d127e 0xd260bb856319f2 0xf243458b8f1811)) (q (w 0xd6418187090e9a 0x24fc32286bf06aa 0x33e437286a90d4e 0x1a2c2478d5c8883) (w 0x1ee407982b509a2 0x121c3dc44698312 0x167c23f868b056a 0x20ac626875108d2)))) (q (q (q (w 0x1c0432c83490882 0x24fc35486d70dc6 0x158c32286bf19f2 0x2c8c287434982ee) (w 0x32f4345444182f2 0x2c0c36b87010cb2 0x11062b186450882 0x1104234c17f0fad)) (q (w 0x166c2cb847f0a9a 0x5dc2b183490a3a 0x2de05180b70c2e 0xdb407f81e11b51) (w 0x207c3828af7157e 0x1b5c26a890d1482 0x81c709417792d6 0x10647428abf11b6))) (q (q (w 0x3aac26a88c707e2 0x18bc1e4896b02ee 0x1afc01082e10606 0x33e435480090b86) (w 0x13420bbc93f0662 0x81e35f8b7105ea 0xe8414b82a51201 0x62c1038d5d0cde)) (q (w 0x24344218c4d113a 0x1aa400486450b86 0x24fc1988cf90dc6 0x81c15b8cf8840f) (w 0x2dc4c8802102ee 0x300c45840b78146 0x28c3648a6b043e 0x293c1d74177816e))))) (q (q (q (q (w 0x191435f8009124e 0x922103c0b70146 0x29f4426421f856a 0x2dc10388b102ee) (w 0xbd60518cf90dae 0x1f84426817d1c95 0x22c40bb82f50a9a 0x2c0a17ac0b7040e)) (q (w 0x81c45882f5056e 0x28c05b8177109a 0x2de3a88b128147 0x357400c83c70105) (w 0x152429b80170026 0x4cc1588aae8107 0x143c1ac835b1432 0x1afc65b86f482ef))) (q (q (w 0xade07984d0840f 0x37e217ac5930145 0x14ba181cb950202 0x313c2cf43499d4a) (w 0x14a661e88d08883 0x1c02297c5630881 0x1ab42ef456d8cc2 0x1a5c58284de8b4b)) (q (w 0x166a2dcc8db07e2 0x162a2adc55b0a42 0x11fc28e868d0cd2 0x4fa2e3c59f0b36) (w 0x36e43f7832f1592 0x4fe17a82c5134e 0xcbe0bc837d0981 0x171a2e5c0d312d1)))) (q (q (q (w 0x1afc197813f0c42 0x4fe17a82c5134e 0xc0a197ccab1165 0x1d2c2dc832f0b96) (w 0x30f400282031866 0xcbc09b87b0865f 0x167c16289a7090e 0x1340bf80dc865f)) (q (w 0xbac26c80b5004e 0x289c47389a305da 0xed41d9833106da 0x8409f832f02f2) (w 0x25cc28d82f5058a 0x1c1a026c2f50b26 0xa3c28740b586f6 0x4fe05783b50766))) (q (q (w 0x5e40bb8de11431 0x20ac2e88b0e82ef 0x2c5416a865904fa 0x1eb44288abf052a) (w 0xbd4101884f10b6 0x1dda197c04d000a 0x22f429485cb0606 0xcec1cd836d0646)) (q (w 0xb842c984d50ab6 0xdee2cf84811d36 0x128c3a4877d1cd1 0x1bd228dc8db0b72) (w 0x1354370832318d2 0x36622e3c5930d7e 0x231c3f7807d101a 0xbd435f85c70f9e))))))))) (q (q (q (q (q (q (q (q (w 0x80c010837b0a36 0xcbc026800505ea 0x14742cf848705c2 0x16e4463437b8b36) (w 0xcbc0c2837a8b8f 0x1bd42d1890486f7 0x1afc26a86e11302 0x1d2c17185c68b97)) (q (w 0x14a44218777008a 0x11600282030b96 0x22dc2e3cef31085 0x128c29084db01fe) (w 0x120428e8593008a 0x61469a8a631d36 0x13417a832f06f6 0x32ac1fc8850808b))) (q (q (w 0x26cc6058c04865f 0x2f943b98c3d1706 0x3a6c2208c3d000a 0x167c2cd8e9b062a) (w 0x61461e80050882 0xbd40108045065e 0x2a3c0954045809a 0x2494428404d8996)) (q (w 0xa9a18ac5c3121e 0x34c1cd82f304e6 0x20e2153c33b170a 0xa9c181437b9b6e) (w 0x1d6c2dc831506f6 0x14a421387770e9e 0x14742908dc90012 0x3a6c23f8481090e)))) (q (q (q (w 0x8426a859f0b36 0x191431380050406 0x11417a817f05ae 0xc56197890e854f) (w 0x1a22197c2a1118d 0x282432c833913ee 0x3fc18a832f1d2a 0xd24251850909b6)) (q (w 0x37241bd80090a52 0x11fc240851b0a3a 0x13542cf859b1d36 0x170c00282030042) (w 0xcbe16b86450c4e 0x5de16289a702ed 0x5dc3eb854d0629 0xa9c19785c30042))) (q (q (w 0xcbc0c282f5008a 0x1594153804505ea 0xd545488954808b 0x147419889da82ef) (w 0x1b8432280091606 0x113c22585d6854f 0x2144302884e862b 0xdee308884e865f)) (q (w 0x1121fcc6110fc5 0x152424c44418632 0x4dc343846f07ee 0x112e32282c51b92) (w 0xbd42c984411ac6 0xdea227c0450c06 0x42448f8ecd058a 0x2e040fa86030542))))) (q (q (q (q (w 0x3134157893c8543 0x11426a82a08a37 0x113c6db82f5089e 0x22aa150c2f509aa) (w 0xc8c527808304c2 0x1afc00489270a9a 0x38dc41c40838c8a 0x3a9a191c6290c16)) (q (w 0x167c74d8413134a 0x6142b1852f0b36 0x114010860b117e 0x18a419180050542) (w 0xa841c784410106 0xa8602284d50b26 0x14b455981ed044d 0xa840e6818f069a))) (q (q (w 0x11430182f50882 0x180c5188ba08543 0xbd415087ad008a 0xbd426a82a11b6e) (w 0x204464e884e808b 0xa8669e8c631312 0x29f42bb869311b5 0x1b940898cf285eb)) (q (w 0x244d084d31dba 0xc8e322893f19f2 0x13f469e898d0542 0x28c022853f18c6) (w 0x1754269441392d6 0x13f46c68cf717ea 0x110616a853f01e6 0x241a209c0a30826)))) (q (q (q (w 0x203c7308829012e 0x6541c7853f0d7e 0x32743e240979a7a 0x3c41f2444f8f6e) (w 0x35346e282070c96 0x113c15283a10662 0x5e427e853f012e 0xc8c04bcd3d033e)) (q (w 0x14fc27e8d3d032a 0x28c4b58413071e 0x2fa103c0a30882 0x11442686c90386) (w 0x280a0e1c207017f 0x1cca098c1310b22 0x4c4191c21d0852 0x70c103813198c6))) (q (q (w 0x5de0bb88428387 0x1141c782f50299 0x110619d8e3c8827 0x104e0e18413040d) (w 0x872227c6631405 0xbd4227421d8c96 0x104c0e1838f040e 0xfdc495890e8387)) (q (w 0x189c2e1853f127e 0x24ac49343f78c8a 0xfdc42688b10dbe 0xfde32286270d7e) (w 0xb8426a80831161 0x20e01083f7071e 0xfde29f88e319f1 0x357467b40838106)))))) (q (q (q (q (q (w 0x241c27e8be116f6 0x316c329853f0d7e 0x5c6ae8ae68827 0x2f845bd80e301e2) (w 0x1afc48384fd0826 0x316c32986510a7e 0x81c02280828827 0x189c22540838386)) (q (w 0x70c1038045109a 0x112e0e1820707ee 0x20e22582f50105 0x70c04182d71069) (w 0x81c1fb8045040e 0x19d445340838386 0x81a0e1c083008a 0x20c02288a7089e))) (q (q (w 0x1bc216bc1c3071e 0x38dc36b8839043a 0x34f40ca87e514fa 0x229c29f82070d7e) (w 0xb5c0e18083008a 0x1141fb88a68387 0x20e04182070386 0x1b4a05fc0bf0145)) (q (w 0xe3c0a641c38dfa 0x53602280bf0146 0x70e02280830386 0x2fc35f82150299) (w 0x3e43f040bf8386 0x2fe02281c3017e 0x3e605f80450541 0x25e07c8097017d)))) (q (q (q (w 0x2fa07cc3750731 0x113a098c0970262 0x53636980bf0dfa 0xe3c04b8083008a) (w 0x2fc61c80978262 0x146c245840e8263 0x13546fa8621189a 0x25c05f853f0106)) (q (w 0x7d479140978262 0x114631814c8263 0x25c21d80bf0106 0x25c21d80bf0646) (w 0x1ac46c286f8812f 0x1afc37682f70d56 0x7bc18e40bf86aa 0x16fc30e80b3008a))) (q (q (w 0x28c5b18083012e 0x20f2051c083012e 0x14fc04b80830d7e 0x6e42ea86f88167) (w 0x1e845fd81fd0a5a 0x12ac25483db07c2 0x2fc67b86a90d62 0x1afc27e80f31aca)) (q (w 0x2cc170853f0b7e 0x2ce04180970146 0x20c02284130639 0x2cc1c78c89012e) (w 0x28c1fb80970146 0x131c0474045812e 0x215c02286bf141e 0x1afc6e088ad107e))))) (q (q (q (q (w 0x182405c4083808a 0x153439587ea811f 0xf24320808f0a3a 0x16ec2b285c9184a) (w 0x20944618609036e 0x22b445c883f008a 0x20e0418a51008a 0x20e0418a670c59)) (q (w 0x2092047cc9d1171 0x23a04bc045026a 0x25c09a860f008a 0x4d446140978106) (w 0x25e0418045012e 0x20c04b8135107d 0x1142b74083808a 0xb5414a409785c2))) (q (q (w 0x22e404b88d70ac6 0x388c0228083115a 0xdac07f83bc8147 0x11471188c28167) (w 0x30e404140a38146 0x131c02d40838146 0x38ca02dc04509ba 0x1342051c04516be)) (q (w 0x237404c86a91be6 0x1a2c3258eab1502 0x1f2c28282b50322 0x11fc24084871d4e) (w 0x19a42cf8e9b0b36 0x1fac2a680ed1b32 0x21dc35f80210e6e 0x11441f85631192)))) (q (q (q (w 0x215c05188d7030a 0x16e022808300b6 0x3cc691801d0165 0x235c2b188d710ee) (w 0x1142f186bf012e 0x114456808300b6 0x121c5e387ca80b7 0x20c772805a812f)) (q (w 0x16c484808280b7 0x30e4047883e8107 0x11441288b90c2a 0x89202dc08300b6) (w 0x72c4c382ad14ca 0x23e03e8191010a 0x32142fc89ef0491 0x1c3c35386e70dd2))) (q (q (w 0x28e1c286650ece 0x61430c82a71199 0x2efc30b88208167 0x19944db88cc8173) (w 0x2fe4688581117e 0x234445f834f1199 0x2cc72d88b4829b 0x18c442980bf1152)) (q (w 0x226c46888bf0c6a 0x22d40db8c1a8167 0x22fc05980a30c32 0x1eb446640b391a2) (w 0x6e620388d0817f 0x20ec0598bbd1041 0x22d42df80b9029a 0x234445f81b91192))))))) (q (q (q (q (q (q (w 0x2cc05f88208173 0x2322059c8bf11a2 0x2e445f81b90c22 0x2cc0a6883a8173) (w 0x2f6c18640b38172 0x234450788528173 0x5c009878c817f 0x381c35187870a86)) (q (w 0x2f4c3708ec71692 0x2f4c23a838b0b02 0x5365928581136e 0x31d20dcc60d0bd1) (w 0x31020e1c39b0662 0x1b84186830b0716 0x1ffc00488b483df 0x7be31981ef03c2))) (q (q (w 0x5e40c2877b10a5 0x214c77c80be83fb 0x1ad467540bf91a2 0xc2c52488b4840f) (w 0x85631986a50d7a 0x81c4648beb03dd 0x7be0fe8559021a 0xdb421281fd0385)) (q (w 0x2fc0f7821517a6 0x81c46488d1021a 0x22a427b814c817f 0x233408688d1017e) (w 0x139a059c89b0166 0x15ac45440bf9b5a 0x1ac42ac84e709ee 0x1bf4294810d0612)))) (q (q (q (w 0x5363198637142a 0x34020e1c18d14d9 0x53405941ef895e 0x199c5b440b39136) (w 0x7f635184e4829b 0x12ea10ac40909d9 0xa86198821d935a 0x102216bc10d061d)) (q (w 0x434703431d9b5e 0x35c19d8bce8647 0x2c5c6178898877b 0x1bc43208cf9112e) (w 0x2e0c45143f78d82 0x1bd419883f7081f 0xf3c1de88330d82 0x212c3ef88970c22))) (q (q (w 0x35640ca8cf90646 0x14cc2d881790dc6 0x248444f43f78042 0xfde01083f70646) (w 0x38dc2208b6f1125 0xd7c4184413928e 0x2fcc4498e370142 0x1f7442488830826)) (q (w 0x1b8c6ac8195105e 0xc8c1fb85330b62 0x2124022884a8647 0xfde793884886bf) (w 0x19ea225c32309fa 0x1e1c20987dd032a 0x104e27e8bd30716 0x113e36982f51111))))) (q (q (q (q (w 0x224a263c8930d82 0x3fc5a0444f889e 0x1bd4227852d0142 0x2864498593098e) (w 0x282227c06f0f7d 0x13dc441844b0826 0xc8c29986e309fa 0x104e0c388c08143)) (q (w 0x3432225c063061d 0x8441944c786b2 0x1c44a244dd9062 0x15f42114071913e) (w 0x11401087928a37 0x15de1e78c2e8a5f 0x164664380210fb1 0x36422e5c49112e9))) (q (q (w 0x15ec19145d18afe 0x19c41fe85f88c5f 0x44408783c08c63 0xb6c3d9838c8c67) (w 0x18d6186830b0506 0x155231bc58117a5 0x1b1c26584cf0a2a 0x10fc03184208a2b)) (q (w 0x194e29e84c88843 0x1aa436b8cef09cd 0x1a943588da28cc3 0x19a619283688cc7) (w 0x12bc16e810f0191 0xf0c1e284e48cdf 0x19ee001884a8ceb 0xbd4449435f86be)))) (q (q (q (w 0xb542b282948d0b 0x389c44246dd910e 0x220a36ec8890dba 0x45451046df9ca6) (w 0xb54183830b084a 0x28842128b5a8dd3 0x7fc0fd85f10fea 0x189436e45f185aa)) (q (w 0x1aec37486cf0be2 0xdaa2f8cb5d0dbe 0x2122367c119023e 0x224c36f84d705ea) (w 0x1aec5ae85f10d9e 0x377444845f19112 0x3aba2f8c5f10d77 0x8f40fd84110522))) (q (q (w 0x27a40d58dd08823 0x1b760c987828d9f 0x1efa36fc2db0e99 0x4dc0bc8e8513ca) (w 0xbaa18dccf10636 0x6dc19d8295059a 0x1f743678684852b 0x21245448887052a)) (q (w 0x3a8435d88890636 0x33d44428921102e 0x17c441886c9040e 0x3a842b2889119ce) (w 0x224467a8921110a 0xc6e61d830c852b 0x2f7426f45f1870a 0x1ec48f4685950e)))))) (q (q (q (q (q (w 0x2e040fa822b1c82 0x8402288848d77 0x161c2c289748d9f 0x20cc02284dc8dd3) (w 0x1bfe3228b008ddb 0xe6a384c4f70b69 0x141c26c472b82da 0x111404a47338946)) (q (w 0x11162ac8a5e812b 0x26da3a4c58114bd 0x3454274474f8b02 0x129c086875194be) (w 0xfb420b477b89e6 0xa47a3477d99b6 0x1e160c087bc8053 0xeaa3d6c6e11605))) (q (q (w 0xfd438e43ab81a2 0x1ece25084ba8e3b 0x6244f247c981a2 0x1f6e23584088fb3) (w 0x1c22406c0cb025d 0x150426547098b02 0x21a634b8c66907b 0x21fe16a86c11bd5)) (q (w 0x10dc33a84f71c21 0x132233ac42b0862 0x98455d488d8d8e 0x20f244eced10bbe) (w 0x1b1c15b483d89fa 0x22ce2bd8dae856f 0x2bea45ac6c71a55 0x22de16a8b5700be)))) (q (q (q (w 0x232e07080ef0f55 0x1eaa11cc1090471 0x34b246ec1050212 0x3ac6ba48e381e6) (w 0x1e403987aa9203 0x1dc03d87aa920b 0x242e1528dbc9213 0x1aee0d786210d75)) (q (w 0x24362dd860919b1 0x12e2487c02111b1 0x388c449415b82b6 0x5361fe814c923f) (w 0x8f412c8265163d 0x249631289f29243 0x235a495cd51099d 0x186c57c491f923e))) (q (q (w 0x24d601f89608c37 0x24f60588471014d 0x9644908b650d0d 0xb6c124426584ca) (w 0x864185495f9e0a 0x152429b86ab04ca 0x1afc401858b0de6 0xeb446c81330706)) (q (w 0x2ff2132c2c50662 0x15fc2bd8d5d0ca6 0x2362329c6c3094e 0x1aac1d285130dea) (w 0x2ae4186812d0b1a 0xffc02c8b9b10b6 0x297c6a98ca70ca6 0x1fbc25384f30d86))))) (q (q (q (q (w 0x39744a580ed0f52 0x224c065803b01c6 0x194c52f4803835e 0x166a329c89309e6) (w 0x14740938179088a 0x133c01f8e5d099a 0x200c36184a709e6 0x111632988b11126)) (q (w 0x13ac23c85131029 0xa5c23f83e90d12 0x20a4109841d0832 0x24ac6d184cd035e) (w 0xfc72e85d50792 0x1b0c25384f3099e 0x111403388931006 0x1f462987ce902b))) (q (q (w 0x13cc26783c9102a 0x224c40186c3094e 0x111403386531162 0x144c2398d5c888b) (w 0x11143148a0d09d2 0x133c266803f1cba 0x1b0c253891f09e6 0x13aa222c8031126)) (q (w 0x4a23cc47508f2 0x194e49a853d0a62 0x3282401c9bd118d 0xb84363894b09e6) (w 0x224c22284a703ba 0x139c2898d9a902b 0x129c279893509d2 0x224c0868593102a)))) (q (q (q (w 0x129c7488652902b 0x15fc6d8465389de 0x14c40738bfd0f52 0x1b1c44684cf0a7a) (w 0x13bc253865303ba 0xfc4a481dc8ca7 0x43440a88b10ca6 0x1b1c6508893088a)) (q (w 0x13bc329803f03ba 0x129c08688151162 0x139a0eec4451126 0xc3a329c4a70af6) (w 0x58c0cd838d03ea 0x1ea420480c90282 0x20542018802902b 0x8fc13082631742))) (q (q (w 0x139c0ef8473047a 0x1a9436384c509d2 0xfc1e488bd035e 0x129c6508653094e) (w 0x1a0c4de44c5807e 0x16342734653918e 0x13141f28429085a 0xfc319803f094e)) (q (w 0x13b4201837e898b 0x10b431988030b1a 0x13bc5d083e50852 0x22f425381af098a) (w 0x31aa1bfc03f0792 0x13a420187a90182 0xdfc261803f094e 0xf2445e81af0ca6)))))))) (q (q (q (q (q (q (w 0x224c48f844503ba 0x3312060c03f0c66 0x14f46dd437f8d8e 0xbcc72e8264888b) (w 0xec06581af02ee 0x252a0bbc89303ba 0x1fbc0bb885b1736 0x133c26480cb0a9a)) (q (w 0x129c0d788d90d7e 0x224c27988930182 0x2f4062815c8183 0x5de28b8142818b) (w 0x12ac1bf41dd82c6 0x57c534816284cb 0xdfe55b874c82bf 0x228c261c04511b1))) (q (q (w 0x306449891f0182 0x12f425d83c9183d 0x133e2bd8e06898b 0x89a319c4f914dd) (w 0x14e42664653858a 0x200e076883c8a73 0x1b1c25580e70999 0x93c12682f2902b)) (q (w 0x223635a894e907b 0x2eaa48fcaed1189 0x348409784cd0066 0x25260ca85411006) (w 0x15524a5c1811b4d 0x25d22aac4290866 0x253e289846d089a 0x346a1edc3db1b55)))) (q (q (q (w 0x151404649618a02 0xa4c04f408d885a 0x10b60cf88e08527 0x25a608581070ff1) (w 0x13745448ce70105 0x2102041c84109aa 0x20e0418833040e 0x25d226ec56b1085)) (q (w 0x18bc56d8b891b76 0x172e24585ca9323 0x354a4d1c3f50831 0xe1c66549a58806) (w 0x26b66f485b4870f 0x23ba36fc6df0759 0x20c41f48ef8326 0x276e01088409383))) (q (q (w 0xc2435287471081 0x20cc4218385021a 0x336c2cc474793b6 0xacc2878cbc93b7) (w 0x32616f80c88567 0x1fe4201896909d1 0x25a6417884085bf 0x27a643e8df10811)) (q (w 0x20c2149c47d0525 0x13dc27e88330006 0x27be36183e488fb 0x1374237894f136d) (w 0x20d428e847f0b2e 0x16a42d58990929f 0x16822d4c94f0dda 0x1f5428e847f02fe))))) (q (q (q (q (w 0x20d422689750a76 0x16a642085a91712 0x23aa4a7c3ed0771 0x11ae237846b11e2) (w 0x2702237c56b0b39 0x129c272459d8b52 0x27bc26649c189e2 0x197c5dd4a038996)) (q (w 0x172412a8c0f0c86 0xa5c53b465f8b8a 0x16a42a3868b0faa 0x1c1c36b865919f2) (w 0x3c9c41583770e0a 0x21043228083107e 0x28263748b168b53 0x38aa506c56b1925))) (q (q (w 0x3ba45c14a138852 0x1bdc09d8c4a942b 0x25e44ba853b1b32 0x2e9425e413b8886) (w 0x28c65fb8f189457 0x161c4db4a418a4a 0x30fc1194a498cd6 0x28a61e58a288467)) (q (w 0x1d620a6c6190299 0x35ec36d882b06ea 0x119c3ea87070e02 0x165c20b851d0a4e) (w 0x190c2b384810f36 0x190441d882d181e 0x352c2e282551482 0x20c41f861117c6)))) (q (q (q (w 0x15b62b687048f37 0x1c1fd84170b2a 0x1cd43b7879d01b6 0x1e3a987770eba) (w 0x12043808467082d 0xfec20c40db8ace 0x1c3b78001003e 0x24c429380db0eee)) (q (w 0x1a5c2dd8a291386 0x281c5f1879b0d22 0x1bb426a883b105a 0x20c41f88370c22) (w 0x303c0bf8be4800f 0x30bc3be85c904aa 0xb7c21e88390b76 0x38c49783c907ca))) (q (q (w 0x376c26684c90a1a 0x20c44a384a709e6 0x20dc308882d000e 0xb7e041883f0dda) (w 0x25d40bc864b1429 0x2e2431789911056 0xb7c41a847d1e4e 0x20fc37688370c22)) (q (w 0x172c2d642df8106 0x11f45c485810646 0x119e041883f0dda 0x4341c08a2d0fa9) (w 0x20c41f86ed030a 0x1a8c4158d070ab2 0x1bdc378883110c6 0x1b84376864b199a)))))) (q (q (q (q (q (w 0xb7c4218467106a 0x20c41f88370c22 0x282437489e88e6b 0x20fc376873512ea) (w 0xb7c42186e10106 0x120460789ce8e6b 0x20ac0c585a10906 0x92c32686f710c6)) (q (w 0x14144cc832d0492 0x1e1c3518611105a 0x1b844db866d17a6 0xcb62938083107e) (w 0x273c1ce8be31821 0x20ac0c585a10902 0x192c37b833110c6 0x1f54293832d12ea))) (q (q (w 0x2f4c336836d0276 0x20fc308882d136e 0x1564676432d8106 0x1f523b7c8631056) (w 0x192c37b876f0356 0x20c4503832d0dd2 0x20d4376873509e6 0x184416f884308ce)) (q (w 0xcb6041883f106e 0x1ba42a78a5b0fa9 0x147442186ed0ab2 0x1392374c083107e) (w 0x20aa272c4ed0232 0x2f8c6a347358e8e 0x118424189cf02b6 0x62c230c59b0b42)))) (q (q (q (w 0x19b409d87d50e6a 0x20c450386e9136e 0x20d4196851d1bb6 0x20b416f884308ce) (w 0x20c41f88370c22 0x107402483fa8277 0x12042cb42df882e 0x127c4a7432d8ace)) (q (w 0x12ec25f85ed0942 0x16742d844679c72 0x100c27446e98b6a 0xb74087830a8e6b) (w 0x15642b5804a8e8f 0x1dbe1648a728097 0x9023c3c0f116d5 0x1646a9424181e2))) (q (q (w 0x67416480b08f37 0x1524555813a8f3b 0x25a44ba47d58d7e 0x210427984a70faa) (w 0x13cc08684a71b26 0x20de50983e48fab 0x36d43f980bd0785 0x94c2e647f39382)) (q (w 0x253e3708b96928f 0x13c46aa87f30fa1 0x1afc4a747d1894e 0x138627087148fe7) (w 0xf8a4b4ce9f0999 0xe7201cc03908aa 0xcf6119833d0546 0xe7608481050f25))))) (q (q (q (q (w 0x1156190825b1765 0x33fc2744991844a 0x1a5c58249999b26 0x1c8226cc4df09b2) (w 0xc3a26fc37306de 0xa460fd8ac50522 0x1c8616a832105f5 0x30c39080c711bd)) (q (w 0x2f446f40c78d8a 0x1acc193832b12e2 0x1b1416a85bf018e 0x7ec6988248817b) (w 0x31e05e86c50b7e 0xc9e06382d50e59 0x74c2ec826905fd 0xc9c0ba82ff8d8a))) (q (q (w 0xb542df80bd018e 0x75c4f18b38817b 0x25bc2eb40c78d8a 0x14b43228ac70dea) (w 0x7fc2fe80610522 0x16fc71086c505aa 0x19141e085d682eb 0xb542df80c702ea)) (q (w 0xbfa0bac0bd0d8a 0xb542df81d313c6 0x7fc2b942918d8a 0x2f43d382d50b7e) (w 0xb542df80c702ea 0x5d63628d30818f 0x12a46ae89ed002d 0x184187832b0d66)))) (w 0x1b1416a85f71472 0x16fc64281750492 0x17fc667018e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,67),(3,76472970616640665281011764),(4,140204712960220),(5,15089819494550180372486),(6,761165517469425716),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(16,16979255381),(17,1099008066954502340),(18,138548599734404),(20,17614360203194986091019809019274780693),(28,14228693133),(34,139102516093015),(37,810701265616502836),(38,8117540287059636322436),(45,1139536064345866327),(53,436884902143926289),(56,1139547061610004600),(65,16711581748),(70,68009641239055373968752773),(71,815244451823886469),(72,108313439240333),(74,57180846399558),(75,5030510527697029477226265910714449),(77,792726454291046533),(78,2150098844208105591415719610859524),(80,1139534415682822228),(81,140203303690433),(82,292758717542432797),(89,876630),(90,69826371108911),(91,1139514613868953628),(92,1035941177349095574),(93,53331481591837),(94,1044962122512375955),(95,999917878962012310),(96,139649050722388),(98,6936696433976968110220),(99,1044962122512629941),(100,7748474768760792842387),(103,125355063803968),(106,702640713217327132),(109,4686022491057880162372),(110,3099179116718851145732),(114,6678478045741919027240),(122,16912670852),(123,66498779238544706290983045),(124,571992890830880815),(152,127006345175209),(153,12953575596),(154,139104932864213),(155,16980123793),(157,1139536063876202548),(158,66498963579883003948712076),(159,76472232805451454317994120),(163,2150158270771006118245676999884844),(164,418870503634346005),(165,9334935305786890158132),(166,127008962699471),(173,3837377681477190844452),(175,5111711971772587458231506138464396),(180,8707876633667238756512),(181,92915712581717),(184,16711950505),(186,1044961022799421613),(187,121508518387858),(199,125906699329705),(203,7121298999746992775313),(211,134704470204557),(212,69219305180665321144688788),(213,140204712632477),(214,123709958062225),(217,1328598175166021636),(220,4464607518428148318249),(223,10773132750418941878276),(224,10773348923201055662084),(225,436884902009708561),(232,99517413433477),(238,465521675725580317569332691084),(244,1324083581899038726),(245,136904298627124),(247,69521536635570073923379337),(251,1040457422433755271),(254,1103503968993730758),(259,16980582615),(260,906210194384796718875747663942),(261,2213848006566183337993),(266,69521425950599287017750662),(269,9335083946571133788180),(270,414377898989232148),(271,102266461061265),(273,436895897461628957),(281,2576121063724932449364843384258604),(283,56630687997974),(284,12148088967),(285,1769972931565568044),(288,990910679572619397),(290,972894630453682326),(291,138553096519884),(292,12483674284),(296,490934144717955118),(303,77078356151918331623342253),(306,972894630655205523),(314,9371648620262064889941),(317,139650929770524),(325,13825794191),(328,8560329707623464476845),(329,16040190086),(330,16711843924),(333,42207248647614553676782130088520089747),(334,4362461201),(336,851230912812589076),(339,77078356097894921062064160),(340,91883048187080092137390096),(345,139103590424753),(347,990909030104334517),(350,106115355779217),(361,1148544911861424294),(363,118210252128422),(367,98531291680774055686422596),(369,127005741097110),(370,3837314625581896466439),(376,454910295165706260),(378,69825901289537),(379,103366241058964),(383,72241878051681716787536053),(384,1139516820744831124),(385,1787980734951604228),(393,1040457421158785193),(394,9003056068993060839629),(395,981897982156013608),(396,126459139006569),(397,7010438345135252815959),(398,69521425955105635693084871),(401,1139534415682822360),(406,69825498677327),(407,8486529200182671515712),(414,172880558113051825153612161055509591597073),(415,238715522013962260),(419,106115557081245),(420,262471399174598936929398964252),(421,103915996954781),(423,140204712976565),(431,9335016377178527694912),(435,1135012671898681519),(437,1144048457918627988),(440,122106193731489567527477280),(444,8523595835),(445,1026926276277772352),(446,1148557006153785504),(447,73752887581088085536284840),(448,9408979018054733373590),(451,140204511338671),(459,140204712665257),(462,116558367064148),(465,1103503968926482582),(469,14647097636781151133702),(471,9335061429123894853728),(472,1139534415213011092),(475,80273342496835),(476,32039855016569794759639046),(477,6308945987),(478,382843356084346909),(479,77075994671426125643939976),(480,108311694327940),(481,109411205955716),(482,116008275722372),(483,124804368744580),(486,571992889958408224),(491,981897982155915292),(492,11953940565911115702276),(493,8449622214436684669076),(497,116561924366468),(498,125358017388676),(499,140204712927439),(505,1135013219036807220),(507,1139534415010627648),(508,1026906485068472348),(509,12027736550504854511622),(514,126458200178887),(515,17114800359),(516,126457663250566),(517,9335178538108174434461),(518,468410098126192657),(519,9371909807048072069152),(520,127558852403350),(521,292763115588919313),(527,572014334193705047),(528,140203236565127),(529,140204511576257),(530,17114325164),(531,15053020595190753755202),(533,112709740839044),(534,123709823844497),(535,1008892084880941089),(536,113809252466820),(538,468422194566078471),(539,120406322233476),(540,65289853454952273038524448),(541,125355600846953),(543,140203236565190),(544,35738289086493),(545,139100905914525),(546,1013428677710028960),(549,896320791397974151),(551,954842291477225481),(553,139101979844796),(554,12819341489),(559,123708011511848),(560,257522057127387094764858392608),(561,2251609936497483573855380341899308),(562,1035947774888738918),(563,262474724200254255718836895750),(564,864776896872185889),(565,9408839395470833492175),(567,572010485164671008),(572,1076479072627450006),(574,8302012213252605149236),(594,572010484829126721),(600,1076417492459176023),(608,1144000075715584033),(609,1144031411797172311),(610,9335083872346448502804),(611,139102986444973),(613,990910679573102740),(615,1013430327178879126),(617,9335115471769868869780),(619,12953493664),(620,88859885128365020432351272),(622,1144013267908943924),(623,1751958533525987372),(624,77078245444445487419154622),(625,14966907031),(626,999917328870719649),(634,1121530463204942039),(645,105015844151461),(646,9003002018649834406021),(647,139101174472878),(650,5111721882547674288205326105936020),(653,1148555359034237121),(660,17046528094),(662,139100905971886),(663,9334710100518767632471),(668,73752555643291296035217556),(682,1135030266232430748),(685,436899197472735261),(686,122408425186410819356295234),(694,13503588686185123004494),(695,1148557009844371508),(698,1148555358832812231),(699,486445941273698389),(709,1139544860908855470),(711,125906229469331),(712,9335034403677772824780),(718,121510062096436),(721,140204712632501),(722,9003074083390563582116),(724,8449622194639703097396),(732,10847153946333620658216),(734,32946807658217446583058476),(736,15436906723),(739,1144053402029162524),(741,1013429776953016372),(743,9335174023513430990996),(744,8302007728900203085969),(749,1062977070777794724),(752,1071984270166614182),(754,124809201172684),(755,140199679328406),(760,77076142119242187397644375),(781,75264229485192091129790611),(785,140200685936797),(788,1144040757646008425),(791,1139534415481471191),(792,9408884439714182652111),(793,136904768676021),(794,1144011623473922198),(795,1148557008301646014),(796,16980123805),(797,53332622876701),(798,9408979025752925896895),(799,9371981886636100870229),(801,200118431744044),(803,1044961021390258340),(809,1044941227764793508),(811,1135037413527748780),(815,172881887584471195191372177407473497948218),(816,9261238420729274294334),(817,972894631259168916),(820,9298023808193461977243),(823,118207835963539),(826,67103315746162836037951583),(827,1144045712428351662),(828,2150158270771006118239079124811820),(829,7896071221203576725568),(833,9371981942711529709673),(834,77078244840900456597733398),(861,15503532069),(869,9335097462319832858797),(870,139104127328388),(871,1139533859148005463),(873,9372085527155850346583),(878,1581213),(879,106115624304819),(884,8302034751045911183412),(885,9003029041897000100018),(886,1139528365549494324),(891,139104060407996),(893,140204712902837),(895,139103724937380),(900,1148541614467711136),(907,1751936540138848260),(908,9297861628023502684180),(909,77078171684497385132818552),(910,14647178704324095262724),(911,414377898519330836),(913,1823994134176776196),(914,1842008532686258180),(915,7748447747163028619411),(916,88519209394236),(917,427877702889340951),(919,1139548157161939118),(920,140202632290476),(921,51133398310982),(922,8523368657784918950023),(923,572010483352510493),(924,959366238379032733),(925,116561924366501),(926,9408708777335462297748),(928,10810269458237556883522),(929,140204712665269),(930,3350821),(931,14429765779),(932,140202833797333),(933,3252519),(934,12953534641),(935,1148557009174143191),(936,69521204589672052039008390),(937,14352044320389790793794),(938,1783483730447679532),(939,1819512527466643500),(940,1842030525603495980),(941,3350833),(942,14499618272979467206722),(943,140200686035104),(945,1148557006153965749),(946,3350845),(947,140203236270257),(948,972865490509766791),(949,3252549),(951,1071986468787331217),(953,14942340130748496445506),(954,103914654392385),(955,14610298737421724516418),(956,1067443828376248418),(957,126458267345030),(958,468430992672677956),(960,1099004218327802025),(961,12953321629),(962,5387097861545668386849),(963,9002984002601855557765),(964,1139538264174731440),(965,140204713033900),(966,80273342496875),(967,756685010740740136),(968,1026900988382969956),(969,954843394345042004),(973,972895731307323527),(974,936854835097075848),(975,3006759),(976,864771401797632064),(978,454896551270432809),(979,138548264091780),(980,1143994578694602878),(981,963850593599782998),(982,140204712960188),(983,1008886589873487968),(985,50583239294995),(989,125906229469332),(990,657604719426961424),(996,50583239565331),(1000,1121518367771648213),(1002,118211795648564),(1004,53332622417937),(1005,126457864577158),(1011,76473561164703735578198173),(1012,50583239294981),(1016,727940178934488086356751859717),(1017,1148557008100360405),(1018,99515802632276),(1019,15369412741),(1020,810728206269186100),(1021,120960709206197),(1022,544992186539229222),(1023,544996034964398118),(1024,544992186538844167),(1025,123709353918621),(1026,125906229502109),(1027,1139529467276435661),(1028,139103590383803),(1029,8117540287063797440645),(1030,118757994332181),(1034,990910679572979859),(1041,8302030241949530955840),(1047,139102919524565),(1051,9371972933319761895556),(1054,29140346839060),(1059,9335047913926496157736),(1066,1040433780048076967),(1071,54429382639636),(1073,140204712665277),(1075,105563250786368),(1076,76471494534826902917111876),(1077,3984965149812410720297),(1079,3837377668281373466660),(1080,544759509646401568347849367685),(1081,3837377668281373466665),(1082,1134992872366907445),(1084,1116972980930379896),(1086,1148538315999994054),(1087,1148557008368713909),(1088,2150098844208105591415721020260358),(1094,139104663568484),(1102,4949474988141426546028659145416852),(1109,7084410015749225414812),(1113,8302021240249378291847),(1114,8117553797861740028052),(1115,140200686035079),(1120,2398315442904628437009),(1125,963869836059918422),(1127,1148524019999645856),(1129,10884056434532395089986),(1133,56631157776466),(1134,117657878691926),(1135,12752167062),(1136,1013430876934242449),(1137,117110606307506),(1138,6383316631413488566420),(1139,69825297276990),(1140,1098984424098644125),(1141,9408812373322977894598),(1142,463918594938707976),(1143,140200685994141),(1144,140203706269907),(1145,1026915284316102793),(1146,51682885394454),(1147,1148557009912430812),(1148,1148557009039884501),(1149,8117414157133615865989),(1150,1044962122311090348),(1151,130304208306228),(1152,1013409432497995912),(1153,16443154552),(1154,963850594338021462),(1155,1148557009576755388),(1156,963863238788849750),(1157,35738154770449),(1158,3800484196078147936288),(1159,139646433157205),(1160,274854729019115366590001463342),(1161,977373484559269928),(1162,1148557007965880501),(1163,136904768757973),(1164,127006345150633),(1165,1139547607807819828),(1166,1139538264443338948),(1167,138555177050214),(1168,1144041864137384101),(1169,972895727750660231),(1170,136904567349461),(1171,1148557009576886460),(1172,990910679573217461),(1173,73753072152125359902728340),(1174,9261116804849248575636),(1175,81919253839900),(1176,55531042127892),(1177,12752068743),(1178,990910679572848773),(1179,9335178535356911689821),(1180,16712114228),(1181,1116974629257904180),(1182,7637744768020833730696),(1183,139103590645948),(1184,8486371573100698812584),(1185,139104060145843),(1186,139104663568468),(1187,3984965149812410785837),(1188,9003024536647970824340),(1189,35738288988177),(1190,262470492037476332793191841836),(1191,1148557009576771804),(1192,138549807693961),(1193,1098995419684708499),(1194,106115624304809),(1195,9408699764637844086932),(1196,1139548159443902652),(1197,11946606655),(1198,1139548159443738805),(1199,106114550431894),(1200,16711983329),(1201,140200686010518),(1202,1008892638194090080),(1203,12751913107),(1204,73752592523266991143714902),(1205,126455112474729),(1206,106113677393948),(1208,134153036538004),(1209,1008923427472842921),(1210,981897982156111924),(1211,139102986543292),(1212,139101979771037),(1213,8560320691076750287017),(1214,604184865318429938479120285828),(1215,16980025501),(1216,1148557007966085293),(1217,631406847849362325410199158806),(1218,98409847750676),(1219,99517480599709),(1220,810736450055700532),(1221,1013431976714764493),(1222,88521222914112),(1223,139102986403949),(1224,7047507509406495703176),(1225,69825498669118),(1226,1139541563179573456),(1227,999917878961815702),(1228,8486475169637499846793),(1229,9335065933273479381197),(1230,46733808001044),(1231,1144045712428294318),(1232,139104060407987),(1233,468430990658830343),(1234,1040450275608535175),(1235,139101174366365),(1236,9408969986663605567636),(1237,972865490979455109),(1238,77077323035183657610887328),(1239,544994935452770340),(1240,69825498677313),(1241,69823350833184),(1242,69825498456112),(1243,140204713033950),(1244,32039670540121858879045636),(1245,2150190453584585897409895756611588),(1246,468430992873914404),(1247,136901345706132),(1249,55531511914578),(1250,572010484829167686),(1251,9335097462319832735908),(1252,15235268758),(1253,463926291520200745),(1254,3984965149813551693844),(1255,3984965149814021595204),(1256,1126034062429536443),(1257,122105418783588687511167017),(1258,554003234286264358),(1259,1008912429335969844),(1260,9335151503865624019122),(1261,257522661627212913174414745632),(1262,436895898602479645),(1263,16712007861),(1264,118758464290951),(1265,73753035317191154599231637),(1266,53332622442513),(1267,68010194893611054185111712),(1268,77077507502626044578029774),(1269,1026926273861558336),(1271,1103499020385951876),(1272,130857454665901),(1273,136904768676053),(1274,140204578291884),(1275,97311141625888),(1276,454892702174330888),(1277,5534315989077550432276),(1278,55531511914516),(1279,8412580039323250327572),(1280,2150098844208105591414070947512326),(1281,66498890031626630177390724),(1282,468429892288561160),(1283,1026919676791791668),(1285,73752887527039391577047177),(1286,69826371133505),(1287,140204713083073),(1288,134153036538020),(1289,139653010940109),(1291,1099004215777730733),(1292,85771571437601),(1293,1071986469257322701),(1294,382843355278901268),(1295,1098981675319574661),(1296,1098977826827509908),(1297,122608030015634),(1298,468400752277372935),(1299,69825297104947),(1301,110016086962608883194429460),(1302,436900846605959197),(1303,103907406004244),(1304,38387232150448702736736333),(1305,140204713033918),(1306,8560320698775009263749),(1307,972894629648474259),(1309,62870636653085369849487502),(1310,9335065932723455115348),(1311,7674624745369370738828),(1313,1126034062429560979),(1314,1040437078246555688),(1315,88517196365904),(1316,140204712845519),(1317,1134992874514653269),(1318,7674566190327676371077),(1319,140204712779965),(1321,1139529467276443805),(1322,118757994446869),(1323,382841706011574301),(1324,66497598579374392717058196),(1327,14899929301),(1328,9335047910077265846336),(1329,53332488675393),(1330,53199193175658590463164552),(1331,16980582613),(1335,136904768684213),(1336,623995531359238162279860240532),(1339,69823350833181),(1340,9002984003701568995476),(1341,69827176415297),(1342,69827176357953),(1344,1117012568181407864),(1345,130857454641328),(1346,9408979022453182972091),(1348,2040037),(1349,136905574064343),(1350,9003074083389556809892),(1351,13221683332),(1353,16711950549),(1354,16712106215),(1355,139650863194285),(1356,77077544414117043620905126),(1357,136349576364152),(1358,1013430327178879174),(1359,118761685827731),(1360,468429892288282644),(1361,1117010915222388856),(1362,1135032456127856660),(1363,1148555359034204353),(1364,1099008066954502308),(1366,106115557138606),(1367,106115624206481),(1368,12953551008),(1370,8412580035474758303764),(1372,13356122247),(1374,314470321470415540720478142508),(1376,121502813560914),(1377,572024229798355023),(1381,118211795378312),(1382,9002983985007522218117),(1383,1013431426018943123),(1384,9261364533069014925476),(1385,414377900465856583),(1386,9335092958719802507432),(1387,136900472766504),(1388,1013431976446255264),(1389,1013428677844263072),(1390,1035932379846656168),(1391,1035932379846680744),(1392,69823804758733514997424190),(1393,70428452361209934345814166),(1394,8597155634079757385896),(1396,118757994446981),(1397,16711983319),(1399,7121168344774156394517),(1400,4464575992129231691817),(1401,9334899277538486009924),(1402,127006345150639),(1403,56631157776406),(1404,1035946675980648595),(1405,140200686010534),(1406,1139541561568633005),(1407,103366240837765),(1409,139105000005820),(1410,88859885128367218314510359),(1411,1013428124396994696),(1412,56630687973398),(1413,83020040822869),(1414,972894630118334624),(1416,9408911461310067622054),(1418,60480052568151),(1419,140204511650014),(1420,1139548158973976733),(1421,118211795779765),(1422,1013430876934627488),(1424,1067447680156934276),(1426,9408852906269715513494),(1427,118760477474949),(1428,468418346275381265),(1429,972894627567829125),(1430,127005539614855),(1431,134705677934742),(1432,495453140528324646),(1433,1144019871287713966),(1434,9408965481964265341062),(1435,9298023808193663434908),(1437,140204511314031),(1438,14905446628856040955950),(1439,140204712542383),(1440,12148138134),(1441,1139548706582134934),(1443,9372044973318794821780),(1444,9408852906269715611798),(1445,14429962406),(1446,1783483730917580844),(1447,9408956494009484279928),(1448,972870438983205009),(1449,8117540287061850898564),(1450,56631627538470),(1451,140200686035094),(1452,139100905775151),(1456,77078356129417375983075356),(1458,1076487319165960318),(1459,140203706007731),(1462,140202632265900),(1465,138553766617157),(1466,125355601207437),(1467,8265145769249046364316),(1468,76170776109298042581254292),(1470,123705862881296),(1471,999917878961823879),(1472,15503532179),(1473,69823350931488),(1474,292763116058705949),(1475,108313439338637),(1476,9335065932723052249140),(1477,959359089606967336),(1478,571992890360987677),(1480,1148557009576632508),(1481,9335169515514951745656),(1482,14647138180723541983236),(1484,1144039658134085701),(1485,292763115253374996),(1486,1098977826223325317),(1487,1139534415213011125),(1488,1144039658134380649),(1489,1026937271394050132),(1490,13429698115552707969092),(1491,1013431976714764495),(1492,1148541614803321039),(1494,9335079442970970595496),(1495,1026919679208005684),(1496,138553766912105),(1498,1148544909915242646),(1499,109413353537668),(1500,98966181019700),(1502,140203236540585),(1504,3837386691973973835783),(1506,131400163344446),(1508,564567155771003225575670390932),(1509,56826191711672146827321412),(1510,968389381894357087),(1511,382843355748802580),(1512,16711868629),(1513,140204712902846),(1515,1130522268155822230),(1516,53332421550112),(1517,126457663250599),(1519,1098994319703179412),(1521,53332421550148),(1523,572010485097603104),(1524,76469022657601430123618345),(1525,121502545199136),(1526,77078171589914098054824056),(1527,77078356169944825700270200),(1528,257522057164208510473557360676),(1531,468429892288651341),(1532,9335169517714511872120),(1533,981897982156210240),(1535,9371648620261259255829),(1536,3726535066004918345748),(1538,14905446628856040898589),(1539,69827176046639),(1541,69825296998447),(1542,8412724196295184293984),(1543,4021795574921199894572),(1545,137998776655966),(1546,486445941139406933),(1548,1148538315932745878),(1550,138552894742660),(1552,468427692124217361),(1553,468430992873758767),(1554,486445391383175204),(1555,262473817100029646078455365636),(1556,106115557138460),(1557,76473265998790206305050800),(1558,1148545463832150192),(1560,125358352932996),(1561,980486898419940586668159139869),(1562,139101174407332),(1563,468429892825489444),(1567,69825297129531),(1569,140203236507838),(1570,16443154516),(1571,123314344747336099095494722),(1572,9003002018100078477460),(1574,139102986346670),(1576,108312969494662),(1579,53332622827552),(1580,1148555359436914878),(1582,9298118379386046660742),(1583,1013427027099844741),(1586,1144030860094988372),(1588,105016044560416),(1589,127005539770518),(1590,32040297616812779986280454),(1591,69826370871355),(1592,5111771402567281864138860839272596),(1593,1148557008569901247),(1594,1148557009576493229),(1595,140204712566957),(1596,8560104494653659848837),(1599,631424986680919950936589779111),(1600,127557308907629),(1601,14905446628855839596585),(1602,127558852821167),(1603,981902380337037398),(1605,16980582505),(1606,1139544860909068476),(1607,21103644601263457654040081686669410348),(1608,50583642480708),(1610,140204713025727),(1611,140204712779966),(1612,140204713025767),(1615,103908211408928),(1616,73752887684684622807072900),(1617,1148552610657870031),(1619,972895731106242695),(1620,139654888955999),(1622,55531511930965),(1623,32989308690452),(1624,851279296895164548),(1626,572010484694515741),(1628,463926292661051433),(1629,954842292349993041),(1631,1130537659036631188),(1632,106115489857681),(1633,7674633752568625479820),(1635,7969714098256210960517),(1636,66498484090639526938181777),(1638,140204712829133),(1639,8523143429417253658646),(1641,468427692862636064),(1642,130307430326404),(1643,6510207008),(1644,3837386691975785865248),(1645,468430992672694351),(1647,887308094182588581),(1649,6510329873),(1650,116004651442196),(1651,16980582569),(1652,119859250946199),(1653,16712106199),(1654,436900846606229533),(1656,16980123808),(1658,16980582625),(1659,9335065929974743072916),(1660,139105000005852),(1661,16712106209),(1662,1148555359436939483),(1664,69521536635570077949935753),(1665,118759202390151),(1666,1067410293070250052),(1667,122060287959250),(1671,131404995559591),(1672,972877036052947077),(1673,118761685827750),(1675,8486475169637499846790),(1676,121510263562405),(1678,292763115857379348),(1679,1139534415213011077),(1680,118757994430599),(1682,73752887527039391577047172),(1683,9334921799940239065116),(1684,76473782561666368001245357),(1687,9335065932723052347456),(1690,53332153073729),(1692,720662262109577349),(1693,972895731307823254),(1694,139103322153120),(1695,855781792648306775),(1697,130857722839121),(1698,1148548759816749222),(1699,4021795574921199894565),(1701,468429893161099300),(1702,1139540463198052540),(1703,9335178535356912214181),(1706,9187469459386929922181),(1707,1031449123063652486),(1708,1013431976714764481),(1709,9002898420463094104198),(1710,1031444175731146949),(1711,436895897662758932),(1712,7268485594932174037033),(1713,1035933475532513344),(1714,1013430876733325493),(1715,103912372445249),(1718,1031427680908943508),(1721,140202833731774),(1723,1008928926910300366),(1725,1139540462862344349),(1726,1144031959606591520),(1727,9408879933364501004454),(1728,129757942767783),(1731,1139534415481462938),(1733,9335065929974743187604),(1734,117110136520868),(1735,66498889919009148548333701),(1737,972895731106570390),(1738,1013428676367401108),(1739,1062977069368598703),(1740,1139544860908699805),(1742,628941248031101359237451366550),(1743,1139548709065031835),(1744,9372062948129247862844),(1745,9002984002601856114836),(1746,8707908164912011411631),(1747,292768063391268881),(1751,999917878962176135),(1753,53330676531248),(1755,127008962691241),(1757,1013430876934611104),(1759,139102651064477),(1760,16712106197),(1761,121510061416542),(1763,1130525566757953671),(1765,1139516820744904864),(1766,118209647952019),(1767,9408852908468806017232),(1769,1071986467646464175),(1770,999917878962151559),(1771,1013428677844263047),(1772,140204712763549),(1777,1148557008301646017),(1778,125906229428372),(1782,1013431976446263489),(1783,16711876777),(1784,999919528296767623),(1787,1148557008569802909),(1790,1117020816129425449),(1791,436884902144081949),(1792,8264843976389180268597),(1793,53330676531260),(1794,97867676172351),(1796,87970997665813),(1797,1098977826827509893),(1798,2398355985747239239697),(1799,74961665921338909939384468),(1802,123709958054086),(1803,572010484829167638),(1804,118761685328007),(1807,105007723020320),(1809,2040021),(1811,16711950517),(1812,140200685912214),(1814,16711852201),(1815,83021651435585),(1816,140202833797265),(1817,140204712976574),(1818,118761685926086),(1819,69823350874141),(1820,54432000286740),(1821,8486515706432528638086),(1823,140202833797318),(1825,69823804943402543954854023),(1828,69825498677277),(1830,851250155071479837),(1831,69825498619933),(1832,1013406682913554568),(1833,16711868597),(1836,1031430430090764457),(1838,1144032512986611838),(1839,127006546428054),(1841,954862087519248519),(1846,16712007895),(1848,118761685516436),(1849,1103508367040241832),(1850,140199880654998),(1851,972895729160028307),(1852,972894628238917765),(1853,117110136447109),(1854,8818336396986193051784),(1858,139652338819167),(1859,9408852905719624155286),(1861,1135033556243505174),(1862,1139534415213011140),(1863,999917878961578119),(1868,1022438075987951764),(1869,53332622811168),(1870,12148064406),(1871,119311306784854),(1873,4685896367176086364180),(1876,1144037465621504206),(1877,69825498456124),(1879,1071984270166507670),(1881,8412679160296561352741),(1882,138548129570897),(1884,2028404386586195586886435954900998),(1886,32038674249289998237229062),(1888,1008926177124515936),(1891,122060287959187),(1892,626471413061271037147977580700),(1893,454892702778335252),(1895,1013430876867526849),(1896,8744747577974843482260),(1898,8191327264454791561351),(1899,14429962418),(1900,14430134462),(1902,864795044384989340),(1903,8744770122914773704864),(1905,105557411659804),(1909,1139534413736353968),(1918,436895898468089885),(1919,1044962122311188615),(1920,436895898468458528),(1922,106114818867350),(1923,14429864102),(1924,468400752277233669),(1928,292763115857453076),(1929,118761685516423),(1930,118757994422408),(1931,14905541226988472623148),(1932,69825498677328),(1933,569517707998579937306322583700),(1934,589329282504707858800415850583),(1935,118761685516424),(1938,122602056810576),(1939,16980385985),(1940,292768064666312721),(1942,720662262109503621),(1945,3394583752918373408805),(1948,1139540463197847709),(1950,10773132750418941878293),(1952,15089914069593136472110),(1953,17614238568164229386743457245607403566),(1954,572013783833829438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9e2ee8a350781 0xc9c0eb86450f4d 0x2f417f85fd03fe 0x175c06385bf0d8a) (w 0x17f40ff832718a2 0x2f436285bf05fe 0x75c19342ff818e 0x17ec2fc81ff0786)) (q (w 0x31c05e86c50b7e 0x314458d40c785fe 0x16fc06380bd064e 0x100c77f42ff8d8a) (w 0xf7c3338012864f 0x156433a432b8782 0x2d9436b87010ae7 0x75c21583c50d66))) (q (q (w 0x924375832b0bba 0x17e40fd86590522 0x2f436282d50bfa 0x16fc063832705fe) (w 0x4c37588fc8657 0xf0c0eb85dd07be 0x2f436282d50522 0xff42df832705fe)) (q (w 0x276205ec0c70656 0xf7c2ef40c7895a 0x2f2148c6c503ae 0x152437c40bd8c32) (w 0x4cc5568a1685ff 0x424596432b8d8a 0x28842f38b468bef 0x8440c45f985aa)))) (q (q (q (w 0x6043e145fd902e 0x11f623e883e8ccf 0x20c441f80031065 0x223c010889e8ceb) (w 0x7fc2008d7e8dd7 0x14c429e83168803 0x1cb616d850a8e43 0x19140118d190dfd)) (q (w 0x17ec0f8834a91fb 0x7344f18d6d16f2 0x7c631085bf0d8a 0x28f2038c6b500e1) (w 0x14fc1d7496f8a7e 0x237608688dc875f 0xc8a4a9c6c712a5 0x64447d49c18afa))) (q (q (w 0x1c260d0870891f7 0x22ca28dc6e70a35 0x161c23544ad895a 0xbfe35f82fe88d7) (w 0x11f2195c3830655 0x184450241eb83d6 0x236008808c88fb 0x56a38dc6c50e35)) (q (w 0xeec5ca415b879e 0xc0e1dd83029167 0x27a1ddcd931e35 0xa1605880a9050a) (w 0x57a4ecc60b1189 0x215432940918122 0x16fc0ba81cd1cb2 0x194e3738cfc82eb))))) (q (q (q (q (w 0x17ea42ac42516d9 0xa0635389f50502 0x25f24f1c60b0fc9 0x16fc3628313039a) (w 0x27b626a8db692fb 0x203a4fac617104d 0x27d2502c617017a 0x2ec44f680030042)) (q (w 0x8ba4f6c0030042 0x7c42ec80330cfa 0x1b1418981cd12fa 0x27620bac1750b7e) (w 0x7c64f680030042 0x38d2189c23d166d 0x229a2ecc3c3078a 0x221a33ec8a51396))) (q (q (w 0x27b644b897d8042 0x852504c4831e01 0xc1a10ac015021e 0x7c44254a158266) (w 0x179a50bc8571092 0x13e430d4a29821a 0x2b44581461b8c66 0x36ba51ac6bd0c8a)) (q (w 0x189427a4a398b02 0x28f624b8cc289eb 0x290601080451111 0x29462a3819911c1) (w 0x296e010889909ee 0x16be246857f0b5d 0x296c44484ef14a1 0x230c27d88e094a3)))) (q (q (q (w 0x22245288899008a 0x29462a3819914b6 0xcc452dc1811705 0x2c6437a88c710a2) (w 0x2c7423286e31382 0x1c452887c70a8e 0x222452088c309f6 0x11924e0c8990042)) (q (w 0x27042d383230916 0x290446184fb100e 0x169e44c80211112 0x241c36b8a7d118d) (w 0x214403881550816 0x151c2d385b70336 0x222452088c309f6 0x245a038c8990042))) (q (q (w 0x1c42e7805b0c56 0x8452088891186 0x15fc5d340719132 0xd6c52d885082ab) (w 0x160446389790662 0x262c0388a510f8e 0x554232419b8a8e 0x1c42a3862f0336)) (q (w 0x922038c07109ee 0x66e35782db0f02 0xd6e4138045102d 0x9e613c827f0bdd) (w 0x9fe44881f11141 0x1b42205c4fd09ee 0x124412344659272 0x169e23585b489f7)))))) (q (q (q (q (q (w 0x5aa18ec31d03f9 0x5c4413416b8c0e 0x173e0cf8b5082e3 0x3002368cb730839) (w 0x6843f6885901ae 0x1adc5524781832a 0x2244450849d19f6 0x187c4cc48079526)) (q (w 0x140436a8a8b0d46 0x22ec3c08a54922f 0x33ec23286b7100e 0x2a4c4488171122e) (w 0x8dc48f49178a02 0x3fc54988911142 0x245e48b810d122e 0x2a2c35186a515c9))) (q (q (w 0x140436a81710406 0x22ec3c0880c8dab 0x33ec23286b7100e 0x2a4c44889170daa) (w 0x2b020b8c50102e2 0x39dc13f46d58936 0x102c08b8951146e 0x1e0608688a084ff)) (q (w 0x7c446a480783e2 0x1e9a48bc171101b 0x8e448fc0ef01c2 0x32c07587189383) (w 0x1fb429389c28e33 0x245c457849d0dba 0x21644068a891176 0x3ac58585f894a3)))) (q (q (q (w 0x231465685270fda 0x22bc5448a951176 0x24e4528838f122e 0x231252ac80d0106) (w 0x203446c8407046e 0x296e48b88af1c2e 0x245c45783eb1389 0x2c62384b887d7)) (q (w 0x4044c983b9097a 0x21ec46683770206 0x22bc5288a55093a 0xfae52d83eb122e) (w 0x2a244628cb91175 0x209c1f588d9080e 0x167a24eca55101a 0x5ac46249179d6a))) (q (q (w 0x236454484071176 0x5ae406849d07d6 0x22421f5cb9d01e9 0xfaa203c16b1c5a) (w 0x19a224ec16b188a 0xb6439389531442 0x24cc3d346698956 0x19a416a8b9d14e2)) (q (w 0x5ac448849d188a 0x24ce2058d94901b 0x235424e880d12e6 0x101e0b58891080e) (w 0x291a24eceb50b31 0x15940ce880d9d6a 0x282a4e2c933115e 0x2362523c0bd05aa))))) (q (q (q (q (w 0x6242cf85630ebe 0x23120c4c7cd1d6a 0x291c19585630636 0x282c4fa82e107e6) (w 0x1e43d38c4505b2 0x2714092818900e6 0x101c49988af02d6 0x147415b431b8fda)) (q (w 0xade20e85970792 0xc6c1f9ce2311a9 0x166218dc16b1122 0x136c24d89290a3a) (w 0x67445785651d6a 0x22440bc81a10232 0x24a618d80ff02d6 0xac415b847f1b49))) (q (q (w 0x123404c80ac856f 0x231204cc5311aba 0x22bc2b282b711da 0xf245c385d50132) (w 0x12ac13282b11256 0x2b343d3807f16a6 0x311416a8a0b05fa 0x348420389f5104e)) (q (w 0x22445868351155a 0x24a4097806702d6 0x1e1c3588acc8133 0x23644598c3284cb) (w 0xa2c57d856502fe 0xaf405880a708e2 0x7407f887b119a 0xbf41a280370312)))) (q (q (q (w 0x5ac62282d505f6 0xc6c08d89290fda 0x3d404c840b115e 0x5ac44883f30636) (w 0x4bc13280f48133 0x1cc3d341898252 0x14c46b242b180f2 0x101c69242b78952)) (q (w 0x132c45083dd1292 0x14f433183db0ff6 0xaf627e86c701e6 0x20546c68d0318a1) (w 0x1ac427e80f30996 0x2cd21edc8af1aca 0x17e416a810914e2 0x150407989a90d8e))) (q (q (w 0x26b21eec8af07b6 0x160c1ee81a10e7a 0xaf412384fd01e6 0x6221eec8af056e) (w 0x13f40c4c6c701e6 0xddc4a543f3915e 0x6840cf88590f9a 0x209c1ee88d907e6)) (q (w 0x2e0c42c43dd915e 0x23642ba88ea87e7 0x684189892d07e6 0x1fb42e787cd02f6) (w 0xcc420388a10afe 0x4a413f812e87e7 0x15fc6ea8d5b07e6 0x101c4508b1b094e))))))) (q (q (q (q (q (q (w 0x91c1ed854107ba 0x13f415b88d5057a 0x1b1c07988af02e2 0x254c0ab866884ff) (w 0x3a3a15bc6c7102a 0xcc638807f0a26 0x22843fd8b1b094e 0x1b1c0ce81930636)) (q (w 0x4ac0c4827f0b26 0x254409542bd81e6 0x245a18dc0f3146e 0xadc2f382b11952) (w 0xb5409582bd1442 0x9fc36380f30636 0x2aa15bc18902f2 0x216404f844d13ee))) (q (q (w 0x2640d283130a2a 0x2dd449a81570aaa 0x22846c68c510662 0x41408487f7143e) (w 0xfac07a810d05aa 0x9fc2c986c701e6 0x62415b811702f2 0xb546b388e282af)) (q (w 0x62646c827f10b2 0x3fc57a85651d15 0x1ce40c485e7084a 0x13cc450827f11d2) (w 0x3cc16a8a2102ae 0x22cc3aa42b78d8e 0xdcc14f8565003a 0xe6c1d080ff01ea)))) (q (q (q (w 0x209c188818b0bce 0x101c1b488590312 0xcc415b87ed0132 0x228416a88e31442) (w 0x1b1c13f815709e6 0x231204cc8cd01e6 0x27d40218b2d08ce 0x32c07089c10f4e)) (q (w 0x28a446685f91c16 0x2284086830b03c2 0xb5404c889102d6 0x3bc0708bb681eb) (w 0x16f42d0415785aa 0x166c2af8569182a 0x3d436288bb1762 0x614514824b10f6))) (q (q (w 0x22440b588a110b2 0x1f3207ac2d50132 0x2f24413819100d6 0x3ac1a58957100a) (w 0x28a428e85270fda 0x434184836d1682 0x22440b588a105aa 0x3d642c80f50132)) (q (w 0x180c5d8817513b1 0x6440b041758132 0x1fb428e8eb501d6 0x2244676859b0b3e) (w 0x92419483210132 0xb541848b41152e 0x22440b588a1021a 0x15ac42c81850132))))) (q (q (q (q (w 0x33b20c4c0f511b2 0x1a7c65f427f9952 0xaf63518bde856f 0x22444a888070255) (w 0x14640a043118132 0x39dc273832502a2 0x228418881070e4e 0xbdc04c889102d6)) (q (w 0x28b46144151857a 0x233c07a43119952 0x163c368431391b2 0x19c03e89511d6a) (w 0xc6e04c889102ea 0x32a40c4863b1851 0x26444883130dfa 0x26418888908627))) (q (q (w 0x39f4387431182f2 0x2ab41d283a90622 0xbdc18982b70312 0x22bc1898123056f) (w 0x228417b815109ee 0x54604c889102d6 0x64c75a8efd0fd9 0x22440c48179033a)) (q (w 0xc6c09243118132 0x5ac4508c1d0622 0x5440e580991122 0x4ac10b87468623) (w 0x1e9c18888af09ee 0x22840a881cb183a 0x54604c889102d6 0x6240ad81931495)))) (q (q (q (w 0xadc0d781cd1176 0x13dc457812502ea 0x54408580770256 0x264448816b1142) (w 0x5d6315863282a3 0x5ac450815111aa 0x22820a8c0991122 0x264448816b02ea)) (q (w 0x3ad40ce818882eb 0x5e40ba88d50b42 0x1fb404c88910a4e 0x28e20bac15101d6) (w 0x32c0b588a119ca 0x47c07780e10f4e 0x22bc04c889102a2 0x15e44dc42b782ea))) (q (q (w 0x12ec1e583d111ce 0xadc46c8377097e 0x224402180cb119a 0x3bc07087a70132) (w 0x22bc0d0885902a2 0x156468342b782ea 0xc461bb849b11ce 0x15645bf86270455)) (q (w 0x7340fb88c5067a 0xddc18889311176 0x5ac45080cb10f6 0x3843d3817912a2) (w 0x68442c811f01de 0x5d4457819f0f9a 0x1fb415b85230a56 0x264448815101d6)))))) (q (q (q (q (q (w 0xffc4c5824683ef 0x23645928581099e 0x22bc15b851d03ee 0x228460e811f02ea) (w 0x1e9c04c889102d6 0x5d60a880ef01c2 0x13dc457875f01e9 0x5d409684f911aa)) (q (w 0x3844a880ef183a 0x22440b588a102a2 0x12841dc41f78132 0x12fc19682b7893e) (w 0x149c0fb88d90e32 0x5d409684f7115e 0x30744a887a70086 0x3ac07780e10fda))) (q (q (w 0x228446681510196 0x54604c889102d6 0x5d625f82b70975 0xac475a8ca90b2d) (w 0xcb40ba80cb024a 0x10c00a88d9119a 0x22440b588a10216 0x13dc49141f78132)) (q (w 0x228408581f7115e 0x7de04c889102d6 0x13dc3f68527115d 0x2284092812d01d6) (w 0xade04c889102d6 0x7dc15b80571d39 0x22440b588a10216 0x186445d41f78132)))) (q (q (q (w 0xc4e01887a68623 0x1c1c34886db0cbd 0x120c27685590e0a 0x2f8c23e841d07d2) (w 0x1b1445788bb16e6 0xdb427b80670d46 0x237c094812506d6 0x23640fb891f021a)) (q (w 0x5ac450887b119a 0x5444fa80991122 0x4345ab80f483ef 0x264448816b1142) (w 0x2d2207ac1f7115e 0xc6e27b8107095e 0x264448816b0f01 0x160423c870c8643))) (q (q (w 0x13dc1908b490d52 0x5ac45081f701ea 0x22ea192c0991122 0xac403f847d0522) (w 0x5440938ed500ce 0xfa45a486ad0636 0xc941238edf164a 0x7dc2c08321099e)) (q (w 0x22440b588a109ee 0xada123c0f50132 0x32c48f84bb00b2 0x2d2424d8b25048e) (w 0x228427b81f70642 0x3d404c889102d6 0x3ad42938f2481eb 0x247c03987ed1d1e))))) (q (q (q (q (w 0x22bc094812d01d6 0x3d446a84f902e2 0x264448816b1142 0x22440b588a1021a) (w 0xc4c15e40f58132 0x7de2738e8f095e 0x15640b8880d115d 0x3d408b811d03ee)) (q (w 0x22440b588a109f2 0x186c69242478132 0x91c158807905b2 0x5ac4508117023a) (w 0x3d40a880991122 0x22ea08ec8d51206 0x22bc293862513fa 0x32c07587ed02e2))) (q (q (w 0x228431984f90256 0x43404c889102d6 0x5ac45088d5023a 0x1fb208ec0991122) (w 0x67c0c888af04fe 0x23644d982a50f9a 0x62408e424782f2 0x1a8c0ab85f88313)) (q (w 0x91c1908b49164a 0x21640c488af09ee 0x264448816b1142 0x6260a880f5104e) (w 0x7dc123c5591459 0x64c3f681790256 0x684457816b1142 0x26444880f50312)))) (q (q (q (w 0x139c2ac849c83ef 0x6740bc87190936 0x22840c987ed0a4e 0x6240d088af02d6) (w 0x7dc04c889101ea 0x22440b588a1021a 0x1ac451041f78132 0x156436284ed0e62)) (q (w 0x106c2cc8b7307d2 0x46475a806f1842 0x5ac45081f7023e 0x5444fa8179104e) (w 0x149c08e819d0f9a 0x26444881930fda 0x3d40c481a1115e 0x474654859a823b))) (q (q (w 0x64c45787ed0a4e 0x3d40bc81890342 0x35f204cc0991122 0xd6412f40f582f2) (w 0x24c422489b8823b 0x17120a8c3cf097e 0x343c2704189981e 0x97e376884083ef)) (q (w 0x150c420427f89aa 0x12b46ea89748523 0x25d42048a9c856f 0xf9c2ab8ba8857b) (w 0x1f5415b82bd0866 0x87a15bc6e9032a 0x1adc27a421f8582 0xb06351831c857b)))))))) (q (q (q (q (q (q (q (w 0xc4e21484330aa1 0x15b218ec49b0f0d 0x28fa190c7730f46 0x31bc4a64325810e) (w 0xd662bf8e14867b 0x2b5409d436987fa 0x20fc37683691712 0x20d442082030106)) (q (w 0x92c488833c8753 0x1bfc1e48cdf19a6 0xf345048be70296 0x80c2f1882d1076) (w 0x28140c285c31062 0x210c4188203000e 0x2104041883f0752 0x20c400388408297))) (q (q (w 0x34a219ec8430752 0x149c42080b70d7a 0x2de60985970a3a 0x121c3db81371081) (w 0x43472f84dd016e 0x20ac19e8a050cea 0xea410188310296 0x2de4218083107e)) (q (w 0x2dc0a5c7d504bd 0x66a05bc083107e 0x210c31080070822 0x31ac59787d51062) (w 0x20c41f86ed021a 0x1e42080b7101e 0x1fe403d809b0255 0x43468986350806)))) (q (q (q (w 0x2dc40781f51702 0x97c003883503d6 0x97a003c083107e 0x26e041883f021a) (w 0x31ac208819b175d 0x1c301809b165e 0x20c41f80b7101e 0x26e0fa8bb5000f)) (q (w 0x7d415d8621044d 0x2dc0e38bb8816f 0x138c38a40b78136 0xb6c1248a990ce6) (w 0x109448c86ab0d5e 0x26c0fa8007016e 0x28e30c80a28137 0x2de0038e331081))) (q (q (w 0x20c41f814b1061 0x1bdc2ce868a8297 0xcc433288410c9a 0x6141cf839b052e) (w 0xdb421283851056 0x20ca0cdc007016e 0x20fc0a581f11c62 0x66c41a80070106)) (q (w 0x20ac407894b0f6e 0x26c05b836d070a 0xa442d64007800e 0x13dc26785cb056e) (w 0x2fa04dc007021a 0xe3c54b810d09ee 0x884165409b8136 0x1a2c2eb85df1dba))))) (q (q (q (q (w 0xf2450388ff1606 0x2e2423c84b91386 0x6b42d681950a3a 0x126c35688410dd2) (w 0x139c2e586a90d46 0xe3c08684f7099e 0x16a409d409b8136 0x210c2bf85591082)) (q (w 0x8ca04dc09b0b02 0xddc4da8eab049e 0x2924004813a816f 0x2f6441680b71086) (w 0x166c28e88411412 0x20d40038839030a 0x327c58140b78136 0x29245e9813b06da))) (q (q (w 0x15ac42188410dc2 0x20d40c280b70ab2 0x1bb40b5409b8136 0x20c41f809b1066) (w 0x2de0748cc68137 0x52a05fc6a50df1 0x9dc2f7409b8136 0x4ee13c839f04e2)) (q (w 0x20e041827f107d 0x12e04d804b19c5 0x13b468386ab03ed 0x43476c89631c52) (w 0x4dc415414b870a 0x12c3db88410136 0x66e1c28d448097 0x2ba43fc80c31331)))) (q (q (q (w 0x26247898129025a 0x26c00384f7021a 0x20c419804b106a 0x12e1358b20800f) (w 0xdfa041c63b0fbd 0x3bac6e5809b8566 0x30e0d086c106aa 0xb141aa86c10135)) (q (w 0x225407a83b48137 0x26c1d687630186 0x24fc5d640f586aa 0x7ac28e80f483d7) (w 0x28b444140f586aa 0x5e474280f512e6 0xeb41da87df0ec6 0x30c04d8895134e))) (q (q (w 0x237446f40c386aa 0x93c23140f58fee 0x264c1bc8e9b0b3e 0xe7c5c18a0d1816) (w 0x2b620f5c377030a 0x115434541f78b06 0x160c335848b0e26 0x2c0c2998543190e)) (q (w 0x8863708cf90c8a 0x321a119caad000d 0x282127c5330a86 0xd5400340a18afa) (w 0x15f42c18c8684bf 0x9e60738c5c84d7 0x17e213fc5271121 0x1144be42918d46)))))) (q (q (q (q (q (w 0xcf62c38bec856f 0x1a1bfc10b0e69 0x45c13243a99352 0x363208bc6c70236) (w 0x5ac448411b85aa 0x26c1da42659142 0xf244e5409b86aa 0x1b1c6ad8a7886ab)) (q (w 0xf6e2c0885487a3 0x1a1eec6df1281 0x7c444943eb95fe 0x7c43ee43f39146) (w 0x135c00344078fbe 0x15c02a830c8817 0x112646e81288823 0x118e44c81f11111))) (q (q (w 0x38a20eec1dd02b9 0x1cbc0034467994e 0x218c1cb83dc88e3 0x11e63618c48872f) (w 0x226224ece9b0691 0x1b3c44a44ad9482 0x13762c684ec89af 0xdc2270c2b7112d)) (q (w 0x4a1b8c3cd167a 0x5c445744e387be 0x139e010889482e3 0x1f7a27ac4930b6d) (w 0x2bd228ac7dd0042 0xe1408e45198716 0x15564ef8006823b 0x167635a86b904c9)))) (q (q (q (w 0x39b22d4c1b702b5 0x167654a859d0c3e 0xf122dec2690cad 0x172e09380b700e6) (w 0x1ae425384f10991 0x139e27388848b9f 0x1a2eac49117f5 0x2f2c00343d187a2)) (q (w 0x14e625485388baf 0xf1230dc3cf102d 0x24d45ef461f8026 0x24a319c80b01f6) (w 0x24e05780a904ba 0x212a0ccc19909e9 0x187a12ec8490042 0x15d416044f5802e))) (q (q (w 0x155a0fec69f03fa 0x10a42d685b5032a 0x840b542c18866 0x6662a2819882d7) (w 0x25622abc57b062d 0xd4c0034575908e 0x16b62c2831686a7 0x209c02d8bd11031)) (q (w 0x33ac2fe461f8b86 0x2b5c41386b50c3e 0x18d66ae84c88c3f 0x14742938d270ded) (w 0x23ac23a89b68c77 0x218c2ba465f8b0e 0x11440c84a70cbe 0x15d630f88250dc2))))) (q (q (q (q (w 0x153c29d8a49062d 0x15940a588188cd3 0xb24557414b8ab2 0x52c1c28ce30f6a) (w 0x19ce16e89628297 0x20a233aca1f000d 0x160c390414b8296 0x244a2c1c5b50b6e)) (q (w 0x16c22dac4b30296 0x122c39083170afa 0x16d40d084450b06 0x160e414814b1036) (w 0x194c6f887db10f9 0x1c2456d8491062e 0x20642c084f70342 0x20942c1881703e2))) (q (q (w 0x20a40a5881b0c3e 0x160e31783168297 0x16d64b5814d0875 0x1ade40b80031031) (w 0xc8624085950641 0x16b20f5c56b03d5 0x16b652487f3199a 0x1ae640f859d1049)) (q (w 0x2b6c18b85431b75 0x1b46248899a8d9f 0x1b7e3368dd30e1d 0x1b843878afd1155) (w 0x1bb672980068dd3 0x1a2b0c56118ad 0x237c00340eb81d6 0x10cc2c289e88e2b)))) (q (q (q (w 0xb6616c80068e33 0x9cc68e867905d9 0x2b42139c39b0742 0x11444546798d3e) (w 0x5fc3ee4721919a 0x1cc630e897a8e5f 0x1a235c46b0e11 0x714003435d86ba)) (q (w 0xbe617c8006838b 0x1a17ec2fd000d 0xbec00341d183a2 0xd161a2800685f7) (w 0x1a1a8c351000d 0xbdc00340f381e6 0x3f617080fc85ef 0x1a070c0e1000d))) (q (q (w 0x3bc00340e781ce 0x3ee07d800681df 0x1a360c6c1000d 0x1b1400346c78d8e) (w 0x72e0e580068d8b 0xd9216ac2d5000d 0xd34003436585c2 0x7360e68006869b)) (q (w 0x1a0e9c1d3000d 0xb840ec41d783ae 0x77e17081de83b3 0x1a1b0c361000d) (w 0xd2c00347359422 0x1cf64df80068697 0x1a3afca6f000d 0x2c6c003476396ae))))))) (q (q (q (q (q (q (w 0x1e1e57980068f03 0x1a3dbca21000d 0x2d1c003452d8a5a 0x168e2d180068fab) (w 0x1a3edce75000d 0x2b3400347f99682 0xc061808006900b 0x1a403cc45000d)) (q (w 0x1bec003480b986a 0x203663b80068df7 0x1a407c915000d 0x1ce4003481592e2) (w 0x1d0e3a180068e73 0x1a415cbc9000d 0x356c00340e581ca 0x20c64ae8006905b))) (q (q (w 0x1a419cd65000d 0x2e7c00348359b9a 0x1fd63fa80069073 0x1a41dcdf7000d) (w 0x3634003483f98f2 0xd9e17083669083 0x1a393c727000d 0x379400347bb8f76)) (q (w 0x1fee3fd80069087 0x1a2c7c58f000d 0x3444003487b9cee 0x22ce1708e6290fb) (w 0x1a467ce7b000d 0xb8476e47f78fee 0x23a65a1800691bf 0x1a475c97f000d)))) (q (q (q (w 0xdac00348ed9d3a 0xb8e171800686d7 0x1a0c7c18f000d 0x255c00348ff94b2) (w 0x24464c380069207 0x1a38dc71b000d 0xd3c00348e391c6 0x22ae17088aa869f)) (q (w 0x1a369c2e10da5 0x313400341318262 0x23e04780069227 0x1a48ace27000d) (w 0xb840af49019202 0x245e1708cb082bf 0x1a11cc239000d 0x22dc003491992a6))) (q (q (w 0x22d645a8006916f 0x1a43fc87f000d 0xcac00340bd817a 0x17e62fc80068657) (w 0x2b52048c2e10121 0x264003491f85c2 0x248e5ce80068133 0x1a0abc157000d)) (q (w 0x46c00340f581ea 0x26e04d80068237 0x1a061c0c3000d 0xa4400348cb9196) (w 0x45e08b80068523 0x1a13cc279000d 0xb8437446338c66 0x1e398800685c3))))) (q (q (q (q (w 0x2222374c8dd0249 0x1c62398c88f0b3a 0x3c9c132492989ee 0x102e0d0840a925b) (w 0x24ce44a8f271141 0x1a9c3568c7f0bfd 0xff42c386310ce2 0x17ec54185e487fb)) (q (w 0x1cc401088988bcb 0x4c648181308bf7 0x18d22ffc5170281 0x18d627784a70d86) (w 0x19c6289844d1501 0x1c324a0c0ef05ed 0x3a32386c6e70b0a 0x1b366a68d1f0d9a))) (q (q (w 0x169a4a4c19f10f9 0x32c17e45a78b02 0x101e20387ea92a3 0x3d24a9c6c51029) (w 0x338c3e549578656 0x149c243846e92b3 0x25c630a815a92bb 0x11ba4b9ccf111a9)) (q (w 0x2352237c52702f2 0x235c4b186a5023a 0x121c0c987eb08de 0x684456819d0f96) (w 0x257438788d6823b 0x3c14186828d0d56 0x1fac08e813312be 0x6740c988ad0f96)))) (q (q (q (w 0x4344b981790342 0x356208ec16b113e 0xa362c08709089a 0x11be56d8bf90b6d) (w 0x1c2607480df0855 0x20523b1c8dd0ec5 0x22824aec0f30d86 0x2576425895d04be)) (q (w 0x164c499c9331095 0x25d667a88a092e7 0xcec3ef8f391141 0x25d444f497b8662) (w 0x227c67388a092eb 0x25fe0d789bc92fb 0x1a1a4c3c7f711b9 0x220a343ca3308aa))) (q (q (w 0x167444c8e231972 0x225c44f897d1032 0x25424c4c89f1512 0xb540ad89fd035e) (w 0x388c44189390a4e 0x167444c88190c1e 0x25d444a897d112e 0x183e44f89891512)) (q (w 0x1f7a4a8c98911d5 0x183e45089510c1e 0x1f024a8c1af05f9 0x25d614b82a5014e) (w 0x3d24bec0f30f75 0x112207ace0306da 0x3cc07a889509fa 0x75c08d444992ba)))))) (q (q (q (q (q (w 0xcc440a44498892 0x112607986c50892 0x22540cf890b0f81 0x2064224895d01ea) (w 0x3cc40a833112fa 0x23a458140f58d8a 0x228446e873503a6 0xcc4362895301de)) (q (w 0x11260f5889483a7 0x5f409280eb0fbd 0xdb438a48e982f2 0x24240e988e90736) (w 0x232c421458f8b1e 0x163e0e6858f0212 0x241410782d912a1 0x1f7a421c12500ce))) (q (q (w 0x6043e0490982fa 0x2404033821092a3 0x61c18687df03c2 0xe641d0889506da) (w 0x28f20e1c2a50386 0x54c0f0830d051e 0x210c48287270696 0x494707829105f6)) (q (w 0xe3c36280eb0322 0x18340e187c105aa 0x20644c380bd1132 0x1b2407a81d30b1e) (w 0x232c2fc41538c1e 0x1f041c786c500e6 0x2f444c860d0386 0x74c2c78819130e)))) (q (q (q (w 0x23a470f47278c1e 0x24a02ec05d061a 0x177a049c429091a 0x8341b681af1392) (w 0xa5c01c804b0732 0x78424b80af0152 0x1834049840500ca 0x25d2025c60f1132)) (q (w 0x149c1d0814f0102 0x17402588950316 0x1c9c09280cb1196 0x1f0444187f70d8a) (w 0x2f444c860d0386 0x74c2c78819130e 0x54c3ef860f01ea 0x5e44ad839a8097))) (q (q (w 0x261c16a804b00bb 0x255c425404b83a6 0x38cc450404b8096 0x218c4504065870a) (w 0x25541ee40819096 0xe1403280810127 0x14fc26b40659096 0x2a6212870e8103)) (q (w 0x2be25584a909e9 0x14b2030c0610895 0x1b8431e40f59b2e 0x54e0b5835a829f) (w 0x20420e1c7491051 0x34f47938179171a 0x1f4c0e188271072 0x74e6df88268387))))) (q (q (q (q (w 0x54c40c41c38386 0x12439241c38386 0xde62b5837886b7 0x20621eec54b1991) (w 0x7aa0e9c15303a6 0x20a4202c8131042 0x16b452488468897 0x101440d44a99052)) (q (w 0x54c40c84a90386 0x36746d744a9904e 0x129c2668b8b0216 0x13cc41785750d7e) (w 0x20640e184a91022 0x39220a9c82702a6 0x20440a581530a3a 0x206c0e987d30952))) (q (q (w 0x388c41241538386 0xccc657415382a6 0xcc439486ce8387 0x206c49f84f70c5e) (w 0x5ac4138819080a 0x155a0e9c153102e 0x3b3c2d88adb0922 0x25ac35b81a109ee)) (q (w 0x187c41281530bc6 0x1f4a202c1d31022 0x35ec31d84a99c92 0x205c40888270c8a) (w 0x101440d84f582a6 0x2441341d383a6 0x74e0e984059052 0x265448f82871225)))) (q (q (q (w 0x16fc30c83150f12 0x13dc41385830d7a 0x205c0f88819029a 0x207c2ce882502a6) (w 0x7ac27a41d383a6 0x204c41081d31036 0x13dc68341d3880a 0x1cc0858124850f)) (q (w 0x10163b682de862b 0x13d61e58483082d 0x13122a5c0d70439 0x131606b8a570d36) (w 0x155e2b88579084d 0x15d6603827113a9 0x20622c1c5fd104d 0x54c40b82bd02d6))) (q (q (w 0x5e427b85a6857b 0x206431b836d0736 0x163e0a9881703e2 0xe6c0c385d10f69) (w 0x205c0f8881909ee 0x163c414837702a6 0x163c4148729062e 0x74c2a18533062e)) (q (w 0x1f4c15e8825104e 0x1e3c35886748b1f 0x13dc6ea831b0cbe 0x11d427245a78afe) (w 0x2c0c322868b0d52 0x5e42d589b3052e 0x150c29983170afe 0x205c0f8881903a6))))))))) (q (q (q (q (q (q (q (q (w 0x74c29986cf02a6 0x205c0f8881909ee 0xcec2d3882902a6 0x3c9c408858f0662) (w 0x1af42a18533062e 0x20940f88819104e 0x54c40b87d3057a 0x151c41342bd83a6)) (q (w 0x5d215ec2bd03a6 0x208406580e50086 0x1d02072c153102e 0xac0e0849f0796) (w 0x70641d88268057 0x2c0c32286df0a59 0x1f4c0c585a108fe 0x206c0e9851d0382))) (q (q (w 0x204441386e1057a 0x8720e0c6fd0296 0x54c40b80d70676 0x11d637e814b1022) (w 0x70423a86690fa5 0x206441381d30a3a 0x7060a9881702d6 0x3c6223ac3ab02e9)) (q (w 0xaf440d858f8a3a 0x169e0e981c11052 0x7ac40882b30d15 0x208432c85a708fe) (w 0x206c41386451026 0x169e0e08829057a 0x1a443498ad30bd1 0x54c40b856b0e02)))) (q (q (q (w 0x20942da85a70b1e 0x207c15e881b0a3a 0x14ec2a78317029a 0x5ac40c882703a6) (w 0x7044148153102e 0xcb4015458f8c3e 0x87412989dd097e 0x163c3e980d70e3e)) (q (w 0x14742e188131042 0x205c15e881b03a6 0xae0e0882902a6 0x206c0e9851d0951) (w 0x94e0e08829057a 0x112c40881930601 0x206c196802b01ca 0x14740e08829057a))) (q (q (w 0xae41381d304a6 0x2f4a072c75d0809 0x14ec2c286f7192a 0x6ac4bc83170383) (w 0x1c5a0e9c8271492 0x13d439f841d0092 0x128460781bf17ee 0x270c12b8027804e)) (q (w 0x2f8c4e7832d02b6 0x1d1479e85cc8093 0x6fe2928c47181e 0x1b5c3488d050df1) (w 0x95e12b894684a7 0x1d4c0df87951455 0x1474292825301b6 0x1b0412b833117c6))))) (q (q (q (q (w 0x6fc02484be837f 0x6fe799815a8093 0x1724607869101b5 0x36c0c442bd8b9a) (w 0xba425e86930d2e 0x1240df8525057a 0xb7a024cbe304ae 0x17143b686910642)) (q (w 0x1494607875d0aee 0x190c1d587968313 0x1a4420b85c507de 0x14940c480db0902) (w 0xcb45188c0e857b 0x21bc0dd82bd139e 0x13544098821179e 0x205c015881d17c6))) (q (q (w 0x9c4e141bb82a6 0x2f8c4e7832d097e 0x62412980da804f 0x1b045f180270a3a) (w 0x36c19080e48313 0x3054348852501b7 0x3965f185770b8a 0x36a0c4c2550311)) (q (w 0x26f40ad8c370d22 0xd8407281890b92 0x10ec5f180490376 0x186c26a88131042) (w 0x54c40b802b103a 0x1260e98829104e 0x1244128207104d 0x36e31786ce8093)))) (q (q (q (w 0x626413819509ee 0x207421d86070d71 0x127c60741bb8056 0x303a129c4bd03a7) (w 0x74c25c869d0a12 0x74e12a825305ce 0x160c02481891035 0x5ac40b404982a6)) (q (w 0x160437d418982a6 0x52c40883bd104e 0x206402487d31052 0xac40e861b0312) (w 0x2732129c153102e 0x244c137814904a2 0xcd42eb851d0a56 0xddc5c18a770662))) (q (q (w 0xef427b80db02f2 0x94c413845f1022 0xac40e861b0376 0x1243e98153102e) (w 0x118206dc1891032 0x2074409861b0376 0x54c40b85270056 0x206c02487d30316)) (q (w 0x35c013414981b6 0x3940ad89fd04aa 0x20440a5861b0376 0x36c40d85270292) (w 0x54c40b88131042 0x1243e9802b103a 0x185c51240278312 0x1262a189768057)))))) (q (q (q (q (q (w 0x2a0206dc38f00c9 0x72c17b40e58af6 0x175c43487868293 0x13c23e414b879e) (w 0x2a3c1484047808e 0x3cc41989350996 0x1f402d41538236 0x56e4c8830680b7)) (q (w 0x15da0c4c18f004d 0x7c1ad418f8c0e 0x1fb200fc41d082e 0x8445141bb84fe) (w 0x138c32342539126 0x843e042558026 0x10cc2a940218f7e 0x339c013427f8852))) (q (q (w 0xb9e364860e85bf 0xc0625686bb004d 0x321a18bc07d0dd1 0x2844838ccd149e) (w 0x28635f853f0966 0x228c67c86d714f5 0xc86793884b0442 0xc84196c5471211)) (q (w 0xc862ac8f271096 0x212a19ac2971365 0x8844518f271706 0xc842d9435b8662) (w 0x2542190c35b0922 0xc846438169043e 0x212c67c86e30dca 0xcb41ad86451e4e)))) (q (q (q (w 0x1dd4793884b06b6 0x8844518f271096 0xcd45e2868a82d3 0x1f7c245817d06ee) (w 0x2c0c2a3824f0dae 0x19144518169127e 0x5a6793884b0442 0x225c52b869b1261)) (q (w 0x5a469e888301ae 0x228c5c687de8443 0x2840a98179032a 0xe3c04084fd1a7a) (w 0x52a040c60f0b26 0x1f7c5c68b830662 0x183c3088179032a 0x52c198840e8143))) (q (q (w 0x225c04088830c22 0x1f7c0be860f02d2 0x1ec46e432191d6 0x3acc0f6815b0616) (w 0x26844378443035e 0x151c44b897b0dee 0x21ac18085cc82b7 0x1f7c0ad8641031e)) (q (w 0x228c05083210442 0x20444183cf0c22 0x2863078169112e 0x25e4326826b10a9) (w 0xef43ef81ab02b6 0x220c1e7860f0c22 0x2840b488970102 0xb5459f89128103))))) (q (q (q (q (w 0x2841f3824f0102 0x28603288a28103 0x2c9a061c0c31141 0x3cc3638ca1021a) (w 0x30c3c084a709e6 0xd142ff883482b7 0x1b1c41683c106a6 0x88607987810ff6)) (q (w 0x42c09580591a75 0x56a127c4f301e6 0x1e04127822107c2 0x434095415b8186) (w 0x8bc013422181de 0xc8612f80988603 0x1732110c22107d6 0x30341e785d7126e))) (q (q (w 0x1aac0d781d7114a 0x97c17d82f70292 0x22b404c80ef0d82 0x30c442822109f2) (w 0x13dc738414982b6 0x30c07781490342 0x1b0412f82fa8293 0x38416c81d78132)) (q (w 0x5260a4840b0f5e 0x24fc5818ea91b8d 0x8840a588a48443 0x52e30586fd07fe) (w 0x2f5c5098b771061 0x52c453422189d6 0x1bf444282210806 0x42c04c88ad04be)))) (q (q (q (w 0x52e1c7898d0dda 0x3c0a587631161 0x52e0ad80c30292 0x229c01380071149) (w 0x1e30586170c22 0x52e0a5811f13ad 0x262196c10b0e29 0xb1401343358d82)) (q (w 0xd4e1e7897e868b 0x1cd20e6c1cd004d 0x6bc5504335866a 0x229409280cb066a) (w 0x1c476832b00ae 0x221437688ad0216 0x56c0a4814b065a 0x3c4a003c3210186))) (q (q (w 0x52400381a109ee 0xb6417e40078186 0x32ec2d0414981c2 0x8820a5c179033a) (w 0x20540ab810d023e 0xf420adc6c104be 0x88607984f3049e 0x97c110859302b5)) (q (w 0x30c04d81930136 0x2643a18099000e 0x30e43e87ca800f 0x1da20adc10d0ff1) (w 0x1aac17d4221833a 0x1594442424f8d3e 0xc86363836a84bf 0x1f0a0ebc2d503ad))))))) (q (q (q (q (q (q (w 0x5ee50c87e102f6 0xcae0eb88b70fe9 0x26c0ce8ce30f7d 0xcac44985630132) (w 0x102c0eb80f3110a 0x1e003816b000e 0x9a04dc63f11ad 0xb542fb407780ee)) (q (w 0xcae315802683af 0xcb66758def1ce5 0x2be219ac4f90b3a 0xd6e27c859d020e) (w 0x5ac30784f90659 0x388c14a86c90b3a 0x17640858466865b 0xf46324868a86c3))) (q (q (w 0x4cc1c183a7133e 0x13241f2812d061a 0x364c5098ea90932 0xd846d78ca71a76) (w 0x42c09681a10442 0x34ea110cacb0bb2 0xdfc11086a5176e 0x42e56585d90216)) (q (w 0x5a110c22b004d 0x1a2a115c5490a6e 0x1aac76b4361889a 0xdfe1c286650e1e) (w 0x11b434585bd0759 0x310c26b87670852 0x28c1bf8665070a 0x310c2c4859d115a)))) (q (q (q (w 0x19941c2870f0dce 0x6fc43943a786fe 0x2fa41e782f1096a 0xfae0138613037f) (w 0x9b21ffc10d0fb5 0x13dc235426d857e 0x144c22b8c86880b 0x144c2a48c868817)) (q (w 0xc1c0f6834a881f 0x3140ee441785aa 0x31611f835d010e 0x343ef810d160d) (w 0x180c0be87dd0fc2 0x71411788411222 0x5e416a823d0572 0x1cf4203400d80fa))) (q (q (w 0x3942047c08f0396 0x1ebc21882c70516 0x233c04741dd80fa 0x4140be81dd01de) (w 0x10941ff87db060e 0x8e40c282d5001a 0xc1420b8406801b 0x49439e83bf021a)) (q (w 0x72c467807b1282 0x23e0bc82d501de 0x240c49c86c7080d 0x5ea0eec7150bf2) (w 0x4a448181dd09ee 0x1e14082871501c2 0x8e40bc838f011e 0x21e2006c00d02fa))))) (q (q (q (q (w 0x200c1ce408f8186 0x414084801b151e 0x21f408b87be8187 0x45e497812f0186) (w 0x7c43e0887d0f55 0x434232808f022e 0x2b72047c1050212 0x109432b83071b02)) (q (w 0x1eac062862d011a 0x42416a87c10096 0x101c4758115020a 0x604047850109fa) (w 0x4340be8179001a 0x221c2128d3e811b 0x7c406187f703a2 0x13f420382d508c6))) (q (q (w 0x230a08bc10d0a02 0x23408b888f046e 0x60404784fd0a02 0x23607f817902fa) (w 0x2b7c1838a6515b9 0x2140628079084a 0x1f843e187af01d6 0xb540848105011a)) (q (w 0x614006817d0302 0x1404203408d82f2 0x3ac07987e11c7e 0x15c03189e1024a) (w 0x2343fc88ed0402 0x5e40c2800d02fa 0x33a411f80a8801b 0xd2c5ba815d049e)))) (q (q (q (w 0xb5407585191222 0x5e43328653017a 0x20fc4914063801a 0xb4c31086a1176e) (w 0x18c0fa82d5177a 0x23a031c105001a 0x5f40c0840709fa 0x18c006859d02f2)) (q (w 0xe240bb4063821a 0x2dd46bb815d18b2 0x2444127882b0626 0x1464098834b0e72) (w 0xb5408288eb01d6 0x43400680bd02f2 0x614217408d80c6 0x18e0468063011f))) (q (q (w 0x113451d81850ccd 0xc4c28b828b0aa2 0x244447f850b11ca 0x23c47580eb0e72) (w 0x1fe4171817905aa 0x1f6c11f871511da 0x2b3a046c00d00c6 0x239429a81431946)) (q (w 0x3ac48888ff0bf2 0x1f6c11f87f905c6 0x13dc0be8406811f 0x17e409486c7018b) (w 0x18c046808f0b3a 0x45e1c78179001a 0x3bc070817d0035 0x23404781170263)))))) (q (q (q (q (q (w 0xb5400680630bee 0x312006c179071e 0x1ec2031c4fd0a02 0x5f40c0801b00f2) (w 0x4a4690812f020a 0x2784185408d82f2 0x18c04681310212 0x23ca031c17905aa)) (q (w 0x1b144888a97042e 0x1f543fc87150616 0x30a046c0eb05aa 0x262047c8dd03e2) (w 0x5c2031c06311d6 0x6143f088ad11d6 0x1eba061c06302fa 0x135c04c40c5830a))) (q (q (w 0x18c061810d030a 0x3ac04681248187 0x30c0be81850fc2 0x340bc838f00c6) (w 0x249c64b840a801b 0x1b0421289070df6 0x1be2046c80d00c7 0x189c48e40c38cf2)) (q (w 0x1e341db81ea822f 0x5761f587908263 0x1e4c0bbc4f30bb1 0x57629787ab02ba) (w 0x63a0bdc7bb004d 0x299c540415182a2 0x10c40bb87ab008a 0x5de3d3842b086e)))) (q (q (q (w 0x184401381170f21 0x7461e083c70c2e 0x1e842c58dc307a1 0xedc3c681eb0ad6) (w 0xf041e385df04b2 0x8f43d386450d7a 0x1eb411e87a90cee 0x177c011891703b2)) (q (w 0xf1c08b86bd0c8a 0x45e21887a70782 0x57608b815d0f4d 0xb144d38e4f0035) (w 0x5dc3c981310f42 0x6a098c15d0f4e 0x188c0bc84e5048e 0x1e4c1e283c306fa))) (q (q (w 0x1e9c21b81770b22 0xc5a0eec4310856 0x7c24387bd0322 0x2e9425e80cb01a2) (w 0x282421387730f32 0x2f8c00d80c519ae 0x1ea40ee87a1077a 0x1e441e7815d0262)) (q (w 0x5ac1db878d022e 0x1e9c0e881770f26 0x13dc2ec40c58b26 0x164406287af022f) (w 0x10ac3d3843702ee 0x13e42ec40c58862 0x5dc2c880c51502 0x10c421587a7086e))))) (q (q (q (q (w 0x4c628e880e818b 0x9aa0aec16b0e41 0x11b433841d18b02 0x85e25685fa83bb) (w 0x1a117c0071dc5 0x64405b423795de 0x8e60c88d38816f 0x18ca11ec0070521)) (q (w 0x1ad44a742478d8e 0x96627b828c849f 0x2852135c6bd11f9 0x12bc10a428d85aa) (w 0xa4613b8574842b 0x8220a9c00702a5 0x6442e542098c0a 0xa6e16e829a858b))) (q (q (w 0x9a07ac6ef01e9 0xaec01342b98572 0x71e0e380268577 0x9a0e2c1c5004d) (w 0xb0c01342ab8556 0xb4e31380268587 0x9a171c61d004d 0xb1c01343138c42)) (q (w 0xabe1578026858f 0x9a156c2ad004d 0x1ec013407d80fa 0x1d603a802680f7) (w 0x9a0e5c1cb004d 0x7d401341ed83da 0x7260e4802683eb 0x9a0e7c1cf004d)))) (q (q (q (w 0x7cc01342198432 0x89e113802683e7 0x9a112c225004d 0x8a4013422d845a) (w 0x8061018200804f 0x7620edc20303b5 0x80c16541d98406 0x1fe101807e8453)) (q (w 0x10c421b81170b21 0x45e3d381770856 0xf1c086887f09b9 0x16441e283c3018a) (w 0x10ac0bb8431086e 0x6a08bc1170f4e 0x1644475857319da 0x1e842158431086e))) (q (q (w 0x5dc3c980c5000e 0xd14116401b8f4e 0x5de0f987a0818b 0xc1a049c3850125) (w 0xb54471420396ce 0xc5e36185de8597 0xc41a5c747022d 0xd2e03d834a86bb)) (q (w 0x45a0a8c3ed02a1 0x1ecc391437d83e6 0xaec1578248876f 0x7b4141830c855f) (w 0xcc44c788d48507 0x25c4439886b0a3a 0xefe30a81b7079e 0x2bea072c57f01c9)))))))) (q (q (q (q (q (q (q (w 0x14c05643c183ea 0xdc0ec40538162 0xf1e07181288787 0x45a1f5c07b18bd) (w 0x101e78a812d0212 0x45a1e3c105078d 0x23a205c4070822 0x3b4122812f0066)) (q (w 0x23e27e81a11006 0x7fc1248139022d 0x1abc570412f83f6 0x3fc186830b06da) (w 0x45a0fdc1f5199e 0x1fc2122c40700ee 0x1d2c181800100da 0xc0e06f81168003))) (q (q (w 0x105e7388ae91e26 0x345a20ec10d0326 0x4341868ed9194e 0x10ae03b810a8853) (w 0x10be0f981110619 0x129c69d8d930171 0x10c603e812c8173 0x4b40948e190605)) (q (w 0x41408b4303821a 0x4e406441098212 0x4e66668ec08193 0x7843558b3b0ffd) (w 0x10ce1c28e2912c6 0x45a05cc10d0171 0x10de35884ab1a06 0x2caa21dc1cb0235)))) (q (q (q (w 0x3864085444b80f6 0x132a085c4a7001e 0x129c215445793de 0xb6c157442b801e) (w 0x1e0222fcf07045a 0x39e420343e187c2 0x11862398bda880f 0x119607781cb05ed)) (q (w 0x3cc08d84371255 0x1d4221bc75f1272 0x7d41a54467894e 0xc24144820088d7) (w 0xa2616e810f0e8e 0x11b64578a6709cd 0x8b2239c36d12cd 0x1286186830b0e5a))) (q (q (w 0xb6c18681ed0491 0x11b2254c5e7084a 0xc4c116446d89aa 0x2cec59844b583ea) (w 0x258c71486ab03c2 0x13760828672897b 0x2c2446d81730e55 0x22b426b88ae82e7)) (q (w 0x882236c4d508da 0x161409c44a18942 0x248209cc3af129e 0x10241d142198432) (w 0x1dec13f8ec916ee 0x116418581f303ea 0x131c326826d1286 0x4341a283ad0266))))) (q (q (q (q (w 0x9fe1a289a684db 0x22944428d5d062d 0x1c1768433046e 0x258c16683851392) (w 0x161c1d9826104d2 0x108c3a682490b0a 0x258c35582db070e 0xe9c453810d070a)) (q (w 0xc5e1d380930662 0xd4411981ed0519 0xd462c28854851b 0x1bc4296844d0dbd) (w 0x1b04370864b1722 0xe9e40683fe8747 0x30021d7c8af09ae 0x19f43d287ff0052))) (q (q (w 0x229c4548865114a 0x14dc44240298676 0x92c0148009098a 0x2c5c32c885516c2) (w 0x135c2c2870d17a6 0x131445240298dc2 0x221406b8b9b036e 0x29240148ec1199a)) (q (w 0x37643f043ff89ae 0xebc0148ec107fe 0x22bc26b8a49109a 0x1c345b08bd28053) (w 0x29246ec8ec10b0a 0xebe45784d70fc2 0x4e652486bf0271 0x22941d783cf0779)))) (q (q (q (w 0x22bc26b8139110a 0x19b422143af909a 0x131416986870fc2 0x21341d786450f5a) (w 0x135c09c88850052 0x19b43864139915e 0x29241d1852d17f6 0x152c42443af90c6)) (q (w 0xcc428e853707ff 0x29240048a610fae 0x108e3d683af10c6 0x108c5fd8ccd07fd) (w 0x29843eb83310a3a 0xebc4318a490012 0x41c60c43af8f5a 0x108e2f183ff8812))) (q (q (w 0x21243eb80d713fd 0x2fec66683a30867 0x298428e83af0846 0x192c50d44c59492) (w 0x1994189870d17f6 0x45c52484c510a2 0x192c34386f6898b 0x1994189870d17f6)) (q (w 0x149c21944d79492 0x357a219c8490fae 0xe043eb44e581ae 0x21244f5810709ca) (w 0x45c666864b0746 0x41c1ff8bfa820f 0x45c52484c509ae 0x149c38f4107875e)))))) (q (q (q (q (q (w 0x21421ffc1b701ae 0x1b842c28b170846 0x37643eb44239492 0x33341d1884907fe) (w 0x213c083842317f6 0x41e08b83af1492 0x63c4de877d1a8d 0x102460c44238b76)) (q (w 0x135e52484c5821a 0x4c6ec8ccd0865 0x1792219ca4909ae 0xffc1898a45055e) (w 0x19941c48dd90fae 0x333442483a31c66 0x19943868a49109e 0x1d9c1b086f689af))) (q (q (w 0x5c32584d710c6 0xd8652486650e1a 0x6f4613856913b5 0x13960bf85bb0e3e) (w 0xe02115c22b11f1 0x21241ff87d714c2 0x4444d786410456 0x5dc783422b836e)) (q (w 0x8ac4d0800f002a 0x2924427836110a2 0x192c1a880168457 0x8ae524822b0c9a) (w 0x29843eb80d709c9 0x214c021822b0a3a 0x213c1b08851065e 0x10ba115ca49075e)))) (q (q (q (w 0xcbe2598265070a 0xd4645d83ff0131 0x35c10e83310125 0xcbc1a88421000e) (w 0xcbe3f684b30376 0x1a9c37384010b11 0x19941c2870f1886 0x7fc1c28b1086a3)) (q (w 0xd4633283510806 0x159430680250be1 0x13cc085436180ca 0x2244007801506c2) (w 0x1dea1a8c351118a 0x8021b0c89106fe 0x1aac1c3870f0cca 0xe145a5810d12c6))) (q (q (w 0x19b40f682028703 0xe1415083ac8407 0xd1447787ed01ae 0x30ac135893e8543) (w 0x1dc23543878c8a 0x10061a283ad896a 0x100e54f84611d8d 0x1ec091834b022e)) (q (w 0x864136412380ee 0x9fc0f6850f12be 0xe946a74219821a 0x89435586a50266) (w 0x48c10c830b1696 0x8661a28cf1021a 0x18641c3426d8802 0x114c51a42b38566))))) (q (q (q (q (w 0x1c7c19881af1d92 0x22f432286bd043a 0x12cc1ff852701ae 0x5c00c8116870f) (w 0x150c29980138026 0x108c2918c908033 0x2bf4114868a87ff 0xfc0ec42298cee)) (q (w 0x237c11444018d96 0x373c5d484fa8453 0x1a3a210c4f71252 0x114e16986490576) (w 0x24a46e78ba90ba9 0x114c42a446189ee 0x1fb443a854a89cb 0xb0624582c089cf))) (q (q (w 0xa02216c4fd0859 0xa063328c2d13e2 0x19540ea83df0cf1 0x1014494801283ab) (w 0xf446fe425984b2 0xf46245866b0d1a 0xf7e298857d0b65 0x1016248864f0d15)) (q (w 0x3a1a275c4fd1bd9 0x75408b811100c2 0xf6c327868f1bfa 0x2a9c10a86a90d56) (w 0x35cc00984910b02 0x4a030c51b070a 0x11142d8848b0a62 0x75627e81a109d6)))) (q (q (q (w 0x6841e383eb0489 0x1044112421589fa 0x1dc03d811687d7 0x24f414580a68917) (w 0xae4180822d04c6 0xb7424540a780fa 0x14b40e28734845b 0x1b0408687f90fb6)) (q (w 0x41407085f884c7 0xb5440282448573 0x23b4077837c848b 0x8921bec2b90bf2) (w 0x23b203ac1f300ea 0x2122088c1f30222 0x11b444a44eb8cf6 0x34425b801e89f7))) (q (q (w 0x15645f589a0803f 0x2f32280cbd30612 0x1474783859b17b6 0x1bcc37b89430d46) (w 0x14041b6839b0662 0x1b8408684a90c9a 0x33640e945019492 0x16ec0c783cf1a96)) (q (w 0x28240d587ad112e 0x1428088990a2a 0x22ea0e9c2230006 0xf241698be30846) (w 0x22c0e380410602 0xb74245811701d2 0xaec0028309085e 0x29a020c10d0952))))))) (q (q (q (q (w 0x1f3445d819105a6 0x335c4a6829d1846 0xe6c1cf833317b2 0x23143f6804106da) (w 0x92c5048223000a 0x74c132810d0952 0x18a020c0030166 0x26440682630b46)) (q (w 0x1060c280030082 0x16842ac847f09c9 0x14740d589e319da 0x18e18c80090f5a) (w 0xae408a81130489 0x22e362817b06fa 0x1040c2806313b1 0x18e16982a68083))) (q (q (w 0x1402053c3a30025 0x44e0208891030a 0x824400879f03d1 0x158409d82b716aa) (w 0x182c1f886fd00c6 0x4b403e87be80c7 0x3fc0318179031a 0x1b8444183f10d0a)) (q (w 0x34fc15b40638c16 0x203404582d5084a 0x140c03188908117 0x10444486c90226) (w 0xfa40868c188083 0x108c21e84f517f6 0xebc4f5884f17c6 0x182c27588451492)))) (w 0x2164020884910a2 0x418082 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,119989724978938122053525545),(1,66527433515093),(2,67),(3,1581108),(4,140204712960220),(5,15089819494550180372486),(6,4362502177),(9,14631420108),(11,119860593524871),(12,139103322218702),(13,657599221734563937),(15,1012666387638228292889223798805),(16,1139528367697166352),(17,1099008066954502340),(18,138548599734404),(19,8560081975006121230376),(20,9408848389469639540777),(21,544961945942671367),(28,14228693133),(32,631418941535267995080217862184),(34,139102516093015),(35,544991085953605639),(36,139103322087612),(37,125908443381812),(38,8117540287059636322436),(41,7674638256168252833927),(45,9335079439119793856599),(46,801729254424846396),(48,631424381922875749240390680617),(50,140202094542912),(53,436884902143926289),(56,1139537164662710374),(58,792723704102576168),(59,9195020328),(61,9195003944),(62,9731907624),(63,648593671881523241),(64,1139534415144861761),(65,7895909078422180773973),(69,631425891677729281983920898088),(70,9408979005957957402676),(71,8301994206003337306140),(72,41875144485144063628145144922815725621),(73,140203169161404),(74,57180846399558),(75,5030510527697029477226265910714449),(76,2064436),(77,9372063008604333727829),(78,2150098844208105591415719610859524),(80,117656200593472),(81,140203236565185),(82,292758717542432797),(83,1148557007831810100),(84,140204511707308),(87,117112150016204),(89,876630),(90,69826371108911),(91,972863841242325125),(92,1035946675981164734),(93,53331481591837),(94,15504023604),(95,9335178530961013309619),(96,139649050722388),(97,626471413061293559543624073380),(98,1044941227563221032),(99,9335151503865624060082),(100,7748474770410060284051),(103,125355063803968),(106,702640713217327132),(109,140202095419478),(110,3099179116718851145732),(112,10000425012),(114,9150598493086072537208),(115,117107988783156),(117,10537312308),(119,10000310324),(121,14295408692),(122,76473118375285377283366964),(123,66498779238544706290983045),(124,571992890830880815),(125,117107988668468),(126,7822122130718134927413),(131,631425892526599281993554075712),(132,1237124),(133,972895731307782279),(136,118206560108584),(139,9798992004),(141,14295531572),(142,136352394838101),(145,1035946122600849448),(151,8523170473009478852740),(152,1148557005817618484),(153,12953575596),(154,139104932864213),(155,16980123793),(156,9408848389469639540789),(158,66498963579883003948712076),(159,76472232805451454317994120),(163,2150158270771006118245676999884844),(164,134151425646644),(165,7822288770498128740436),(166,127008962699471),(167,1148557009576755391),(168,262474421894980842871523950596),(169,1013430876934676532),(170,1013430876934693071),(171,13355884596),(173,14429839412),(174,8121049175),(175,5111711971772292256281481385705525),(180,1139536614907363414),(181,712789),(184,16913473632),(185,463918595878428732),(186,3911124121526621863942),(187,7084301905715446415400),(196,125906698272808),(199,59380540940373),(203,7121298999746992775313),(204,1013428677172764817),(205,140203706032294),(211,134704470204557),(212,69219305180665321144688788),(213,140204712632477),(214,123709958062225),(217,1328598175166021636),(220,4464607518428148318249),(221,1135023664799686749),(223,76469022671121025300078633),(224,9408979008708549247133),(225,35738087759892),(226,95118829191208),(228,125905692565544),(229,90718635196456),(230,125905154768936),(231,125905155432488),(232,1148541615004549206),(234,123709958037697),(235,15503253556),(236,774709854475821097),(237,1026915284114505769),(238,1117015317967151224),(239,1026915284114505781),(245,572015433302425665),(246,11745419304),(247,69521536635570073923379337),(248,8120885333),(249,11208286248),(250,15503515688),(251,1148541614534811808),(253,1040401339219894312),(254,9408942985959314227415),(256,1035923583015108649),(257,140200484659240),(259,16980582615),(261,2213848006566183337993),(266,123709353893928),(267,1139537163924963430),(268,76776124633981323654471720),(269,9335083946571133788180),(270,414377898989232148),(271,12483698833),(272,1044926384022028328),(273,436895897461628957),(274,792724804889280552),(275,1044931881714614312),(276,2832539045185604473609242397418217172900421673),(277,42374274347646167634647017896530149429),(278,12013609000),(279,4295393308),(281,106115557081140),(283,869283245211688981),(284,86321730297989),(285,1769972931565568044),(286,116008544272436),(288,990910679572619397),(291,990910679572586548),(292,12483674284),(295,1148557009912316124),(296,490934144717955118),(297,1144053407936053374),(298,8560320694376492990597),(299,468429891147636781),(300,1148544363917926593),(302,1139528367697559616),(303,1008922871139590228),(305,1148557007629221928),(306,16913187028),(309,1139537714687484116),(310,9372085523309909254184),(313,17614096554156082120668584334258864148),(314,9371648620262064889941),(316,1135024214086041652),(317,139650929770524),(319,139101174210600),(320,1148555909259911376),(321,97318524338216),(322,62871743399174749788635270),(323,123709958054098),(324,1035946121661300777),(325,13825794191),(326,106115556081704),(328,572014334193311791),(329,16040190086),(330,16711843924),(333,5152252032179510928849073786224787),(334,4362461201),(336,77078319028691070823604264),(340,91883048187080092137390096),(341,106114751782952),(342,97318524297256),(343,12483698728),(344,138548264181897),(345,1139537714687410369),(347,1139536058171293783),(348,134153304694836),(349,11879686184),(350,95042366073928189103713900314103563015255112989114389),(352,9298172445126060310735),(353,106114751537192),(354,65289779492336695667474577),(355,11879456808),(357,14295728180),(361,15638241320),(362,1466420),(363,118210252128422),(364,12013690932),(367,16980582440),(368,631425893375221598867894272053),(369,128108608659496),(370,3837314625581896466439),(371,16711860310),(376,454910295165706260),(378,69825901289537),(379,103365100077108),(380,1098981675118133300),(381,1098981675118002228),(382,1098976176620339252),(383,9335178530960543686844),(384,1044931881580167208),(385,972895727750717572),(392,138554103357540),(393,15638257704),(394,968361890748178567),(395,9408848402118855303264),(397,140202833797267),(398,9002984002596956577875),(400,1144031413408006196),(401,1139534415682822360),(402,7674624745370176069774),(403,1044962122311327879),(405,16712015912),(406,249),(407,77078319028726258551496789),(410,2040023),(414,9408956492909435781240),(415,238715522013962260),(418,12953460776),(419,106115557081245),(420,262471399174598936929398964252),(421,968365188544774184),(422,139100906020916),(423,140204712976436),(424,42374254087519786921568342554689667113),(425,743151120033816661),(426,887265758219247657),(428,123709488226502),(429,16711868563),(430,968365190423847046),(431,9335016377178527694912),(432,9408974502908421783636),(434,7084401006900166230069),(435,1135012671898640437),(436,127008694264015),(437,1144048455838236724),(440,122106193731489567057715232),(444,8523620411),(445,1026926276277772352),(447,140203236450497),(448,1148536115432570921),(451,42208120870445093193144868982560727069),(459,1148557008637010110),(462,116558367064148),(465,140204712763444),(467,140204712845364),(468,9408969986661927780404),(469,14647097636781151133702),(470,127008022855720),(471,1148557008570081344),(472,1139534415213011092),(475,122407133819733020048932868),(476,32039855016569794759639046),(477,69521204589670399416123540),(478,382843356084346909),(479,9150125548046263951401),(480,1148544911525953576),(481,774709855079800873),(482,116008275722372),(483,118761551298707),(486,571992889958408224),(488,631424381922875744841203294249),(491,981897982155915292),(492,11953940565911115702276),(493,140202833797292),(494,64382863906313925882445969),(495,9408852907918848819360),(496,1031442526463107124),(497,116561924366468),(498,125358017388676),(499,140204712927439),(501,7010555472814518886440),(505,1144031967324389497),(507,1139534415010627648),(508,1026906485068472348),(509,12027736550504854511622),(510,1148545463832207567),(511,257522661737839324523928240157),(512,5132024103121443125865275728502825),(513,1035946675980787859),(514,1071980420131061933),(515,118761551298696),(516,126457663250566),(517,972881983855280260),(518,468410098126192657),(519,76472786333895349449113686),(520,12751806599),(521,292763115588919313),(523,972895727750717590),(526,118761685786781),(527,572014334193705047),(528,9408974511156907180247),(530,17114325164),(531,15053020595190753755202),(532,126458334470334),(533,7969961830873352429608),(534,123709823819921),(535,118210251776040),(536,972865490509766696),(537,347130055760242705181767970958003447267381),(538,468422194566078471),(539,1121515068766322740),(540,65289853454952273038524448),(541,117106914263080),(543,140203236565190),(544,35738289086493),(545,139100905914525),(546,1013428677710028960),(548,67707741676898214035865665),(549,972894627567804456),(551,954842291477225481),(553,125908041441320),(554,12819341489),(555,74054823991683100345270404),(559,1044953322191126568),(560,77077507516137393148657728),(561,1035945576267456614),(562,103363018915880),(563,8486475169637701173382),(564,864776896872185889),(565,1040449720617582632),(566,15033172055),(567,626472621581226255008058835064),(568,1139548157161881652),(569,10067533887),(570,982956431121395484359301439494),(572,8449599695888791928980),(574,544991085953859592),(581,9799016488),(590,17614238570642527759756376763237924892),(592,1044926383082504232),(594,572010484829126721),(596,140199276494888),(598,1139537163924217958),(600,1076417492459176023),(602,127005405282344),(606,77076142299411461327085655),(608,1144000075715584033),(609,1144031411797172311),(610,9408875425917119873158),(611,139102986444973),(613,990910679573102740),(615,1013430327178879126),(617,9335115471769868869780),(619,5172640916414933126954727141810240),(620,88859885128365020432351272),(622,17114341523),(623,1751958533525987372),(624,1139536064412590180),(625,1031444175261311109),(627,9297861625274723475509),(629,7896161332229927927872),(637,15034138720),(646,9003002018649834406021),(650,1139528367697264668),(660,17046528094),(662,139100905914420),(668,9002997515050206601364),(677,414377898989232157),(682,16712007732),(683,15053115179580162408514),(685,436899197472735261),(686,122408425186410819356295234),(688,53332153065504),(694,13503588686185123004494),(695,1148557009844371508),(718,2040039),(721,140204712632372),(722,9003074083390563582116),(724,3837377681477190721577),(727,68010194893611054184792209),(732,10847153946333620658216),(736,15436906723),(739,1144053402029162524),(743,1121517267924459716),(747,56823350899569048402034740),(749,1062977070777794724),(752,1071984270166614182),(764,1098983872262209588),(775,14362280022),(788,1144040757646008425),(791,1139534415481471191),(792,9408884439714182652111),(794,69219305198682468769243342),(795,1148557008301646014),(796,16980123805),(809,140203236532443),(816,9261238420729274294334),(817,972894631259168916),(823,118207835963539),(833,9371981942711529709673),(834,77078244840900456597733398),(864,16980549684),(866,16443547700),(867,16443416628),(870,1139534415213011132),(872,1139534415682797773),(873,9372085527150213128245),(874,121510195667029),(878,1581213),(885,1139547059529613432),(891,139104060407996),(893,140204712902708),(895,139103724937380),(900,112710479159430),(902,140203706245335),(906,12751913012),(908,1148544363515281623),(909,9408956496203473682484),(910,14647178704324095262724),(911,414377898519330836),(913,1823994134176776196),(914,1842008532686258180),(919,954848889419759649),(920,116556286443604),(921,51133398310982),(922,134153036398644),(923,572010483352510493),(924,959364588843016244),(925,116561924366501),(926,136900204724276),(931,14429765779),(933,3252519),(935,1148557009174143191),(938,1783483730447679532),(939,1819512527466643500),(940,1842030525603495980),(941,3350833),(946,3350845),(947,140203236270257),(949,3252549),(951,1071986468787331217),(953,14942340130748496445506),(955,14610298737421724516418),(956,1067443828376248418),(957,126458267345030),(961,12953321629),(965,140204713033900),(973,972895731307323527),(974,936854835097075848),(978,454896551270432809),(980,1143994578694602878),(982,140204712960188),(983,1008886589873487968),(987,1098976177224319028),(996,50583239565331),(1000,1121518367771648213),(1004,53332622417937),(1011,76473561164703735578198173),(1012,50583239294981),(1017,1148557008100360405),(1018,81922609545268),(1019,15369019444),(1020,11745280052),(1021,120960709206068),(1022,544992186539229222),(1025,123709353918621),(1026,9002983983357046595636),(1027,16442359860),(1028,139103590383803),(1029,139101174267956),(1030,140204712501300),(1041,8302030241949530955840),(1050,118207835955252),(1051,9371972933319761895556),(1054,29140346839060),(1066,17114579116),(1071,54429382639636),(1073,140204712665277),(1075,105563250786368),(1080,544759509646401568347849367685),(1081,3837377668281373466665),(1082,1134992872366907445),(1085,972895727750635572),(1088,2150098844208105591415721020260358),(1094,139104663568484),(1102,4949474988141426546028659145416852),(1109,7084410015748688412725),(1113,954848892909838389),(1114,8117553797861739757620),(1115,140200685658164),(1120,2398315442904628437009),(1129,10884056434532395089986),(1133,56631157776466),(1134,10134519894),(1135,864795044049289269),(1136,1013430876934242449),(1139,69825297276990),(1141,16979828788),(1142,11141300276),(1143,140200685994141),(1144,140203706269907),(1146,51682885394454),(1147,1148557009912430812),(1149,990895282651799685),(1155,1148557009576755388),(1157,35738154770449),(1158,3800484196078147936288),(1159,139646433157205),(1161,139102986289204),(1162,16711950388),(1164,117110606028852),(1165,1139547607807819828),(1170,136904567349461),(1174,123709421158593),(1177,117654187327552),(1180,16712114228),(1181,1116974629257904180),(1183,139103590645948),(1186,139104663568468),(1188,1013428673146036276),(1189,35738288988177),(1190,262470492037476332793191841836),(1196,1116971880478941278),(1197,11946606655),(1200,16711983329),(1202,1008892638194090080),(1204,73752592523266991143714902),(1206,106113677393948),(1207,1139534415615606868),(1209,123709420126272),(1212,139101979771037),(1213,71334925355913894225748021),(1216,1148557007966085293),(1217,631406847849362325410199158806),(1218,98409847750676),(1222,88521222914112),(1225,69825498669118),(1227,999917878961815702),(1230,46733808001044),(1232,139104060407987),(1233,468430990658830343),(1234,1040450275608535175),(1237,972865490979455109),(1240,69825498677313),(1241,69823350833184),(1242,69825498456112),(1243,140204713033950),(1244,32039670540121858879045636),(1245,2150190453584585897409895756611588),(1251,9335097462319832735908),(1252,15235268758),(1253,463926291520200745),(1256,1126034062429536443),(1257,122105418783588687511167017),(1258,554003234286264358),(1260,138553901129833),(1264,118758464290951),(1265,1035913684323213340),(1266,53332622442513),(1267,68010194893611054185111712),(1269,1026926273861558336),(1270,1139536064413335652),(1273,136904768676053),(1276,454892702174330888),(1277,5534315989077550432276),(1278,55531511914516),(1280,2150098844208105591414070947512326),(1281,66498890031626630177390724),(1284,53332018831392),(1287,140204713083073),(1289,139653010940109),(1291,1117010369560707136),(1292,85771571437601),(1294,382843355278901268),(1297,122608030015634),(1299,69825297104947),(1302,436900846605959197),(1303,103907406004244),(1305,140204713033918),(1309,62870636653085369849487502),(1313,1126034062429560979),(1316,140204712845519),(1318,7674566190327676371077),(1319,140204712779965),(1321,1139529467276443805),(1323,382841706011574301),(1327,14899929301),(1329,53332488675393),(1342,69827176357953),(1344,1117012568181407864),(1345,130857454641328),(1346,9408979022453182972091),(1348,2040037),(1350,9003074083389556809892),(1355,139650863194285),(1357,136349576364152),(1359,118761685827731),(1361,1117010915222388856),(1364,1099008066954502308),(1367,106115624206481),(1368,12953551008),(1370,8412580035474758303764),(1372,13356122247),(1374,314470321470415540720478142508),(1377,572024229798355023),(1383,1013431426018943123),(1389,1013428677844263072),(1393,70428452361209934345814166),(1396,118757994446981),(1397,16711983319),(1400,4464575992129231691817),(1402,127006345150639),(1403,56631157776406),(1409,139105000005820),(1410,88859885128367218314510359),(1418,60480052568151),(1419,140204511650014),(1427,118760477474949),(1428,468418346275381265),(1433,1144019871287713966),(1438,14905446628856040955950),(1445,14429962406),(1446,1783483730917580844),(1447,9408956494009484279928),(1450,56631627538470),(1452,139100905775151),(1462,140202632265900),(1465,138553766617157),(1470,123705862881296),(1473,69823350931488),(1474,292763116058705949),(1481,9335169515514951745656),(1484,1144039658134085701),(1488,1144039658134380649),(1489,1026937271394050132),(1492,1148541614803321039),(1499,109413353537668),(1504,3837386691973973835783),(1511,382843355748802580),(1513,140204712902846),(1515,1130522268155822230),(1516,53332421550112),(1517,126457663250599),(1523,572010485097603104),(1525,121502545199136),(1527,77078356169944825700270200),(1528,257522057164208510473557360676),(1532,9335169517714511872120),(1533,981897982156210240),(1535,9371648620261259255829),(1536,3726535066004918345748),(1538,14905446628856040898589),(1541,69825296998447),(1545,137998776655966),(1548,1148538315932745878),(1550,138552894742660),(1552,468427692124217361),(1553,468430992873758767),(1554,486445391383175204),(1560,125358352932996),(1561,980486898419940586668159139869),(1567,69825297129531),(1569,140203236507838),(1571,123314344747336099095494722),(1586,1144030860094988372),(1588,105016044560416),(1590,32040297616812779986280454),(1593,1148557008569901247),(1594,1148557009576493229),(1600,127557308907629),(1601,14905446628855839596585),(1602,127558852821167),(1605,16980582505),(1606,1139544860909068476),(1607,21103644601263457654040081686669410348),(1611,140204712779966),(1612,140204713025767),(1626,572010484694515741),(1628,463926292661051433),(1632,106115489857681),(1636,66498484090639526938181777),(1638,140204712829133),(1642,130307430326404),(1643,6510207008),(1645,468430992672694351),(1649,6510329873),(1654,436900846606229533),(1656,16980123808),(1659,9335065929974743072916),(1660,139105000005852),(1664,69521536635570077949935753),(1673,118761685827750),(1678,292763115857379348),(1687,9335065932723052347456),(1690,53332153073729),(1693,972895731307823254),(1694,139103322153120),(1695,855781792648306775),(1697,130857722839121),(1701,468429893161099300),(1702,1139540463198052540),(1706,9187469459386929922181),(1707,1031449123063652486),(1710,1031444175731146949),(1712,7268485594932174037033),(1713,1035933475532513344),(1731,1139534415481462938),(1733,9335065929974743187604),(1735,66498889919009148548333701),(1737,972895731106570390),(1740,1139544860908699805),(1743,1139548709065031835),(1744,9372062948129247862844),(1745,9002984002601856114836),(1747,292768063391268881),(1753,53330676531248),(1759,139102651064477),(1760,16712106197),(1767,9408852908468806017232),(1770,999917878962151559),(1771,1013428677844263047),(1772,140204712763549),(1777,1148557008301646017),(1790,1117020816129425449),(1791,436884902144081949),(1792,8264843976389180268597),(1793,53330676531260),(1794,97867676172351),(1796,87970997665813),(1798,2398355985747239239697),(1802,123709958054086),(1804,118761685328007),(1809,2040021),(1815,83021651435585),(1816,140202833797265),(1817,140204712976574),(1819,69823350874141),(1820,54432000286740),(1821,8486515706432528638086),(1825,69823804943402543954854023),(1828,69825498677277),(1830,851250155071479837),(1831,69825498619933),(1838,1144032512986611838),(1839,127006546428054),(1846,16712007895),(1858,139652338819167),(1862,1139534415213011140),(1868,1022438075987951764),(1869,53332622811168),(1871,119311306784854),(1873,4685896367176086364180),(1876,1144037465621504206),(1877,69825498456124),(1879,1071984270166507670),(1884,2028404386586195586886435954900998),(1886,32038674249289998237229062),(1891,122060287959187),(1893,454892702778335252),(1896,8744747577974843482260),(1898,8191327264454791561351),(1922,106114818867350),(1923,14429864102),(1924,468400752277233669),(1928,292763115857453076),(1929,118761685516423),(1931,14905541226988472623148),(1934,589329282504707858800415850583),(1935,118761685516424),(1939,16980385985),(1940,292768064666312721),(1942,720662262109503621),(1952,15089914069593136472110),(1953,17614238568164229386743457245607403566),(1954,572013783833829438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225409c82630131 0x2214453860b0006 0x21d41cd40418082 0xc240bc819506da) (w 0xa1c08686b1025a 0xc6c24584f70b02 0x3c7c358805c80c7 0x17627b810d050e)) (q (w 0x3ae458281bd0365 0x1a6c34b824b05d6 0x40408181730952 0x2174370868501fe) (w 0x4a080c88307e2 0x122c02e41138da2 0x110202ec5810636 0x192c009411586da))) (q (q (w 0x17602e80408277 0x1740bdc08104c9 0x31d202ec04103e2 0x160427b806303fa) (w 0x193400c86f680c7 0x18c1ed418d9492 0x18e02e83310082 0x4c12483291b0d)) (q (w 0x2924024818d0cda 0x4a0c6c6370e9e 0x74442a41b38a8a 0x9944bd80490c9a) (w 0x7c402e833100c6 0x2ae4204405d8082 0x385416080638d62 0x2620dec4f7050e)))) (q (q (q (w 0x1042c081c78df6 0x7c40bd405d80ba 0x18a02ec04100ba 0x6f41438e151492) (w 0x6f602080638b02 0xce4199827d1d79 0x4040818b1516aa 0x25bc0048685056e)) (q (w 0x222c370808b07ce 0x224444183f10c16 0x10402e8889037a 0x1b240318a1680bb) (w 0x3cb2020c05d0082 0x17608681170916 0x6ec031c8630125 0x24c43182a08117))) (q (q (w 0xd1447780070116 0x18c457408b8082 0x964020808b00c7 0x6ec0a5408b8082) (w 0x80c1d98863068e 0x1041a283850126 0x24a045c08b110a 0x9640454101851a)) (q (w 0x5ac032408b8082 0x40e0458041071e 0x136474d84a311a5 0x97c0bf8cd711b6) (w 0x217444588ef0fba 0xd1430583f1110a 0x10408188891106 0x22c020892d0116))))) (q (q (q (q (w 0x8ac21981068083 0x4a045c859075e 0x29246ec81ab0382 0x41e52480188207) (w 0x31e00982d5018d 0x8920a5c18b0ab5 0x4a0dec30508aa 0xb0c0cb41c18b0a)) (q (w 0x43423584a0832f 0xb8c2df832703ea 0x13dc086899683a3 0x7a6135800883a7) (w 0x7f60fa85e11e0d 0x292426b870d17f5 0x12d2101c66510b2 0x4141c4848b055e))) (q (q (w 0x7d42f08eaf060e 0x104104c6650626 0x91624880128457 0x2c5c35382810c62) (w 0x4a12cc6530b02 0x98e332870d07fa 0x29241d1870d0025 0xa8616a83c08503)) (q (w 0x19941898a8304c5 0xf9c0534263868a 0xe7c4e9839a814f 0xabe0be8b84854f) (w 0x27215bc1911991 0x3c243f4409d8756 0xb8e574840a8583 0x1dca182c385155d)))) (q (q (q (w 0xc665ec8a0919ae 0x141c78139030a 0x2cc1b783730eae 0x185c115431b82d6) (w 0xe84676834286fb 0x8ac1c78029030a 0xc6c04c86fb0ab2 0x5ac05984df0ec2)) (q (w 0x6141d0431b86de 0xd0e19c838f0272 0xe842cd83310261 0x8ac1c78029030a) (w 0xd0c04c86fb0ab2 0x62c1d041318636 0xc6e19d838f0272 0x22e0b5808b00c9))) (q (q (w 0xcba1a1ce33072e 0x7e40ff8093068e 0xd0c42c83811696 0xcbe0b580650456) (w 0xcbc09c837f00c5 0x1f8a031c16b00ca 0x4c4031432f8206 0xe9c04c434386da)) (q (w 0xd0c1a3c16b00ca 0x43438a41318262 0x29241d181c08687 0x1aa414341c197a6) (w 0xdfe1b685810e22 0x4c40f8817b0262 0x216415f8060872f 0x192030c22b0d92)))))) (q (q (q (q (q (w 0x4c41cb81f106fe 0xafe2c08b6c8263 0xe3c6d981390019 0xd1a09cc131073e) (w 0xdfe09c806380c6 0x21621cbc3171099 0x80c04543a7870a 0xe9c1d78385068e)) (q (w 0x22c1c280288117 0xdfc11581390407 0xd1e14080988273 0x4e40328db31129) (w 0x18a09cc0030262 0xdfe00180650116 0xdfc001839700c9 0x252c71887cc86ff))) (q (q (w 0xe5e1cc8331031a 0x16041f383230225 0x4e409883968227 0x4e4001817b0456) (w 0x1c4c33280608263 0x1862c08bd3057e 0x378c0838b1708c1 0x18215fc5810dc2)) (q (w 0x18603282bf074e 0x4c609c81310006 0x4c209cc34f04c9 0xc643ab413186fa) (w 0xa64059839306de 0xa9a15fc005053e 0xc05982a78632 0xc8e0c2822b000a)))) (q (q (q (w 0xe3c0018029057e 0xa9a1c9c22b0262 0x262153c005030a 0x2620e0c3930382) (w 0xe4c0e08425101a 0x22c63980288383 0x7041158063074e 0x70619788ba8117)) (q (w 0x1a6416783d517e1 0xcbe0db87a510e6 0xc8e19783910645 0x704098822b0532) (w 0xe8c06343918446 0xe4404c8a490d82 0x22c2e0822b0052 0x80c031408b871e))) (q (q (w 0x1bea031c08b0456 0x22e1118ced0ab2 0x1eb44f68cb90119 0x99404587df0356) (w 0x2254115800300ca 0x185c00180631132 0x19b429640638456 0xa9a032c7ad0502)) (q (w 0x18c09880bd057e 0x22e11580030166 0x1a2c24a81bf0f89 0x292438680130c96) (w 0x199409882970456 0x23419188ba811b 0xa640458063054a 0x19941a381310456))))) (q (q (q (q (w 0x6fc44b408d80c6 0x22c04682650272 0xa400180630456 0x185c115837f071e) (w 0x2421040638456 0x139c29a81b28117 0xf44045851d020e 0x4c411582970d92)) (q (w 0x18da045c06307b6 0x22c45d81c1022a 0x18c2c081c700c6 0x9643a783108117) (w 0x22e031808b0cca 0x22c44b816904c9 0x2312045c06303e2 0xcbc198818d1972))) (q (q (w 0x37f4640408d8532 0x1f3424b85c3031e 0x1b2404686fb118a 0x4c411582a5052e) (w 0x22e03185810116 0x22c33288f1050d 0x7c40bd80630b02 0x7c4030408b80c6)) (q (w 0xdf4045406180c6 0x18e448806180c2 0x1bec5e981150fb9 0x18e03080630206) (w 0x1484611890d028d 0x221c18d8441014a 0x40c1d180090fba 0x8ac42e888b1122)))) (q (q (q (w 0x14740308885030a 0x614009859b1d36 0x18c2ac85870b0a 0x18e0308889110a) (w 0x22244db825f0961 0x224403180611106 0x12c4519408b80c2 0x23603088910ab2)) (q (w 0x1efc69a821f1a85 0x1c2c212806b0c9a 0x234035c36d0712 0x8ac03088891122) (w 0x18444188850116 0x40c3ee406380c6 0xdb403588830882 0x19941a78e33136e))) (q (q (w 0x18c442822b1122 0xa64128406380c2 0x1e943ee82cf055e 0x111c37b83310356) (w 0x2bc40db8c250c82 0xf9c4b78009110e 0x8ac03180611122 0x1bea035c0611112)) (q (w 0x1ac44880a70afa 0x1bda035c06300c2 0x25bc009840508aa 0xf9c7198c990f16) (w 0x1ac44886530cca 0x8ac30b806300c2 0x24c431889080c7 0x1ae03080631092))))))) (q (q (q (q (q (q (w 0x8ac0cd81ff0701 0x199403080631092 0x113c4fc408b80d6 0x3c740f08007060a) (w 0x221c2ac86a70d56 0xe140518c430e1e 0x19943b3808b1106 0x184031884900d6)) (q (w 0x13cc05c40618456 0x1ae29b801280c7 0x17e5ed805f09d9 0x4a045c1cf0601) (w 0x297c030408d88ba 0xbf40e58c1c8147 0xb5436382790bf2 0xd441b040a78222))) (q (q (w 0x31e66680608173 0x45a083c0ed056d 0x7d418640f181e2 0x16140638012822b) (w 0x18a063c0a30b0e 0x198a08ac10d022a 0x380c783887501da 0x824274836d17b6)) (q (w 0x129c279810d022a 0x161c2c2801300c2 0x31c0518581115e 0x4e66ae84788263) (w 0x31c09883a70229 0x98c080411580c2 0x18408a80c7014e 0x13cc0798da2814f)))) (q (q (q (w 0x22ea063c6c7094e 0x4e426583311ac2 0x13cc00980ed020e 0x29414c81468203) (w 0x2162083c31b0882 0x33342c084b30172 0x28c2c385850026 0x148408340b980c2)) (q (w 0x335c28e81010fda 0x1f3405c81850b36 0x16042ac88cd19c6 0x16140098ccd087a) (w 0x1403080a30b0e 0xc1205cc0a70c2e 0x2e406341018592 0x161c2c2801300c2))) (q (q (w 0xa405340b98146 0xa605185810172 0x28c2c080b9062d 0x61423440298052) (w 0x224c11187ee8147 0x9d444940a790b6 0x31e1fa81508173 0x41e06f80e90f51)) (q (w 0x1d42f581af10bd 0x49425a8107118e 0x1f40c888fb1cba 0x1f3c14b827704e2) (w 0xcc41b9829d073e 0x23443b98273167a 0x9fc42d41158052 0x236400f81150263))))) (q (q (q (q (w 0x168428e8525188e 0x122a09cc02911a2 0xc4c0fa845f0e8e 0x141c2b48138828f) (w 0x41c09241398b42 0x157c3bb84750086 0x2c40428e5d11a2 0x1f3c03e8191058e)) (q (w 0x11fc24384810b2a 0x41e50480290272 0x236208ace090229 0x21472e81150262) (w 0x1f40c882c70162 0x120428e851f0f9e 0x167c2cd847f090e 0xa44498a09020e))) (q (q (w 0x3a408b4107800a 0x4c60868124822b 0xe7a09cc56b020d 0x1dcc6478f171816) (w 0x15b41fa8bc082a3 0x93417586950d32 0x34741d0800b096e 0x109c2cd81510672)) (q (w 0x167c24087730f46 0x77a0a8ca0917ce 0x1d422f816985a6 0x4c406f811702ee) (w 0x5de163819100fa 0xb1c0588085010e 0x5ee3dc807d0322 0x4940ac8133032d)))) (q (q (q (w 0x1e740428087183a 0x64c13f87cd00fa 0x5442cf847f02f6 0x4e4294859f090e) (w 0x21608380050052 0x224209cc88b03d5 0x21409c884904fe 0x224a042c005020e)) (q (w 0x2174445802903d6 0x236413680a6820f 0x15ac053c5930052 0x67409f4159810a) (w 0x1fb403e82c7027f 0x11fc24387b10fae 0x14a42cf8a2d02a2 0xa400280a702b2))) (q (q (w 0xa463240a7810a 0x224c39b87dc82a3 0x4fc42441598052 0x1efc03e82c702b2) (w 0x5442cf847f090e 0x21604280a71122 0x10bc18482dd00b9 0x29e0c2808480bb)) (q (w 0x5da08ac0df0229 0x1743dc8a970472 0x5e40148183021a 0x21405381790f06) (w 0x29e01484c080bb 0x4fe042805d0ad6 0x6ec2938cf10fad 0x3f423988e682a3)))))) (q (q (q (q (q (w 0x2c406580350976 0xb0c086807d0262 0x11fc0bc8a190146 0x4fc0bc81510b2e) (w 0x21402e80a7030a 0x176042805d0e5e 0xa431481d11741 0x4c40f98114810b)) (q (w 0x2cc0f540a78942 0x45600284d50163 0x358a042c05d010a 0x276209fc37b03a2) (w 0x29c03b846b04fe 0x180c086813f0326 0xd74113407780ba 0x1de0428076814f))) (q (q (w 0x88c1fc81d113c5 0x27640148218810b 0x4fc1a283ad0b26 0x1de02e8077010a) (w 0x312042c85d0271 0x41c4248345014e 0x22242df81f5064e 0x180c03b8ba30c16)) (q (w 0x3814513405d80ba 0x2cf41d04077859a 0xc641b9836f1906 0x135405982a7030a) (w 0x216c0a2827a814f 0xa402e8005014e 0x22741e180c2814f 0x1be40b186a70072)))) (q (q (q (w 0x1c240b141078d7a 0x321419380390886 0x1af42df86190046 0x7ac05341398c96) (w 0x4fe26a80b3000a 0x1af409c873b0045 0x4e613586ff0c8a 0x5463dc8cf10f99)) (q (w 0x6c40618b591299 0x7620acc6bd035e 0xd0447d80c30496 0x5140ac82f30662) (w 0x6c41a040c38d7a 0xf2450e8bcf02b3 0x311c3b2801f0186 0x149428f851d028a))) (q (q (w 0xfb434881b88187 0x30a0bbcac30cb6 0x2d44a640c38c8a 0x261478240b5957a) (w 0x33c0a880c310b2 0x311c2cf801f02f2 0x1ee40c98150803f 0x1a40f2820e8187)) (q (w 0x287420a821282f7 0x7c0bd800b107a 0x338c05a824b0362 0x147c65c856b06f2) (w 0x2cc0028c470a4a 0x5dc09f810d09aa 0x5ea00fc05d014e 0x1ddc05a84750362))))) (q (q (q (q (w 0x264c0b28510831b 0x120c0c6849f0db2 0x15ac1bc85970b36 0x1740028177003e) (w 0x7e05384d50166 0x566176815905dd 0x83c10881b10551 0x1a420c804f1842)) (q (w 0x1b6c0ac84b70016 0x1e8c2b5856d0d2a 0x311c3b987650eb6 0x147c0a284d50166) (w 0x4dc428404f8a4a 0x37c0b141458272 0xd5c11c80870036 0x16fc30c8e5f064e))) (q (q (w 0x4340a28859118a 0xaf412b88728037 0x56628f83cf05e2 0x33c00d818302a1) (w 0x12042cf817902b2 0x1428e804f0ace 0x29c26a80b300ba 0x29a00dc01f027e)) (q (w 0xa4c344404f8ad6 0x397c1938649064a 0x231416485bf0c32 0x30c067814510b2) (w 0x166c23f848702f2 0x6c2d4804f0b2e 0x174086813f003e 0x7e00281ea8037)))) (q (q (q (w 0x131c4d0810d1e09 0x1f8c32280b10fae 0x2e40dd852702b2 0x17400280290a3a) (w 0x13e00d84d50166 0x164c3f7838711b1 0x2c6059801e814f 0xa400d8115014d)) (q (w 0x39243eb40c380ba 0x15ac2cd817919e2 0x33c72487ec819f 0x6c053804f0186) (w 0x253200dc02900ba 0xcc419c8979011a 0x9bc1988333191a 0x7f2027ceab1b32))) (q (q (w 0x196455e88c30626 0xce459e855d0e0e 0x70c43b88c91d56 0x15ac11880b4811b) (w 0x230c43b88c9014f 0xddc04681c3028e 0x149416f810311ae 0x159c38340b58a3e)) (q (w 0xddc046865d016a 0x51c461810311ae 0x23628f852505be 0x235c4648f411d55) (w 0x196c38340b58206 0x19742f740c38ace 0x2c05a81e707ea 0x230c0618c47011a)))))))) (q (q (q (q (q (q (q (w 0x40c46b8377028e 0x2e16f88771192 0x3aaa046c6ab017d 0xddc46180c31e86) (w 0x235c43b88c9028e 0x30c05340b58206 0x149428f81471186 0xdd411a88771192)) (q (w 0x322c08188d7016a 0x333419e400b8016 0x36fc44740b58fe6 0x235a005c2df0016) (w 0x1fac05a80bf8e6e 0x1fac293888f019f 0x4ea005c00b0a3a 0x292447b824f0b0a))) (q (q (w 0x235416f800a8277 0x4fe1958e6c8017 0xccc06180a71299 0x147c75583770672) (w 0x4fc00540a78a4a 0x23546df80ce8017 0x26d2061c51d111e 0xadc3e580cf854a)) (q (w 0xfc75583e30662 0x24322802311ae 0xefc45c888d0dfe 0x147406584b311aa) (w 0x30c29387eb0016 0x6bc1e48a1c827f 0x223437f86450046 0x235400582f11172)))) (q (q (q (w 0x4fe461813f0186 0x2324053810311ad 0x149c3f588d510ee 0x105a053c13f0186) (w 0x189441b40c389f2 0x173c2788d5513e6 0x4fe09d84a70fa2 0x147c293804f0fc9)) (q (w 0x22fc35a852510da 0x167428e813b118e 0x1474462813f0e62 0x13e053859d0b26) (w 0x307209dc33f1299 0x644158812710e2 0xd6c38c8c210f9a 0x4fe27c80cb0b3a))) (q (q (w 0x173a061c10d0185 0x22ea0a2c89106aa 0x5461038891124a 0x14740a882070289) (w 0x51602780a70016 0x1f320a8c99d1d95 0x30e0618191019e 0x14745b9813f02a1)) (q (w 0x22ec06188d90c12 0x6ea061c20715d6 0x51425980c3040e 0x2e00580a7009e) (w 0x1032027c071114d 0x73c0134071836e 0x2c1038170804f 0x12342498012814f))))) (q (q (q (q (w 0x16c424880e48187 0x13dc0ca88d508de 0x29c28e800b115a 0x5160868416827f) (w 0x4a0a8ca971155 0x566368862f02aa 0x43432589a10611 0x564072804902a2)) (q (w 0x1bf4072c4f7071e 0x5960cf843082b3 0x29c09f8e370fd5 0x4c3298718827f) (w 0x235c6e78ba90922 0x29c45684f7027e 0x18d2005c51d0016 0x45a053c57b0afe))) (q (q (w 0x25a428680e30216 0x223c4a284a71d3e 0x2c42b851d09aa 0x149c36e87ea827f) (w 0x2c42b88d5027e 0x3c9c46a413f915a 0xcb409f800b10ae 0x4fe4fe88b88017)) (q (w 0x2d65248b930169 0x14c05682930edd 0xecc099826704d2 0x2b624b81a31982) (w 0x22e2099c0e30915 0x42c3bd417185e2 0x223a0c1c4d51d3e 0x60e0c1811d823a)))) (q (q (q (w 0x289a0c6cb93098d 0x23520cbc2cd12b6 0x129c74f8d93031a 0x4340c18e5f09aa) (w 0x2fa0c1c857023a 0x14fc072418d816a 0x60a072c4f70226 0x22b446a87eb031a)) (q (w 0x113403e8498831b 0x2422981c90602 0x292409f82bb05a6 0x35c46a810d0952) (w 0x22b40c680bf111e 0x4fe00587eb0306 0x764055867f0bb5 0x8043e5800f00ae))) (q (q (w 0x166416b84870516 0x77416d845108b2 0x2a41248bef0ab2 0x1b84005842510aa) (w 0x2a600486451492 0x3c55c83e31519 0x43454084c51832 0x1c2c02f82008337)) (q (w 0x1abc35689c90616 0x114422685df05c2 0x237c05482610336 0x223432280090f5a) (w 0x2fc0c5838f1492 0x230c65c88b9021a 0x223c0c188ad027e 0x17e46a87eb031a)))))) (q (q (q (q (q (w 0x1bcc45c8641031d 0x1ac418481511606 0x2fe46c986a90d46 0x39446b888f02b2) (w 0x230c0c1838f0226 0x2a602f84f7021a 0x1ab459381cf0bb9 0x364c76381170d46)) (q (w 0x13dc086857f1baa 0x2a605488d481cb 0x22b43f580bf0305 0x7a406b8170817f) (w 0x1fac05f80b5111e 0x17e46a813f00be 0x235c0ac836917f1 0x17c27b81830226))) (q (q (w 0x122a02fc8d50152 0x2a6096812901be 0x107442b84f30239 0xb1205ac85700be) (w 0x26c205fc3bb095e 0x2e05a88d70016 0x2c02f810311a9 0x13dc6eb400b915a)) (q (w 0x13dc0ca8144816b 0x842005c00b00be 0x4a02fc1e30522 0x297c2bf80a70a7a) (w 0x2e19a800a814f 0x241a056c2c90159 0x251406fc54d0356 0x158c09b89588207)))) (q (q (q (w 0x235a089c00b113e 0x5ac4a28113141e 0x215c005889f11aa 0xc2c11684a08227) (w 0x3c209fc31303ea 0x1cdc08940e381c6 0xbd408940f191ae 0x516005889f11ae)) (q (w 0x158c0a281fb1185 0x516005889f11ae 0xf120accda10225 0x3a6425580af1c86) (w 0x1bfc02d83e509a2 0x2a6c04381d9025e 0xf7447d816102c6 0x235c06787cb0322))) (q (q (w 0x5ac4a28331028a 0x1bac076854d113e 0x2c089815911aa 0x230a02dc0f10fd6) (w 0x44c02d80cf85ea 0x16e005889f11ae 0x922013c2d3004d 0x244c085c113a2)) (q (w 0x28cc5c980af0cda 0x33343708e33192e 0x3c45f5814e81e3 0x5ac44788d5128a) (w 0x44c02d818b0aca 0x40a089c00b113e 0x1fac02d88d50966 0x5ac447405b8226))))) (q (q (q (q (w 0x2c44f805b0207 0x31d45278b9280b7 0x25140788425029e 0x41424540f18966) (w 0xa1423b8a4c8227 0x22b410a811c828b 0x1b4c067414f80b6 0x2c44f80f111ae)) (q (w 0x23540a7885700b6 0x33e005889f0206 0x6842228b4f03a9 0x5ac44f40f189fa) (w 0x14c04f414f8016 0xd9c12d80871476 0x3832029c16302be 0x215c3e5833b06ee))) (q (q (w 0x33c0bc81a1033e 0x235204fc05b115a 0x5ac44781599a7a 0x2c44f805b115a) (w 0x27e3f588d7013e 0x4720a7c14f111d 0x3c602d88ad01e2 0x215c0c388c1019d)) (q (w 0x33e3f5809f01e2 0x6b2078c53f0dd5 0x67c27e8445169e 0x227c06787cb0206) (w 0x2c04f805b115a 0x27c0ca8158813f 0x16e0a7805b115a 0x27e26e83850815)))) (q (q (q (w 0x101a067ce230529 0x166a03ec19f00fa 0x10c08b4103893a 0x53e24a8012823b) (w 0x183c0b580cf00b5 0x6c449400b8016 0x12b4462405b8016 0x1fb402287de819f)) (q (w 0xfc44c18af682b3 0x59e0b3831e82bf 0xc1a0b8c3f71121 0xec4449418383da) (w 0xfd40f285ee831b 0x25cc1d88170831f 0x135426183f28337 0x22c400d88a28347))) (q (q (w 0x6ae00580611126 0x6b646380291131 0x6c646c80291141 0x6ce005801b1121) (w 0x6e642d80291095 0x6ee44a80291161 0x226009808900a5 0x13bc26581a70999)) (q (w 0xb7478241a7894e 0x1c742f641c1821e 0x8c00c8400838f 0x186437f86450d7a) (w 0x1aa011c14d0b7e 0x3fc25e406b8a92 0x13c3f2414d82be 0xcdc176404f918a))))))) (q (q (q (q (q (q (w 0x5c444241c9859e 0xa479388b082e3 0x225a0e7c1b11266 0x2ca0e8c8bd0052) (w 0x57444d41dd82ba 0x796030825282bb 0x1c020e7c1cf0371 0x78e32e81e313aa)) (q (w 0x79e3f780290fbd 0x24ca0f4c0611125 0x20627d88a10102 0xcec79441fd828e) (w 0x5943e38377009e 0x2c0d684f7021a 0x214479388c4809f 0x13e04081fd009e))) (q (q (w 0x2040278147114d 0x237403d89aa809f 0x3a40ef40a98152 0x122c1418125044a) (w 0x2a5c16d82dd071a 0x4fa092c30d0616 0x21620a3c04f1c5e 0x11b40058045042a)) (q (w 0x4fc08980c4835b 0x6b450b831303ea 0x13c26a86c9028e 0x122c11041478016) (w 0x82409f80c1020a 0x51c082c31303ea 0x51e005804f03e2 0x4ce09481330259)))) (q (q (q (w 0x51c02784d5019d 0x11ac09541478016 0x12cc08241ad821a 0x269407181ac820b) (w 0x2c408241ad89e6 0x4120efc5e3028e 0x51c466800503d6 0x2c0ef80450bc6)) (q (w 0x6742b280d483bf 0x158c0fd40d58326 0x178c0a38105033b 0x6b60d6884a820b) (w 0x4fc062807b11b9 0x77c08281ad0626 0x7ac12e40c583ea 0x243c451410583ba))) (q (q (w 0x2c06280611126 0x4140628264827f 0x178c0a38005027e 0x4fa082c00b018a) (w 0x4fe2f18147033a 0x140c04181930151 0x41409f88831d0a 0x178c0a385930d92)) (q (w 0x17400580c500c2 0x2c2f18147018a 0x3161c780a08107 0x41620381130265) (w 0x3a6c399856111a5 0x159453181850b72 0x2c1f881dd000a 0x1d2c582815e8227))))) (q (q (q (q (w 0xa8c1b68697169a 0x21d4157844102e6 0x4143e681950fda 0x44c27d84fd00fa) (w 0x77442c88d907e2 0x11404189d9019e 0xe9c0a6407d8016 0x20c4ec80cf11b2)) (q (w 0x1f41c7800b008a 0x37e35f80de80fb 0x26041b285c11509 0x103c37a80af0012) (w 0x37fc1b68bd3192e 0x333406f87df0676 0x2637086bf1096 0x1f445188a10106))) (q (q (w 0x1f4062807d0102 0x20c06782f500fb 0x2c02288590016 0x85420f84fa815f) (w 0x11406789d9015e 0x2be03e800b0106 0x1f4062c89b003d 0x4160578081015e)) (q (w 0x3a1467181370f81 0x41442589330227 0x2bc450807d0dfa 0x1b2404d889280fb) (w 0x2c041807d0082 0x2be305841e8137 0x20c06782f50135 0x2c03e826504ba)))) (q (q (q (w 0x5ac0578170820b 0x26c082838f019e 0x26e005808300fa 0x10404d80c51145) (w 0x204005808300fa 0x338c01040c58136 0x104742825d026e 0x31449982650106)) (q (w 0x86005807d0136 0x18bc56d82450b6d 0x129c07681a88083 0x6841a283b480fb) (w 0x174c03a409b915e 0xe341f281a5055a 0xb6c50984c901da 0x3aa402684a10d4a))) (q (q (w 0x364c09181f31572 0x18c52f8d3b0896 0x13cc25381330ef6 0xa4041859300ba) (w 0x136010810d0016 0x8942508a9702d1 0xa5c031c1f3085e 0x4ac4d980e912ca)) (q (w 0x5e4091898d032a 0x20c01484d50152 0x134010810d0016 0x1284169812480eb) (w 0xa4098896503e6 0x316010810d0016 0x2c014800f00c5 0xe32031c021021a)))))) (q (q (q (q (q (w 0x1d1c064830903da 0x2292064c2dd095e 0x9e013822506a6 0x31a045c2d30115) (w 0x16ec6a587fd05d2 0x9c0f0808b114a 0x18c06487af003a 0x47c4d9839b052e)) (q (w 0x2cc08680c502f2 0x13cc44284d5009e 0x13427b884d06ee 0x2c010802900ea) (w 0x122c09080c8803b 0x84086800b0052 0x213200ec075003a 0x1b543f140279c02))) (q (q (w 0x1f7458181551b26 0x21d402486cd07ae 0x6041cd86610662 0x133c1bb8e370f62) (w 0x126010810d02ca 0x12840a886811a99 0x7cc21780631166 0x84086800b0052)) (q (w 0x74c71d8d1280c7 0xb4c072825480eb 0x12fc29583fe8117 0xec04589eb109e) (w 0x212403a840301fa 0x1442c80630ef6 0x133c26a804f0106 0x4ac065804d0fae)))) (q (q (q (w 0x122a031c021021a 0x84086808303de 0x1d4024806280eb 0x13dc026801d004e) (w 0x134010801d004e 0x5e406589fa803b 0x840868f1f0256 0x13dc0ca80a88093)) (q (w 0x1354005804d0376 0x13cc02440638042 0xb7452b848b1126 0x2c0108029059a) (w 0x13dc0b240498676 0x37fc0c381bb0f9e 0x124184836d0736 0x6e403181e70676))) (q (q (w 0x2c01484d5003a 0x13a00ec021021a 0x1354005804d0c16 0x1dea00ec01d0042) (w 0x20c005805d0856 0x26a024c01d0042 0x10a478f83a50432 0x84041800b0052)) (q (w 0x100c1a5404d803a 0x1240268e190916 0x3c7a024c0210106 0x7401081a100ea) (w 0x20c10c40498092 0x7400580210052 0x13cc27b805d115e 0x7600580210092))))) (q (q (q (q (w 0x8607684570a71 0x1f5c0658e9b0275 0x14140108a030146 0x284c2c68ea906f2) (w 0x5dc2ac801d000a 0x119c428800f03c6 0x7426a80b30052 0x4342538d930016)) (q (w 0x8608a8a5f0ab2 0x3aa426686bf10b1 0x45401089a501c6 0xa42538a5f1b26) (w 0x2122010c00b021a 0x14010801b03d6 0x8600584d50166 0x1260ba845d002d))) (q (q (w 0x1f0c05b81910605 0x4341bb80271296 0x86010884d003a 0x9e00e829901f1) (w 0x106c37f8cdb114d 0x294c0d8404d87de 0x16c00584d5094e 0x13e00580291162)) (q (w 0x3aa426686bf0361 0x13542538a5f1b26 0x1760058029021a 0x17444980b90a95) (w 0x135402781e70676 0x17600580291162 0x10c1cd83731401 0x2cc00e800501c6)))) (q (q (q (w 0x18e19d80cb09aa 0x18c44980b90439 0x32c02781e70676 0x22c426a818500ba) (w 0x840dc800b0052 0x6aa010c00b09aa 0x212426a80b3003e 0x2c01084f30036)) (q (w 0x6d410281c6809f 0x147438f87c91c72 0x4e432288a7020e 0x26cc3aa8331115e) (w 0x2cc00283cd1706 0xddc4a587c30322 0x3c440e184d50356 0x7444282f1114a))) (q (q (w 0x644322810680bb 0x21341bb894b0f86 0x221417888a5115e 0x9f40154075803a) (w 0x11744dc8703129a 0x4c1e58693093e 0x14ec25f84bb0582 0x22bc03a851d0a9e)) (q (w 0x22140028331072a 0x213478881c306ee 0x155a015c00b003a 0x2f3c3ac8a270796) (w 0x174015802705da 0x2cc00281c31e22 0x21341bb8885003a 0x8427981ab009e))))))))) (q (q (q (q (q (q (q (q (w 0x4e4452402b89aa 0x5ec10788a7008e 0x1c8c17488af00d2 0x2cc00283711706) (w 0xddc4a587c30322 0x2c00e84d50356 0x11e44280d901a2 0xfec1dc80950971)) (q (w 0x15e42b885570d26 0x9f43b887070e06 0x26ec0348c6d0e4a 0xe54174820d0426) (w 0x2cc00283390666 0x3640688377003a 0x1d603489a280bb 0xb3c36d8167187d))) (q (q (w 0xf2c244408386ee 0x63c03a841b0cb6 0x2743bf806907ea 0x229c04187550476) (w 0xcbc45788a50272 0x1740138399053e 0x64401580d9008e 0x141bb894b0f86)) (q (w 0x213400e81ab0166 0x13cc027888509aa 0x1a4026402b8042 0x6bc29188a5129a) (w 0x300445783cb1402 0x87434c82cf1e22 0x35c1de802705e6 0x74002833b14ae)))) (q (q (q (w 0x1b940fc838c808f 0x23437c830b0612 0x22bc35e8645009b 0x17600e82f1114a) (w 0x14742a7853b0091 0x2594457805d0086 0x213402387e10196 0x1401388808093)) (q (w 0x12202ec01d1e22 0x2594021805d0662 0x11c3f0802b0196 0x6ac027884d110a) (w 0x434059802109e6 0x86005802909aa 0x904618805300fd 0x362c3cd8d93034e))) (q (q (w 0x129c03e85411006 0x65427b8127003a 0x16bc15b80128057 0x1f9a023c19509ee) (w 0x8fc121845b0d46 0x164511801709d2 0x1fc00a80b51daa 0x363c0b18161008e)) (q (w 0xfa402840498a8e 0x15640b7816d1c2a 0x2e0c1cc8705040a 0xda4567404f86ee) (w 0x1f3405f82b1008e 0x133c00e83771296 0x65427b810d024e 0x7419880490662))))) (q (q (q (q (w 0x13dc0868127099e 0x13c1794049832a 0x1a5426a80b300ba 0x222027c01d05da) (w 0x2fc1588369159e 0x133c48587cd0186 0x65427b810d024e 0x14600e80210092)) (q (w 0x1efc1978cf90f89 0x19841cc88e1003a 0x65427b83771216 0x124013810d0056) (w 0x840288547003a 0x6c42a38040804f 0x2c26a819509ee 0xc0a013c0270042))) (q (q (w 0x3a4010819509ee 0x72013c0270083 0x38dc3f640499216 0x17cc4e34051804e) (w 0xc3c3f181d90bea 0xca423e8013047e 0xfa42bf8d010282 0x3b1c16e84af0cde)) (q (w 0x1e40398117153e 0xec409387dd00ce 0x434267801d0016 0x335417f405389ee) (w 0x22cc00b8e8d014e 0x434267800f016a 0x355c359400f89ee 0x3b1c16e84af0afe)))) (q (q (q (w 0x11ec70a405d953e 0xd45268285028a 0x1f8c35e805d01fa 0x3c07187dd05e2) (w 0x43426780c30cc2 0x1ec402980cb09ee 0x38dc1bb894b16fa 0x7644e3400f803a)) (q (w 0xbc40098a970fc6 0x15fc1848ae30bea 0xb7425787470fba 0x38c54f8ec70512) (w 0x740178073022e 0x434267800b0052 0x13a017c0cb09ee 0x3c19883990416))) (q (q (w 0x1ec402980cb005e 0x38dc1bb894b16fa 0x840138051003a 0xbe209801c801f) (w 0x19bc01acd9f00b9 0x1474470404f822e 0x2ffc0c64051843a 0x14e00580290196)) (q (w 0x74433786bd0069 0x1cc03c82f1022e 0x741d881271126 0x133c005802909aa) (w 0x67c02984f7021a 0x18c0288892806b 0x1243e7819f006a 0xcec0be81b100a6)))))) (q (q (q (q (q (w 0xa426a800f03ce 0x9c01084f70016 0x50c194830e801f 0x208c27481610d62) (w 0x5405a805900ae 0x164c4c68127099e 0x4f2013c10d09ee 0x2162008c011005a)) (q (w 0x11c03f402d801e 0x151c008801d004e 0x4342678127005a 0x842c9898d09ee) (w 0x177c4274027801e 0x116c35186ad0f4a 0x156427480770072 0x16402b813d002e))) (q (q (w 0x216c00a80b51daa 0xcc4015800b0052 0x74013836303b2 0x49c01685470022) (w 0x263427b810d099e 0x5600780210b26 0x279c009819900fd 0x4400a8117153e)) (q (w 0x74093802d0a8e 0x164c4c6810d099e 0x10401084f7001e 0x216428e8cf88023) (w 0x35c24d8ab50976 0x1644248bd709d2 0x3c00887d70f36 0x43401084f7024e)))) (q (q (q (w 0x86c56d8d2e802b 0x216401084f70066 0x213c35e804f001e 0x74093801505e2) (w 0x35c27b810d099e 0x135401088590336 0x5600780110fae 0x8c49f84910451)) (q (w 0x74178884f0ca2 0x1f5c06b800b0052 0x43426780170022 0x8405a801909ee) (w 0x840cf800f10b2 0x64271821a802f 0x43427b812a804f 0x1694680402b8042))) (q (q (w 0x213c35e80230c8a 0x1fc1788031164e 0x540cf80170056 0x135400e819b01ae) (w 0x2164086802109ee 0x5600780110fae 0xf2442789cb10a1 0x22cc74680a7134a)) (q (w 0x13dc08684cf003a 0x3c00888590042 0x8c2044011802a 0x13dc54f8ec70afe) (w 0x74178884f0042 0x32c00880e31092 0x5e0078859002a 0x9c6c986450b49))))) (q (q (q (q (w 0x213c01e803b0d7a 0x7400b82f1022e 0x8427b810d099e 0x38c42480cb10b2) (w 0x185c00780150022 0x2292007c00b003a 0x4aa008cf270566 0x3aa40718a030482)) (q (w 0x297c0858d931426 0x5608684f3094e 0x15ac67181370f7d 0x5402d801b0366) (w 0x3c00580290b26 0x65c5178b02802f 0xf2c594401b9826 0x1d6400d8557090a))) (q (q (w 0x229403788a700be 0x1f0c19f81c90022 0x4dc4b68237037e 0x434007800519e2) (w 0x2c00e84d50166 0xa4457801502e2 0x3c1c78017039e 0x1fa008c00b09aa)) (q (w 0x2ba40968f13015a 0x7400881a109ee 0x7430b810d001e 0xb9406e400f8016) (w 0xbcc34d82d107a6 0x740db87a510e6 0x5600780808023 0x1bf405881131095)))) (q (q (q (w 0x5e00784fb1142 0xe6c1b68e330011 0x37c3ef818b0676 0x5c45180a101b6) (w 0x3c27d88831142 0x562c980148013 0x7ac27540098012 0x79444d80050c72)) (q (w 0x12cc28a800b09f6 0x393c00788a10012 0x12cc45081e509f6 0x54005800f0012) (w 0x5600f88d88013 0x11400784fb119a 0x33a00bc00b0012 0x1ccc46d83e9087e))) (q (q (w 0x120c24083490946 0x145318d350aca 0x2c0048003001e 0x2402288cd002e) (w 0x5e00784fb0016 0x13ea00dc0710039 0x180200ac00f002a 0x3a6433580cf025e)) (q (w 0x21c00988db07d2 0x1414251873307ca 0x40c07b816302c2 0x15940c28cd70a3a) (w 0x3b41ee800514c6 0x4419880150322 0x22ec00d87cd0006 0x3c0ac84fb002e))))))) (q (q (q (q (q (q (w 0x2c0048045119a 0x1b0c55480ce8023 0x6dc20c88bb07e2 0x3b44206806f035e) (w 0x7400787cd0122 0x2402280ed071e 0xf242a081950016 0x442a0842d1006)) (q (w 0x46005800f02b2 0x7dc22283df0025 0x216406a87828027 0x2c0048011008a) (w 0x216200ac00f09f6 0x5e0058009008a 0x6e00781590015 0x23c42c4015802a))) (q (q (w 0x240228011002a 0x10d2008c01b0016 0xb3c39287a507b2 0x25343b580d3019a) (w 0xa64213877704e6 0x2e1405d80a50ac2 0x52c19d818b119a 0x11400e8003000a)) (q (w 0x2400784fb0022 0x2200ac0170016 0x5e00784fb0aca 0x140bf80011865) (w 0x2bc000c009003a 0x6c08088d88037 0x11400b87d90f9a 0x5400484fb0022)))) (q (q (q (w 0x56005800f02ba 0x125c0098e370345 0x11401787cd033e 0x2400a84fd0022) (w 0xdb475140118016 0x4e09482e30196 0x3fc012831d09b5 0x4c04f88d8802f)) (q (w 0x2c004804515d2 0x5427e81a1078e 0x1b0c3d288ba8027 0x4c07f801711ea) (w 0xf1c55885590662 0x21640d081d5080e 0x13f4022801d0022 0x46004800b002a))) (q (q (w 0x3c00281eb09f5 0x4444580611126 0x4e00580090006 0x3c36982f508c5) (w 0x4444880611126 0x164c00580090006 0x428a40138026 0x13ac4458639083e)) (q (w 0x5c42b1800f1122 0x4403088930026 0x185c004800b0006 0xc82000c00b003a) (w 0x40798029021a 0xcd45518d928013 0x1fec1f0806b0012 0x404c84f3094e))))) (q (q (q (q (w 0x264022804a8013 0x1faa005c0010012 0x370447582cb1c9a 0x235a007c0010d8a) (w 0x3cc3628dc10e36 0x54a007c001001e 0x3c27d84fd0a7e 0x246c42b400f8002)) (q (w 0x264004800b001e 0x2022004c001000e 0x12a005c001069a 0x39c17e400f8002) (w 0x1042008c00105b2 0x7cc113822108aa 0x4740ba401385a6 0x406580ef01c2))) (q (q (w 0x5e0b582e6802b 0xbf200dc00105f1 0x417d401d8002 0x8600082f6803f) (w 0x39a011c00101c1 0x407740258002 0xa600080fa804f 0x1b02015c0011271)) (q (w 0x4363402d8002 0xce00086c4805f 0x24ea01ac00105a9 0x439a40398002) (w 0xf6000873c8077 0x1eda020c0010465 0x429640478002 0x12e00085a28093)))) (q (q (q (w 0x175a027c0011009 0x41d440518002 0x15e000880680a7 0x11c202cc0011015) (w 0x439c405b8002 0x17e000883480bb 0x1fda031c00110f5 0x42e340678002)) (q (w 0x1be00088ea80d3 0x8ba038c00111d9 0x41b540738002 0x1de00087f880eb) (w 0x244a03cc0010add 0x448a407d8002 0x20e000891880ff 0x22d2043c001116d))) (q (q (w 0x42fc40898002 0x23600080bc8117 0x55a047c0010131 0x408d40918002) (w 0x2660008554812b 0x1fd204dc0010479 0x4075409d8002 0x29600080f2813f)) (q (w 0x2522053c001048d 0x407a40a98002 0x2c600081cc815b 0x75a003c001000d) (w 0x40e540b58002 0x36000800c816f 0x10da05dc0010389 0x40ad40bd8002)))))) (q (q (q (q (q (w 0x30e0008148817f 0xb2a062c0010311 0x423240c78002 0x33600082b88193) (w 0xa32068c0010221 0x421d40d38002 0x196000806481ab 0xd0a06bc0010541)) (q (w 0x7a444740018002 0x36e0dd88ac81b3 0x37644f80611145 0x45a06fc1b910ad) (w 0x2c401980670186 0x4e06280b10026 0x135405981eb1109 0x24032889310ba))) (q (q (w 0x2edc5eb805a8163 0x237406684f7017e 0x135401a803300ce 0xe3c058800b8016) (w 0xeda02dc0091122 0x134107851d00da 0x6bc0f08c050086 0x1c43f081170196)) (q (w 0x334322801f0076 0xcc4033806f11ba 0xd401981eb1706 0xf3426a80b3071e) (w 0x4c006805b0dfa 0x23c009860d000a 0x7c0f588a6803f 0x23426a80b3000a)))) (q (q (q (w 0x1bc65a87ea803f 0x2354456805b001a 0x120400a401f803e 0x2374293808b0b42) (w 0xe3c019806900ce 0x135406d80b3001a 0x6c402d800900c2 0x235a00ac4d5003e)) (q (w 0x7c00a88d500ca 0x23c1c7800a802b 0x123c0a74015802a 0x2bac00a401f8156) (w 0x222c0f580d8802b 0x3c002800902d6 0xa52002c01509f6 0x24002804382d6))) (q (q (w 0x362002c015001e 0x9940b5821705ea 0x54007808d0012 0x2122002c00512c2) (w 0x560028009000e 0x27c03980a31459 0x219c426808b0ad6 0x14019800700ce)) (q (w 0x2c42c4015802a 0x3c00a8005000e 0x215c30684ea8017 0x2426a800710a2) (w 0x260028013011a 0x24002800701bd 0x1654480090016 0x72004c48f0159))))) (q (q (q (q (w 0x2e0178029016e 0x45c012810f0115 0xbc01a80d10016 0xca405d8248801f) (w 0x45c011805f0042 0x2a5c0ed40138192 0x22c02480270076 0x140168001017e)) (q (w 0x4c024808e802b 0x8e05f800101a2 0x26c18a829b022d 0x43404f81910472) (w 0x23a012c0bf0002 0x1bf40868023002a 0x3445998012802b 0x1122011c0bf0002))) (q (q (w 0x5442588611136 0xa405b8020802b 0x70408b4021822e 0x9e06880bb016e) (w 0x52010c0830041 0xcac04c4015800e 0xce08680748053 0xc2c00e80b70739)) (q (w 0x33c05a81f5013a 0x13540228035015e 0x76047802d02d6 0x31c08480770091) (w 0x5ac00e888f01aa 0x3d1200ec015011e 0x231401a8d3f06da 0x142ce85631176)))) (q (q (q (w 0x7600e801505be 0x22400f828f1a7d 0x1aa00fc2b5006a 0x37f43e5801f0012) (w 0x12445c85e313ca 0x260028045018e 0x2bd408c80970949 0x10e400488c300ee)) (q (w 0x76c01f80370062 0x31c04a80470092 0x215c01c8035001a 0x742b1808f008a) (w 0x1400a816b00ae 0x2404288488013 0x29a004c01502d6 0xf402381db17d6))) (q (q (w 0x7e00280350056 0x2f400f8179009d 0x158c27f80a5006a 0x2400e80150056) (w 0x1c00a80090086 0x22e427088ba8013 0x24236401d800a 0xd6400c4009802a)) (q (w 0x2fc019807d0122 0x56004802d0dfa 0x6600288bb112e 0x135400e813513d9) (w 0x1400488bb0032 0x764f081168033 0x164c04780150101 0x1c01140158012)))))))) (q (q (q (q (q (w 0x8e022808e803f 0xcc437987790075 0x99402b86d70d22 0x340118a7d1706) (w 0x5400c81f109aa 0x1c1af808e8033 0x6600a801909aa 0x140f880231745)) (q (w 0x335200cc0150032 0x3c467b84d3014e 0x23c00280a509fa 0x52011c4d50012) (w 0x54011888f02d6 0x26004807f0032 0x8200ac0b70379 0x2374254401981a6))) (q (q (w 0x29400580471146 0x2401a802f001e 0x18400f80dc801f 0x3e004838f001e) (w 0x7e08b80531485 0x2c05281090115 0xa010c035005e 0x8406c80610d06)) (q (w 0x142f1838f001e 0xe2c0c1400f8012 0x38c00f4023806a 0x6f401d401f805e) (w 0xc1c02a84250176 0x17400f81f30616 0x8c01a802f0016 0x46348012803f)))) (q (q (q (w 0x235c01180d1001a 0x7c06e8009001e 0x178c2e0800f11ae 0x5ac0028009071e) (w 0x3c46b801f01b2 0x241c785e30b82 0x84030400f800a 0x322009c009118e)) (q (w 0xc1c084807b002a 0xd400981f50616 0x6f2009c38f001e 0x4400d811700aa) (w 0x230a00ac035005e 0x3c00988d70412 0xfaa007c0290012 0x1040f982ab0706))) (q (q (w 0x2c01d8011022e 0x216c06c80c1005e 0x460048035001e 0x284013805911b1) (w 0x22f446b86110006 0x24008800f10b6 0x2ec00a4011800a 0x7d4183830b084a)) (q (w 0x62005c0350016 0x2c2e0801f010e 0x24002801101b2 0x35c06980928017) (w 0x2c259806110ae 0x2e014800f0022 0x3e00480c10129 0x3c063804b011d))))) (q (q (q (w 0x3c14a80d8801f 0x46259800f8012 0x2e4047804900a1 0x30843e780bf004a) (w 0xc06e80db1732 0x3c46b88bd0c26 0x1400580090022 0x2a4031801c8027)) (q (w 0xdb46d387cf033e 0x34086800100e2 0xc06e885b09ee 0x4c46b88bd0c26) (w 0x3c008800b0012 0x1e446a4001800a 0x6000801100c2 0x3c0008017066a))) (w 0xe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h62 h64 h76 h81 h91 h92 h100 h120 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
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
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4001,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z985 u81 81),Z1810,(R Z2646 u123 123)⟩,⟨⟨Z247,Z4102,Z247,Z247⟩,(R u85 Z1156 85),(R u36 Z2016 36),(R u120 Z2898 120)⟩,⟨(R u15 Z525 15),(R Z1340 u92 92),(R u76 Z2268 76),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z785 15),Z1583,Z2414,Z3694⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,(R u37 Z1876 37),(R u120 Z2680 120)⟩,⟨⟨Z363,(R Z4131 u62 62),Z363,Z363⟩,Z1194,(R u57 Z2074 57),(R u121 Z2932 121)⟩,⟨(R u76 Z606 76),(R u85 Z1475 85),Z2333,Z3323⟩,⟨(R u76 Z822 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩⟩,⟨⟨⟨Z87,(R Z4048 u62 62),Z87,Z87⟩,(R u85 Z1064 85),(R u37 Z1907 37),Z2753⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1224 120),Z2152,(R u121 Z2979 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1524 u62 62),Z2368,Z3491⟩,⟨Z906,(R u101 (R u65 Z1692 65) 101),(R Z2537 u81 81),Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R Z2829 u56 56)⟩,⟨(R u76 Z488 76),Z1288,Z2201,(R u121 Z3132 121)⟩,⟨Z720,Z1545,Z2387,Z3598⟩,⟨Z936,Z1758,Z2593,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4011,(R u1 Z11 1),(R u1 Z11 1)⟩,Z995,(R Z1814 u100 100),Z2651⟩,⟨⟨Z288,Z4117,Z288,Z288⟩,(R u85 Z1166 85),(R Z2035 u56 56),(R u120 Z2908 120)⟩,⟨(R u91 (R u76 Z546 76) 91),(R (R (R u91 Z1390 91) u92 92) u123 123),(R u37 Z2284 37),(R (R Z3237 u59 59) u191 191)⟩,⟨Z792,(R u91 Z1592 91),(R Z2430 u79 79),Z3747⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4033,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u101 Z1889 101),Z2688⟩,⟨⟨Z401,Z4135,Z401,Z401⟩,(R Z1206 u56 56),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨(R (R u76 Z614 76) u92 92),(R u85 Z1487 85),Z2344,Z3351⟩,⟨(R u21 (R u1 Z842 1) 21),Z1646,Z2472,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1913 37),(R u120 Z2792 120)⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,(R u120 Z1228 120),Z2164,Z3052⟩,⟨Z684,Z1530,Z2372,Z3500⟩,⟨Z922,Z1712,(R (R Z2565 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4087,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R u120 Z2839 120)⟩,⟨(R u76 Z496 76),Z1305,(R Z2220 u123 123),(R u121 Z3144 121)⟩,⟨(R u15 Z729 15),Z1550,(R u15 Z2391 15),Z3613⟩,⟨(R Z957 u27 27),Z1765,(R (R Z2615 u59 59) u179 179),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1014 u28 28) u148 148),(R u36 Z1822 36),(R u36 Z2661 36)⟩,⟨⟨(R Z296 u69 69),(R Z4122 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),(R u120 Z2051 120),(R u57 Z2923 57)⟩,⟨(R u91 Z558 91),Z1447,(R Z2299 u173 173),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u76 Z814 76),Z1608,(R Z2434 u79 79),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z405,Z4140,Z405,Z405⟩,Z1216,Z2112,(R u121 Z2944 121)⟩,⟨(R u15 Z619 15),Z1500,Z2356,Z3385⟩,⟨Z894,(R Z1656 u128 128),(R Z2484 u128 128),Z3896⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4072,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1080 21),(R u101 Z1936 101),Z2796⟩,⟨⟨Z469,Z4160,Z469,Z469⟩,(R u57 Z1245 57),Z2168,(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨Z700,Z1537,Z2376,Z3517⟩,⟨Z926,(R u36 Z1727 36),Z2580,Z3941⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4092,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1130 21),(R u101 Z1988 101),Z2849⟩,⟨(R u76 Z500 76),(R (R Z1313 u58 58) u154 154),Z2252,(R Z3205 u128 128)⟩,⟨(R u15 Z736 15),Z1557,(R u15 Z2398 15),Z3651⟩,⟨Z969,(R u36 Z1773 36),Z2627,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4024,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2674 120)⟩,⟨⟨Z336,Z4126,Z336,Z336⟩,Z1187,(R Z2059 u100 100),(R u57 Z2927 57)⟩,⟨(R u76 Z598 76),(R u21 Z1462 21),(R u101 Z2317 101),Z3318⟩,⟨Z818,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1057 21),(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1220,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2975 121)⟩,⟨Z650,Z1511,Z2362,Z3445⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),Z2488,Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4077 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u101 Z1940 101),Z2806⟩,⟨⟨Z479,(R Z4167 u62 62),Z479,Z479⟩,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z714,Z1541,Z2382,Z3525⟩,⟨(R Z930 u81 81),Z1737,Z2589,Z3947⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4098,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R u120 Z2886 120)⟩,⟨Z504,(R Z1336 u92 92),(R u76 Z2259 76),Z3209⟩,⟨Z777,(R u15 Z1569 15),(R u15 Z2402 15),Z3666⟩,⟨(R u91 Z979 91),Z1785,(R Z2641 u123 123),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4003,(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,Z1811,Z2647⟩,⟨⟨(R Z272 u5 5),Z4114,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1157 85),(R u36 Z2022 36),(R u120 Z2901 120)⟩,⟨(R u15 Z530 15),(R u91 Z1379 91),(R Z2270 u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z786 15),(R u91 Z1584 91),Z2416,Z3742⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1034,(R u37 Z1879 37),Z2682⟩,⟨⟨Z372,Z4132,Z372,Z372⟩,Z1196,(R u57 Z2076 57),(R u121 Z2933 121)⟩,⟨(R u76 Z609 76),(R u85 Z1478 85),Z2336,Z3325⟩,⟨Z823,Z1634,Z2462,Z3824⟩⟩,⟨⟨⟨Z88,Z4049,Z88,Z88⟩,(R u85 Z1066 85),(R u37 Z1908 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u65 Z441 65),Z4151,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1225,Z2158,(R u121 Z2980 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1525 u62 62),Z2369,Z3495⟩,⟨Z908,(R u101 (R u65 Z1698 65) 101),Z2541,Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R Z2830 u56 56)⟩,⟨(R u76 Z489 76),Z1293,Z2214,(R u121 Z3137 121)⟩,⟨Z723,Z1546,Z2388,Z3601⟩,⟨Z943,(R Z1760 u100 100),Z2594,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4013 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1001,(R Z1815 u100 100),(R u36 Z2655 36)⟩,⟨⟨Z290,Z4118,Z290,Z290⟩,(R u85 Z1167 85),(R u120 Z2045 120),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u76 Z547 76),(R (R (R u91 Z1391 91) u92 92) u123 123),(R u37 Z2285 37),Z3257⟩,⟨Z793,(R u91 Z1597 91),(R Z2431 u79 79),Z3749⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u92 92),(R u101 Z1890 101),(R u120 Z2691 120)⟩,⟨⟨Z402,Z4136,Z402,Z402⟩,Z1213,(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨(R (R u76 Z615 76) u92 92),(R u85 Z1488 85),Z2347,Z3352⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1653 u92 92),Z2476,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R u101 Z1932 101),(R u120 Z2793 120)⟩,⟨⟨Z459,Z4157,Z459,Z459⟩,Z1229,Z2165,Z3092⟩,⟨Z690,Z1532,Z2373,Z3501⟩,⟨Z923,(R u36 Z1723 36),(R (R Z2566 u58 58) u178 178),Z3915⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4088,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u120 Z2840 120)⟩,⟨(R u76 Z497 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2221 u123 123),(R u121 Z3150 121)⟩,⟨(R u15 Z730 15),Z1551,(R u15 Z2392 15),Z3635⟩,⟨(R Z962 u27 27),(R u36 Z1770 36),(R (R Z2616 u59 59) u179 179),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1015 u28 28) u148 148),(R u36 Z1824 36),Z2662⟩,⟨⟨(R Z298 u69 69),Z4123,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),Z2052,(R u57 Z2924 57)⟩,⟨(R u76 Z592 76),(R u21 Z1449 21),(R u101 Z2304 101),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u76 Z815 76),Z1614,Z2435,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,(R u120 Z1217 120),Z2117,(R (R u121 Z2945 121) u123 123)⟩,⟨(R u15 Z621 15),Z1501,Z2358,Z3388⟩,⟨Z896,(R (R Z1657 u92 92) u128 128),(R Z2485 u128 128),Z3898⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4073,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),(R u101 Z1937 101),Z2797⟩,⟨⟨Z476,Z4161,Z476,Z476⟩,(R Z1256 u27 27),Z2169,(R (R Z3102 u92 92) u123 123)⟩,⟨Z705,Z1538,Z2377,Z3519⟩,⟨Z927,(R u36 Z1728 36),Z2583,Z3943⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4093,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1131 21),(R u101 Z1995 101),Z2850⟩,⟨(R u76 Z501 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u76 Z2253 76),(R Z3206 u128 128)⟩,⟨(R u15 Z743 15),(R u15 Z1561 15),Z2399,Z3661⟩,⟨(R u91 Z970 91),(R u36 Z1774 36),Z2630,Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4025,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1021,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2675⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4127,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1188,Z2064,(R u57 Z2928 57)⟩,⟨(R u76 Z600 76),(R u21 Z1464 21),Z2325,Z3319⟩,⟨Z819,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z429 u137 137),(R Z4146 u62 62),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u120 Z1221 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2976 121)⟩,⟨Z654,Z1512,Z2365,Z3446⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4078,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),Z2823⟩,⟨(R Z480 u12 12),(R u121 (R u91 Z1274 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z715,Z1542,Z2383,Z3551⟩,⟨(R Z932 u81 81),Z1755,Z2590,Z3948⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4099 u62 62),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1141 21),(R u101 Z1999 101),(R u120 Z2888 120)⟩,⟨Z505,(R Z1337 u92 92),Z2261,(R Z3210 u128 128)⟩,⟨(R u15 Z779 15),(R u15 Z1573 15),Z2409,Z3668⟩,⟨(R u91 Z980 91),Z1791,(R Z2642 u123 123),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4005,(R u1 Z7 1),(R u1 Z7 1)⟩,Z990,(R Z1812 u100 100),Z2649⟩,⟨⟨Z284,Z4115,Z284,Z284⟩,(R u85 Z1158 85),(R u36 Z2024 36),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u91 (R u76 Z541 76) 91),(R u91 Z1384 91),Z2276,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z787 15),(R u91 Z1586 91),Z2420,Z3743⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4031,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1036 u92 92),(R u37 Z1885 37),(R u120 Z2684 120)⟩,⟨⟨(R Z376 u136 136),Z4133,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1199,(R u57 Z2080 57),(R u121 Z2934 121)⟩,⟨(R (R u76 Z612 76) u92 92),(R u85 Z1481 85),Z2340,Z3327⟩,⟨(R Z827 u79 79),Z1635,Z2465,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4065,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),(R u37 Z1910 37),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z443 65),(R Z4152 u62 62),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1226 120),Z2160,(R u121 Z2981 121)⟩,⟨Z671,Z1527,Z2370,Z3496⟩,⟨Z920,(R u101 (R u65 Z1703 65) 101),(R (R Z2562 u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨Z139,Z4085,Z139,Z139⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R u120 Z2837 120)⟩,⟨Z491,Z1294,(R Z2217 u123 123),(R u121 Z3138 121)⟩,⟨(R u15 Z727 15),Z1547,(R u15 Z2389 15),Z3604⟩,⟨Z946,(R Z1761 u100 100),Z2600,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1011 u28 28) u148 148),(R u36 Z1819 36),Z2656⟩,⟨⟨Z291,Z4119,Z291,Z291⟩,(R u85 Z1168 85),Z2046,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u91 (R u76 Z548 76) 91),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u37 Z2287 37),(R (R Z3258 u123 123) u128 128)⟩,⟨Z797,(R Z1603 u79 79),(R Z2432 u79 79),Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u92 92),(R u101 Z1891 101),(R Z2697 u100 100)⟩,⟨⟨Z403,Z4138,Z403,Z403⟩,Z1214,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨(R (R u76 Z616 76) u92 92),(R u85 Z1493 85),(R Z2353 u62 62),Z3357⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1654 u92 92) u128 128),(R Z2482 u128 128),Z3871⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4070,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R u120 Z2794 120)⟩,⟨⟨Z465,(R Z4158 u62 62),Z465,Z465⟩,Z1235,Z2166,(R (R Z3099 u123 123) u128 128)⟩,⟨(R Z692 u142 142),Z1533,Z2374,Z3505⟩,⟨Z924,(R u36 Z1724 36),(R (R Z2567 u58 58) u178 178),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4089,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1128,(R u101 Z1986 101),(R u120 Z2841 120)⟩,⟨(R u76 Z498 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2222 u123 123),Z3193⟩,⟨(R u15 Z731 15),Z1553,Z2394,Z3644⟩,⟨(R u91 Z967 91),(R u36 Z1771 36),(R (R Z2618 u59 59) u179 179),(R Z3959 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4021,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R u36 Z1831 36),(R u36 Z2663 36)⟩,⟨⟨(R u15 Z305 15),Z4124,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1180,(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨(R u76 Z595 76),(R u21 Z1452 21),(R u101 Z2307 101),(R Z3263 u123 123)⟩,⟨(R u76 Z816 76),Z1620,Z2437,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1050 21),(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1218 120),Z2124,(R u121 Z2973 121)⟩,⟨(R u15 Z622 15),Z1503,Z2359,Z3412⟩,⟨Z897,(R (R Z1658 u92 92) u128 128),(R Z2486 u128 128),Z3900⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4074,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),(R u101 Z1938 101),Z2798⟩,⟨⟨Z477,(R Z4165 u62 62),Z477,Z477⟩,(R u121 (R u91 Z1265 91) 121),Z2170,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨Z709,Z1539,Z2379,Z3521⟩,⟨Z928,Z1729,Z2586,Z3944⟩⟩,⟨⟨⟨Z173,Z4094,Z173,Z173⟩,(R u21 Z1132 21),(R u101 Z1996 101),Z2851⟩,⟨Z502,Z1331,Z2255,(R Z3207 u128 128)⟩,⟨(R (R u15 Z745 15) u143 143),Z1562,(R u15 Z2400 15),Z3663⟩,⟨(R u91 Z971 91),(R u36 Z1775 36),Z2636,Z3987⟩⟩⟩,⟨⟨⟨⟨Z35,Z4026,Z35,Z35⟩,Z1022,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2677⟩,⟨⟨(R Z349 u69 69),Z4128,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1190,(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z602 76),(R u21 Z1467 21),Z2329,Z3321⟩,⟨(R u76 Z820 76),(R (R Z1630 u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),Z1905,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1514,Z2366,Z3471⟩,⟨Z903,(R u37 (R u1 Z1677 1) 37),Z2511,Z3905⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1105 85),Z1958,Z2824⟩,⟨(R Z481 u12 12),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨Z718,Z1543,Z2385,Z3559⟩,⟨(R Z933 u81 81),Z1756,Z2591,Z3950⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4100 u62 62),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R u120 Z2889 120)⟩,⟨Z510,(R Z1338 u92 92),(R u76 Z2262 76),Z3211⟩,⟨(R u15 Z780 15),(R Z1575 u27 27),Z2411,Z3670⟩,⟨Z981,Z1808,(R Z2644 u123 123),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,Z992,(R Z1813 u100 100),(R u36 Z2650 36)⟩,⟨⟨Z287,Z4116,Z287,Z287⟩,(R u85 Z1159 85),(R u36 Z2029 36),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u76 Z542 76),(R (R (R u91 Z1389 91) u92 92) u123 123),(R u37 Z2278 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z791,Z1588,Z2425,Z3746⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4032 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1037 u92 92),(R u37 (R Z1888 u5 5) 37),(R u120 Z2686 120)⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,(R Z1205 u56 56),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨(R u76 Z613 76),(R u85 Z1482 85),Z2342,Z3328⟩,⟨(R u21 (R u1 Z836 1) 21),Z1640,Z2470,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4066,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1073 85),(R u37 Z1911 37),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1227 120),Z2161,(R u121 Z2982 121)⟩,⟨Z678,Z1529,Z2371,Z3498⟩,⟨Z921,(R u101 (R u65 Z1704 65) 101),(R (R Z2563 u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u120 Z2838 120)⟩,⟨Z495,Z1296,(R Z2219 u123 123),(R u121 Z3143 121)⟩,⟨(R u15 Z728 15),Z1548,Z2390,Z3609⟩,⟨Z955,(R Z1762 u100 100),Z2613,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4017,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1013 u28 28) u148 148),(R u36 Z1821 36),(R u36 Z2657 36)⟩,⟨⟨(R Z295 u69 69),Z4121,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1169 85),(R u120 Z2047 120),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u91 Z554 91),(R (R u91 Z1393 91) u123 123),(R u37 Z2296 37),(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z803 u12 12),Z1606,(R Z2433 u79 79),Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u92 92),(R u101 Z1892 101),Z2700⟩,⟨⟨Z404,(R Z4139 u62 62),Z404,Z404⟩,(R u120 Z1215 120),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨(R (R u76 Z617 76) u92 92),Z1496,(R Z2354 u62 62),Z3375⟩,⟨Z883,(R (R Z1655 u92 92) u128 128),Z2483,Z3872⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u120 Z2795 120)⟩,⟨⟨Z466,(R Z4159 u62 62),Z466,Z466⟩,(R u57 Z1242 57),Z2167,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨(R Z697 u142 142),Z1536,Z2375,Z3506⟩,⟨Z925,(R u36 Z1726 36),Z2579,Z3917⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4090,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1129,(R u101 Z1987 101),(R u120 Z2842 120)⟩,⟨(R u76 Z499 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,Z3204⟩,⟨(R u15 Z733 15),(R u15 Z1556 15),(R u15 Z2395 15),Z3645⟩,⟨Z968,(R u36 Z1772 36),(R (R Z2619 u59 59) u179 179),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4023,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1018,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u36 Z2667 36)⟩,⟨⟨(R Z323 u5 5),Z4125,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1182,(R u120 Z2057 120),(R u57 Z2926 57)⟩,⟨(R u76 Z596 76),(R u21 Z1456 21),(R u101 Z2311 101),Z3317⟩,⟨Z817,(R (R Z1627 u28 28) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1053 21),(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z414 1),Z4143,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1219,Z2135,(R u121 Z2974 121)⟩,⟨(R Z643 u5 5),Z1506,Z2361,Z3420⟩,⟨Z898,Z1659,(R Z2487 u128 128),Z3901⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u101 Z1939 101),Z2804⟩,⟨⟨Z478,Z4166,Z478,Z478⟩,(R u121 Z1268 121),Z2188,Z3105⟩,⟨Z713,Z1540,Z2380,Z3524⟩,⟨Z929,Z1732,Z2588,Z3946⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4097,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1133 21),(R u101 Z1997 101),Z2858⟩,⟨Z503,(R Z1335 u92 92),(R u76 Z2256 76),(R Z3208 u128 128)⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1563 15),(R u15 Z2401 15),Z3665⟩,⟨Z972,Z1782,Z2639,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1025,(R u37 Z1873 37),(R u120 Z2678 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4130,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1193,(R u57 Z2070 57),(R u121 Z2931 121)⟩,⟨(R u76 Z604 76),(R Z1470 u157 157),Z2330,Z3322⟩,⟨(R u76 Z821 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4047,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1223 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2978 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1517,Z2367,Z3488⟩,⟨Z904,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3907⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4082,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u37 Z1959 37),Z2826⟩,⟨(R u76 Z486 76),(R u121 Z1280 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3129 u62 62)⟩,⟨Z719,Z1544,(R u15 Z2386 15),Z3560⟩,⟨(R Z934 u81 81),Z1757,Z2592,Z3951⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4101,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1144 21),Z2011,(R u120 Z2892 120)⟩,⟨Z512,Z1339,(R u76 Z2265 76),Z3231⟩,⟨(R u15 Z781 15),(R u91 Z1580 91),Z2413,Z3690⟩,⟨(R u91 Z982 91),Z1809,(R Z2645 u123 123),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
