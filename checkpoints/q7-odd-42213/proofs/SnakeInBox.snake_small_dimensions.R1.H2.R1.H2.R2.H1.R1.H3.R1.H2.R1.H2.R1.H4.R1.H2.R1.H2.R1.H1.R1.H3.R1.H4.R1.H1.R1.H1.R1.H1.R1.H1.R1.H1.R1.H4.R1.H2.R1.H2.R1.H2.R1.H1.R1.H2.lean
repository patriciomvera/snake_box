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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658213859356) (lf 57349) (lf 57349)) (lf 25841275035655) (lf 6912925767) (lf 486445941139210276)) (node (node (lf 92918464454789) (lf 15435874371) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 14027448519) (lf 1957999)) (node (lf 12147925139) (lf 33538661834789) (lf 51682885550102) (lf 17114816699)) (node (lf 4228128795) (lf 1564735) (lf 1008927827197264028) (lf 3326257))) (node (node (node (lf 2483101701) (lf 15435874339) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 5436383241) (lf 495453140528185382)) (node (node (lf 918828892453707908) (lf 139652204838996) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 6510223377) (lf 16040927441)) (node (lf 1237015) (lf 12819259559) (lf 136904298930391) (lf 69826371108926)) (node (lf 6509830161) (lf 1144019871287689390) (lf 69825364418639) (lf 3244363))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957412) (lf 1794243) (lf 7047274537)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 102157552558725185994768402) (lf 2056437)) (node (lf 10805747849) (lf 16845873339) (lf 14832853203) (lf 3350935)) (node (lf 123708011454609) (lf 869299194305052832) (lf 53332690051105) (lf 3309933))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 15906480325) (lf 893035)) (node (lf 14161207443) (lf 12953460905) (lf 414377900465750036) (lf 16443416757)) (node (lf 119859250946194) (lf 4094074925) (lf 53332555702301) (lf 3260709)) (node (lf 88255274414894044026257412) (lf 6778691653) (lf 1013431976714764448) (lf 13087408144)))) (node (node (node (node (lf 548871) (lf 10469859356) (lf 548871) (lf 548871)) (lf 10847144907794593103878) (lf 47834057990151) (lf 9003074085041039229092)) (node (node (lf 1155085) (lf 1925315) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 14966972615) (lf 13503516619794991923246)) (node (lf 117110136283283) (lf 32988906012708) (lf 122610110881943) (lf 8255152189)) (node (lf 6375612439) (lf 69823350956079) (lf 53332690034775) (lf 3326269))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 3837138962656239321096) (lf 57179973910536) (lf 131407143297191)) (node (node (lf 113809185431687) (lf 14362173526) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 14027448465) (lf 130857723297968)) (node (lf 14429642899) (lf 12752142502) (lf 15101272277) (lf 140204511707326)) (node (lf 53330676293661) (lf 35738289143856) (lf 105785658228184424664186958) (lf 3211601))) (node (node (node (lf 4764803079) (lf 116560312827956) (lf 4764803079) (lf 4764803079)) (lf 1044931881915941000) (lf 5436448837) (lf 8121032745)) (node (node (lf 7674638256168252833928) (lf 15772467302) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 14698602707) (lf 2056419)) (node (lf 87970997764232) (lf 1548349) (lf 14967070875) (lf 3326223)) (node (lf 417827) (lf 565315) (lf 436900847076114464) (lf 3285391))) (node (node (node (lf 1122313) (lf 12885778496) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 15906480269) (lf 1941739)) (node (lf 29139004465171) (lf 1466419) (lf 134705007206597) (lf 16712106216)) (node (lf 51129505521685) (lf 106115557187765) (lf 6241820701) (lf 3227943)) (node (lf 99517145063557) (lf 55531042021381) (lf 1859683) (lf 125353990062096)))) (node (node (node (node (lf 1204357) (lf 11274616867) (lf 1204357) (lf 1204357)) (lf 11342766215) (lf 118211393151111) (lf 9003074085041038983332)) (node (node (lf 86321394720901) (lf 17047249022) (lf 86321394720901) (lf 86321394720901)) (lf 3288719375) (lf 14966972559) (lf 16040911023)) (node (lf 12147925125) (lf 32988905898004) (lf 999917878962176198) (lf 8188035132)) (node (lf 6375858199) (lf 11732696719620923932718) (lf 69825498701911) (lf 3227973))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 97318121824421) (lf 12175328519692063703106) (lf 1071984270166769830)) (node (node (lf 44533509398543) (lf 125359358771296) (lf 44533509398543) (lf 44533509398543)) (lf 16040452239) (lf 15101206673) (lf 129757943038128)) (node (lf 14429642899) (lf 104465551376534) (lf 1794139) (lf 3162371)) (node (lf 12953329821) (lf 35738154827808) (lf 140202833862871) (lf 3318163))) (node (node (node (lf 4765048839) (lf 126455917625396) (lf 4765048839) (lf 4765048839)) (lf 385059) (lf 7315497029) (lf 15638257833)) (node (node (lf 3422724115) (lf 16644923512) (lf 3422724115) (lf 3422724115)) (lf 11879702673) (lf 1744981) (lf 1859763)) (node (lf 118757994446984) (lf 4094124061) (lf 53332555816989) (lf 3293461)) (node (lf 55528357437477) (lf 1614019) (lf 123710025212065) (lf 3187075))) (node (node (node (lf 1140924421) (lf 14227767363) (lf 1140924421) (lf 1140924421)) (lf 7315234853) (lf 6376005711) (lf 1941613)) (node (lf 46731190509573) (lf 11289668610479358230546) (lf 9002984002601856041108) (lf 2056315)) (node (lf 103914386186381) (lf 106115557138589) (lf 123709890977949) (lf 3195179)) (node (lf 125906229502117) (lf 125907840311429) (lf 1053968771944571074) (lf 139647641436176)))) (node (node (node (node (lf 1597587) (lf 14227767331) (lf 1597587) (lf 1597587)) (lf 15503581351) (lf 1035941177349128326) (lf 61029808136231)) (node (node (lf 112711552868493) (lf 126458065109076) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 5436465169) (lf 140203773452463)) (node (lf 117108525670533) (lf 1098981675319574676) (lf 999917328870719638) (lf 69826438225983)) (node (lf 2214830097) (lf 17114341567) (lf 8523620447) (lf 3227975))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 1925325) (lf 7047274597)) (node (node (lf 2951623176328392572936) (lf 136354475212896) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 35737416622097) (lf 6107603027) (lf 811091)) (node (lf 14563860629) (lf 4501284810151336230938) (lf 6376087635) (lf 3252619)) (node (lf 123708011454621) (lf 106115557105825) (lf 1008928926708973774) (lf 3309923))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 14027432133) (lf 136904835899561)) (node (lf 12013707411) (lf 106114751766673) (lf 51132995510293) (lf 16712114389)) (node (lf 10404369013426366930962) (lf 35738221912093) (lf 53332555767885) (lf 3326241)) (node (lf 55528894341157) (lf 1613893) (lf 123709890961617) (lf 92368640737296))) (node (node (node (lf 9731907719) (lf 15033172035) (lf 9731907719) (lf 9731907719)) (lf 11879686285) (lf 5302181903) (lf 15906676941)) (node (lf 10182981046450943836164) (lf 1532083) (lf 52232641470535) (lf 8523833435)) (node (lf 8117288054694580748428) (lf 864795044787683484) (lf 123709890863261) (lf 3326251)) (node (lf 1026915284316102788) (lf 1026937276495052932) (lf 59930162274341) (lf 105563585773596))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 5839052807) (lf 128108474179749)) (node (node (lf 11342520453) (lf 15436636262) (lf 11342520453) (lf 11342520453)) (lf 12684992653) (lf 14966989007) (lf 69826438291535)) (node (lf 14295408787) (lf 33538661834773) (lf 423386199232135190) (lf 16846119099)) (node (lf 6375612443) (lf 4362592315) (lf 995415378645057692) (lf 3277107))) (node (node (node (lf 4630585349) (lf 1925155) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 57179973926980) (lf 495452590436827174)) (node (node (lf 1140973575) (lf 123159664394326) (lf 1140973575) (lf 1140973575)) (lf 11879702671) (lf 12396644407632502292496) (lf 16040927409)) (node (lf 5838659603) (lf 12819259543) (lf 15101272279) (lf 140204578693311)) (node (lf 6510092321) (lf 1581121) (lf 6376054863) (lf 3293515))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 1925339) (lf 8121032805)) (node (node (lf 7674638247921714299016) (lf 136354743648356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11215841098488869093392) (lf 14430150867) (lf 2007267)) (node (lf 14563942549) (lf 12819325083) (lf 16846135515) (lf 3211529)) (node (lf 1008911880453062800) (lf 106115624206496) (lf 53332622934096) (lf 3342701))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 13758931085) (lf 909419)) (node (lf 12013756563) (lf 11879653521) (lf 50583239688212) (lf 2039929)) (node (lf 1286173) (lf 4094074909) (lf 6510321693) (lf 3309861)) (node (lf 99517413531813) (lf 5704818693) (lf 1013431976714698912) (lf 116557896908816)))) (node (node (node (node (lf 286739) (lf 15771861020) (lf 286739) (lf 286739)) (lf 11745435815) (lf 56630687883271) (lf 8707908163813707907236)) (node (node (lf 15944059559941) (lf 16643981379) (lf 15944059559941) (lf 15944059559941)) (lf 1433647) (lf 16040714439) (lf 13503584176538449985582)) (node (lf 10537312389) (lf 32988906012692) (lf 119311441649815) (lf 7315628093)) (node (lf 6375612431) (lf 8523358271) (lf 69825498701915) (lf 3277119))) (node (node (node (lf 4630814725) (lf 105564391079976) (lf 4630814725) (lf 4630814725)) (lf 468396903785332744) (lf 647245) (lf 1071984270166999238)) (node (node (lf 113811198713999) (lf 15772336214) (lf 113811198713999) (lf 113811198713999)) (lf 16040452263) (lf 15101206733) (lf 1071986469257216176)) (node (lf 1237127) (lf 12752142486) (lf 16711885013) (lf 140204511576254)) (node (lf 53330676293649) (lf 35738289143840) (lf 123710025195735) (lf 3293521))) (node (node (node (lf 4764852231) (lf 117659824472116) (lf 4764852231) (lf 4764852231)) (lf 385069) (lf 6241787981) (lf 15638257893)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 11879702697) (lf 14430134419) (lf 2056403)) (node (lf 972865490509791368) (lf 35738222026805) (lf 1810525) (lf 3178773)) (node (lf 811043) (lf 581699) (lf 53332622835744) (lf 3309935))) (node (node (node (lf 22541129293831) (lf 15772155968) (lf 22541129293831) (lf 22541129293831)) (lf 4094042157) (lf 8707854109071898083468) (lf 1958123)) (node (lf 46731190509587) (lf 3959857203) (lf 9003002018649834406084) (lf 16712106200)) (node (lf 51131384569877) (lf 106115557187741) (lf 6241755165) (lf 3309863)) (node (lf 125906229469349) (lf 97926681115943859833552900) (lf 6913040483) (lf 126453501706256)))) (node (node (node (node (lf 1597573) (lf 12080021539) (lf 1597573) (lf 1597573)) (lf 15503532199) (lf 127008023044231) (lf 1892455)) (node (node (lf 95117487743109) (lf 117661971955796) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 16040714383) (lf 17114718415)) (node (lf 14295408773) (lf 99517816152213) (lf 999917878962176150) (lf 67077457805372)) (node (lf 279240770828025870) (lf 12953575611) (lf 6510338135) (lf 3293509))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 1695949) (lf 1071983720075411622)) (node (node (lf 44532435656713) (lf 126458870415456) (lf 44532435656713) (lf 44532435656713)) (lf 1450033) (lf 1008921229322190992) (lf 1007715)) (node (lf 14429642887) (lf 4228358203) (lf 6376104027) (lf 3187075)) (node (lf 15100813469) (lf 106115691421873) (lf 140202833862863) (lf 3342687))) (node (node (node (lf 2582715319200744800263) (lf 12080472116) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 483375) (lf 7315628109) (lf 136904835915945)) (node (node (lf 5570207763) (lf 17046683755) (lf 5570207763) (lf 5570207763)) (lf 106114751766697) (lf 51132995625029) (lf 1728691)) (node (lf 118757994430600) (lf 35738221977645) (lf 6241869909) (lf 3326229)) (node (lf 29139809902597) (lf 1630403) (lf 123710025179345) (lf 3219847))) (node (node (node (lf 2751537157) (lf 14228676692) (lf 2751537157) (lf 2751537157)) (lf 7315365933) (lf 7449747535) (lf 7315693645)) (node (lf 46732801187861) (lf 1482931) (lf 9003002017000365523092) (lf 1040507)) (node (lf 103914386137229) (lf 106115557073053) (lf 121510733455517) (lf 3244331)) (node (lf 125905692565637) (lf 125908377182341) (lf 1876069) (lf 10469269532)))) (node (node (node (node (lf 106662426886276) (lf 14362001443) (lf 106662426886276) (lf 106662426886276)) (lf 15503515783) (lf 5436399685) (lf 495453140528414790)) (node (node (lf 112710479093893) (lf 14227955796) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 53331750412305) (lf 140203773255855)) (node (lf 117110136348821) (lf 1098977826827436180) (lf 123709622509781) (lf 69827176546398)) (node (lf 4362346525) (lf 140200686117039) (lf 69825364451415) (lf 3342663))) (node (node (node (lf 13221601413) (lf 11275165736) (lf 13221601413) (lf 13221601413)) (lf 128104447402121) (lf 1695939) (lf 57731273498665)) (node (node (lf 2951695233922430500872) (lf 139653010145376) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 35737416605737) (lf 5704933395) (lf 811059)) (node (lf 10805764233) (lf 12819341499) (lf 8255135771) (lf 3260675)) (node (lf 12953329809) (lf 869299194305052832) (lf 1144037465621479630) (lf 3342691))) (node (node (node (lf 13355786375) (lf 12885450816) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 14832771277) (lf 16712016041)) (node (lf 14161191059) (lf 12953460909) (lf 50583239802948) (lf 16712114357)) (node (lf 102814874558611) (lf 4362575917) (lf 6510321749) (lf 3178789)) (node (lf 55528894275589) (lf 5704884293) (lf 123709890896033) (lf 98965710602256))) (node (node (node (lf 92918464454791) (lf 15033983072) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 7449862223) (lf 15906676909)) (node (lf 10182981059645553156114) (lf 1466515) (lf 51682885648454) (lf 8523833403)) (node (lf 8117414157133615939732) (lf 864795044787617948) (lf 121510330736797) (lf 3178801)) (node (lf 1026919682362613892) (lf 1630279) (lf 486445941139456068) (lf 10469531676))))) (node (node (node (node (node (lf 548869) (lf 125354795368476) (lf 548869) (lf 548869)) (lf 56627600613383) (lf 6912794631) (lf 130307497435301)) (node (node (lf 11342585993) (lf 1925187) (lf 11342585993) (lf 11342585993)) (lf 15906349229) (lf 16040730831) (lf 69826438291503)) (node (lf 99516339626131) (lf 29140480991253) (lf 119311441748119) (lf 8255283293)) (node (lf 2214780943) (lf 69823350956091) (lf 1008927826794610844) (lf 3309875))) (node (node (node (lf 2483134469) (lf 16643981347) (lf 2483134469) (lf 2483134469)) (lf 26940786647049) (lf 57179302821896) (lf 131407277777063)) (node (node (lf 5301739535) (lf 125358687682646) (lf 5301739535) (lf 5301739535)) (lf 16040468655) (lf 15101206735) (lf 15638077617)) (node (lf 5838659591) (lf 12013854871) (lf 16711885015) (lf 140203773386943)) (node (lf 35736342732817) (lf 35738221944865) (lf 8523604055) (lf 3342667))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (lf 1044928033423917192) (lf 1053962173398220994) (lf 66527500738601)) (node (node (lf 7674638256168252850316) (lf 139653278580836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215908654132681342992) (lf 14698586323) (lf 2007251)) (node (lf 14563844233) (lf 16845889723) (lf 14832853147) (lf 3293449)) (node (lf 303139) (lf 106115489988768) (lf 436900847076114464) (lf 3211631))) (node (node (node (lf 13356032135) (lf 125357211287616) (lf 13356032135) (lf 13356032135)) (lf 128655344124076) (lf 15906611405) (lf 876643)) (node (lf 7748434236364146507923) (lf 12953460881) (lf 121510330785941) (lf 136905641238745)) (node (lf 33537319477275) (lf 4094009373) (lf 6241820749) (lf 3326245)) (node (lf 95119098552453) (lf 6778560517) (lf 1013431976446263456) (lf 117657408552976)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349911810076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 98531217821735768159698950) (lf 9003056068993060733092)) (node (node (lf 42333143965709) (lf 16644595832) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 13893165199) (lf 17114718439)) (node (lf 12147990677) (lf 29140413874196) (lf 118211661586583) (lf 8188166236)) (node (lf 6375858209) (lf 8523341883) (lf 6510338139) (lf 3350935))) (node (node (node (lf 2508919334607006007301) (lf 11274838056) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 468400752277372936) (lf 745549) (lf 1071984270166999206)) (node (node (lf 113261375774854) (lf 136353804124246) (lf 113261375774854) (lf 113261375774854)) (lf 12819226767) (lf 123709085556881) (lf 130857723101360)) (node (lf 14429642887) (lf 11946737814) (lf 16711950553) (lf 140203706269886)) (node (lf 10625756967207516209168) (lf 292768064666468384) (lf 140202833862875) (lf 3162451))) (node (node (node (lf 2617434119) (lf 123157382692916) (lf 2617434119) (lf 2617434119)) (lf 368675) (lf 7315529805) (lf 128108608659625)) (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 14698569875) (lf 2056371)) (node (lf 118757994446996) (lf 4362575931) (lf 53332555817045) (lf 3227925)) (node (lf 1351717) (lf 680003) (lf 53332488618016) (lf 3342703))) (node (node (node (lf 1140924423) (lf 136352327729216) (lf 1140924423) (lf 1140924423)) (lf 7315267629) (lf 1695823) (lf 1925347)) (node (lf 46732801122323) (lf 3557187603) (lf 8117540287063797563540) (lf 136905574121688)) (node (lf 2213753419977885646860) (lf 103916399665309) (lf 105180088500219139439820828) (lf 3326247)) (node (lf 125905424130181) (lf 125908377247941) (lf 106993846205060452603936802) (lf 15771762704)))) (node (node (node (node (lf 1204359) (lf 12885426211) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 1035945575865442498) (lf 61029942616135)) (node (node (lf 95118293082253) (lf 123159530176596) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 1712209) (lf 17114718383)) (node (lf 14295670933) (lf 846776247694688404) (lf 972895731106496662) (lf 7248511036)) (node (lf 423372451980984334) (lf 140200686117051) (lf 69825498701903) (lf 3342661))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 1679555) (lf 1908841)) (node (node (lf 44533509398537) (lf 15033262176) (lf 44533509398537) (lf 44533509398537)) (lf 35737416622121) (lf 1728595) (lf 1007699)) (node (lf 10805764245) (lf 4094124059) (lf 6241869907) (lf 3195139)) (node (lf 106113677893777) (lf 106115691421857) (lf 140202699612375) (lf 3162467))) (node (node (node (lf 9597689991) (lf 15772057652) (lf 9597689991) (lf 9597689991)) (lf 876603) (lf 7315496973) (lf 16712016101)) (node (node (lf 3422740499) (lf 17047576702) (lf 3422740499) (lf 3422740499)) (lf 97318390276241) (lf 51132995624981) (lf 1126034062429536434)) (node (lf 3959660571) (lf 35738221977629) (lf 51133398294557) (lf 3326235)) (node (lf 55528894308389) (lf 1728707) (lf 123710025179297) (lf 85771570872336))) (node (node (node (lf 2751602697) (lf 14362001475) (lf 2751602697) (lf 2751602697)) (lf 11879686309) (lf 6375989319) (lf 7315693613)) (node (lf 46732801122309) (lf 12550840499) (lf 9003002018649834291348) (lf 1007707)) (node (lf 121506572181645) (lf 103915996946589) (lf 123709890928845) (lf 3260715)) (node (lf 125906229436549) (lf 954875284410613892) (lf 59930162520101) (lf 92369446043676)))) (node (node (node (node (lf 1089541) (lf 15033172003) (lf 1089541) (lf 1089541)) (lf 1035923583082487942) (lf 7047012421) (lf 495453140528414758)) (node (node (lf 112711552966797) (lf 15772319828) (lf 112711552966797) (lf 112711552966797)) (lf 4058562945784431820814) (lf 6510223437) (lf 9372022478413690945710)) (node (lf 117110136283269) (lf 9002857884217955877012) (lf 136903762043093) (lf 69827176546366)) (node (lf 6509830173) (lf 17114325179) (lf 6376087639) (lf 3162443))) (node (node (node (lf 11074183301) (lf 15771959336) (lf 11074183301) (lf 11074183301)) (lf 128104447385737) (lf 1794255) (lf 8121032807)) (node (node (lf 114908697043081) (lf 126459138850916) (lf 114908697043081) (lf 114908697043081)) (lf 26941055115281) (lf 6107619411) (lf 679987)) (node (lf 14563942551) (lf 12685107379) (lf 4501428942933745877018) (lf 3293443)) (node (lf 15100813457) (lf 106115624304816) (lf 1843297) (lf 3178861))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 15906513101) (lf 1117020816129425576)) (node (lf 10403111059) (lf 11879686289) (lf 50583239802900) (lf 16443547861)) (node (lf 120407060603027) (lf 4362575901) (lf 53332555767837) (lf 3195173)) (node (lf 88253503491431971867082756) (lf 6778626117) (lf 1013431976714764496) (lf 105562780467216))) (node (node (node (lf 11342520455) (lf 15301640259) (lf 11342520455) (lf 11342520455)) (lf 12684992677) (lf 7449731087) (lf 15906480301)) (node (lf 10182981059645083369476) (lf 12550824083) (lf 51682885648406) (lf 8255135803)) (node (lf 8117414157133615939724) (lf 851282596235411612) (lf 1008927827197329612) (lf 3211569)) (node (lf 1026919682631049348) (lf 5839118407) (lf 486445941139456036) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 10846892702916925472774) (lf 56630687948871) (lf 9003074085041039229124)) (node (node (lf 756683911430455428) (lf 1597547) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218125) (lf 14027448463) (lf 13503584176538450182222)) (node (lf 117108525670547) (lf 33538661720085) (lf 122610110881991) (lf 8255283261)) (node (lf 4228128791) (lf 4362592303) (lf 1826911) (lf 3178813))) (node (node (node (lf 2483200005) (lf 17046683683) (lf 2483200005) (lf 2483200005)) (lf 468400752277372964) (lf 57179973926920) (lf 128108608413863)) (node (node (lf 9961593105863934074886) (lf 126458199326806) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226791) (lf 123709085573265) (lf 130857723298000)) (node (lf 1237139) (lf 12819161239) (lf 136904298930389) (lf 140204511707358)) (node (lf 53328528777233) (lf 292768064666468384) (lf 8523604047) (lf 3178833))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (lf 1044931881915957384) (lf 1679437) (lf 7047258153)) (node (node (lf 7674638256168252850312) (lf 15435915366) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 14295916691) (lf 2007219)) (node (lf 14563942537) (lf 9224227824150620029082) (lf 16846151899) (lf 3244301)) (node (lf 319523) (lf 1597507) (lf 53332622934048) (lf 3244399))) (node (node (node (lf 7305658333200028598407) (lf 126456722931776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 14832738445) (lf 1007723)) (node (lf 1220629) (lf 7084346957107568115856) (lf 119311307415701) (lf 136905574121688)) (node (lf 33537319477269) (lf 95507501207548606221221916) (lf 51132995575837) (lf 3211559)) (node (lf 125905692598437) (lf 55531042086981) (lf 1013430876934635680) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 127008023109831) (lf 9003074083391570215076)) (node (node (lf 9887797121271134789636) (lf 17046683715) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228259887) (lf 16040845519) (lf 16040911055)) (node (lf 14295474325) (lf 270245118056103956) (lf 122609976533143) (lf 8188166204)) (node (lf 4228079639) (lf 8523341871) (lf 53332690001999) (lf 3178821))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (lf 468400752277356552) (lf 745551) (lf 1044962122311188646)) (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 14027432081) (lf 130857454665904)) (node (lf 1761431) (lf 12752044182) (lf 1117015867454570708) (lf 1148555359906676926)) (node (lf 10805813393) (lf 35738289045536) (lf 123710025162959) (lf 3178845))) (node (node (node (lf 4764917767) (lf 125356405981236) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 6241755205) (lf 16712016103)) (node (node (lf 1812111379) (lf 16643981419) (lf 1812111379) (lf 1812111379)) (lf 12953460911) (lf 8043744303020015894674) (lf 1859795)) (node (lf 118757323341960) (lf 4094124085) (lf 6510321755) (lf 3277077)) (node (lf 29140078370853) (lf 811075) (lf 123710025212113) (lf 3252619))) (node (node (node (lf 2751537159) (lf 139650862661696) (lf 2751537159) (lf 2751537159)) (lf 4094009381) (lf 5436465223) (lf 2056427)) (node (lf 29139004465157) (lf 3959840787) (lf 9003002018649834406036) (lf 16712007896)) (node (lf 3394471143134332092428) (lf 106115557138605) (lf 123709890978005) (lf 3162411)) (node (lf 99517413499013) (lf 117111747289221) (lf 15504023779) (lf 136349106503696)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 11745419399) (lf 963883583311200390) (lf 56631493189671)) (node (node (lf 112710479126669) (lf 125358553464916) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 6510223439) (lf 140203773452495)) (node (lf 99516339626117) (lf 1098981675319574692) (lf 999917878962077846) (lf 2089087)) (node (lf 1318945) (lf 12953575599) (lf 6510338127) (lf 3211591))) (node (node (node (lf 10000375941) (lf 125355600674856) (lf 10000375941) (lf 10000375941)) (lf 97318121824393) (lf 1794253) (lf 66527500755045)) (node (node (lf 44533509529617) (lf 15772418144) (lf 44533509529617) (lf 44533509529617)) (lf 26941189333009) (lf 5839167571) (lf 1007667)) (node (lf 10134659209) (lf 8254890043) (lf 8255152219) (lf 3227907)) (node (lf 123705863938193) (lf 106115691323553) (lf 140202699579599) (lf 3228003))) (node (node (node (lf 10134560903) (lf 136351522422836) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 3984911095072614285324) (lf 15638241449)) (node (node (lf 10134659219) (lf 139654620758136) (lf 10134659219) (lf 10134659219)) (lf 11879686313) (lf 46734814781461) (lf 16712114405)) (node (lf 6107144219) (lf 4362575925) (lf 6241869853) (lf 3244321)) (node (lf 55528088969221) (lf 1859779) (lf 123710025113761) (lf 9663963152))) (node (node (node (lf 9740061023700435124228) (lf 14362894422) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12685025453) (lf 7449731143) (lf 13429720636300764741676)) (node (lf 10182836931262867980292) (lf 12148170899) (lf 1761367) (lf 1007675)) (node (lf 6936696433977169445004) (lf 864795044787683500) (lf 123709890928797) (lf 3309867)) (node (lf 810742502202318980) (lf 1026932878448541828) (lf 59930430971941) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 15301640227) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 4765294601) (lf 468430992672604198)) (node (node (lf 918828891648401540) (lf 136353669906516) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 5436448785) (lf 16040960233)) (node (lf 7822230220957683957892) (lf 1098981675319459988) (lf 14564384981) (lf 69827176415294)) (node (lf 4362346513) (lf 17114325167) (lf 8523604059) (lf 3195211))) (node (node (node (lf 13221666949) (lf 136350717116456) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 1925327) (lf 66527500754985)) (node (node (lf 6493974569610265067656) (lf 15301697636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605713) (lf 5839151123) (lf 67076786634802)) (node (lf 14563860617) (lf 12685107355) (lf 14967087323) (lf 3326211)) (node (lf 15101075617) (lf 106115624304800) (lf 53332690051153) (lf 3244397))) (node (node (node (lf 13355835527) (lf 116561118134336) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 14832738501) (lf 1925227)) (node (lf 12013723795) (lf 106114751733905) (lf 46734747664404) (lf 16443547829)) (node (lf 119859250954395) (lf 33538661785629) (lf 6510321741) (lf 3227941)) (node (lf 88255274378863047984037892) (lf 5167947781) (lf 8302034753247350751392) (lf 9664225296))) (node (node (node (lf 9731907717) (lf 15302418532) (lf 9731907717) (lf 9731907717)) (lf 11611185293) (lf 4058707078566841466894) (lf 1067481769849749676)) (node (lf 10537312403) (lf 1482805) (lf 47834259308566) (lf 17114816731)) (node (lf 8117414157133615890572) (lf 864795044384964764) (lf 1008927827197329564) (lf 3260721)) (node (lf 1368103) (lf 6912860231) (lf 468429893160960036) (lf 116558702215196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc7a46cc40109f5 0xdd418ac3150d8e 0xcaa18fc11703de 0x7a418a48db85e6) (w 0x1bcc38f48dd822e 0x238625b84fc91bf 0x238e13e827f02ed 0x239638686b509b5)) (q (w 0x239e1ca839b04c9 0x27a474c6b50e3d 0x164c28048eb88c6 0x23be1b8831891db) (w 0x1842478c5b70a21 0x18b2305c60b0d86 0x1b2c39346118da2 0x5fc19f816091e7))) (q (q (w 0x1af427e48f582f2 0x13d436284ec91ef 0x13d636584ee89db 0x1c4247cc4b709b9) (w 0x17ac30d48fb8de6 0x23fe08a84ee91fb 0x20d2480c7d30f3d 0x1b9a481c8310a52)) (q (w 0x1ae42ff49058db2 0x2426109862e920f 0x13ec485c6b50e35 0x23fe37088fe921b) (w 0x78c0f588c104c9 0x244631b88b0921f 0x1ffa489c1e304c9 0x52248ac7f7022a)))) (q (q (q (w 0xb4c1324917821a 0x246e17083c49233 0x216448ec1151141 0x1ddc3d887a2923f) (w 0xcb2490c2570862 0xbdc18c49238422 0x2432493c109124b 0xef223cc47908fa)) (q (w 0x78c18a447d85c2 0x24a61c0832a921b 0x1de612b87410ef1 0x1452495c1b11085) (w 0x13ba496c6ed0d8a 0xe64195492f8986 0x24ce108832e9263 0x17fa49ac2fb0655))) (q (q (w 0xe041d749378d76 0x43408788489273 0x1b1c1964915922a 0x24f617983189277) (w 0x9d4132493f8dc2 0x2236446801a9283 0x210a4a1c39d04c9 0x217a4a2c84d037e)) (q (w 0x21824a3c895037e 0x9224a4c8a3037e 0x6c4431494b85c2 0x12dc26f494d8366) (w 0x25460d9814a929f 0xcb24a9c6f90e3d 0x1af426f49558da6 0x1dde3bb825692af))))) (q (q (q (q (w 0xf0a34ec48b0d39 0x23a427e495985c2 0x6c4086815292b7 0x4ac093801a92bb) (w 0xd8c388495f9122 0x158c38849618ac6 0x25962a5871092c7 0x259e153829f0775)) (q (w 0x54a4b4c0e7029d 0xb043f1496b8216 0x1c0e38186d492db 0x171a4b7c59309f5) (w 0x24043e249718346 0x25ce34489018862 0x68c4bac38b075d 0x25e63e7873692ef))) (q (q (w 0x13ca4bdc00d0ee6 0xe2c46f497d8a96 0x344bc87a092ff 0x244c18d49798862) (w 0x260635985fc9227 0x13ea4c1c2f30635 0xf8426d49858b22 0x262625b8984930f)) (q (w 0xc624c5c1ab0b99 0x7542ff498d8692 0x26462cc85ca931f 0x39239fc7410e7d) (w 0x1ae42fd474185ee 0x414492499389b6 0x26560ea8226924b 0x25fa4cbc2f904c9)))) (q (q (q (w 0x1b6c37449998b0e 0x75432385fe9337 0x267e1c983be933b 0x21924d0c4a10b95) (w 0x19e430349a387c2 0x65c1a483c0934b 0x120433e8444934f 0x26a61e986af0d52)) (q (w 0x26ae357827b0d4d 0x26b636c851d0dcd 0x26be35389ab0cfd 0xec24d8c70104c9) (w 0xacc1d849b386ae 0x26de338870e936b 0x1c324dcc6470455 0x1cdc00649bb8ce2))) (q (q (w 0x1af426e47378e72 0x26f61f084e28e73 0x26fe153829f0779 0xc324e0c4b30d4d) (w 0x16642e347398e72 0x27161f084249387 0x1c0a4e3c3490e21 0xf8442747038992)) (q (w 0x272e228870c9393 0x273610c89970655 0xc5a4e7c04107f1 0x83c13249d185e6) (w 0x27561c0871c93a7 0x27424bdc97b04ad 0x1dcc12b49d783e2 0x137435a870c8ee7)))))) (q (q (q (q (q (w 0x276e35985fa93b3 0x9923d0c7a10861 0xdb413249dd86d2 0x21ac3fc89df86ea) (w 0x1b341a0891293c3 0x12843f849138cde 0x279635a871093c7 0x255c18649e789b6)) (q (w 0x27ae01e831893d3 0xa224f6c27d0631 0x2440bf49ef812a 0x27ce1ec84de93e3) (w 0x136a4fac6b70e3d 0x1cc400649f78ab2 0x15742e347318e66 0x27e61cc87288e67))) (q (q (w 0x26c24fdc1210a01 0x7544dc49b18cde 0x39c2a584ee9373 0x27fe1f9860c93fb) (w 0x26da500c5910b8d 0xf4c20b49b786ae 0x281604a80c49407 0xc2c503c6b70e21)) (q (w 0x282e37989609413 0x312506c2e90655 0x166446f4a0f85ba 0x20cc2c888409423) (w 0x131c17d86d49427 0x285e0cb85ca942b 0xe8250cc07f0181 0x14ac4824a1b82b6)))) (q (q (q (w 0x2876079830a920b 0xc2250fc0e709b9 0x6742e34a2186ae 0x28964d184da9447) (w 0x144a513c1970b8d 0x164c4b84a298986 0x28b615480be9457 0xdda50cc0911431)) (q (w 0x48427f4a2f867e 0x28ce16083b09463 0x1bb251ac3630ff1 0x16644b84a378db6) (w 0x277251dc55b1473 0x9f41bd49dd86de 0x28fe2c985c6947b 0xde61bc825b06fd))) (q (q (w 0x10fc2198481135d 0x1bbc36b8525082e 0x189c03283d30dd2 0x14b4377437f8c52) (w 0x29061ec84ec882f 0x1c7a521c4c309e1 0x291e2d28a458716 0xd8c524c5690e21)) (q (w 0xc3435d85fc9497 0x293e2b488f8949b 0x11743544a5181e6 0xaa4056445d8d5e) (w 0x294e0cb80c88553 0x295620085a50a01 0x295e27f86b90c35 0x1baa52cc6550dd1))))) (q (q (q (q (w 0xb3c1e14a5b8a42 0x297e17283c294bb 0x2482530c56909b9 0x1baa0aac15502ae) (w 0x1ba2531c6d90a4e 0x96c1d04a658c9e 0x2540bf4a6784b2 0x29ae363832894d3)) (q (w 0x1442536c69904c9 0xdac1324a6f8b5e 0x29c61e183bf04ee 0xbcc4f5c9eb13a1) (w 0x13242d5851094e7 0x4c4265851494eb 0xf8448384de94ef 0x29ee098888c94f3))) (q (q (w 0x29f61e282750629 0x29fe35686250d61 0x2a061cc85b10e55 0xdae1b5837304c9) (w 0xf12541c2db04c9 0x268c26f4a8585b6 0x29263798a48950f 0x2a2603180650659)) (q (w 0x2a2e34186851241 0x1bba546c6b90c3d 0x17bc3164a8f8c9e 0x2a4e153821c9523) (w 0x2a5636989550656 0x2a4a54bc05902a1 0x1454196832b1512 0xcc18d4a93825e)))) (q (q (q (w 0xdaa54cc11102a6 0x2a6e1e183c5072e 0xb3c132836b133d 0x27724cfca9b05b6) (w 0xdbc5424a9d859e 0x2a7e2c385e4950b 0x2a8625b89c909bd 0x1792551c4a50bc9)) (q (w 0x179a552c4a50b5e 0x1782553c4ab0af2 0x872554c5ab0ae2 0xcac14f8aab8256) (w 0xfec3194aad8652 0x12542f34aaf8d02 0x2ace1c088de9563 0xe6439486250651))) (q (q (w 0x1454313832c956b 0x4841964627825e 0xc40a64ab783fe 0x1b5c3764ab982a2) (w 0xc6419d8a3c9577 0x43418a4a3d8636 0x2afe2968a8e957b 0x2a0a560c29f0785)) (q (w 0xefc1e28393072e 0xf842b484da9507 0x2b1610c83289587 0xca2563c4010a01) (w 0x146c5144ac98732 0x2b361ec85fe9597 0x2b3e01880330629 0x542568c6810c55))))))) (q (q (q (q (q (q (w 0x169446f4ad38a46 0x2b5e20084fe95ab 0x13c24a0c2a11281 0x16944704ad9822a) (w 0x29764738a5c95b7 0x2b7636186d1062d 0xc6a56fc68d0e4d 0x2b62570c6c30da2)) (q (w 0x1ca2571c6e10986 0x2b9647383c3054a 0x32573c4690141 0x9ec307473f8e7e) (w 0x2ba603a842884f7 0x2b061cb8ac10651 0x22aa575c6c113f1 0x2bb6090812f15b6))) (q (q (w 0x2772577c21b0659 0x2bc61e283c3072e 0xe82579c4010c41 0x1a3410e4af58676) (w 0x2bde39483290d2a 0xdea4a1c39f1285 0x7d418d4af984be 0x1a043944afb8dbe)) (q (w 0x2bfe155832895fb 0xbcc46d82a70659 0x2c0e2f5861c9603 0x2c1646d8b0115e9) (w 0x144a4f6c9ed0635 0xe041974b078b62 0x2c2e340872e9613 0x2922586c3410da9)))) (q (q (q (w 0xa7c1974b0f86ba 0x2c4e4a188da9623 0x187a58ac4b10191 0x2c662008b178bd6) (w 0xc6258dc6f3148d 0x236a582c2f3160a 0x26c43944b1d8732 0x2c8636d86ea963f)) (q (w 0x2c8e02c805d017d 0x2b42592c0610651 0x3cc5304ad187f6 0x96412f837c964f) (w 0x2cae36687289653 0xf0a596c5ef0c55 0x13c2588c3971622 0x1bcc38e4b2f806a))) (q (q (w 0x1cac34a89b09663 0x2a745414b338e5a 0x9fc0fc4a9d95e2 0xec4754b358072) (w 0xaa602e82a891d7 0x106220ac3d30829 0xf5c2f8441987a6 0x133e1ea84ce8be3)) (q (w 0xfda1fac3d107e9 0xf441fc43f787a2 0x19fe334867e87f3 0x274234ec66b0d39) (w 0xf444e74b378db6 0x260e36d8982939f 0x23ba571c51f15c5 0x198433b48ef821a))))) (q (q (q (q (w 0x81e0e382068cef 0xbc2104c1c70411 0xf3426042f18392 0xfae1e483ea8983) (w 0x772206c3cb0819 0x198c34541dd838a 0x1a1e33186868d17 0x17b2344c6630d11)) (q (w 0x7140ef45ed8cca 0x7860e281e083bf 0x27fa50cc1af1431 0x1b8456c49ff8dba) (w 0x2ce631c8b1895b3 0x244a4d4c25d1351 0x168423c49138d82 0x2cee2b18a2288f3))) (q (q (w 0x32545c6631515 0x1cd4006473d8e7a 0x3639d800c8e6b 0x95a39dc76f04ad) (w 0x1dd412b476f8ee2 0x1dc63c182f084af 0x10c2178c78505e1 0x1e7c21847758f3a)) (q (w 0x1e163d184308f07 0x1302218c7a50861 0x1edc2f644c18f5a 0x1e7e3dd85ec8f3b) (w 0x17b23d1c7b90bd9 0x1f4439d45ed8f6a 0x1dd63e887748e77 0x17b2260c7d10981)))) (q (q (q (w 0x1f4c3ae45ed8fa2 0x1cd63e987348ebb 0x1e0a3b7c7d30edd 0x1f3c3a647838fa6) (w 0x1d7e3e7875e8e9b 0x1e423b4c7cf0ed1 0x1f3c3cc47918f9e 0x1e763e7879c8f33)) (q (w 0x1dfa3b0c7c90ec1 0x1f24006477f8f92 0x95e3e48256801b 0x1d423a2c7b10e89) (w 0x1ec43c947518f62 0x1e963d887aa8f27 0x1e1239ec7b10e79 0x1e343a447858f62))) (q (q (w 0x1d963c687648e93 0x1db23aac78d0ea9 0x1e343a9476d8f1a 0x1e263c687888ea7) (w 0x1e023acc78d0eb1 0x222400d47818f1a 0x10ee21d801a8f1b 0x6a1eac3d50035)) (q (w 0x205c00d43d187a2 0x1eb6443801a8f57 0x6a1e3c3c70035 0xf5c00d43d387a6) (w 0x10d621a801a87af 0x6a220c4410035 0x21fc00d47b1905e 0x1ede439801a8f6b)))))) (q (q (q (q (q (w 0x6a3dcc85d0035 0x21dc00d47bb9122 0x1f3e441801a8f93 0x6a3e8c87b0035) (w 0x1f8400d47d3908e 0x6e3fe801a8fc3 0x111200cc0190889 0x5c22240138026)) (q (w 0x111636d8a72802f 0x1e8a3cfc1cb0f3d 0x72c2f647a38396 0x1e760e5879c8bdb) (w 0x26423fec9cd065d 0x75452648178346 0x4ac09387b8905f 0x1c54338860e908f))) (q (q (w 0x13b4278854b0d9e 0x24dc184485d8dba 0x25ea43bc1d510e7 0x7e243dc2ed05d6) (w 0xc6c4f6887f8066 0x5c00c888c9107 0xf42443c8d10026 0x2232444c12b024e)) (q (w 0xca2448c12b024e 0x12ac3534991947a 0x16cc00b49cd8cf2 0xdec18c4a4d8b5a) (w 0x29ce366870113da 0x2cf60f582f70635 0x13c259fc9430655 0xe2c1d54b4187b2)))) (q (q (q (w 0x2d161aa83b09687 0xcaa5a3c0f309bd 0xd545a14b498256 0x2d3620088509697) (w 0x1cda5a7c68d0d51 0x13f428084bf0806 0x23424f845696a3 0x2d4e339856b07ba)) (q (w 0x2d562d1859d0f09 0xc6a5abc3e11189 0x2d6e1798b5983d2 0x29ca5aec6431189) (w 0xd743fb4a738d82 0x8441ea4b5f86ae 0x12942ee4b6192aa 0xf425b2c5b316c7))) (q (q (w 0x13b447f8b67898e 0x2dae321884e96d3 0x914194839d1281 0x1a343288611048e) (w 0x19443084b6d8426 0x49c3d84b6f8d1a 0x49c3e94b718256 0x84c3164b738256)) (q (w 0x17bc5bbc68d16eb 0xf642794b798cae 0xc5459a817e96f7 0x17f4359870c96fb) (w 0x12ec25c897896ff 0xc540e685fe92f3 0x138c26d80e70d72 0x2e0e2c385189703))))) (q (q (q (q (w 0x1baa5c2c9570615 0x25ea5c3c6d90a3a 0x89a4bdc203040a 0x2e2e0e68b8983fe) (w 0xb6616c82cd04c9 0xeea5c6c0690191 0x162c4a94b8f8702 0x2e462c685c692a7)) (q (w 0x1a045c9c5870e4d 0x71c0e28226972b 0x234416c87ee972f 0x2e6e07384de9733) (w 0x89a5cec54d09b5 0x15345c84b9f8412 0x2e8e2a585c69743 0x2825d2c5b5110d))) (q (q (w 0x4742774ba788c6 0x5c00c87b89753 0x2440644bab8026 0x4c00b87ba975b) (w 0x25405f4baf91aa 0x2ece1c6871e9763 0x27425dac4930159 0x39c4be4bb7839a)) (q (w 0x2ee62ad85cc92fb 0x2eee33086670e1d 0xfda3c3c78706cd 0x1c325dec4630076) (w 0x1bdc3884bbf8cce 0x29ea5e1c3511783 0xa4c38e4a7b8266 0xf2426d4bc5851e)))) (q (q (q (w 0xa4c3904bc7879a 0x7341154bc9851e 0xb1439d877a9797 0x2f3e0148600979b) (w 0x17f25e8c7750f4d 0xdbc5994bd38cca 0x187a5eac399077a 0x19845df4bd78d76)) (q (w 0x71c0e2822a977f 0x2f6e135871497b3 0x264e33983e71325 0x1c325eec34d1781) (w 0x2f7e339844913b6 0x187a5f0c5f50d7d 0xa345814be3809e 0x17ac2fe4be58526))) (q (q (w 0x11d423d861a97cf 0x2f8e0268be297d3 0x17ea5f5c68d0d5d 0x75c5e74bed8bd6) (w 0x2fbe1cc83bc979f 0x135429a80d30981 0x199c331871a8983 0xe1437d871e8a6b)) (q (w 0x2fce346872c97e3 0x13ca5fac5eb17c5 0x11cc38d4bf78986 0x2f4a5fcc5950b96) (w 0x9ac3874bd38cc2 0xe141d54bfb8cea 0x2f863828be097fb 0xf424edc9db0e1d)))))))) (q (q (q (q (q (q (q (w 0x1c2c3004bff8082 0x300e2f586be9803 0x30161a683830755 0x301e14782910325) (w 0x2fea604c4a10851 0x8aa5fdc6751302 0x5c3da4c0b804e 0x2f6a606c0130032)) (q (w 0x125c2e54bdb84da 0x3046346872e981f 0x8b2609c387075d 0x161c46f4c1583fe) (w 0x130c08d84f2982f 0x306e1c0871e9833 0x2c725d5c86b1755 0xb743564c1d8242))) (q (q (w 0x308617287f0983f 0x822611c3af10b5 0x19942fd4c258ed2 0x1bec38e4c278cc2) (w 0x13c422f85809853 0x112422688e49857 0x1e143e08676985b 0x1a22618c273185f)) (q (w 0x19c43584c338f9a 0x30de2ad85c6986b 0x18b261cc6f50e21 0xd345fe4c3b8d1a) (w 0xad415d877697fb 0x1a4410c862c987b 0xdc408d893c987f 0xb6c5994c418dc2)))) (q (q (q (w 0x1f22621c39917aa 0x22ac00c8013002e 0x311e364872e988b 0x2482624c1ff0455) (w 0x12e426d4c4b97e2 0x313e1c58720989b 0x2c7a628c8e71665 0x314e16d82cf11ce)) (q (w 0x2b262ac4b509b5 0xd241d54c57802a 0x13c422f83f698b3 0x440848c5b89de) (w 0x317e100822c98bb 0x18b2630c01717fd 0x193c34687270d92 0x1c9c364862a98c7))) (q (q (w 0x193c631868d06fe 0x158c1ae871098c7 0x16542c5878498cb 0x2e7625c8b9c98cf) (w 0x2ebe46a8019175d 0x31a6261851d09dd 0x1cba60acc150651 0x158c2e34c6b8916)) (q (w 0xb6c167826498db 0x19bc39388d498df 0x12843f14c718cd6 0x31d6366831a98e7) (w 0x279a63bc6f10e51 0x6a63ccb810692 0xf1263dc11b023a 0xb440624c7d85ca))))) (q (q (q (q (w 0x31ee0848c7a98ff 0x13c22f8c66d0be1 0x132c1ea4c818212 0x3216379871a9907) (w 0x5fa4d7c693135d 0x1a543944c87812e 0x46c4ef83189913 0x32361c08a109917)) (q (w 0x304a4e3c6f1138d 0xd6c1d84c138572 0x32465f283ae991f 0x324e1ee86730bf5) (w 0xfda64acbc710e1 0x165c2e54c9788c2 0x2fa42e54c99892e 0x19cc1f388e49937))) (q (q (w 0x11cc237861a87cf 0x1a2a64dcc9b11cb 0xe1c6484c9d8f8a 0xf2c1e484229923) (w 0x31e61f08c78993f 0x3286063802f0189 0x31e2651c20b0651 0x16d42884ca58c86)) (q (w 0x32a625a84dc994f 0x2dda655c27103b9 0x1a0430e4b778ca2 0x1c4437886b30e5e) (w 0x18ac1bf862c995b 0x32be1ab870e86ff 0x280a658c48b0831 0x143e03184890a1e)))) (q (q (q (w 0x1baa659c0dd02c1 0x10dc2bf4cb58a4a 0x1ef433b457f8b0a 0x31c01780a08b0b) (w 0x6a43994cb7818a 0x32ee05080c89973 0xdc23381750141 0x5d606080c704f2)) (q (w 0x29f2233c6d909e1 0x23ea53ec8e706de 0x14b43754cbd8a96 0xe645888a70997f) (w 0x33063468c5294e3 0x10624b2c34912c9 0x14542d78cc380b6 0x19e43054cc58a26))) (q (q (w 0xcb402c814e998f 0x332e09785129993 0x872666c5991675 0x333e03282ab0c52) (w 0x1452668c07f02a5 0xdaa669c12f12aa 0x1062572c37315ca 0x1fc3d84cd58912)) (q (w 0x336632a86ee99af 0x336e54288e7077d 0x241266ec63d1071 0x15c0a94cdf8caa) (w 0x2b843064ce1829a 0x33964f681f899c7 0x2540644ce78636 0x33ae26284f299d3)))))) (q (q (q (q (q (w 0xc62676c5930b85 0x2a3446c4cef8dc2 0x48419781ff19e3 0x18f446f8ac70702) (w 0xd2447d4cf38802 0x19ec0f8860899eb 0x3fc08587b099ef 0x33ee2c985ca99f3)) (q (w 0x17bc3044cfd8346 0x125c3a9843099ff 0x42c03f81489a03 0x2bfe1578afe9a07) (w 0x2ce2682c4c30a29 0x34261948d0783fe 0x342e1798b2511b5 0x2b22686c4950d59))) (q (q (w 0x86434c8d0f9656 0x296636b8a589a23 0x26c223cc47908fd 0x250c396872b15fe) (w 0x344e1f085fe88ff 0xef268ac5eb0c72 0x146c49742cf859e 0x346614f821c9a2f)) (q (w 0x2bea68dc37513ad 0x4cc6824d1d822e 0x153c2c485c69a3f 0xd6c5ed83b09a43) (w 0x14cc29c84dc9a47 0xefc1a189408a73 0x17bc36a4d25878a 0x34a637986be9a4f)))) (q (q (q (w 0x1b64275803f09dd 0x34b60df85e09a57 0x2f1a697c08312d5 0xbdc5ff4d318ab6) (w 0x21c2699c3150632 0x15a45e34d3589be 0x34e62968d2c9a6f 0x1fea69dc5931445)) (q (w 0x14a447f4d3d9a6e 0x350625885e29a7f 0x350e1e683cb1461 0xc526a2c6450bfd) (w 0x26c47a4d4783d6 0xf341e584fe8137 0x352e2d9872c9a93 0x4c1e34d4d8d26))) (q (q (w 0x1b7c59e4d4f8032 0xf2c3248424967b 0x7546a24d518792 0x32526a2c3cf0792) (w 0x6c443c87fb0aba 0x21d264ac871037e 0x349418a4d5389fe 0x355658b88809a4b)) (q (w 0x355e1e783c9131d 0x42c0bf802f0295 0x356e1a181609ab3 0x357628984890a29) (w 0x5326afc1bf077d 0x144a6b0c52d037e 0x12242dd4d638a3a 0x359e04281489acb))))) (q (q (q (q (w 0x35a6277845f09e1 0x13ba6b5c2e3048d 0xb041d74c2b9856 0x35be36d83189adb) (w 0x13b26b8c6810c35 0x196c4164d738aea 0x144403185129aeb 0x35e620885169aef)) (q (w 0x35da6bdc1a3075d 0x1b9a6bec4c30a3a 0x18428a4d7f8a42 0x360e25585e69b03) (w 0x1b0c6c2c68d06fd 0x734073885c9b0f 0x52a6c4c3090616 0x362e1e483cd1736))) (q (q (w 0x35da6c6c54b144d 0x132c0724d8f8d96 0x3646094810105ee 0x13ba6c9c5b10bb9) (w 0x5c6a74d95898e 0x90415383c29a9f 0x22146a74d978596 0x366615086ac9a9f)) (q (w 0x16bc6cdc12d1af1 0xf241e584249b3b 0x16ac2d78d4e9b3f 0x120c242872c9b43) (w 0x36960df85e49b47 0x35da6d3c65b0ddd 0x40c1e34da98992 0x43c6344dab8226)))) (q (q (q (w 0x25c0644dad8db2 0x161c2e54daf895e 0x36ce0e6860a9b63 0xeaa6dac21f0cb9) (w 0x20c1e34db78352 0x10642884db980fa 0x36f60d183aa9b77 0x24be08a851f125d)) (q (w 0x34d26dfc4c90a25 0x285c0a84d35822a 0x144c2c38da110f2 0x285e24a812f0992) (w 0x353c24084830a2d 0x1fea50bc12f142e 0x1d45a387df1432 0x7d441688451aa2))) (q (q (w 0x183443883c703da 0x130c2658411091a 0x144c28b86c50d9e 0x222c09783c9079a) (w 0x34c443844119576 0x21e428a84c31b83 0x4bc2088da10912 0x370e0d787de8823)) (q (w 0x108c39984a10ff6 0x37160cb83c90796 0xcb419782f91281 0x20b41098245048e) (w 0x221431e86491102 0x362e6e28d8a9b8f 0x362c43886dd09d5 0x161c6d0853f10f2))))))) (q (q (q (q (q (q (w 0x10446a784c90a26 0x2aec4458dc7142e 0x2cec43c4411825e 0x13ac3fd85870aea) (w 0x1b74278810f0a26 0x137a50bc12f0986 0xf241e6896992d2 0x4bc2088a1710e2)) (q (w 0x183401983c68823 0x1b1c36882fb00b2 0xcb26c5c32b065e 0x84c6dc8da185f6) (w 0x18f43248881105a 0x33126e5cd9f1b93 0xbec265832d0426 0x372a6e6c12f1b72))) (q (q (w 0x222c2088069025e 0x164c43c44119576 0xf341e5896e9b97 0x10446e7c87512df) (w 0x35444164dd190f2 0xd541d54d519b72 0x137c4388115108a 0x1fec27f84fb0322)) (q (w 0x6fc0d980e710b6 0x350c0a8814f032e 0x21d41e483cd0796 0xeaa6e9cdd10822) (w 0x362c1c0818906ae 0x21d41e584fb09fe 0x10466e983cd0822 0xf241e680e71a69)))) (q (q (q (w 0x20b416087de9a6b 0x7ac0cb81bd0762 0xc6418d814d0692 0x211417986df1a6a) (w 0x3542208cdd10822 0x39c26f88710206 0x104442d81bf029a 0x1a46e883c9079a)) (q (w 0x49c6a844119ba6 0x10466e980690822 0x222a6a8c2130489 0x3322208c4111576) (w 0x6cc0a64cc98256 0x367c03489689b17 0x353a4b4c3c9079a 0x1454289853f0912))) (q (q (w 0x4bc2618a1709d6 0x285c4b48870942f 0x25a609784110c6a 0x1f7c0de8dcb09f5) (w 0x367c034807502a2 0x195c41683cd0796 0x25a443a84110c6a 0xf2c4b488751462)) (q (w 0x4bc6a94411879a 0x25a61e683cb0242 0x34c443c81b31a79 0x285c5cd814c942f) (w 0x21c44b483c9079a 0x2202208c4110dba 0xe041d44a178c96 0x350e6a188749a7b))))) (q (q (q (q (w 0x181a6a9c67b0c15 0x1cb436089430cf6 0x17bc442868d0e4e 0xf341e584fb0b0e) (w 0x21e429188750c96 0x37462c98dcb8822 0x374e208851f1b81 0x374c43a8dd109f5)) (q (w 0x372e6e583cd0796 0x371a6e8c0e70291 0x169427d4dc79b92 0x21e26e4c3cd0796) (w 0x21d4291851f1b82 0x372c44784111b92 0x372e69888789b93 0x1f7c26f81bd1ba1))) (q (q (w 0x32541c08c229ba3 0x13440a4832f032e 0x1dc3a2876a9847 0x1411180b5040e) (w 0xa6461180058012 0x186c64f80e703fe 0x367c03484df0c3e 0xf3c1e483cd0796)) (q (w 0xa6434540098c7a 0x1d166e788788447 0x21c4611c5290a3e 0x25a42088dcf8012) (w 0x187a6e4cdc91102 0x14943a24dd383fe 0x10446e4888b0a5a 0x7fc1098d548823)))) (q (q (q (w 0x1b6429586ea8e8b 0x361e6c386e89aab 0x353c636857b0ff5 0x13b40a6853f032e) (w 0x144c28a84890b0e 0x21d428f812f0986 0x36342754d4f92de 0x2a2402d86c702a2)) (q (w 0x14542c38d4f1b56 0x4bc28f84c30a26 0xcba6a7c96f10ea 0x1a46cf4dc98732) (w 0x353e6a78dc09bab 0x37066a78cbf10f1 0x18d443e8d571ae9 0x1b6c42284111aaf))) (q (q (w 0x21e429686ef1b82 0x190c43e4d759a9e 0x37066ba888b0822 0x327a6ebc96902a1) (w 0x1fec5a28d9f016a 0x6f40d9885b0fbe 0x353c43c8197037e 0x367c0348dd69bb3)) (q (w 0xcaa6ebcdc11bb2 0x2e6c0a44ddb8da6 0x367c6ec896900d2 0xf3429488710c86) (w 0x222c6a788790792 0x375c208887d1aea 0x35d6109832c9a9f 0x375e08a86e10635)))))) (q (q (q (q (q (w 0x1fec4ef89691601 0x375c18a88711a6e 0x221469a85ff039a 0x104443e83cf0792) (w 0x37046a7884505e6 0xd401f814e8823 0x6f46e680869a6b 0x4bc69a814f029a)) (q (w 0x16c6694d378822 0x10dc2dd4d4f80b2 0x37366ea81509b83 0x35144458d571209) (w 0x196c4824d578be6 0x1469e832e9bab 0x187c64f81ff0532 0x19444408d9f0c36))) (q (q (w 0x34f61e783cb0c6a 0xea23a2c3cb0e89 0xcbc12083810566 0xf242ff81cd0e8a) (w 0x222c69e8643079e 0x34f66ab882d1baa 0x1b844f68b131609 0x34f442282f3022a)) (q (w 0x36aa69ec88510b6 0x6fc0a6815100fa 0x2cec3fd4d578a52 0x26843ef4dab821e) (w 0x53c0a68085032e 0x130c28985871b56 0x21e44b788750a3e 0x161c51449a19aae)))) (q (q (q (w 0x65c4b785c710ea 0x21e40d887fb0ac6 0x19146e68d3d037e 0x26844168d551116) (w 0x21a69ecc231a7a 0x53c0a68d4f0376 0x35144224d579a6a 0x26844168d57022a)) (q (w 0x24fa4d0cc230822 0xd5c1ae8845122a 0x2a0a6a2c34909a2 0x37564428dab837e) (w 0x222c4b789a110e9 0x216c6ea8d5510f2 0x268669e83491a8a 0x186c64f82930009))) (q (q (w 0x37340cb83b10c3e 0x192c4408dcf1b3e 0x222c1e783cb0c6a 0x268443e8d4519be) (w 0xcac174830a800b 0x39c08a8381108a 0x367c034814f0756 0x371c6118dcd032e)) (q (w 0x21f46a28cdf1116 0x327a002c0051342 0x6ec43c87df0942 0x1442d8dcd037e) (w 0x34f631a8dc6800b 0x222c69e8c230009 0x164d0887d19be 0x124d0c19b1695))))) (q (q (q (q (w 0x33641fc400592d2 0x142088b4b9a6a 0x14b44b788789847 0x25be6a481211846) (w 0x21d409785251695 0x25be002841112de 0xcbc17c82af04c9 0x221410981e7065a)) (q (w 0x16fc6e281489697 0x137c26d8c9f01ce 0xf241e68d9f00d2 0x222c69e800510e2) (w 0x11643554c2392de 0x10444448c22993f 0x1a403a8dd099bf 0xf241e68d3d1b3e))) (q (q (w 0x14438896f1116 0x21e420888891a7b 0x36e41224cdf99be 0x18b41968b4b05f6) (w 0x222466f882d0426 0x20b25a5c5ef0822 0x1046a88cdf9a7a 0x2d2e2088b4b006a)) (q (w 0x25a45a58c2310f1 0xbcc36f831a9697 0x222c6e7814c9847 0xb041d34d3d92de) (w 0x1fec3ef816b1a8b 0x5ae0cb81b3037a 0xebc3fd82c11b85 0x216c0b588790aba)))) (q (q (q (w 0xcbc0cb8c950702 0x187c07381ff1a7a 0x18fc4b484df09b6 0xf3c1e483cd0796) (w 0x25bc445800510e2 0x7ac080831a82d7 0x18f46e947df8dbe 0xf2c01a8041048a)) (q (w 0x25bc4458411079e 0x2d2c440816b105a 0x25a4444800892d3 0x222c2088b4b1102) (w 0x26002887112de 0x5ac50b48818cae 0x260048881105a 0x3c69a8d371a85))) (q (q (w 0x1400483f9007e 0x1d14196416b8822 0x25bc4458643027a 0x24179816b10fa) (w 0xf2c51881488e8b 0xfe401f8035079a 0x220620880050012 0x220409e874519bd)) (q (w 0x1d160b5852310ea 0x1fec440c1b30291 0x21146a48b470242 0x5ac29188750e8a) (w 0xd443883c9079a 0x1400483f9007e 0x144388dcb0822 0x262d88726800b))))))))) (q (q (q (q (q (q (q (q (w 0x3920b5c27f03ed 0x1046266815d82ba 0x133625187a50ed5 0x308a3a2c67b0c11) (w 0x12944d747fb83d6 0x643db49698866 0x25be44e80170026 0x26be08081110f6d)) (q (w 0x145c28984131905 0x3fc08587b6942f 0x15e404b8178968f 0x320e2928aba9697) (w 0xb1c48c4c958caa 0x83c16582469233 0x337e25b84fe841f 0x34de22985330861))) (q (q (w 0x81a69ec68d0c61 0x350e30d861f0532 0x1cfa6a4c5ef1211 0x279a6cfc0ed01ea) (w 0x4243a04db98ab6 0xcec1324dc3898e 0xf4018823e9b8b 0x21ee43d830a9b8f)) (q (w 0x1c42653c4c9194d 0x6842e54dcb86c2 0x4444f64dcd8942 0x3746297814c9b9f) (w 0x375609785230a2d 0x1c526a4c64d1a91 0x37661b0830904e2 0xdac57286cd1581)))) (q (q (q (w 0xdda572c399077e 0x238212fc25904be 0x7245104ddd8b26 0x37864098ddf838a) (w 0x164c6f1c1a3186d 0x16941c5895a9bcb 0x37a625b8ad69bcf 0x37ae18c80d70f55)) (q (w 0x1eac6f6c11115f5 0x37be179812b024e 0x187a6f8c277047d 0xe041d54df38802) (w 0x37de1cb8ca29beb 0x20826fcc35d0755 0x164c25b864f11b2 0x355465a88191036))) (q (q (w 0x37ca6fdc6db1336 0x20726fec1cb038e 0x37ee36d8dfb197e 0x2b626ffc6db197d) (w 0x10044c44e018a56 0x380e09785149313 0x872313c6271525 0x146432586571512)) (q (w 0xcb41c088df0b0e 0x12dc40d88db1602 0x1bcc35f84b505e6 0x38166f781c90396) (w 0x381e1a48cbd09e5 0x4546eb83190c06 0xbcc36f8e051032 0x72c37986bf096a))))) (q (q (q (q (w 0x381c18c4e058392 0x2062703c6e1022a 0x17fc1ec8e0707c2 0x1afc25a8e05103e) (w 0xbcc0e581c50392 0x207a702c6f30c6a 0x4745ac4e099a26 0x4cc4914b598dc2)) (q (w 0x38364f68b129c17 0x27b411a89430651 0x383e17988230636 0xd74708c19b0755) (w 0x2c4c4a18b249c27 0xbcc411811513da 0x49c5894b258dc2 0x2c943d5810913da))) (q (q (w 0x381441382f31046 0x31b2592c8190dc2 0x26c457b4e158352 0x250c32e83290432) (w 0xbcc41189ed15f6 0x474707800f1bf6 0x209c40c86e1164a 0x16c46ea4b259c0a)) (q (w 0x44410887aa9c1f 0x37bc3fd87df065a 0x7147048e1785e6 0x382659286350396) (w 0x38660e581c51a25 0x386e2b4835d13cd 0x346c30f87f3083e 0x37bc3258b131042)))) (q (q (q (w 0x8ac70c881f0dbe 0x208c0e38e091022 0x209c31a81cb038a 0x37aa704cb251c0a) (w 0x171c40e4deb93d6 0x2a742c38197037e 0x1fcc14f856917aa 0x2c94411837113ba)) (q (w 0x382440a82f31592 0x2072592ce05104e 0x4bc40d8ddd1abe 0x2f5658e81210732) (w 0x26fc6afcab50439 0x2c946f586c11592 0x2c741798ac900c2 0x38144138e09102a))) (q (q (w 0x8e44ee83bc964b 0xe645648b250416 0x38144138e09102a 0xcb2592c2f31046) (w 0x1eaa6eec2110256 0x32b26f5c12b024e 0x209c2b488e10b0e 0x18dc4ef8adb0fe6)) (q (w 0xd2441083270416 0x206418a8d51048a 0x2d6408881e90106 0x4840978deb1036) (w 0x2c941798823038e 0x37ec4128e17103e 0x92413b8dc49aa3 0x208c0f48083062a)))))) (q (q (q (q (q (w 0x1fcc2b48c789b8b 0x375c18a881913be 0x208431b8b011046 0xbcc6a8832d0426) (w 0x37ec4128e17103e 0x2c1436280e498f3 0x2c4c13283930686 0x37143d58c7903c6)) (q (w 0x236c5808b251046 0xbcc6a8832d0422 0x40408887aa98f3 0xcb41088c791b8b) (w 0x91263cc2f31aa2 0x34a26a8c1e90062 0x7243708819096e 0x16944ad4d298396))) (q (q (w 0x256e1c0839f104e 0x86441081c71671 0x37bc40f895b0652 0x2c04090812f1036) (w 0x161c27e495b85e6 0x8645484e058e5e 0x382620f861e9523 0x209463c86491021)) (q (w 0x16645114dfb9bf6 0x207270ec55d1c2f 0x2c744138e1d1b56 0x36ae4ad882313ba) (w 0x387e25881bd018d 0x20742ae841f09c5 0x205416087d71c3e 0x1fcc410861f1b56)))) (q (q (q (w 0x43410d805d1032 0x72c0738dc5022a 0x8ac0348b970566 0x20446fd81c5038e) (w 0x36ae179832d18f2 0x6bc40a8df90fe5 0x1f5a710c1970376 0x36ac0a48e2100ea)) (q (w 0x8ac03488db0702 0x20446fd81c5038e 0x2d3c41047d798f2 0xacc6f388271bfa) (w 0x20645ea8826969f 0x277449e86e11a52 0x17f43388b4f102a 0x4bc40f8dc51036))) (q (q (w 0x1f5c0908def0256 0x2c940e581c51046 0x20446fd8b9712b6 0x242c27e47d798f2) (w 0x256e6a781509217 0x108a592c6d30635 0x1b6c65a4b4f88a2 0x1a042c3872c97ab)) (q (w 0x34a623083f498f3 0x1c6a5c1c3fb1705 0x23e26d5c6f30b22 0x19dc3874dc58ab6) (w 0x37ee25085cc9bdf 0x2772710c41b0b85 0x297666d8a8514ba 0x43c18783630fe5))))) (q (q (q (q (w 0x204c0e281c901ce 0xe644ac4a858fae 0x18b42458a0299b7 0x4ac03e81489c47) (w 0x20c17d87aa9c4b 0x84c7128149065a 0xb8432882468f57 0x164c56388210426)) (q (w 0x389e0908deb0106 0x20726fec63d1bf9 0x20c0a985291c4e 0x2e5c03a82c49c4f) (w 0x19241154b9797b2 0x5243d580691022 0x2e5a3d5c1c5038e 0x936128824d0c92))) (q (q (w 0x37ac1268e271021 0x6c46fe88210f56 0x3554412424d902a 0x3e43a7877f049a) (w 0xc3418483630fe6 0x2c0018a851bbe 0x1f5c4098819038a 0x1f5c6f040038392)) (q (w 0x9360da83c08017 0x94604181e50491 0x209a3bfc3fb1461 0x1eae1c0839915aa) (w 0x6c440e8ccd0fe5 0xbe4194481d837e 0x6c43d583be9463 0x205407983490fe6)))) (q (q (q (w 0x724005830d0612 0xc3eb8813038a 0x1eae1fd8d488007 0xef2542c55b09b9) (w 0x39c5204b978692 0x2f6624185e69483 0x1b442808aaf1215 0x164419783290242)) (q (w 0x361e3278d869bbf 0x38626c2c64f1b09 0x156c3884de18c8e 0x37f629286ee9bd7) (w 0xc40d8e198cb6 0xc6fe881a9c4f 0x1b143638a929c53 0x1494716ccb51c57))) (q (q (w 0x19546f0881e9c5f 0x204671388111c52 0x206c4088b871031 0x6ec1e240038006) (w 0x206604181529023 0xfd240dc12f0299 0x132c5b0481f8082 0x6f425885e49bc3)) (q (w 0x38a636e8bbc9c4f 0x38c6277817f09da 0x2c40a8823133d 0xc241b187f3103a) (w 0x1f5c40981c50392 0x18723f9c00b102a 0x1a0434688210c7a 0x209c0e581c70e52))))))) (q (q (q (q (q (q (w 0xe00188250fe6 0x7140e48b970611 0x1c0463787d71026 0x1fcc41383990006) (w 0xe00588151046 0x2e2bb86dd09dd 0x1e720e2c3cf0f45 0xf3c3cf41c7879e)) (q (w 0x72e1e785ec8393 0x358a1e7c6d918d1 0x4544d745ed8986 0x1e7e370892e8f3b) (w 0x2c5a3d1c6e11831 0x18dc58147d78c6e 0x204e36f8d1a8fe7 0x83a40ac6e11751))) (q (q (w 0x6dc5a5420f8ca2 0x20863308d36903b 0x3172411c63717cd 0x15941f348258dc2) (w 0x209e0cf8c1287cf 0x2da2497c43f12d1 0x1b846454969822a 0x2b960d88ae4935f)) (q (w 0x29c25a5c26917f5 0xbdc3ef4a718372 0x209626388248fbf 0x34424c9c5651325) (w 0x112c5ef4b69873e 0x2f7e2b28c2c9753 0x22f25fdc12f1aad 0x10c2609c63f0c8a)))) (q (q (q (w 0x263a2a6c54d0ab2 0x64630498f8bd6 0x30b63248cdc9833 0x1c9a62ec637131d) (w 0x1a5e36086970b66 0x261a630c1db0619 0x367c2a64c69896e 0x322e001898709be)) (q (w 0x211a66ec65b0dd1 0x180c1fb4d118222 0xf5268dcd690082 0x1b4c019888300fa) (w 0x34de200861a9107 0x12d45bd4d578bd6 0x30325bdc4fb0846 0x148c7134c0d9182))) (q (q (w 0x1ae426e4d638b62 0x1f410882449c67 0x4b409487ba9c6b 0x54007811e9c6f) (w 0x38ee26485189c73 0x38f62b289cb09b5 0xc398874b01ed 0x390613481e09c7f)) (q (w 0x3342721c2bd0945 0x4040a64cd18222 0x33946eb4e458252 0x54a672c1150dc2) (w 0x2d62723c529037e 0x69c2e64e4985e6 0x8fa725c5630942 0x19ac4ee89190556))))) (q (q (q (q (w 0xf442c084f29c9b 0x13ca727c4350882 0x164c4574e5187ee 0x22ac52e4e538b32) (w 0x201a72ace530b26 0x20044ee8ac7041e 0x395459d83711016 0x4fc09e81210a3e)) (q (w 0x2774636880a841f 0x1ca411f8e53041a 0x39340cb83b50772 0x1b4c727807d0292) (w 0x1f7c0f5831b0d9a 0x147c72481150dc2 0x3956107837106d2 0x10fc33484b30d59))) (q (q (w 0x8fc10689dd0872 0x52472681bb0772 0x1b4c17b8e4f00fa 0x392408a86e10636) (w 0x1ca21dcc37106d2 0x23544418149076a 0x158c27988fb098e 0x110c40583f70b02)) (q (w 0x1b84337866b0872 0x39361b88349022a 0x2d84727820d065d 0x39344ee83710dc2) (w 0xed472a83b91c92 0x393608a820f0292 0x57c21b85451ca1 0x3934728c4c71b86)))) (q (q (q (w 0xda472481150dc2 0x393672a820f06e2 0x393a728c6e11ca1 0x394408a86e11106) (w 0x39541dc8e4d00fa 0x4541b48371041e 0x394c2e3420f9c92 0x1b84107893c8773)) (q (w 0x45449f420f822a 0x24fe106823e9107 0xe5c105813d065d 0xda448c89dd15e2) (w 0x83e10788b71106 0x22c2441c1270fa1 0x53a578c401162e 0x83c08a807d0256))) (q (q (w 0x246449f82649c9b 0x30ac727844300fa 0xda41b886d305ee 0x1b8418a831b06de) (w 0x24fe1078e49022a 0x316a727c3d51c9d 0x45437083190da6 0x24fc0f5820f1c92)) (q (w 0x395663688009ca3 0xdc472688251c9d 0x83c49f81eb1ca2 0x83e08a86e11c92) (w 0x24fe0ce81a10fa9 0x29b6319866b14d9 0x1f82726c6c71ae9 0x1fb400b80130032)))))) (q (q (q (q (q (w 0x2f665ec85e09c9f 0x178a728c5b10a31 0x209272bc4ab0af2 0x145a412c109167a) (w 0x144a72cc05700b6 0x166c38d4e5b8b5e 0x190c2114e5d8df2 0x1b0c36784f29cbf)) (q (w 0x172c22585c69cc3 0x55600181549cc7 0x25ea545c0031515 0xc398497b8006) (w 0x36001800c8e63 0x25e239ac0030e69 0xc39f49798006 0x1cde00187368e7f))) (q (q (w 0x1dda39ec0030e79 0xc3bc47778006 0x1dce00187728ef3 0x1dba39dc0030e75) (w 0xc12b476f8006 0x2d460018b5084af 0x2482625c0031895 0xc61e49218006)) (q (w 0x2f360018bcc987b 0x367a43dc00310f5 0x14fc2dc40038006 0x399624b89209b3f) (w 0x399e295851f1159 0x39a603e8211048d 0x2232735c5251125 0x13f2736c0ff0216)))) (q (q (q (w 0x14fc2dd4e6f8242 0x39ce1c58dbc9ce3 0x187a73ac73d0eed 0x49427e4e77880a) (w 0x1b8c7338e6a9cf3 0x39ee308832c9cd7 0x17bc109864d0c59 0x22940ea88329cfb)) (q (w 0xa0413a86aa9cff 0x77c39e87629d03 0x6bc04281509d07 0x1dcc3b482069d0b) (w 0x3a1e2f58d12840f 0x6400980170fa1 0x1cfc2184e89916e 0x132c09885129d17))) (q (q (w 0x91c01982409d1b 0x6fc29185e69d1f 0x3a4e097832a9d23 0x4bc5144e958da6) (w 0x1dd43d7856c9453 0xc2c0138e828adb 0xc2c42c47af8612 0x3a0e38886b70de6)) (q (w 0x3a5e2d083fd09f5 0x100420180030391 0x854209862e9d33 0x3a6e0668e3e842b) (w 0x3a762c785890f41 0x265a74fc2930d11 0xcbc19589978416 0xcbc4cb8b3e9d43))))) (q (q (q (q (w 0x15a40798a08932f 0x3a964a1872e9d47 0x3a2a50ec3551439 0xfc0a94ea787b6) (w 0x13ca754c3f5006a 0xdfa755c6e1023a 0x3ab6336866b0c9e 0x18ca757c6bb1339)) (q (w 0xb8441e4eb18426 0x182275ac6451d67 0x19a421c8607103e 0xe6446a481f8cda) (w 0x3ae63248eb29d6f 0x235475dce5311bd 0x3af627b83810732 0x280a75fc3631015))) (q (q (w 0x182c4604ec180b6 0x3b16325862c9d87 0x8b40ea81ff1182 0x3b1e336866b045e) (w 0x3b1a764c1d5045d 0x20f41728e4f00ea 0x10e41598eb905c2 0x3ab44688443087e)) (q (w 0x1d45db822e9d8f 0xb941708e4f107a 0x110c21f84390566 0xecc76388550dc2) (w 0x2ede75688d11d72 0xc6469986d315b1 0x2b66370811519c2 0x19ac31680650c55)))) (q (q (q (w 0x2a243194ecb8cda 0x3b36336866b0436 0x156c45b8ab10845 0x30341f08ca50a96) (w 0x10fc21c84430dbe 0x36c3c64ab187f6 0x19bc4f583190daa 0x148c62249eb8cda)) (q (w 0x237c2cc85a5116e 0x110c21f84391d9f 0x311455885109da3 0x3b4446f85870b4a) (w 0x303475a839911aa 0x3b344f586c50dbe 0xe04221843f0872 0x3ab446883b3076e))) (q (q (w 0x2edc44e8ec710aa 0x27ae527880a8767 0x3b1c42a82f30765 0x2ac60978c448767) (w 0x22725dbc12f0659 0x39c08a810d13d6 0x10fc2dc8c7093d7 0x4b44ad4eb58886)) (q (w 0x353c56a88aa92b7 0xe6409588d502a2 0x3682763c3b70702 0x35c0a94ecd824e) (w 0x8747664ed182a2 0x984763878d05c2 0x4ac3c64ec78766 0x4845634ed3824e)))))))) (q (q (q (q (q (q (q (w 0x235445585a51572 0xecc4648399025e 0xece1db8ec71572 0x10e433582e51381) (w 0x3aca763c669087e 0x3b3c46a4eb38c7e 0x110c21f84390732 0x156c6344ecf8702)) (q (w 0xece76783b29dab 0x2a2a767c5991d11 0x3b5e38e88df0b3e 0x1bbc7638527103d) (w 0x2ac2293c6d70caa 0xf6419784250802 0x8b40e681ff0c1e 0x110c21f8439045e))) (q (q (w 0xacc03a866d0cd2 0xb94727883d0766 0x3acc21c8443087e 0xca2558c52711a2) (w 0x1d460a4ec783fe 0x23447598ab10d8e 0xacc1728e4f0a4e 0xecc221843f0872)) (q (w 0x4b43c64527907a 0x2302558ced102a2 0x19bc39445278a4e 0xecc3944eb38cd6) (w 0x87276cc66f0cd6 0x184c130832f1a9e 0x202c2cc8c6c9db7 0x3b6c0a881970362)))) (q (q (q (w 0x3b6446a812f0766 0x267446d88549db7 0x3b6c28f889d07c2 0x20f42f583b3025e) (w 0x10fc2218c450a4e 0xbcc763499d8872 0x8bc11681d510aa 0x4bc0a84ec78c76)) (q (w 0x1a429181bf1db7 0xacc4ce88b71d8e 0x110c622883d0766 0x26762938439087e) (w 0xcaa763c34f0eed 0x2ab2555c3291556 0x3b7630983b305e6 0x7fc197812114a9))) (q (q (w 0x18ec1d982b3044e 0x7544ce8ed911aa 0x3b7442a883d0a4e 0x26760898e468a4f) (w 0x1b5252ac11302a5 0xbcc336866f0986 0xb842934ed98dc2 0x3b76336862a8a4f)) (q (w 0x30ca76fc6f30e19 0xfec4fd4c338ef2 0x2152770c6330662 0x1d47644ee383aa) (w 0x10e431a864b181a 0x18b2772c443087e 0x3ae403a822d03fe 0x20f41728e4f0566))))) (q (q (q (q (w 0x23241bf88d105c2 0x10fc221866d0a4e 0x1afa75cc66b0872 0x3b947274ee7897e) (w 0x10fc21c82b305ca 0x3b9629388c90886 0x161c2d2872f11a9 0x42c0a44ee98a02)) (q (w 0x1e3476989349dd7 0x3ae4772883c9ddb 0x1d41164eb985c2 0x10e415982e51c9e) (w 0x20f40ff8443087e 0xbcc19482130c6a 0x23241d98eb910aa 0xfec7744e4f8a4e))) (q (q (w 0x4bc4558e4f0c56 0x19ac33788db0242 0x149c46483b30cda 0x1e321d9ceb910aa) (w 0x2302293c1010222 0x18454b4e4f87c2 0x4a4081814e952f 0x3b9625886a69d73)) (q (w 0x3ba6336866b06fd 0x2272777c38b0751 0x12d425b86d50dc2 0x3b92778c66d0cde) (w 0xecc173866b0cd2 0x3b72772c26104ba 0x13dc5014edd8cd6 0xf847614ef3887e)))) (q (q (q (w 0x280a761c66907b2 0x7347614ef5887e 0x147c1138423113a 0x3bd432486a7092a) (w 0x234441e82b30cd2 0x3b2c0ff83fb1dd2 0x3bd6335866d0c5a 0xf4a779cecb1de5)) (q (w 0x6bc0a5810b01fe 0x3be61ae83b09def 0x4bc77b880b0352 0x22ac324822d00d2) (w 0x18b476581ff1de6 0x3b9445b8edd1dea 0x19b43358ee911a2 0xb9c41e886b0566))) (q (q (w 0x3b2e13083b304ba 0xecc43582b31df1 0x3b761d9886b0336 0xf4c26582fb0c4d) (w 0x3b744058ef700fe 0x98412e82e7025e 0x189e2098ecb0766 0x125c4bc855b09b5)) (q (w 0x108c0378073093a 0x147c44e83e1084a 0xfec3138523116e 0x18d441e88850cbe) (w 0x189e765864b1182 0xf841a4855b1701 0x375c1c0889d0752 0x75442a82f30656)))))) (q (q (q (q (q (w 0xacc0978227039a 0x3b9646083b310d6 0x1e3440582a91431 0x10fc2918a771dba) (w 0x22dc10d86a505ce 0x189c31981ff1dca 0x974325866d0cd6 0x3b2c31a82610766)) (q (w 0xbcc6724627907a 0xf8442a889d0d4b 0x20f4117842503aa 0x16946384a199182) (w 0xc2435e84fb0b0e 0x3396352885506ae 0x112c29984711d15 0x13ec27f8423019a))) (q (q (w 0x12dc1f084df09b6 0x339276ec8850cbe 0x3b7444e86a51dc6 0x3c0218a1900e6) (w 0xacc21f83fb1406 0x230441e83b310d6 0x3445f04a199156 0x15a44ed8e3f19cb)) (q (w 0x136c07383150692 0x375c44e83e109be 0x1bc42a82f31de2 0x8b40e6802103aa) (w 0x286431981ff044e 0x19b433586271156 0x18d441e82b3110a 0x189e765864b1182)))) (q (q (q (w 0x984460890f0c11 0x2866336866904c6 0x2dd6336866b16e9 0x2dd2765c9550a25) (w 0x3ac2313c6270ca2 0x13ca758c66d0cd6 0xd5c4354acd959a 0x12544c54edd8766)) (q (w 0x19bc2d8872e9317 0xe2c4354ee38cd6 0x1ca446a4ee58766 0x19ac33783811dca) (w 0x3b941ab83a89dcb 0x3b961d9886b0566 0xca2774c1230e7d 0x1b7c50c4ef385e6))) (q (q (w 0x48456b4a199182 0xbcc1968ef11deb 0x215445586271192 0x9cc2fe4ef99dca) (w 0xbcc5db426f84de 0x3b9677288551df2 0x3be601d803f11e9 0x26335866f0011)) (q (w 0x25ea77dc8e911b1 0x236277ec2eb05da 0x161c5224eff896e 0xd6c4904a459452) (w 0x3c0e1f0898e9e03 0x1c32678c40119e1 0x3382782c6f50aa6 0x2af44054f078a52))))) (q (q (q (q (w 0xd241ab835d10aa 0xecc43582b30752 0x19bc1c087289e13 0x2c244744f0b8cd6) (w 0x4bc1974f0d8242 0x1454661814a9e1f 0x3c4e0cf83b09e23 0x8de02c82370439)) (q (w 0x3c5610e80651a3d 0x2c1a6c0c0651b01 0x3b94771851b064e 0x26cc42a4ee38986) (w 0x1e341928b590346 0x360420c8a770a2a 0xacc21f82611e2a 0x189c77283b310d6))) (q (q (w 0x147c77188b70986 0x8e411886089dc7 0x3c5e772866d0cd2 0x187c35c8b9309f5) (w 0x3b940ff866b0cde 0x189c46484010c7a 0x291a771cee31156 0x7fc200861f0d66)) (q (w 0x21ac77188d51dca 0x189c464863d0766 0x10644cc85109e33 0xecc435843f0422) (w 0x3b9428d8f150986 0x3b8c46a82610c4e 0x2702771cf191156 0x10e4335823905c6)))) (q (q (q (w 0x3b8c7728669087e 0x270428f8f149383 0x189c1308f191156 0x1de43e649c19dca) (w 0x106278cc68b1dc7 0x8c43054f1b80ca 0x5d42f34f1d8472 0xb9c25881bd0296)) (q (w 0x18402e83f51e3a 0x19a421c825d001e 0x189c77282370766 0x5fa0bac9c104c2) (w 0x1c4440581970a96 0xd5c3798a4b0762 0x21541bb83f5007e 0xb8c50c8f1d11d6))) (q (q (w 0x23040ba821d0472 0x10e4131826104ba 0x189c77282b30cd2 0xecc43589c1113a) (w 0x14541d08dda82eb 0x9841d98263025e 0x3c6c0ba8b391156 0x7fc31388c9087e)) (q (w 0x23220bac7171dca 0x376e3138a4b8c7a 0xea41c08aed0655 0x3c5c42a86c706ae) (w 0x227415988c11432 0x8e41d9886b1382 0x10044554f179dca 0x5d43eb8f1d8a46))))))) (q (q (q (q (q (q (w 0x232477281ff1e2e 0x1c647844f178c4e 0x22ac31084b709f6 0x89c0e685231e3a) (w 0x5d46ed8f17107a 0x232477281ff0566 0x5d64e0889d0c4e 0x89c0e68f0b1e11)) (q (w 0x3b940ff82b30c7e 0x189c464817511aa 0x3c5e78583a89bb7 0xecc43582b306ae) (w 0x286442a817511aa 0x3b946ed883d0472 0x100470788aa9433 0x7fc50c87d707f6))) (q (q (w 0x235431388c91dca 0x23520bac8b702ea 0x3acc2ad835711f6 0x3c2436f838110aa) (w 0x3c0e683f50c1e 0x8e441e821d044e 0x19b4334843904c2 0x5d477281ff0566)) (q (w 0x232431e83b310d6 0x28664e0889d0c4e 0x1adc76181cd0611 0x156c1ab87111b72) (w 0x286440f86df10aa 0x21ac0ba89c1113a 0x6ac03b481f8766 0x1cd41d884290e86)))) (q (q (q (w 0x25e425d8edd093a 0x10142ff8c8b03b6 0x221432f821f07c2 0x17ac4e0889d0566) (w 0x18dc3eb8b0308ee 0x23041d9886b02ea 0x7fc31388c9103e 0xacc4ca883d1dca)) (q (w 0x230431b8ee503fe 0x1de31388c9103e 0xecc43581a302e9 0x39c2ad89bc8e87) (w 0x23044e0889d062a 0x1dc42a8175103e 0xec250ccee50462 0xacc50c83490e86))) (q (q (w 0x202a3a1c3b310d6 0x21ac0cb81a9122e 0x189c77282370766 0x1c642e3423784c2) (w 0x1de43e6854d0d16 0xec41d7829b0666 0x89c03081d1046e 0x21543a1883d043a)) (q (w 0x221432f826100ee 0x11dc4e0889d0566 0x5d431b87d71606 0x207c46083b310d6) (w 0x3b940ff86271192 0x12dc76184da80ef 0x22dc44e88ab0ab6 0x1bbc296852b0a4a))))) (q (q (q (q (w 0x8c411c807711a2 0x2ce446441759dca 0x195478188c0846f 0x234431388c90c6a) (w 0x8e60ba883d00ee 0x22dc4558ed51181 0x1ba425885250dae 0x19ac11c86a70dde)) (q (w 0xecc12e82e70cd2 0x1dc468826102ea 0x1b545ea84ce8473 0x1b6c336866f05e6) (w 0x1dc468823910aa 0x9840ba821d002a 0x134422186271dca 0x8e4482889c8473))) (q (q (w 0x3c52173c07711a2 0x2ce445543b38a3a 0xb9c32a88c10766 0x7fc4648239113a) (w 0x189c772826102ea 0x1c3a03bc07711a2 0x19ac35441758de6 0x39ca11cc0770cd2)) (q (w 0x1cf43b542e786ae 0x1e3403c8ab08767 0x189e0dd8e4519a2 0x35544558ed51139) (w 0xdc44054719996a 0x31a454988aa8e87 0x156c75682390cb6 0x1b1c36c86e5113a)))) (q (q (q (w 0x1c6611c87190d8a 0x207e38c8cbf116d 0x196c1f0898f1079 0x3ab446482390c6a) (w 0x227440f86db10aa 0x1c6638c88b714c6 0x207e46c86b91a6d 0x8e438c86551181)) (q (w 0x1c662b1880a8473 0x136a48bc5910b85 0x43c2c049c1896e 0x17fa2c0c4eb08ce) (w 0x53250cc1d707ca 0x353c3c64ab1821e 0x542581c1511572 0x7541844c8b80f2))) (q (q (w 0x3ab602f84189bb7 0x27e2759c3e109bd 0x32924fcc66b0cde 0x16446794ec38ab6) (w 0x17fc65585fa99e7 0xdc438c88fa9957 0xbac18447198692 0xcac7788e6e9dbb)) (q (w 0x1a0c38d4ee585e6 0x2dd44644ef18b2a 0x31362a98c4c9e13 0x166c27d4f1587c2) (w 0x1ef278fc401097a 0x25ec30f4f218e76 0x3c9639e8c3c9e47 0x17fa5e8cbd10945)))))) (q (q (q (q (q (w 0x30a2793c1d707d2 0x14cc3864c29870a 0xd3c3874f298dea 0x18c5014f2b8dee) (w 0x243c36f860e9e5b 0x3ac44644f2f9182 0x3cbe1ec8f2e9d63 0x3cc61c483850eed)) (q (w 0x1f5c29387fb1181 0x8e446881ff0422 0x3cd658d886a9e67 0x22ac09783a111b5) (w 0x1c5c13182611e6a 0x3ce625b8e3c9e6f 0x3cee0df80770785 0x3cee79d838115a9))) (q (q (w 0x148c0978e451605 0x2c0e0df8f3b1156 0x54455c8e590f19 0x2c0e5818f369cb3) (w 0x40c4058ea31139 0xd42764f3781fe 0x3cfe79b878c9e7b 0x6cc4cc8e8d1cb1)) (q (w 0x291444e8ea31016 0x3cd44558523025e 0x2c0c42a83570de6 0x3cfa522c86b116e) (w 0xcbc55c814d152e 0x3cdc07f8ebe9cb3 0x2ae40a68d4f0f1a 0x22ac291812f02a2)))) (q (q (q (w 0x2c0c42a81bf1e76 0x149a522c8b7148a 0x2c0e0a6815100fa 0x2bb47698b591139) (w 0x3c747584aed85e6 0x12c453f4b5987f6 0x8b410e82c10fda 0x19a4130806900b2)) (q (w 0x29fe41e81ff00ee 0x2322758c5d518e1 0x29fc5ac8d751e66 0x2d66179832d0292) (w 0x280c464832714d9 0x4840958ad71c0a 0x9744f58eb116b2 0x10fc131866b0cde))) (q (q (w 0x12dc27b88d50cda 0x2d664358529113a 0x29fe0a78a7f0659 0x19ac3378b9311c1) (w 0x21ac4f58a7f0242 0x6cc1bd4b9385e6 0x1b8418c8a991d63 0x29fc7698b93113a)) (q (w 0x21ac4f5826304ba 0x7fc11b4a7f85e6 0xc5211bc32d1aea 0x20c0f481531d62) (w 0x1fec46082371da6 0x98c12e82f314fe 0x235445b8b5913d6 0x174c3564237948a))))) (q (q (q (q (w 0x23544fc82368ba7 0x174c6384237948a 0x291403b86690cd6 0x12c435645d3916e) (w 0x19ac16087ed13d7 0xd5c78b80770cd2 0x2d660cf83aa94ff 0x396474283810fda)) (q (w 0xd5c0d98d2f1da6 0x66c78583aa9727 0x29fc41e8b931016 0x22dc42a886b06ae) (w 0x174c11b8a4511aa 0x8de52288d513f2 0x235411b80091155 0x2342004c8b7148a))) (q (q (w 0x8de00482390c92 0x2411c863d11a1 0x18d411b883d1e12 0x398c73240098012) (w 0x33f44a982bb056a 0x197c1c589770346 0x242c88bf1110a 0x172c25087ec846f)) (q (w 0x20f411b88d48ba7 0x164475e8ee4846f 0x1c645c748b78012 0x1c66004807711be) (w 0x235411b88b710d5 0x16441c58efa846f 0x2bb46ba88c90012 0x22de11b88d505e6)))) (q (q (q (w 0x1c64464c197186d 0x83c44e80090b22 0x16f411b88b710d6 0x21da11bc00911aa) (w 0xb045a2471987c2 0x27e6359861c916f 0x398c522c4731241 0x1c844a983531792)) (q (w 0x39cc4bb81a319fa 0x221432f8bf10716 0x215400488d50b22 0x6ec1e14237846e) (w 0x1dc6e687ed0cbf 0x21ac46a80090b22 0x21ac0048ebd046e 0x1d3407c4237846e))) (q (q (w 0x20c77548858ee6 0x13dc2de8eb492ef 0x8de11b87170012 0x29fe14a829b0c39) (w 0xeac576c1a30011 0x3966089814e9727 0x39da742ce730011 0x3a1446a4e77840a)) (q (w 0x19ac337872910d6 0x2e4c435466f8702 0xd41fa466f8cde 0x10e40a681490a3e) (w 0x65c0dd85d29727 0x754460860f1726 0xc2c18480e7039a 0x22ac004866d0cd2)))))))))) (q (q (q (q (w 0xba4363866f046e 0x4bc46d832b10aa 0x174e41e82371156 0x65c0d387430775) (w 0x172a3a1c00900ee 0x19a433587431a1a 0x1cca335c00900ee 0x22744058743833a)) (q (w 0xeec28f83711a1b 0x19ac3f681bb0c4e 0x8dc455800900ee 0x19ae1c085d28c4f) (w 0x22747618f2f1b71 0x19a41318261041e 0x16f411c88d10cda 0x3a16337866b0012))) (q (q (w 0x171c405855d1139 0x53c0cb81b10a3e 0x20c18580e70292 0xcac10882e91dda) (w 0xe04004812f065e 0x19bc33582371156 0x1fb2335ce8510aa 0x65c0a480851b9a)) (q (w 0x359a742c0e70012 0x12846b3c7ed0376 0x39c0048e850b96 0x189e313866e9d0b) (w 0x23561cc88df11a9 0x189e313866b0cde 0x4543cf8d8d1725 0x243a5c9c00915c6)))) (q (q (q (w 0x202c11f855d137a 0x984073810d028a 0x986004807704c6 0x65c0d887331015) (w 0x393c21442638012 0x1fb43c684a10fbe 0x1a4041808500fa 0x69c3f6478d8012)) (q (w 0x202c05087331646 0x444086852704c2 0x974581878d0292 0x227413180770872) (w 0x98600485bd041e 0x19ac33788d50ba5 0x27d475b832a8873 0x37346b3452785d2))) (q (q (w 0x23042ae89bc8ba7 0x44c307880b113a 0x1b1c776803f0216 0x19a4197832b0422) (w 0x3782334c0090cda 0x3c6c05f8519006e 0x21411f82130552 0x16ec6e687ed0376)) (q (w 0x110c21f86690732 0x174c00485bd00ee 0x24742830f039a 0x19ac11b88ab0a4e) (w 0x19bc21c862710aa 0x10e611b88ab025e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(4,1925216),(5,69219305180665321144688788),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(59,1925297),(77,544759511306622050728527675525),(170,262466865186185465618499870747),(174,66196437058138960729112723),(181,810740302977540228),(186,8523710524),(226,222108194734179),(227,218259904036963),(228,224307217989731),(229,213861857525859),(238,10773132750418941878276),(239,10773348923201055662084),(240,10773348927599370608644),(259,32038674249289998237229062),(260,1324114368627269638),(263,1008923427472842921),(266,8560329705974398263431),(273,1648386740299874343),(283,1925207),(284,2040043),(294,7121298999746992775313),(296,1044931882184417413),(299,1806001728584532012),(303,105565801316527),(304,71031513160816367254700126),(305,1058452026109444181),(311,468429893160902701),(317,73752924623199418436657316),(340,13825794191),(359,106115624304815),(364,1053948428160475281),(371,69825498456117),(376,1819486138784964626),(394,103366241058964),(399,99517413433477),(437,1053948428361777309),(444,105565801316508),(447,1121527164670107874),(473,1328598175166021636),(476,1144031959606591520),(483,80273342496835),(487,1121517267924459668),(488,108311694327940),(489,109411205955716),(490,116008275722372),(491,124804368744580),(499,6778691661),(501,11953940565911115702276),(506,116561924366468),(507,125358017388676),(508,125358554259588),(518,12027736550504854511622),(520,8080475631340185878675),(522,126458200178887),(523,16712007905),(524,126457663250566),(536,15053020595190753755202),(538,112709740839044),(540,15771353148),(541,113809252466820),(544,120406322233476),(546,136901815607429),(558,130857454641328),(563,9187451443338951557268),(572,38387453479846891496267846),(574,106115624304809),(575,1148546562739552428),(608,1751951388109856789),(614,10884011393588319059984),(615,981902380739747986),(630,990910679573102740),(634,9261364524272049627284),(647,14966907031),(666,8523702366),(668,52232909922324),(678,123314344747336099095494722),(694,2150173130585465956269840052797468),(703,123160135106716),(704,5050924173756326852867019085807812),(706,1747456585514975276),(758,1121518367436087446),(760,15436906723),(773,1062977070777794724),(776,1071984270166614182),(815,106115624206481),(827,1639370194458083372),(831,130307430383788),(835,1648386740300070990),(836,1648378493358686254),(837,1648386740299874350),(843,1148552610657870031),(846,1144045712428294318),(850,1026937825176912004),(897,9003029041897000100018),(908,3837377677627222302761),(920,1751936540138848260),(922,1769950938648330244),(923,1787965337157812228),(924,414377898519330836),(925,1751958533056086060),(926,1823994134176776196),(927,1842008532686258180),(928,7748447747163028619411),(929,53332622876701),(930,9003056068993060544676),(932,3350799),(934,3252501),(936,3318037),(937,3350805),(938,3350811),(940,3350817),(942,3219749),(943,3252517),(944,3285285),(946,3350821),(948,3252519),(950,3350823),(951,1769972931565568044),(952,1801471740275482642),(953,1783483730447679532),(954,14352044320389790793794),(955,1819512527466643500),(956,1842030525603495980),(959,109411541114962),(960,3350833),(961,14499618272979467206722),(962,14942340130748496445506),(963,117268165960611931365933084),(964,3350845),(968,3252549),(969,3318085),(972,3252551),(974,99515802632276),(975,120960709206197),(976,14610298737421724516418),(977,8117535783463230546077),(978,3318097),(981,127008962322503),(982,80273342496875),(983,2028404386586195586886435954900998),(984,756685010740740136),(986,1026900988382969956),(987,954843394345042004),(988,864771401797632064),(989,1143994578694602878),(996,963850593599782998),(999,1035908187637710950),(1000,1008886589873487968),(1001,810728206269186100),(1003,544992186539229222),(1007,125906229469331),(1008,657604719426961424),(1017,544996034964398118),(1021,125906229469332),(1022,1053969319149797526),(1032,106115489988753),(1033,125906229502109),(1034,8117540287063797440645),(1035,69825498579009),(1036,972870438983204997),(1037,118761685516436),(1038,8301958157414907936913),(1039,495453140528382039),(1040,15053034108739421585474),(1041,544994935452770340),(1042,972894629648474259),(1043,4362461201),(1047,3984965149811403989012),(1059,105563250786368),(1070,69218973125751846554730556),(1081,3837377668281373466660),(1083,3837377668281373466665),(1085,2150098844208105591415719610859524),(1087,1026915284316102793),(1088,1013396237888684168),(1089,1008889338652557408),(1090,2150143409444798691865274177699844),(1091,1117012568181407864),(1092,13221683332),(1094,1116972980930379896),(1096,136349576364152),(1115,2398315442904628437009),(1124,88517196365909),(1132,56631157776466),(1133,12752167062),(1134,846776247090651269),(1135,8523595838),(1136,51682885672982),(1137,6383316631413488566420),(1138,468430992672694351),(1139,1148546560793501868),(1140,69825297276990),(1141,108313439240333),(1142,53332152991766),(1143,1098984424098644125),(1144,9408812373322977894598),(1145,140203706269907),(1146,66498963579883003948712076),(1147,51682885394454),(1148,50583374045204),(1149,8523579452),(1150,495453140528439366),(1151,990910679573217461),(1152,13540387581146570522690),(1153,977373484559269928),(1154,16712007893),(1155,468429892154327076),(1156,1044962122311188649),(1157,572017632124526614),(1158,846776247359185044),(1160,8412724170455587283040),(1161,9261116804849248575636),(1162,81919253839900),(1163,572010485164728400),(1164,1053948428160475305),(1165,106115489931424),(1166,1144013821154672724),(1167,1143996227424780340),(1168,262470492037476332793191841836),(1169,97867877499015),(1170,1098981675319402643),(1171,1098995419684708499),(1172,11946606655),(1173,810736454149341236),(1174,9187523502582592487574),(1175,1148545463630962895),(1176,140200686010518),(1177,104464947265671),(1178,12751913107),(1179,468429891147554852),(1180,105007722922016),(1181,16443031702),(1182,134153036538004),(1183,85771571437601),(1184,1053947328648847525),(1185,140203437580460),(1186,810736450055700532),(1187,954851638131720256),(1188,963858837386477632),(1189,1044941227764777096),(1190,88521222914112),(1191,47834460618772),(1192,8302007697010540576904),(1193,69825498669118),(1194,14161330326),(1195,46733808001044),(1196,106115624149152),(1197,118761685516423),(1198,972883634532098184),(1199,139648111247486),(1200,67076719288349),(1201,67076719345693),(1202,14832607354),(1203,869298093920936096),(1204,8117540287061850898564),(1205,972865490979455109),(1206,7822068051783042080809),(1207,981901280825409620),(1208,53332622934081),(1209,274854729019115366590001463342),(1210,69823350833184),(1211,761196308493156485),(1212,262468981064678267941168398340),(1213,2150190453584585897409895756611588),(1214,9002970490152766119957),(1215,8523595841),(1216,554002134774620196),(1217,136901345706132),(1218,572010484829143110),(1219,55531511914578),(1220,572013784035156053),(1221,941305654608928785),(1222,1098977826827305021),(1223,3837386693623106936873),(1224,73751559361466084355178644),(1225,57181383336013),(1226,3837377660034230853670),(1227,9408893424369824768150),(1228,14966317121),(1229,16712007861),(1230,1013427027099844741),(1231,128655813771421),(1232,69823350874141),(1233,1026926273861558336),(1234,9003056068993060806852),(1235,869299193498804257),(1236,8781695134059420057773),(1237,130857454665901),(1238,136904768676053),(1239,8634035592734449189021),(1240,140204578291884),(1241,35737685065760),(1242,97311141625888),(1243,130300315705397),(1244,454892702174330888),(1245,15905800284),(1246,55531511914516),(1247,106115489980583),(1248,50583374045252),(1249,69825498677280),(1250,468429892288561160),(1251,16845873244),(1252,1026919676791791668),(1253,67076383940677),(1254,1071984270032773325),(1255,125358554259621),(1256,134153036538020),(1257,8634116660276118233255),(1258,105011884277870),(1259,1099004215777730733),(1260,59379802611732),(1261,486445941139210300),(1262,1053948428361834670),(1263,1053946228801650845),(1264,7084401004151520624668),(1265,1143993478645817425),(1266,6174695484),(1267,50583239688252),(1268,382843355278901268),(1269,1071986468787191953),(1270,1098977826827509908),(1271,71333560125763489279221905),(1272,66497856775238581375606917),(1273,108307600261140),(1274,69825297104947),(1275,436895898602676292),(1276,554003234286264358),(1277,83019436843078),(1278,9002984002601855197205),(1279,8560320698775009263749),(1280,572010485164728352),(1281,117661570228358),(1282,62870636653085369849487502),(1283,6174507059),(1284,50581561843732),(1285,69825498357789),(1286,12751913011),(1287,7674624745369370738828),(1288,8523620414),(1289,9371909852130196578344),(1290,1126034062429560979),(1291,8523395679932774531204),(1292,468429893160738821),(1293,76773873955536453938405523),(1294,382841706011574301),(1295,81919790981202),(1296,35737685082148),(1297,53332622934045),(1298,8412580039323250475072),(1299,88517196365916),(1300,122060287959253),(1301,53332488675393),(1302,53199193175658590463164552),(1303,864795044384964763),(1304,12752216230),(1305,292766963879641105),(1306,864776894657568821),(1307,136904768684213),(1308,69825498677313),(1309,69825498619969),(1310,73751559406503730701631636),(1311,53332488675360),(1312,990910679572062229),(1313,9002984003701568995476),(1314,2251609936497483573855380341899308),(1315,69827176357953),(1316,69824693108765),(1317,129208052293737),(1318,9408893443614701092999),(1319,47834460299284),(1320,47834460495901),(1321,7674638247921580048417),(1322,972894628238917765),(1323,4058752127208035762198),(1324,2040037),(1325,136905574064343),(1326,1148546560793419936),(1327,106115624075409),(1328,46734747344916),(1329,16711950549),(1330,16712106215),(1331,139650863194285),(1332,66497856833787026402869393),(1333,16443228326),(1334,77077544414117043620905126),(1335,8302007728900404797638),(1336,9408893443612687442070),(1337,9408969986663605567636),(1338,1013430327178879174),(1339,118761685827731),(1340,468429892288282644),(1341,1117010915222388856),(1342,77077654945958849548648596),(1343,468430992672546863),(1344,1148555359034204353),(1345,128655814000800),(1346,53332018872340),(1347,8412580035474758303764),(1348,13356122247),(1349,314470321470415540720478142508),(1350,468430991665971238),(1351,16711999704),(1352,1071984270167023791),(1353,8486475169637500076200),(1354,1035943924047462534),(1355,118758464290951),(1356,9002983985007522218117),(1357,1053948427489247389),(1358,128655813943456),(1359,1013428677374115935),(1360,8412525993378942713876),(1361,1013431976446255264),(1362,1013428677844263072),(1363,1013428677172789405),(1364,8302021240249377882269),(1365,1035932379846656168),(1366,1035932379846680744),(1367,1040455769877504071),(1368,972894628239089814),(1369,12818833502),(1370,9408965505607322312882),(1371,11945697303),(1372,118757994446981),(1373,136904768790744),(1374,103366241058973),(1375,16711999713),(1376,106114818891936),(1377,55531042127901),(1378,127006345150639),(1379,56631157776406),(1380,140200686010534),(1381,1013431976379195542),(1382,4949452701291341344343972727504932),(1383,103366240837765),(1384,1044962122310475847),(1385,1013428124396994696),(1386,8523538494),(1387,56630687973398),(1388,972894630118334624),(1389,69824827531286),(1390,124807187701924),(1391,140204511650014),(1392,124806717800596),(1393,118211795779765),(1394,140203437596829),(1395,1067447680156934276),(1396,468418346275381265),(1397,140204176163009),(1398,15771115553),(1399,127005539614855),(1400,68917036327809877375901734),(1401,495453140528324646),(1402,1144019871287713966),(1403,9408965481964265341062),(1404,864795044049420444),(1405,1031423832416747653),(1406,140204511314031),(1407,16040476847),(1408,12148138134),(1410,9372044973318794821780),(1411,9408852906269715611798),(1412,11141300287),(1413,1148555358832672879),(1414,9003029036947452944562),(1415,69824693149725),(1416,106114617442454),(1417,1148546559988039830),(1418,8301827554674377588872),(1419,468430992873930790),(1420,468430992874070054),(1421,8523538497),(1422,140200686035094),(1423,1148548759615291564),(1424,16711876789),(1426,1098994319703179412),(1427,46734747541533),(1428,103915929854108),(1429,140203706007731),(1430,1071984270167023814),(1431,73752444949314401467441285),(1432,8523726910),(1433,140202632265900),(1434,125355601207437),(1435,136901815607460),(1436,56631627538470),(1437,6510329885),(1438,1031423831812767891),(1439,1148546559786713238),(1440,9002984002601855647813),(1441,69823350931488),(1442,292763116058705949),(1443,954849442665644116),(1444,12752142471),(1445,57181383041069),(1446,1035926876180766772),(1447,490949539357368390),(1448,14647138180723541983236),(1449,55530504822801),(1450,14942340133497879494722),(1451,1144039658134085701),(1452,35738289143825),(1453,1098977826223325317),(1454,1144039658134380649),(1455,98966516015165),(1456,950352440175247492),(1457,1013431976714764495),(1458,1148541614803321039),(1459,959382732328190084),(1460,140203236270255),(1461,1026919679208005684),(1462,1148546563343458440),(1463,1148544910586355878),(1464,92369111253032),(1465,98966181019700),(1466,129208187412649),(1467,140203236540585),(1468,140203236565161),(1469,4949452701289053749914950640992326),(1470,564567155771003225575670390932),(1471,486445941139406884),(1472,56826191711672146827321412),(1473,968389378672681031),(1474,382843355748802580),(1475,16711868629),(1476,752158315597078564),(1477,752191854459879465),(1478,7674638256168252833801),(1479,869298093987987519),(1480,53332488708128),(1481,8670938105673510207582),(1482,140204510666847),(1483,106115624206397),(1484,9150454357554480742416),(1485,81919321194564),(1486,53332421550148),(1487,727940178934465571109608914950),(1488,53332421550112),(1489,121502545199136),(1490,77078171589914098054824056),(1491,887303695062114436),(1492,57181383303245),(1493,981897982156210240),(1494,62870636594536924620849285),(1495,1144034165945630846),(1496,53199119357155448965939336),(1497,69827176415291),(1498,131403317633158),(1499,14429864102),(1500,53332018855968),(1501,876604),(1502,15302434957),(1503,876636),(1504,6174507067),(1505,6174498845),(1506,69827176046639),(1507,6174711875),(1508,69825296998447),(1509,743151115872550920),(1510,32038895664264827462058000),(1511,3984965149810598518789),(1512,262472305868950137102397882384),(1513,58830852235300),(1514,16711868597),(1515,468430990793400358),(1516,1013430876934627488),(1517,6174416941),(1518,6174548027),(1519,5704917069),(1520,4021845122763840700453),(1521,468430992672219143),(1522,468430992873758767),(1523,486445941273698340),(1524,468430992672809039),(1525,1148545463832150192),(1526,486445941273698372),(1527,140200686092464),(1528,69825297129531),(1529,140203236507838),(1530,468430992873545735),(1531,9003002018100078477460),(1532,572024229395554336),(1533,7969961822077259677844),(1534,69823350923296),(1535,108312969494662),(1536,3837377682025805750308),(1537,549495786166698034),(1538,4362559520),(1539,220702222412103702),(1540,468427692124020744),(1541,3837107435808439205893),(1542,1026940575633997924),(1543,53332622827552),(1544,1148555359436914878),(1545,1035953266741813289),(1546,7010564445921127768072),(1547,14966317118),(1548,8634058124478226407589),(1549,105011884277854),(1550,140200686034967),(1551,1071986467646316689),(1552,1144020420103487504),(1553,125906229428372),(1554,1787985130246430726),(1555,58830852235332),(1556,69826370871355),(1557,604182447060917304153515196564),(1558,126455112474729),(1559,269902968788186869195566759980),(1560,269902968788186869195566759997),(1561,33551602663459632861003820),(1562,127557308907629),(1563,53332622876704),(1564,6174761020),(1565,1148545463832297638),(1566,14905446628855839596585),(1567,127558852821167),(1568,117110941851805),(1569,140202632290485),(1570,981902380337037398),(1571,1148548762098712766),(1572,752158315127275528),(1573,21103644601263457654040081686669410348),(1574,6107603012),(1575,69826371108929),(1576,1148546562739675308),(1577,1148548762568237233),(1578,116004651442244),(1579,113261375807631),(1580,103908211408928),(1581,73752887684684622807072900),(1582,4464575992129231691817),(1583,3837138965954975301639),(1584,454892702778163205),(1585,140204444541150),(1586,67076719386653),(1587,122408425186410819356295234),(1588,55531511930965),(1589,9408965499558397796542),(1590,53332622442525),(1591,128655813984433),(1592,15772401790),(1593,954842292349993041),(1594,1130537659036631188),(1595,140203706007675),(1596,140200484135007),(1597,959366236432547868),(1598,106115489857681),(1599,7674633752568625479820),(1600,73752444949314404689027219),(1601,136904768790743),(1602,8523726942),(1603,66498484090639526938181777),(1604,140204511314095),(1605,972865490509766791),(1606,12818833505),(1607,35737349496864),(1608,3837386693622905561120),(1609,57181383442509),(1610,16711983319),(1611,130307430326404),(1612,6510207008),(1613,3837386691975785865248),(1614,1765480330611507246),(1615,8781713156154913759408),(1616,7674638256168252850309),(1617,104465551450281),(1618,815218059786289237),(1619,1148538315999994054),(1620,116004651442196),(1621,722988418740655753939327975428),(1622,631416522428763731119649030182),(1623,67077457584181),(1624,131407076188294),(1625,119859250946199),(1626,16712106199),(1627,515044718053547161499015979150),(1628,436900846606229533),(1629,4219246330294658346999938901147780),(1630,14832099388),(1631,16712106209),(1632,1148546563343655089),(1633,126457663250569),(1634,69521536635570077949935753),(1635,1044961021390258340),(1636,118759202390151),(1637,122060287959250),(1638,8523620381),(1639,131404995559591),(1640,972877036052947077),(1641,118761685827750),(1642,126458804101254),(1643,6198763614035793461288),(1644,16711983320),(1645,140200685936800),(1646,16712106153),(1647,47834460635158),(1648,118757994430599),(1649,73753035317174659844440212),(1650,32946955245681382145564691),(1651,73752887527039391577047172),(1652,62870636653085369849487496),(1653,9003002020299101733012),(1654,53332488675408),(1655,959370086871089300),(1656,468430992404308006),(1657,572023680042541143),(1658,12684615772),(1659,9003056068993060610221),(1660,756691059061342248),(1661,53332153073696),(1662,53332153073729),(1663,9003074085041173471396),(1664,83722024154955344087973954),(1665,720662262109577349),(1666,972895731307823254),(1667,91816133959767),(1668,855781792648306775),(1669,12752167047),(1670,1058462471134388318),(1671,1148548759816749222),(1672,864790644392108096),(1673,468429893161099300),(1674,56631627522084),(1675,9003024538847128756372),(1676,1035925232349929606),(1677,604185167070210948325298184340),(1678,1031423832416821381),(1679,972895731307823239),(1680,53332421566496),(1681,50581897322528),(1682,70729281737444505093890196),(1683,9224471042172816867506),(1684,130306356584580),(1685,9187469459386929922181),(1686,1013431976714764481),(1687,972870438983278725),(1688,6510256195),(1689,9002898420463094104198),(1690,118760477474949),(1691,495453140528414807),(1692,1121520017173348545),(1693,53332488675357),(1694,1148545463832068262),(1695,1013430876733325493),(1696,1013431976714305681),(1697,88859885128367218314510342),(1698,2398355985747239239697),(1699,1031427680908943508),(1700,127008962560169),(1701,1148548761964372158),(1702,140202833731774),(1703,118761685328007),(1704,8560104494653659848837),(1705,1044961020786090148),(1706,2040021),(1707,495453140528439383),(1708,66498889919009148548333701),(1709,119859586490514),(1710,972895731106570390),(1711,5172633489377868885745002412826758),(1712,1121520015226618004),(1713,140202833797265),(1714,1144037465621479623),(1716,9002984002601856114836),(1717,1044928033423761544),(1718,292768063391268881),(1719,1121499673456427156),(1720,1076417492459208774),(1721,8302007727800557535380),(1722,127005539770518),(1723,999917878962176135),(1724,8191327264457945694343),(1725,53330676531248),(1726,1121518367436087431),(1727,1121530463204942039),(1728,972895731106242695),(1729,1013430876934611104),(1730,140204444541154),(1731,17114800359),(1732,69218973125751839574630450),(1733,1013428673951482004),(1735,1130525566757953671),(1736,118209647952019),(1737,9408852908468806017232),(1738,9003002018649833898131),(1739,8560158541147924627616),(1740,1071986467646464175),(1741,999917878962151559),(1742,1013428677844263047),(1743,1008928926910300366),(1744,11141300371),(1745,140201759989950),(1746,1013431976446263489),(1747,16711876777),(1748,999919528296767623),(1749,69826371133527),(1750,1121517267924459677),(1751,7563957791726800871560),(1752,122602056712224),(1753,1062977070777794597),(1754,1117020816129425449),(1755,436884902144081949),(1756,53332018757692),(1757,69521425955105635693084806),(1758,53330676531260),(1759,999919528296767638),(1760,1144037465621381325),(1761,959366236768223379),(1762,53332153114644),(1763,792726454291046533),(1764,140200685912214),(1765,67076383744045),(1766,6510329873),(1767,1098977826827509893),(1768,74961665921338909939384468),(1769,752158319288533062),(1770,123709958054086),(1771,117110136520868),(1772,50581092057133),(1773,454896551270432809),(1774,11946762375),(1775,8523251537251001966679),(1777,53332622876737),(1778,53332153114689),(1779,69824827367446),(1780,56630687997974),(1781,67076719550524),(1782,125906229543045),(1783,13429779179795774930988),(1784,6973648475517619568776),(1785,468430992672743462),(1786,105007723020320),(1787,106114818891945),(1788,35738288914461),(1789,53332488224785),(1790,16712007895),(1791,16711950517),(1792,1121513419298078901),(1793,118761685926086),(1794,77078245444430635421286422),(1795,7859258839086304477311),(1796,3837386691973906481161),(1797,118209446748295),(1798,77078024065482410702323860),(1799,140202833797318),(1800,35738289143837),(1801,4362584093),(1802,53332622712861),(1803,69825498677277),(1804,16711868585),(1805,46733808115741),(1806,69825498619933),(1807,1013406682913554568),(1808,436900847076040773),(1809,70126220951341722831732870),(1810,92919471177863),(1811,123709958062225),(1812,134704470204557),(1813,1103508367040241832),(1814,1121522765549723816),(1815,136904634458280),(1816,544758907139085345617897300116),(1817,54432000286740),(1818,127554691563655),(1819,1144032512986611838),(1820,954862087519248519),(1821,999919528229519510),(1822,67075914219597),(1823,19949194611137382822494212),(1824,10773348927599706152964),(1825,831924723608170158329017245737),(1826,972895729160028307),(1827,1013427027099943048),(1828,117110136447109),(1829,6509797393),(1830,134705677934742),(1832,9408852905719624155286),(1833,139652338819167),(1834,7895909078422180773920),(1835,1013431975707672733),(1836,972894627567829125),(1837,8302007728900404797590),(1838,69826371084375),(1839,544991085618315332),(1840,1022438075987951764),(1841,53332622811168),(1842,2150175605558518084890695901233196),(1843,119311306784854),(1844,127555161366663),(1845,136903760986196),(1846,1116979029250982008),(1847,83019436843090),(1848,1144037465621504206),(1849,69825498456124),(1850,262463237744553761983627837444),(1851,468430992672366599),(1852,51682885648391),(1853,1071984270166507670),(1854,130857387729065),(1855,8412679160296561352741),(1856,1071984268623061157),(1857,1144013267573112852),(1859,468430992874053668),(1860,1008926177124515936),(1861,262470492037476332790507159556),(1862,122060287959187),(1863,1044931881915957381),(1864,1013430876867526849),(1865,14429962418),(1866,14430134462),(1867,69824827506767),(1868,247617931981227830882779701269),(1869,19949194611138482535448580),(1870,119687567288493311217205314),(1871,1648378493358686257),(1872,1053946777953443990),(1873,46733271146525),(1874,9408965508356302946476),(1875,2150158272886700103058918511525892),(1876,972894081436393632),(1877,8117526774614708363397),(1878,126457663250575),(1879,454900949316952105),(1881,55531042127892),(1884,972895731307405448),(1885,1144031961619898430),(1887,129203085746229),(1888,117661570228361),(1889,815218059786330197),(1890,1071983720276967590),(1891,14905446626656480772140),(1892,3837377660034230853640),(1893,999917878961815702),(1894,1360019),(1895,8265123243004034801759),(1896,118757994422408),(1898,55531847475285),(1899,314473646016356425058098823212),(1900,129207046414517),(1901,118761685516424),(1902,32989308690468),(1903,8523710556),(1904,589329282504707858800415850583),(1905,1652879341253935148),(1907,549493036447842323),(1908,15089828501747421724676),(1909,720662262109503621),(1911,69823350931504),(1912,572024229798355023),(1913,12752167078),(1914,83020040822866),(1915,65289336770478926436827270),(1916,66498963746517840032841861),(1918,2150190453584401461496005454520324),(1919,56631157776469),(1920,2150158270771006118245676865765422),(1921,3837386693624247787561),(1922,7248502869),(1923,1013427024885350535),(1926,747667363440779287),(1927,14429962406),(1928,569517707998579937306322583700),(1929,35738154827793),(1930,6778740821),(1932,38085258972469627871150124),(1933,126457663250599),(1935,69825901322327),(1936,1643872141999194156),(1937,144297005627753958997277645950011090026500),(1938,2150098845719447346883892655210500),(1939,3837377684775725506565),(1940,7248535643),(1941,7248240693),(1942,117661570228375),(1944,14905541226988472623148),(1948,67076048461901),(1950,8117540287059636330629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b6444e8aed186d 0x215411b88ab0012 0x110e24d8920887f 0xf8c2714527904e) (w 0x10fc1ab84388ba7 0x434686443f90d6 0x24f2313c009022a 0xcc0fc86698dbe)) (q (w 0xc5412e82630292 0x10fc31384390692 0x9745c9889c84bb 0x10fa12ec2371156) (w 0x22ac097825d04c2 0x98c1e2425d846e 0x10fc21c834900ee 0x9860d88ab080ef))) (q (q (w 0x1dc44e851f1d7e 0x215421c82371156 0x22ac097843f04ba 0xf844834077846e) (w 0x161c2cc8c70846f 0x35b2004c00900ee 0x156c47d40778356 0x24324883c84bb)) (q (w 0x292a131c23911a2 0x2344004863516ea 0x1cda004c2630472 0xd64798423981ea) (w 0x13c74d42638762 0x12dc47084fb0873 0x1dc435f443f800a 0x3212313c66704aa)))) (q (q (q (w 0x1994313466b88ee 0x19b62a98c388c4f 0x1cfc337cf150861 0x1dc633a870e8e67) (w 0x1e364078b1d0ff1 0x8ac117828d0411 0x15c42bc8baa8fdb 0x20f625b8eb29017)) (q (w 0x234a42ac0510455 0x164c41a486b9886 0x1ef437b8dee913b 0x22ae2a987751242) (w 0x822460c6f70e1d 0x39040f0822d0496 0xcd40c9424b8fda 0x30f405383830756))) (q (q (w 0x1d8c1254335856a 0x234639a873d0ece 0xdc40dc8399077d 0x235640288b1118a) (w 0x241e1158e410459 0x21a2487c3711279 0x19843338a4b995e 0x30f413183ae9563)) (q (w 0xd54188426397e2 0x18643904aed83aa 0x14d423b89208c33 0xbc2581c3cb190a) (w 0x186c3f642f18e7a 0x24843b7847b0ece 0x2c8e115822f051a 0x321446f829b1605))))) (q (q (q (q (w 0x1dc61ad87709607 0x2c4a5bacee90861 0x4043e84b138012 0xcb46e789ed0436) (w 0x22cc45d82f31626 0x30e61ba8b7c9727 0x31c6086837116f9 0x1e843ad87690495)) (q (w 0x1db41254d0d8eea 0x7260e581c90eb6 0x72435f85371a19 0x38320e4c8d101aa) (w 0x1e3436f810d05e6 0x24421886510de 0x24841a688aa8397 0xd3446045378aa6))) (q (q (w 0xf8c1fe8e8a9a1b 0xf8c1fe81c89acf 0x107c027844f096e 0x238425b84fb1dfe) (w 0x3636179832c8393 0x19a20e4c0050391 0x1e3446a810d06e2 0x29c43fb46698746)) (q (w 0x24334884d10b2 0x13740e484de8cd3 0x26320e4c83d096e 0x202438788d5821a) (w 0xba436f8661149e 0x199c25b86650d7e 0x20f40e48853117e 0x101c10189208393)))) (q (q (q (w 0x29c66128772907b 0x18ba612c1b118e1 0x4ac00d4c718436 0x1bc460d832a9b9f) (w 0xe4c1cb82649837 0x3a2a6f0c0090656 0x155607885550ace 0x8ba2b3c01f1815)) (q (w 0x1862605c01f004e 0x1dcc3b487ed0716 0x302c11582b50576 0x1866027801f004e) (w 0xcb400f80271891 0x10a2624c2f3087e 0x31226f7c3fd17a2 0x1552624c8e10242))) (q (q (w 0x3c4006862707fa 0x13c06680051892 0x312647084b709f6 0x383633386650d7d) (w 0x390617f8c490391 0x1dca131c19b04c5 0x237c5e183650536 0x1cdc3138a49190a)) (q (w 0x12dc27d804f001a 0xa474d800511c2 0x7240668e4109b6 0x13ec027800505fe) (w 0x1dca720c8e1096e 0x10043f64e4f856e 0x3ac63308ede9d0b 0x3ad60e783530621)))))) (q (q (q (q (q (w 0x186474d873d04c5 0x2fc4066804f000a 0x39040e488531086 0x98e47084b709f6) (w 0x18660e7826b0621 0x1dca5d9c6fb1765 0x10c230cc6191792 0x1c8438f84770df2)) (q (w 0x73c20f822e97e3 0x18645f8838f0ee6 0x9b411746199766 0x137c22786189d6f) (w 0x13c39f873709ba 0x1447084b709f6 0xa41f088d08c33 0x2a0e0048a829d7b))) (q (q (w 0x2342742c41f1d09 0x8ac20080270e66 0x524197806903fe 0x11dc0df80e710a6) (w 0x237c6428e3d0702 0x213406682630de6 0x48472080050392 0x238425b84fb009e)) (q (w 0x154c1a78b0284c7 0x73c30c82ed0616 0x137c22784fb03a6 0x186629a84b709ba) (w 0xbac2a983611605 0x13ec30c830d0622 0x12dc26e84df089e 0x1e842a9853c8c33)))) (q (q (q (w 0x321471e818f08ee 0x1cdc29a86f311be 0x1402780f501da 0x12dc47084fb0c32) (w 0x1da43f6426384c6 0x18661158773107a 0x2fc423781870b95 0x1d9c3b687830e67)) (q (w 0x2e742ac88d90fda 0x7c014802709b6 0x14d40028743087e 0x238425b84fb009e) (w 0x1c7a468c2630392 0x153237dc6fb0666 0x153629a85590e66 0x170c0c3844917e1))) (q (q (w 0xc2a684db0b8e 0x13c29a80051b8a 0x234447084b709f6 0x1a34596426384c6) (w 0xe1c1d4454d8c96 0x142a98d668ab3 0x13c26e84df089e 0x1cce47084b709f6)) (q (w 0x1004468c7850389 0x1c24581c6bf07fa 0x48c3994bf1889e 0x24c4558473391c2) (w 0x1ccc4698e0d05d2 0x12dc0e488e10242 0x67c1d341c984c6 0x1cce0048942874f))))) (q (q (q (q (w 0x250e2b285530f41 0x21a215ec2bd1c9d 0x24469880915ca 0x201457288649c83) (w 0xd3c76e4e4f8012 0xcdc60182089d7f 0xe1c3b9433784a6 0x107c75e4c038706)) (q (w 0xe1c1044ebd8802 0xc0c61e82270752 0x230461e4ed385d6 0x2eec60186770752) (w 0x73c76983089183 0x2eec21884071182 0x1cdc1ab866d0aca 0x1d9c00187c30e7a))) (q (q (w 0x33402780f50e6a 0xd5c43b48c1800a 0x230626c88c11da7 0x300c37e8c3d0751) (w 0xc1c70686bf1ace 0xf6c74281cf060a 0x1cf439b84b71d32 0x33407a87350ece)) (q (w 0x136c4c3804f000a 0x652460c4b71182 0x250a76cc295052e 0x1cdc25b84fb07fa) (w 0x3cc720800501ea 0xa3c0d681949dbb 0x2ea0cac2bd0522 0x2ee76c81ad030a)))) (q (q (q (w 0x230402780cd1db9 0x61647084b709f6 0x1dcc0ca80bb0459 0x23c35f853b0dfa) (w 0x3a146b381cf060a 0x107c20d8e9907b6 0x1d5c3a380f3096e 0x3d439a87670e6e)) (q (w 0x136c00280cd009e 0x13ec4608e41030a 0x23e07988e1096e 0x12dc1fe8943130d) (w 0x2304720808f000a 0x1407980f50e6e 0x13c0e480cd04c6 0x23e47084b709f6))) (q (q (w 0x1fb4160844b0999 0x7c0138c0b0852 0x31244298555087e 0xff42008ebd09b6) (w 0xec205dc005096e 0x2ea0c2c2bb06b2 0x13ec02781c9019a 0x2ee04788e1096e)) (q (w 0xff475e855509b5 0x10fc0068627096e 0x13ec02780cd000a 0x822006c8e1096e) (w 0xff420084310eda 0xa342b28553032b 0x302c720822b09b6 0x3c400f8029004e))))))) (q (q (q (q (q (q (w 0x7241318005001a 0x238425b84fb009e 0x1c52006c0bb011e 0x388426d408f88a2) (w 0x3425b84fb0ab6 0x2ee3c687f6801b 0x136c27d80290871 0x72600284b711c2)) (q (w 0x2440781b1133d 0xf6c2018d6684c7 0x13fc09280028523 0x12dc1ed82910862) (w 0xaf62d1859d01da 0x21521acce531175 0x106e09284ff0092 0x168c2ce84310006))) (q (q (w 0x286c0724439896e 0x133600282bc887f 0x5aa29dc26310dd 0x49427f416b8072) (w 0x189e4bd861c8aab 0xc4237ece4f1189 0x1cfa1afc1cf06be 0xfa4410873585da)) (q (w 0x137426f882f061a 0x1425b85a303aa 0x1d5e34687288e8f 0x74c75a87310b09) (w 0x1e3618582ed0622 0x24840378c3d18bd 0xad439d48218f0a 0x13433b822d0f7a)))) (q (q (q (w 0x208423a84ff008a 0x1adc175870f0f1a 0xd5c75a830b1776 0x20862d28e408f1b) (w 0x2084417c5a30861 0x208600282ed0e7e 0x88611282210539 0x2fc427f85a316e9)) (q (w 0x2c9c4108e0d0616 0x14e426e85650f1a 0xa7625b800509be 0x109c11682b70945) (w 0x100c03787a90402 0x109a100c7831242 0x11623884ff008a 0x2eec100882188ea))) (q (q (w 0x73c00282eb0602 0x11410043018836 0x3834185834f17e2 0xa7420d81cf0602) (w 0x14e426e85650ab6 0x11625b800509be 0x39040df8b8f1661 0x80633188b510d2)) (q (w 0xa3410086191645 0xbac1a483610566 0xc44115822f0d76 0x40e98023061a) (w 0x156c2b2878d008a 0x1426e84df0a72 0x10e2022c4b7164e 0x1364389866108a2))))) (q (q (q (q (w 0x1418283030d6e 0x159400284388403 0x80426d8bbb053b 0x11425b83050606) (w 0xc0622886768403 0x383426646198e2a 0x19ec307478d896e 0x17bc3468ec490ab)) (q (w 0x286e1cc872a9183 0x3402282010f19 0x14001882e8f1b 0x100c0378424905f) (w 0x159415a88aa9647 0xea40c683b09157 0x1efa455c8ab16eb 0x1efe35f8677038e))) (q (q (w 0x383400285a31155 0x6b40c94c49896e 0x24840ac82b7051e 0x8b40e386bf0dee) (w 0x124028840b0096 0x1d643aa812509fe 0x250c70680050862 0x156c25b8e0d000a)) (q (w 0x31242d185650a66 0xa740e78307105e 0x1e3426d85330aca 0x11407682011c1a) (w 0x11625b8b27001a 0x2f4c20d84390e8d 0x12dc02281d51326 0x250a022c00d000a)))) (q (q (q (w 0x107c125404b8b46 0x3540acc4ff15ae 0x4ac3e841c78e7e 0xa760d283b08403) (w 0x13fa21cc4030aa9 0x1360378907009a 0x20843c287630806 0x168c74585558002)) (q (w 0x1dac0ac47478b3a 0x2d542aa80cd0ec6 0x5662ce80290e8e 0x73420d475587b6) (w 0x22fc06882f11846 0x39c00282551c1a 0xbc6325860684ab 0x240df8a7d077d))) (q (q (w 0xbc62f782f08f1b 0x992410c00911cd 0x243fe42658012 0x239e00489de8ffb) (w 0xdaa483c00913b9 0x2454d436b8012 0x277e0048a9c93bb 0x2cfa4a0c0091281)) (q (w 0x245b64a9b8012 0x4e0048012953b 0x5a16cc00905b1 0x2400c40178012) (w 0x29360048a4c8033 0x314259fc00918a5 0x244d74b6d8012 0x29f60048a7c935f)))))) (q (q (q (q (q (w 0x2972624c00918dd 0x246604a5d8012 0x267e004899e98a3 0x349223fc00908fd) (w 0x245724c538012 0x2466004891895cb 0x3a8260cc0091831 0x247524c5f8012)) (q (w 0x274e00489d298df 0x32004c009132d 0x49c10049978b26 0x95612a88528403) (w 0x1d52660c9070629 0x1425b802904aa 0x132692c045001a 0x1d3c3ba876108ea))) (q (q (w 0x407b82550e96 0x211a026c005000e 0x1fe417981cb1a3a 0x310c477880e8397) (w 0x72c37e86df05e6 0x35043ed474f8dfa 0x1d43a7884d128a 0x1fb2125c54b0496)) (q (w 0x1da4125801f004e 0x168c72089430ebe 0x14cc2b2804d0b4a 0x12dc69284db0ad2) (w 0x342c38005008a 0xa94483424b932e 0x1d3e0df878d0786 0x1d8617486df1319)))) (q (q (q (w 0x214c70688bf0e26 0x2022389c6610cce 0xba436f856911de 0x2b5c06680f6931b) (w 0xa400284310ea6 0x72e0e588648ea7 0x3400280450ea9 0x12dc2b4875589b6)) (q (w 0x3476487880e9887 0x34960d881bf1005 0x1cb2487c90f1005 0x34943a7ca7d0e9e) (w 0x72c36f8d1d121e 0x1b34556490f8dfa 0x21641cc8a1b0786 0x16944878843128a))) (q (q (w 0x342c380451886 0x92c30980e7043e 0x2634389424b932e 0x214c70688bf10d2) (w 0x39c02284b70496 0x12dc53081ca8497 0x169402288430496 0x4046e741cb801a)) (q (w 0x243c334810d0222 0x216457287f68cd3 0x161c0228a4f0cd2 0x92c6e281cb001a) (w 0x92e00987d28397 0x72a334c6df11dd 0x5620e5c00d0b4a 0x95426d871508a2))))) (q (q (q (q (w 0x12dc078856906ba 0x72c0028045001a 0x140928e9a82b3 0x1c4e25b875484ab) (w 0x37b451e8b490035 0x1d5640282f30dbe 0x22ae45582bb16e9 0x1afc11386170389)) (q (w 0xd6c3848c3d03c2 0x1e143af88ab069a 0x34427f84751286 0x11425b8e3f1d36) (w 0x3429981cb000a 0x168c29b41c58aca 0x302c0f0c2b50576 0x14cc2b2804d038a))) (q (q (w 0x11400684b70e26 0x1360ac81cb000a 0x383445f87611775 0x11425b804d10a6) (w 0x2fc427f404d81ce 0x1d8c3b58123038e 0x168c5aa87470862 0x22aa0acc0050aaa)) (q (w 0x1402281590b46 0x1594006853909be 0x72c25b804d09ba 0x8c0f0822e82b3) (w 0x13742b284df0056 0x1400681cb009a 0x23520acc159096e 0x2eec40482e90dbe)))) (q (q (q (w 0x5644298e0d117e 0x1345278045096e 0x566346862a809b 0x71641e8be5044d) (w 0x200a0e3cc690099 0x72e4268863184a 0x89c14b82950325 0xb145cf41e1980e)) (q (w 0x1fb403a81ad03c2 0x33c35f8be10bd6 0x1e0407b800701a2 0x9543a687690eb2) (w 0x14cc00287a10862 0x7862d186750e0a 0x17ac3f68b550ed5 0x400f80271e4e))) (q (q (w 0x1425b89db03c2 0x156c2b48565001a 0x71c26c8045009a 0x6b4053819283c3) (w 0x2c405b8192814f 0x29c5748075045a 0xd9c1298333066e 0x1d243b687890eb2)) (q (w 0x33c27f84750cde 0x1425b8007019a 0x17ec35d8565001a 0x1364385860103a2) (w 0x1140e3855b0ad2 0x168c3ba40a7809a 0x29c07b874b0163 0x140f0870b179e)))))))) (q (q (q (q (q (q (q (w 0x15a42b2800d0a66 0x29e0e38045009a 0x2de14c82951661 0x9c79385eb0fd9) (w 0x64e07b8001003e 0x1afc17781c50eed 0x17ac2fe87050cea 0x71639d8786835b)) (q (w 0x13425b80a71d65 0xc540e68bd2814f 0x21aa0f0c10d06e2 0x78440485691d62) (w 0x114053885310d2 0x29e026800d0b0e 0xdd44738aff18dd 0x43418d83150d82))) (q (q (w 0x213445d880305e6 0x94e1f0804c83c3 0x17ac0d68be10bf5 0xea414a8194835b) (w 0x63419c4255844e 0x1d412a8335187a 0x18043f687050e16 0x1d243d087690f0a)) (q (w 0x63629984750862 0x62c6f786870441 0x30f41c38827075e 0x2f844ed834d1242) (w 0x1f2c0d6818d03a2 0x33c27f84750f0a 0x14cc00380cd01a2 0x1d343b48192819f)))) (q (q (q (w 0x94c26f80cf0096 0x264c0028045096e 0x29c0e38997009a 0x2b0c00685a5001a) (w 0x2022006c04d096e 0x7342b48349157a 0x214c5e98bbf1776 0x360268045001a)) (q (w 0x1c52022c6b70e1d 0x5c3e7404b8ad2 0x3302026c0130032 0x6e448d40a783d2) (w 0x194469e40cf86e2 0x62e3a7883481a3 0x63623a84710845 0x20d40df8a1f0315))) (q (q (w 0x20820c5c00d096e 0x64e1e183c506de 0xb4c4838821077d 0x20820c9c193058e) (w 0x6b61e183c506e6 0xe641e141c785c2 0x195c36f8ce28443 0xdbc5b6425383d6)) (q (w 0x5c12542559a8e 0x79c3a242978032 0x164c0c542ef8cae 0x1334414418b8b0e) (w 0x210426e84db0316 0x22c20c5c00d096e 0x164c52e81bf04aa 0x349212ac0e70b0e))))) (q (q (q (q (w 0x8844a2833581e6 0x62c12a82e10b26 0x79c6a9425598d2 0x13dc72943378cae) (w 0x7ac6cb890686cf 0x2164079853a899b 0x22ec0df83c5099a 0x2314170865706ce)) (q (w 0x13740c58c6904aa 0xaf4421418b896e 0xf64073885b04a6 0x3441584b709b6) (w 0x13740c58c6910ca 0x23422b418b896e 0x4c00c87b0811b 0x2f74691877684a7))) (q (q (w 0xd9e5f18d4284ab 0x9541d8828f0755 0x115e1ab871484ab 0x1dda266c6b70611) (w 0x1fd229bc34b06a6 0x2dc454d453986ba 0x20dc6118afb03e2 0x3425b8841130e)) (q (w 0x14ee17988f901ce 0x1ed4194831f0e65 0x6cc45e8e250426 0x32c07587550ea6) (w 0x168c3d084390e6e 0x1fec63488c51162 0x39c2c983a30a76 0x12dc26d8029178e)))) (q (q (q (w 0xbcc17f818b11f2 0x167425b84db07b6 0x15563e186768a77 0x17e4300c4cd0e21) (w 0x19be22b83570c2f 0x19be33785f31391 0x14ec5e382bd1051 0x3447c84b709b6)) (q (w 0x13fc3d588508d0f 0x1cdc07580cd0ea6 0xa425b87a10872 0x168c2ce83db109e) (w 0x136c29d866f178e 0x1a1c0c588f9096e 0x23e426d8bc7057a 0x88c3eb418b896e))) (q (q (w 0x17ac2ff422391fa 0x12dc4e484da857b 0x2c4a337c5f30a77 0x1a1e0f181e90402) (w 0x20d4343856903c1 0x164c0c58587001a 0x1c265b8814c83c3 0x11fc389c8131871)) (q (w 0x343fa810d0366 0x1ccc651447f85e6 0x1d16179837513c2 0x1ccc0f182d7047d) (w 0x1ee23a3c0570652 0x1ccc06e83290422 0x5ec18a827f1626 0x1d2646e82f302fe)))))) (q (q (q (q (q (w 0xe7c39988e71219 0x1d263a287488e9f 0x239c46e84010f9d 0x49c105821309fe) (w 0x1d3c46d83290242 0x6cc712810d05e6 0xc523a9c4b7021a 0x1ccc0f187559be2)) (q (w 0xbcc19683290276 0x201c20087d68eb3 0x20143ac81ff0426 0x248c00d47598ff6) (w 0x1d640808111026a 0x20c3aa475985e6 0x49c399801b03c6 0x1d56179832d0652))) (q (q (w 0x7fc1098b39100d 0x1fec71288050eaa 0x4446ee801a8eab 0x1d4c3ac87550202) (w 0x152c2c3856908fe 0x7860f082f30316 0x2a7223fc5931099 0x108c2148b4d00d2)) (q (w 0x1d5641485e3092a 0x13fc1fd8d491699 0xf8c21c873f0246 0x161c25b87551392) (w 0x6cc00688290a96 0x10c442685690fee 0x62c2c985650a66 0x8fa0f0c1e1108a)))) (q (q (q (w 0x1b444e481e704f6 0xcbc19687330d8e 0x1f4c1ec821100fa 0x3fc08584df16e6) (w 0x168c0f0427b81ce 0xafc1c1892083c3 0xd5c1d883ab0572 0x6bc4a685a30fce)) (q (w 0x24ca3aac879032e 0x42c3e847598256 0x71c41a476181fe 0x15a44018755001a) (w 0x14cc0f0855b0aca 0x10e400147558316 0x156c43c876b896e 0xac21c87368f03))) (q (q (w 0x137c185831105da 0x12dc4a184310f02 0xd5c43c85650a66 0x62c2ad875510c6) (w 0xb5c132475583c2 0x168c3aa47818596 0x1fd4572882a8eab 0x6fc0d987f88f0f)) (q (w 0x1dae002876a8f13 0x268c2008d4910cd 0xf8c39b47ab87f6 0x1eac27f8123024a) (w 0x12dc0e3876b129e 0x1e240068787000a 0x2ca416989b08ed7 0xe6448d8a1b0786))))) (q (q (q (q (w 0x1e84218876b0ff2 0xbfc0c585330aca 0x161c2d1800503c2 0x1d543c4800d0f0e) (w 0xc2c1f187348eab 0x12dc21c882f09be 0xd5c00285a30862 0x7843aa85330aca)) (q (w 0x7860c585690316 0x1cd636f81eb13a1 0x1d5618a81e31bc1 0x237411f82a111cd) (w 0xca44af808303d2 0x1dae17982131aea 0x233420085eb1a85 0x1fec46284390ed6))) (q (q (w 0x168c4a18769021a 0x3442084b710b2 0x62c2b4880f111e 0x3524466476b83c2) (w 0x48c27f8ad707f6 0x223c1f18b570e6e 0x137a3d5c4b70872 0x250c3d58439105e)) (q (w 0x210429984b70b46 0x62c2b2888f001a 0x23820c5c76b03c2 0x307447041e18242) (w 0x10e600688291056 0x39c2e381971ba1 0x1b8c27b84d111f2 0x1ccc004476b8b7a)))) (q (q (q (w 0x2384090876a8013 0x1eae0c5855b0ed7 0x20be086874f11b5 0x4c00c80170035) (w 0x6fc3438cc0907b 0xbcc56481930416 0x39c3fd8a248d0f 0x48458e84b711f2)) (q (w 0x210a435c43911c2 0x22ae21c894519b6 0x2c7434381350325 0x253408687488327) (w 0x15a43fc468782c6 0x21ac2a581930d0e 0x62c3d584391156 0x10e637a853c8327))) (q (q (w 0x952343c4950851 0x14078873d0336 0x12dc26e835d019a 0x13ec02784dd0392) (w 0x200a0e4c8e1096e 0x201a12ac835105e 0xbcc3a98d750802 0x4340d987128e93)) (q (w 0x343a487f51626 0x1d4e17989228e93 0x15a42a581210e91 0x13ec090800d04aa) (w 0x7242b488e1096e 0x35d417d87d284ab 0x5245a680830e93 0x20a425b827b1c4a))))))) (q (q (q (q (q (q (w 0x95442687f70366 0x48427d81c90ad2 0x64c00684b711c2 0x37420c9c18b0f56) (w 0x294469288030ec2 0x13dc26883990eb2 0x3441a88630dc6 0x300c1d541c983c2)) (q (w 0x3d46e88737032e 0x1b8c26880e7019a 0xa4212ac3570242 0x12dc18584df05da) (w 0x99c12a427b8cda 0x9ec09088790012 0x20d443c84f706ae 0x12dc27d804f001a))) (q (q (w 0x64c0c581c911c2 0x2b9440341c98f56 0x261c37e8d4910ce 0xff420187371286) (w 0x1425b83fb0802 0x3425b878709f6 0x3cc07a80ed0316 0xbec6ba42558326)) (q (w 0x2a1c1ec83368dfb 0x1e1c0e384b709be 0xb4c1e141c78f12 0x71c3fc47ab8732) (w 0x1e1c0f080090f56 0x12dc593800d0f12 0x9540e481930316 0xa444a184da838f)))) (q (q (q (w 0x1f520e4c4b707fa 0x72212ac1b3037a 0x9ec07680f50e6e 0x13c00283570cda) (w 0x62c47084b709f6 0x94a0c9c193038e 0xe4c13241c7802e 0x1b4432889088393)) (q (w 0x100446682539aea 0x13ec006884107f6 0x62c4708121096e 0xbcc6ba418b8326) (w 0x9ee37e87ba8327 0x236a3c3c5a50315 0x1c7c47083810242 0x1eae0c586f30f0e))) (q (q (w 0x20a2417c1bf13bd 0xca2435c00d0f56 0x37343ea48ab8426 0x7261cb81c891ab) (w 0x6c43fb855d0ed5 0x25ca3b5c843128a 0x23ec79c829b0aa6 0x1437988df190a)) (q (w 0x13ec200818b1d2e 0x246c1a48787096e 0x21ac3c3876b1086 0xf8c753476b8f56) (w 0x1eae0cb8b4287c7 0x1dae0c58b1b0ed5 0x2c0a435c29b0d11 0xf2c25b86f30aa6))))) (q (q (q (q (w 0x243e1388308921b 0x24ce38e8e9f0751 0xea24c6c4a50bc5 0xbb44864993978a) (w 0xa461f083c90522 0x3b407a87371285 0xa42486c4df09b6 0x24343798f390aa6)) (q (w 0x13ec0278c8508ee 0x39d2148c4b7000a 0x372c37d80ed01ea 0xa6c14888fb09ba) (w 0x238427d8c85009e 0x12dc37988df000a 0x13e3c3876b0316 0x108a0c5c7690f41))) (q (q (w 0x169438d42918896 0x84c30e88c68897 0x1dae332866303fe 0x352445f83e10bf5) (w 0x198c3308d37118e 0x34027883b0cca 0x24360dc899e8f0f 0xba43c3877f0659)) (q (w 0x12dc33386bf0ed6 0x13c006883b0cca 0x2774163836a801b 0x2642027c1b11236) (w 0x2b5c428476b85e6 0x194c711862e8eff 0x99406e83468f0f 0x237436081e3111a)))) (q (q (q (w 0x844473893d062a 0x1d3c46d83290416 0x23324c8c2f311ae 0x4841cf8de914ca) (w 0x239c1058b010652 0xbcc4c886db0632 0x2d3447e4997801a 0x2a243174a1f90a2)) (q (w 0x287c3298787144b 0x213c193868109ee 0x1b0c36b872b0e4e 0x3442b8cdd0d82) (w 0x6cc296814c8f0f 0x1b34191872a943f 0x216450f83238f0e 0x1e1e006899710ae))) (q (q (w 0x82c194839f06b1 0x264436d831911ce 0x13dc3c3847f05e6 0x1cca1acc587001a) (w 0x29f6194823f04ee 0xc5453e83270e55 0xbcc448808303d2 0x2a7668388ca950f)) (q (w 0x29cc5438193065a 0xe8c00688d71186 0x2a1e07387fb05e6 0x1b6c3b582350dd1) (w 0x39c543876b9306 0x24ea543c5870746 0x1bac0a786ef0476 0x215c073852d0646)))))) (q (q (q (q (q (w 0x2a1c42c847f001a 0x39c2c385a506b2 0xd6646c88ca8647 0xcaa49dc1e11609) (w 0x2af63638a879566 0x230c561cac31019 0x1fec00684b70ed6 0x2244589476b81ce)) (q (w 0x1dae1d1876a95cb 0x17c436a80e107a9 0x39c4cb876a9607 0x1dfc32989088ed7) (w 0x215c25b81210a1e 0x39c3618a1f001a 0x1e1c65f800d10ae 0x1dfe006885701ce))) (q (q (w 0x1dac3bf8de31099 0x369a3bfc3231636 0x265e42b87878a5a 0x1fdc4cb8cb91099) (w 0xc8c58d876b0efe 0x7846f04323801a 0xbcc1b8831503c6 0x20bc51188b88ed7)) (q (w 0x21b43b5880d0ad2 0x24ea3bfc5a501ce 0xbcc18c871706e2 0x27b46f08b04905f) (w 0x1b6c0f0893b85e6 0x1c5c07385a50efe 0x378416989dc8eff 0x52404187d305f6)))) (q (q (q (w 0x16940d88e2503c2 0x71613981c483c3 0x39c0f049978536 0x20645b941e19086) (w 0x2d266b0852d037e 0x16945a487431099 0x215c42181e10fee 0x29a0f0c0e70efe)) (q (w 0x2c7456488910416 0xbcc07388d710da 0xdc43a2886e814f 0x211c589474582c6) (w 0x37dc483477f90de 0x27b40f4877f16eb 0x29c36d89830632 0x210a053c0e705e6))) (q (q (w 0x157469d477f809e 0x1fdc5a4884d173f 0x29c42b88430efe 0x34073832303c2) (w 0x156c0cb8a00814f 0x8443a3832c83c3 0x26440828117111a 0x3458d88d705e6)) (q (w 0x1d1e527880c8647 0x248c446477f801a 0x29c191877e9693 0x28062ad8a008647) (w 0x3a1c46686530dd1 0x2c0a5e3c733118a 0x244e10582131226 0xc8c581c6db19b9))))) (q (q (q (q (w 0x2f3e74388cc8647 0x27b43fd8bc70651 0x1b6c4c181cd05e6 0x1b6c18c87fb1226) (w 0x244e4c181e905e6 0x23141238653179d 0x15c19d87331282 0x7344898d0b0422)) (q (w 0x1fec4c1831913da 0x6a329c6db05e6 0x164c61b4913949e 0x26442d2876a978f) (w 0x2b2456d88d68ed7 0x1dac082888d0422 0xdc446e82f30242 0xbcc3aa476b801a))) (q (q (w 0x1d540828b488eab 0x21b41b888dd0ed6 0x20ba3aac2f3001a 0xbcc18c87450b4a) (w 0xc8c3aa810d0db6 0x48456d86528e8b 0x328a329c77f1a22 0x35bc4f689070392)) (q (w 0x2dd23aac6db05e6 0x1114489476b85e6 0x1d5406b812b0ed6 0x1fe2222c77f0ca6) (w 0x78c59b4653949e 0x1114329876b1bc2 0xbcc19187450efe 0x3b041234323814e)))) (q (q (q (w 0x194e00e873c888b 0x2a823a2cde51099 0x196437447558dae 0x1d5400688571542) (w 0x341918857014e 0xc8e348862c814f 0x10923aac571110d 0x6ac6fd477f80d2)) (q (w 0x237625885e6905f 0xc52489c07d0f75 0x34a24c8c10d11ce 0xfe3068609007e) (w 0x62550c4070861 0x350256dc5710af2 0x15e43aa4b37836e 0x16b42d988868eab))) (q (q (w 0x351c56e803e9693 0x2f3e58d88d696eb 0x184424587810889 0x84c6ba825305f2) (w 0x1116587880c84a7 0x2e124c9c3891325 0x2c6c45d4be58056 0x301e54483d297e3)) (q (w 0x30762b285531241 0x19da5c7c349171d 0x2c9c4064c399e42 0x328e2b48c689887) (w 0x32e60d8836b0789 0x338e1b387691d39 0x102e20584071d15 0x35d2688c1211bd1))))))))) (q (q (q (q (q (q (q (q (w 0xc8c1324b6f96de 0x34a625084268647 0x22f2574c4a115d1 0x2cfa6a1c64f0caa) (w 0x35c19646a38d46 0xf261e483e29ac3 0xf8e19489bf1555 0x22c24dfc3e11735)) (q (w 0x91a5cdc8350c8a 0x1a643164d679232 0x213c32288289b2f 0x27ce07389f29b9f) (w 0x306a6eec6411e05 0x7ac5ba4c1b8d9a 0x9944e98d9696eb 0x365e31e886693a7))) (q (q (w 0x2eba6f7c6490019 0x1aa26f8c68d0d1e 0x18ec5f3429f853e 0xa7e155829e8d53) (w 0x235a5f3c0f30621 0xbac7914df79ce6 0x2a2a710c6bb05da 0xe1638f871b070a)) (q (w 0x1c62711cc3f04c9 0x192c67f4e258c8e 0x39063c28f3099ff 0x179a727c2eb1241) (w 0x522742c52d0366 0x1a645484e87835e 0x3a660e783089d17 0x5824f8c10b13e1)))) (q (q (q (w 0x1bc1164e9b8a92 0x2e9e01d8ba69d3f 0x38ea5a3c10f168d 0x147c5144e3b8b6a) (w 0x37b61798dec9453 0x3ae231dc63b131d 0xf344bc498f8a3e 0x38fe0028e3e92f3)) (q (w 0x2dd2205c3cb0815 0x19441294b758dbe 0x656201819484a7 0x3a8a6abc6391aad) (w 0xf2c0ca4ea186c6 0x3a960ff8cf0832b 0xcc2753c3f50c15 0x122c7964eb18d9a))) (q (q (w 0x122e73e8d4904a6 0x5326a4cd450fdd 0x27b45724eb99cda 0x52a572c2f31bda) (w 0x641254ebd80fe 0x92e2d985ad149a 0x304c41b86371071 0x19243218836949b)) (q (w 0x210431f88cc9827 0x3b6632488409d8b 0x274a76ec6d10655 0x23324e9c7811352) (w 0x22ca772c8c50c6e 0x18f445e49119222 0x3bb609082529dd3 0x3477dc63d1199))))) (q (q (q (q (w 0x185630a84fa9e07 0x22c2784c63d10a1 0x190c7744f0b8c86 0x38e60d98e389dd3) (w 0x82278bc3551ce5 0xf42764047808e 0x3c761a58c3c8413 0xeac18583811419)) (q (w 0xb6616c80c4941b 0x9923f6c1d30fd9 0x7b44ff4f218542 0xf4c4844f238bde) (w 0x1be429e490987ae 0x24da37cc59b097a 0x24de0ed8c6107ca 0x17fa793c45907ed))) (q (q (w 0xbe41984f2d8046 0x3cc6175830a9e5f 0xe0431986d10651 0x242c47483fb0d02) (w 0xec2799c4fd0a02 0x3cd61a9831104d2 0xf4279bc2c1045d 0xfcc1f680170032)) (q (w 0xf2c1e684fa9e77 0xf361c08c588797 0x16e262cce530b95 0x30279fc433086e) (w 0x3d061fb803b006a 0x3e27a1c4bd09f9 0x143988f458e96 0x1cdc0928b509e8f)))) (q (q (q (w 0x2abe55784fa9e93 0x379a37ec1270df9 0x2abc3904de78242 0x44c3e84aaf91d2) (w 0x26844014f4b8206 0x21dc52083109e9b 0x7243fe4a4183aa 0x3d462448a029e9f)) (q (w 0x17127a9c6d30651 0x1ae427d4f558942 0x12d435c8acc9eaf 0x3d661468bcc959b) (w 0x28627adc5ad15bd 0x2adc59c4a198c8e 0x352a55bc4010a02 0x31e452b4d4b8736))) (q (q (w 0x352e34d8d4a9ebb 0x2b1c46c81ff1e19 0x1732786c59119e2 0xeba2b0c49d0ac2) (w 0x1d479b4f5f856a 0x3d861c48f5e9e6f 0x288a7b1c19b1005 0x6744074f658a96)) (q (w 0x3da60ce87f89ecf 0x32da168c2d104c9 0x12d473740ab8156 0x95e12b878a996f) (w 0x3d223c5c11509e5 0x234a5a8cb510246 0x21ac38d45358a6a 0x1ae41b3850090d7)))))) (q (q (q (q (q (w 0x171a737c8d90802 0x24da2a8c5890aa2 0x22240a7493781de 0x355c4634f4989da) (w 0xa6464e4f6b8cc6 0x3dac6ab8b390f06 0x108c01183ea9ed7 0x1e4474e4f6d884e)) (q (w 0x13e430d4e9d9eda 0xe4c51844f98d72 0x1641984d679ace 0x38461aa8e109edf) (w 0x2ae40a881031225 0xece1d983669227 0xea27b8c6b31a6d 0x84c77943898712))) (q (q (w 0x3360668f469de7 0x26441648a2d047d 0x2140d7809103d2 0x3dd62a2857c9ee7) (w 0x30fc31589a904c9 0x1ca436486ff0e02 0x26a61cc868d18a2 0x214c7bbc79f1135)) (q (w 0x3de6657854b0ab6 0x22a43338661177e 0x192441d4f7b90d2 0x1e8c44d4f7d96f2) (w 0x309e61383d907c2 0x20246138813117d 0x2efc1ae88530a96 0x1cb45dd8733195e)))) (q (q (q (w 0x231c33386610d1a 0x3dda409c8d30b62 0x22d45df854b0ab6 0x234c58e88691026) (w 0x3dec45a4c279152 0x204e45488691026 0x2f4e45f81d517a5 0x231c40989a90c96)) (q (w 0x1494496481391a6 0x24c436386ea925b 0x3dee6c388d29eef 0x3df4613c12f184d) (w 0x22a446988c7117e 0x204c5bb883a9eff 0x17bc7be8f7f10a6 0x231c7bd88cf117e))) (q (q (w 0x19444d44f7d91a6 0x20ec52588c711a6 0x204e33386611026 0x231c7bd8643119d) (w 0x309c4294a4b9efa 0x204e4548a4b1026 0x188a525cf1b065d 0x1434765862383fe)) (q (w 0x16c4332866307f6 0x141628289548a1b 0x186a4aac11d15f5 0x146c2884c278c7e) (w 0x14345834f7b8986 0x143609785231c1e 0x145c76583fb0c45 0x188e09786650cc6))))) (q (q (q (q (w 0x19840d18f790b8d 0x6c455c46658cce 0x360459d87ad1012 0x24c41978e9505f6) (w 0x161c33288690732 0x143445a812f0c46 0x226c2ad8bbe8c47 0x143445a86230a3e)) (q (w 0x143645488d31026 0x144c29185991169 0x4bc19586d30b0e 0x199c4ea87170a6a) (w 0x6ac51946238cc6 0x199e2658cc48ccb 0x143645486230a19 0x1442311c68f1659))) (q (q (w 0x106428c48138d8a 0x28ce533833093ab 0x1e844a185571e8d 0xcc2596c0050e6e) (w 0x11c47ab4f79825e 0x2a245014f5791ca 0x18bc196868f0a16 0x1d43f1450b8c5a)) (q (w 0x3dfe0d288b69efb 0xf027c0c0650661 0x16b450d4f838392 0x3e1e1f08bec9f0b) (w 0x3a427c4c4ab052d 0x4c41e84f8b8956 0x3d443964f8d8266 0xaec6474f518a9a)))) (q (q (q (w 0x348c5ee8772991f 0x3e4616e80c89f1f 0xa8417c89190741 0x230248cc32f065a) (w 0x13aa7c9c54d00ca 0x3e5e79d8f958aea 0x35a274cc3611d31 0xdea7ccc6c70da6)) (q (w 0x153c2184f9b867e 0x279c5ee8f009f3b 0x1b8408d8d169e03 0xbec09880e49a2f) (w 0xf542884f9f8996 0x1e8c00d4fa187a6 0x152c2ad85630f6e 0x3e8e00688608f47))) (q (q (w 0x225c1798593156d 0x3e946ff88949f4b 0x245418c4fa59132 0x3e9e17f834906ba) (w 0x27b27d4cbd51125 0xca419687330272 0x1ccc58f4fab85e6 0x18943ce89ed163f)) (q (w 0x1896179821b0432 0x1ba431286551f49 0x2c847d486db1f56 0x4f40a1893a8c4b) (w 0x277c58d885e9f4b 0x18947d28fa91142 0x2282312c6db1642 0xcf455a4d879b0e))))))) (q (q (q (q (q (q (w 0xefc13b82651362 0x2ad61cc8b690786 0x8643fe82af1cf5 0xb9c42f47fd84b2) (w 0x193c55e86e896d3 0x361c5478e6b0b22 0x2da255ecabf112a 0x4f466687ff133e)) (q (w 0x2afc44a8a8f157a 0x2af631288491b0e 0x14b444a840111d9 0x226409788930242) (w 0x3b2444b48ed957a 0x19043f182c114b2 0x54c418806900fe 0x1edc55e88991a5e))) (q (q (w 0x4ac3ff8b47024e 0x2d1e312884911da 0x1bac44b86c7156d 0x6cc44a859314b2) (w 0x22643ff88ed168e 0x23b60978893157a 0x2d1e0cd859318d9 0x6f403f80931f21)) (q (w 0x225479b87e30962 0x75457b8733168e 0x20c431a86c10d8e 0x224c6d386ef0dd6) (w 0x49c09587b7025e 0x225c47686251092 0x2d1c44a409394b2 0x4bc44980930a5a)))) (q (q (q (w 0x2c6c450409391da 0x24e09788930126 0x140a476c3631bb5 0x20c444b88ed0d7a) (w 0x105c3c387ff0caa 0x100442f8121121a 0x212455e88990126 0x4bc44985a50c4a)) (q (w 0x23b60d8899e8a07 0x16942818b3b1129 0x23b43ff812f1126 0x3122281c09310be) (w 0x2aac1e18af785f2 0xe645418b2919b6 0x1bac3638d0896d3 0xe6444b8b69027a))) (q (q (w 0x189428188a114b2 0x4bc4498abd1132 0x24e049885f11da 0x140e55b82e90611) (w 0xe645b4cea5065d 0x1ffc66688a11b0f 0x2264320809311da 0x140a7c8c593157a)) (q (w 0xd5c52c889703aa 0x22642c98f9110be 0x140e3128849157a 0xbec16b82510f6d) (w 0x24c3ac832b18be 0x3a3c3db42518cb6 0xbe419087811cd2 0x2ed4061432185f6))))) (q (q (q (q (w 0x2141248e8104fe 0x33ec24a84a10fc6 0xc8419682110416 0x20c432d809304a2) (w 0x39cc45043218a06 0xb5c19047818012 0x21241ab87810346 0x140c41880930c4a)) (q (w 0x1ffc66688a08643 0x217c3c0c8ed0732 0x140c41882510642 0x332471c8a9684a3) (w 0xcac19682a7043a 0x14b43c386eb0d8e 0xa9c1288894854f 0x24e3128abd0126))) (q (q (w 0x39ac4498abd1c59 0x24c7358da70126 0x9460d787e28127 0xc8652b8b950a01) (w 0x1baa281c36b077d 0x20c484462594d6 0x1bf410982451c6a 0x2e561478920957b)) (q (w 0xa5a5dac65b1295 0x179262fc5b70b6a 0x3cec1fb4cfb8a46 0x38e60c483aa9c6b) (w 0x39a625e853309f5 0x28a2148c44f0521 0x16c45144e738b0e 0x13b42a587149d1f)))) (q (q (q (w 0x28a466a85149f23 0x147c261812f19ab 0xf642fc8f909f53 0x23941ff84228bf3) (w 0x3eae0cf87e09f23 0x248212ec35704b9 0x3b411c4fad88ea 0x3b425d84dc8473)) (q (w 0x3ec617283ba9f5f 0x1cb4365869313a9 0x120420c49d58e56 0x3ed61a489e49f67) (w 0x170a7dbc9e509b9 0x16c467d4fb98b2e 0x3eee2bb84ec99f7 0x1782565c5b11595))) (q (q (w 0x345a7dec5ab0ade 0x152c5034d178aee 0x3e842918ece9f7f 0x3b3e21a843b0882) (w 0x13aa233c51d08cd 0x31ec2794fa18dc2 0x3f06370854b0ac6 0x16027e1c2f30da9)) (q (w 0x13ea2c0c6d90a56 0x3eea7e2c4bd1e52 0x1b843c54fbb8a52 0x3f1e2d58d768f17) (w 0x1bfc38089d30c55 0x2b7c34686510d92 0x13fe35a84fe93a7 0x2b22675c6e119d5)))))) (q (q (q (q (q (w 0x1861798b1d00c2 0x3f2608081110f91 0x1f223a9c12b0ea5 0x33ba7e5c1270256) (w 0x4344404cef822a 0x3f362b48ca49103 0x3f3e03f80790f91 0x3f4603e80830f91)) (q (w 0x376a7e9ca07061d 0xb047894a07940e 0x129c2568bae9e27 0x3bec5f18ad69fab) (w 0x87c44785f30f5e 0x19c467f47af919a 0x25ec6f94be38dba 0x23145f188cd1d8a))) (q (q (w 0x223c469884103aa 0x9c40e687110d66 0x394c27d4be38e2a 0x1ebc46286730816) (w 0x1adc27b88d3119a 0x1c4437a86b50d66 0x3a45f1871504e2 0x180417f8e8301de)) (q (w 0xd8c5e18ea11142 0x194455e47af8ac6 0x3a45f187af039a 0x22843008e8301de) (w 0x158c75083631786 0x8dc26d47af85fe 0x2af66aa88a0846f 0x2f8e24e855f0b99)))) (q (q (q (w 0x26b26f9c40f0c45 0x346c2784e838caa 0x2af655e88d69a37 0x2fa104c0410411) (w 0x6d4243c0c9090e 0x3f5e166836a9d8b 0x992233c4c308cd 0x18027eccde105f2)) (q (w 0x14a40e682090a96 0x18044fe83109fb7 0x3e545d749fd86ae 0x130c2d785ab1e76) (w 0x65c6364f958dba 0x3e5402d88bb02a2 0x147c5148d1f0b0e 0x38dc08787bb101e))) (q (q (w 0x3f76450803d0206 0x228428f8f951451 0x65c73985c69f2b 0x38dc277854b0296) (w 0x130c28f84f10082 0x22ec4508fdd0dba 0x14fc60c4e739f2a 0xfec3558517091e)) (q (w 0x10a421282b3092a 0x13bc0e68841045e 0x18141ec8d1b1ad2 0x147c27880411c6e) (w 0x22847ee86dd0986 0x1fc260cce7300d2 0x30640428c099812 0x130c28f84f107b2))))) (q (q (q (q (w 0x22ec4508fdd0dba 0x306673980691f2a 0x145429f84891e75 0x306477d8e73942e) (w 0x13c427780411c6e 0x1b742618abd0a3e 0x39ca60ccfdd1142 0x15cc0094e738986)) (q (w 0x103c5374f958af6 0x15d42b7801294df 0xaf44664fdd8412 0x247c28f8c5a9fbf) (w 0x130c0fd82ff0dc2 0x35927f0c8a11832 0x82428a85130a7e 0x18026b2c4c30a3e))) (q (q (w 0x35947f04fe386c6 0x3596450812f0b7a 0x146c2618e5b1fb9 0x1eec2d78d789cb7) (w 0x15d42b78109175e 0x7ec3708fa109e2 0x35e628d84c31cb6 0x35e4020891d03f5)) (q (w 0x30640978d651176 0x7ec3708c5b1142 0x22ec28d8d790082 0x2284261812f1aca) (w 0x16ac289491d9832 0x84c1984d658986 0x57c0bf81b90742 0x35e63dd841901ca)))) (q (q (q (w 0x2d746bc84131fbd 0x96412d827d04fe 0x145428981fd0912 0x73436386e109d2) (w 0x130c02083d9118a 0x1042618c5b1aca 0x233477282bc89d3 0x10dc2dd85129acb)) (q (w 0x130c27483f70866 0x13a60208f8d0082 0x16ec28c841304f5 0x10cc21b8f8d1fbe) (w 0x13a428d8b5d07ee 0xf6446284c3039a 0x3646ba427b8082 0x130c28a84130f76))) (q (q (w 0x359413d84e70082 0x24741ec88c5039a 0x3e344508abd1832 0x1b84640427b8082) (w 0x13a670587ba89cf 0xd8c174880f020e 0x32060738311061a 0x2164084831309d1)) (q (w 0x24740e6803d1902 0x278c2e643139142 0x54a274c197036a 0x120c24786ab047a) (w 0x23f414c8f1893c7 0x103c46685eb0c3e 0x320623688d307f6 0x13a464089e31025)))))))) (q (q (q (q (q (q (q (w 0x15cc17088bb175e 0x203c43785770af6 0x18041b18357069e 0x2dfc42c86710cea) (w 0x13b4278854b0dc2 0x2d7426181cd0626 0x3064462891d04f6 0x360a13dc8a1157a)) (q (w 0x147c13d43138aea 0x9b41d8427b9142 0x244c0a644e984e6 0xee61dc88ba9027) (w 0x5da489c5ef0c5d 0x58248ec0d701ba 0x30660bf89e38a8a 0x13ea640cf9b1b85))) (q (q (w 0x1ddc4908b55080e 0x233413684530aae 0x1af4455870f0e22 0x223c46982e90d6e) (w 0x257c64087ba9acb 0xbcc0f181e919de 0x30146b28a2110b2 0x58c1d181cd0eb2)) (q (w 0xec41d5828f0702 0x9ec45788a106ba 0x39c188891e8eb3 0x11c44904c81839a) (w 0x15842a88e1517ba 0x13ea6b2c5630b9a 0x1134251846f08e2 0x109c59a8b8c9af3)))) (q (q (q (w 0x248433b83fd0be6 0x32ea5c6c7790f86 0x10a40fa81f100d2 0x111c6498451118a) (w 0x30f43d28d79171a 0x1c5435986f510b2 0x1c4430089e517ba 0x19240e6888f11a6)) (q (w 0x1fc415d82b50566 0x2e9a3d2c8410582 0x6542124b8d84fe 0x2e3406480690456) (w 0x15ac2ab84ed07b2 0x6f425887a50a96 0x32046b288bb0a52 0xb0415a82bb0fe2))) (q (q (w 0x210432483b10566 0x234c0b1835d0eb2 0x9ec45781cd111e 0x7ea3accabd1142) (w 0x7ee4b484ef0dba 0xee62a585770771 0xd2406e8b090755 0x43c1dc817f02f2)) (q (w 0xcc03c87bb035e 0x734324822b03fe 0x376042884100d2 0x4fc492817101c9) (w 0x2f435843b985ee 0xee42738d1b0c0a 0x37459a816b0dba 0x1924263822f0566))))) (q (q (q (q (w 0x21403c88410f76 0xcc034810f039a 0xb04324822e817b 0x29aa06ec0691082) (w 0xd5c4fe83ab0702 0xee6263882510b2 0x22ec273c4a118b1 0x1f43dd83b90a52)) (q (w 0x2f43f880dd0466 0x52a05ec1cd0066 0x14a40d983b992be 0x2f408784e71176) (w 0xae4442831089cf 0xec417582ed057e 0x7a442c83571442 0x73446984e7003a))) (q (q (w 0x203c55e88a104f6 0x394c73c44e78eb2 0x1af417683111e8e 0xd5c7ed88bb1442) (w 0x73400e81e910b2 0x1d64450827b115e 0x1e964af81488c0b 0x139c3f881af0c0a)) (q (w 0x1d6440780bd021e 0x139e4508abd04f6 0xee608785290771 0x110a302c10f0f49) (w 0x398c413835b0a9e 0x3c4c6028a2b19fa 0x6bc45d8e530fe2 0x22bc44788d30366)))) (q (q (q (w 0x9f467583768887 0x5e40bf88f5067e 0x441d18a2b0a96 0x822412c0390082) (w 0x209445d85290aee 0x139c42084430c0a 0x1d64407810f017a 0x2af4450827b115e)) (q (w 0x110e0d188ba817b 0x181610484e78a52 0x18143acc5770885 0x65c1dc84428c0b) (w 0x115401643b98c0a 0x1e1439e80fb08a2 0x1bd420d846d0ea2 0x1c444f28baf187a))) (q (q (w 0x15cc5ee86010e2a 0x223c469854b0af6 0x22bc11783a502c6 0x2f40e688a104f6) (w 0xb427381fa805b 0x1eec32480cb098e 0x1a406e87f100f2 0x73408786050772)) (q (w 0x210405e8abd1142 0x32e0cd880e805b 0x1e92016c0bd005a 0x376065810f032e) (w 0x3ee0bc8a2f02fd 0x37401c81e903ca 0x32c08781970746 0x1fc2065c0cb0eb2)))))) (q (q (q (q (q (w 0xb40658085033e 0x322016c8a1017a 0x12543f88197010a 0x9fc2e18dcd0b8e) (w 0x3a9205ec1fd04ea 0x3d3c19788cd1df6 0x257c05e81e70392 0x294c3f840bd8b26)) (q (w 0x37342e38c21092a 0x2f401980390b86 0x13c40740bd8b26 0x22ec10780bd0ac6) (w 0xf601e8818809f 0x6fc01e895f1025 0xb443788a10a52 0x21bc02788ae807b))) (q (q (w 0x2af4450827b007a 0x6845e6403d805a 0xa3430085c7069e 0x5fc117822b0a96) (w 0x203c133827d1db2 0xbfc3d7816b03ee 0x13e42081cd11a6 0x38c4778b3b101d)) (q (w 0x1fc403c87bb1b86 0x13c42c86e11b9a 0x3d1a027c06910de 0x13c0a440bd80e6) (w 0x228401e802d1ca6 0x22ec13d88af157a 0x13c0198148809f 0x43c3d7880e809f)))) (q (q (q (w 0x228413d88af123e 0x12fc7a340cb957a 0x140427e830d0806 0x257c00e8e5311ee) (w 0x22bc09081cd0f5e 0x13f206ecabd04f6 0x394c49e85631f6a 0x48445d88af1a3a)) (q (w 0x21bc06e88590dc2 0x13c13d88a1005a 0x31b2027c8bb0196 0x65c0d8880f1ca6) (w 0x21bc13d88bb009e 0xb34055404f805a 0x15bc0438baf1faa 0xdc401989690aea))) (q (q (w 0x391c670827d120e 0xf442c891f15b2 0x13c0df88a10a52 0x53201ec02d10de) (w 0x2ae0df852912be 0x15dc40783631fb5 0x2ae29480ab0412 0x43c40783631901)) (q (w 0x21bc027803d0156 0xa72016c8a1005a 0xd74789403d86ba 0x2ae2d58dbe809f) (w 0x13ba065c57309dd 0x43c7dd40dd821e 0x131c08484ee81c7 0xd45b341798dc2))))) (q (q (q (q (w 0x38c670815309de 0x35b20fdc1b30aee 0x2f7c2e64275833e 0x319c3bb427b8ab6) (w 0x11ac2ba847e859b 0x181c32b86a102d6 0x19e436e84fb0c1e 0x34dc42786b90bd2)) (q (w 0x1ac20b5c6811aae 0x213a1dcc6790cae 0xee4221cb4d11fa 0x1ac431a86ad0d02) (w 0x5aa22ac8510956 0x10cc5a6865d1e76 0x1b8c3468851086e 0x115431a800d1092))) (q (q (w 0x1a0432a844282d7 0x1a3442886b10c6a 0x215a221c4ab0d5a 0x1a34358844302d6) (w 0x34ea0b5c4ab0d5a 0x116c14b44438ac6 0x13ba22ac53f0906 0x152c2b1847f922a)) (q (w 0xfb46b944e789a2 0x18162968cd887db 0x26e21b85790135 0x23ea158c2b10159) (w 0x31a4425475996be 0x1e1c2968e2c8f4b 0x298c42447af957e 0x1814427884b18d2)))) (q (q (q (w 0x21423d7c54b0f5e 0x212420b864f1dfe 0x2512409c5871aaa 0x3a142f387f7161e) (w 0x16bc2d582970956 0x355442488131096 0x204e3d7852d0b7a 0x106458d8dd51095)) (q (w 0x204c69c8b631086 0x193c3d7800f0a5a 0x1bfc3934813882e 0x177425586a1052e) (w 0x328c424481996ca 0x12ac74287f714c6 0x16b42d882971096 0x204c42c8b651032))) (q (q (w 0x213c29684170f5e 0x298c15347af8c0a 0x20660de88dc9027 0x1ebc5b98abf1025) (w 0x4b409487d28f5f 0x209622e8c5e9027 0x2162442c4a9052d 0x12947c4488f8b32)) (q (w 0x23be3408d3691bb 0x1092492c6811909 0x62446f495f880a 0x6744cf87f68313) (w 0x25a62cc8c37032e 0x32224fec4131a3d 0x294e3608a2f8736 0x32e41df83951891))))))) (q (q (q (q (w 0x294e529836b0362 0x1ba40d886a30789 0x1a8c1e14abd90ae 0xe6c42b86e90362) (w 0xe6e5298abd06d6 0x1792529c36b0781 0x193c4124abd9b46 0x20963468c6318a2)) (q (w 0x6b2584caf70779 0x386442b41ad8362 0x2c3c4128e2e961f 0x296429d482590ae) (w 0x1fdc42b85690a77 0x209442588490736 0x1fda1cdc8571aaa 0x25a44244825833a))) (q (q (w 0x216442b86eb0db2 0x215c295839b8736 0x213c29287a492d3 0x21242ad87a594b2) (w 0xe6e1cd885712d2 0xe6c4b4c7af1099 0x3f5c63e439b90ae 0x2b4427d4b0f93ba)) (q (w 0x2164568c5a5190a 0x17bc31a84b71352 0x346e7863f10a2 0x17325b3c39b043e) (w 0x1a3432e4b8d8342 0x24fc2e34ba78d62 0x21340d6865f0ab6 0x1cac5408c490b0e)))) (q (q (q (w 0x4bc19586cd05f2 0x2d9c42588590732 0xe4e1c98f2e9503 0xa5a17ec2fd01c9) (w 0x1b525b3c6dd1f2e 0x35c06c85130a8e 0x39cc06f86d481b3 0x36427784f10a86)) (q (w 0x3662f786dd0986 0x3cec06fc67905e1 0x854791874898b3 0x3c8c3e981310bde) (w 0x19244148635042a 0x8565b58f090bde 0x144a06cc01101b1 0x36a420c474998be))) (w 0xc5f994e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(4,140199276650646),(5,69219305180665321144688788),(6,66527433515093),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(22,139649050722388),(30,35737349365777),(31,73753035317191154599231637),(34,7248248883),(35,1324114368627269641),(37,59379332644893),(38,1035947774888738918),(39,35736879603729),(48,140200686035079),(59,436884902143926289),(70,32644391690834856225513489),(71,50582702825532),(73,16711843924),(77,68009641239055373968752773),(83,761165517469425716),(85,1013430327178879126),(88,117571947095157762127659074),(91,8523210791),(93,5756059760215013621788),(94,25388954971033592498561030),(101,73752555643291296035217556),(102,3099179117818564100100),(103,1013416031178530973),(104,1148544911861424294),(108,69823915677937673894011027),(110,9003002018649834406045),(111,1099005318041018564),(113,123709353918621),(125,544751652366511396798814388364),(170,262466865186185465618499870747),(172,1148545463832297670),(174,66196437058138960729112723),(181,631420754960859373380628570164),(186,8523710524),(188,990910679572979859),(194,292758717542432797),(196,69823149383703),(197,10884056434532395089986),(198,57180980633668),(201,127005741097110),(202,32039855025575894637199399),(214,140200685994141),(226,269902967459890680502558244892),(227,981897982156013608),(228,12953575596),(229,564568365877355874538238672924),(238,10773132750418941878276),(239,10773348923201055662084),(240,725149365505286229),(253,9003024536647970824340),(256,123155436830816),(259,32038674249289998237229062),(260,990910679572848773),(263,1008923427472842921),(266,7933059317379904643124),(272,140200685994144),(273,906210194384796718875747663942),(283,3837377681477190844452),(284,14647097636781151133702),(293,9408852910117267865652),(294,7121298999746992775313),(296,954851642225360912),(297,127007955689622),(298,123705862881296),(299,1436706559140151340),(302,572010484694786101),(303,105565801316527),(304,972894630453682326),(305,139650929770524),(306,12483674284),(311,468429893160902701),(314,35738288988177),(317,53332018831392),(328,57180846399558),(331,981897982156111924),(334,292766964349378577),(335,129757942767783),(339,9187514500330938597526),(340,13825794191),(344,131405465116806),(350,468430992873914404),(358,2576128492272046993798201285656620),(359,106115624304815),(360,102266461061265),(364,62871263900930670324727948),(371,69825498456117),(375,1099004218327802025),(376,1099008066954502340),(382,7748474768760792842387),(384,1639370194458026028),(393,1013428677710028960),(394,103366241058964),(399,99517413433477),(400,77078244840900456597733398),(401,8560329705972452130982),(410,7121168344774156394517),(411,125907236135081),(428,9150620954451239428178),(431,238715522013962260),(435,88859885128367218314510359),(437,106115557081245),(444,105565801316508),(447,1121527164670107874),(450,2576168108166656024956687278940204),(452,571992890830880815),(457,106115422797974),(461,106114952658996),(467,292768064666468369),(473,17282053276050488806731322601660006404),(476,1031438677635891369),(483,80273342496835),(484,32039855016569794759639046),(485,6308945987),(486,105016044560416),(487,1121517267924459668),(488,108311694327940),(489,109411205955716),(490,116008275722372),(491,124804368744580),(497,8486371573100698812584),(499,6778691661),(501,11953940565911115702276),(502,8449622214436684669076),(506,116561924366468),(507,125358017388676),(508,125358554259588),(517,262474421489161483201370275844),(518,12027736550504854511622),(520,8080475631340185878675),(522,126458200178887),(523,16712007905),(524,126457663250566),(525,3837314625581896466439),(536,15053020595190753755202),(538,112709740839044),(540,423388948615282714),(541,113809252466820),(543,42207248647614553676782130088520089747),(544,120406322233476),(545,6510272541),(546,9150287691928849522753),(549,69827176546391),(554,1004424226965717044),(555,59379802447925),(558,130857454641328),(563,1121514519011033236),(572,38387453479846891496267846),(574,106115624304809),(575,604181238061297200772896161820),(579,7637744768020833730696),(581,127008962691241),(608,1751951388109856789),(614,67623992074276),(615,981902380739747986),(627,73752444949314398044528692),(628,59927746158624),(630,990910679573102740),(634,9261364524272049627284),(636,4058752127208572772435),(639,67625804152854),(641,869299193365397661),(642,119311441748134),(645,8560329705974532554918),(646,876630),(647,14966907031),(659,17614238560735380151424584671998345233),(666,17046528094),(667,14905446628856040955950),(668,756690503667785768),(669,9187289247223657439284),(678,140203236565190),(680,436899197472735261),(682,1837528578062385196),(684,35738154827823),(688,53331481591837),(691,468396903785209861),(694,2150173130585465956269840052797468),(703,123160135106716),(704,75263897394257518854242500),(706,1747456585514975276),(745,50583239294981),(758,1121518367436087446),(760,15436906723),(764,65289853238753650522161189),(768,50581561843748),(770,16711983329),(773,1062977070777794724),(776,1071984270166614182),(778,4095650118955552137298),(779,4021845122213212553269),(780,13429680096205456506924),(785,1044962122512588998),(786,136903694729382),(787,149741855825782718108185127149784916967428),(797,463926291520200745),(809,1824030971037630470),(815,106115624206481),(818,436884902009708561),(819,69521536635570073923379337),(820,1031430429688086685),(821,69825297244231),(822,6107603004),(823,6641282780681177047092),(827,1639370194458083372),(831,130307430383788),(835,114905944981512),(836,1648378493358686254),(837,1648386740299874350),(843,1148552610657870031),(846,1144045712428294318),(849,140203370487985),(850,1026937825176912004),(852,486445391383175204),(892,572007736318550042),(893,69825297096763),(894,15503532179),(897,9003029041897000100018),(900,7969750132550787956776),(905,66497598579374392717058196),(908,3837377677627222302761),(920,1751936540138848260),(921,17114325164),(922,125906699329705),(923,1787965337157812228),(924,414377898519330836),(925,1751958533056086060),(926,1823994134176776196),(927,1842008532686258180),(928,7748447747163028619411),(929,53332622876701),(930,8264952040789266407476),(931,9150287688078344232980),(932,631414709962848949953109344308),(934,3252501),(935,9408699764637844086932),(936,3318037),(937,12148088967),(938,9150598491985956544632),(939,140204511649982),(940,810733703357235265),(942,3219749),(943,3252517),(944,1008892638194090080),(946,3350821),(948,3252519),(949,106115557138601),(950,3350823),(951,1769972931565568044),(952,67076987822125),(953,1783483730447679532),(954,14352044320389790793794),(955,1819512527466643500),(956,1842030525603495980),(959,75323526398020),(960,954869236693213268),(961,14499618272979467206722),(962,14942340130748496445506),(963,16711950505),(964,123705863176220),(965,990909030104334517),(966,9408852893623519715476),(968,3252549),(969,3318085),(972,3252551),(974,99515802632276),(975,120960709206197),(976,14610298737421724516418),(977,532373460936253588940776022109),(978,9187455928788717314100),(981,88519209394236),(982,80273342496875),(983,136904298627124),(984,756685010740740136),(986,1026900988382969956),(987,954843394345042004),(988,864771401797632064),(989,1143994578694602878),(991,302090316577803481804960055340),(996,963850593599782998),(999,1035908187637710950),(1000,1008886589873487968),(1001,810728206269186100),(1003,544992186539229222),(1007,125906229469331),(1008,657604719426961424),(1014,727940178934488086356751859717),(1017,544996034964398118),(1021,125906229469332),(1022,127558852403350),(1029,8302030241949530955840),(1032,106115489988753),(1033,968372886065676340),(1034,8117540287063797440645),(1035,69825498579009),(1036,123709823844497),(1037,118761685516436),(1038,8301958157414907936913),(1039,495453140528382039),(1040,140200686117036),(1041,544994935452770340),(1042,810733701343641633),(1043,4362461201),(1047,53332488495121),(1054,981897982155915292),(1059,105563250786368),(1066,9003042556542897725604),(1070,69218973125751846554730556),(1077,110621398517228527652814911),(1081,3837377668281373466660),(1083,3837377668281373466665),(1085,2150098844208105591415719610859524),(1087,1026915284316102793),(1088,1013409432497995912),(1089,1008889338652557408),(1090,8043721780621751754804),(1091,1117012568181407864),(1092,13221683332),(1094,1116972980930379896),(1095,1144013267908943924),(1096,136349576364152),(1102,1008898681883779112),(1109,127006345150633),(1115,2398315442904628437009),(1120,140203236565158),(1124,88517196365909),(1128,262474119626695511910847709250),(1130,702640713217327132),(1132,56631157776466),(1133,12752167062),(1134,1013429776953016372),(1135,8523595838),(1136,51682885672982),(1137,6383316631413488566420),(1138,468430992672694351),(1139,103915996954781),(1140,69825297276990),(1141,108313439240333),(1142,1581213),(1143,1076417492459208791),(1144,9408812373322977894598),(1145,140203706269907),(1146,66498963579883003948712076),(1147,51682885394454),(1148,50583374045204),(1149,8523579452),(1150,495453140528439366),(1151,990910679573217461),(1152,13540387581146570522690),(1153,977373484559269928),(1154,16712007893),(1155,106115557138606),(1156,8560329674633686073476),(1157,572017632124526614),(1158,15101075613),(1159,490925348289396781),(1160,8486529217774857560160),(1161,1044962122512515238),(1162,81919253839900),(1163,572010485164728400),(1164,1144011623473922198),(1165,106115489931424),(1166,6936696433976968110220),(1167,1143996227424780340),(1168,262470492037476332793191841836),(1169,97867877499015),(1170,16040058974),(1171,1098995419684708499),(1172,11946606655),(1173,810736454149341236),(1174,1121523864994103446),(1175,1148545463630962895),(1176,140200686010518),(1177,906210496653136089734894305340),(1178,12751913107),(1179,468429890140741637),(1180,105007722922016),(1181,1144048457918627988),(1182,134153036538004),(1183,85771571437601),(1184,105015844151461),(1185,14610298739071461736514),(1186,810736450055700532),(1187,954851638131720256),(1188,963858837386477632),(1189,1044941227764777096),(1190,88521222914112),(1191,47834460618772),(1192,8302007697010540576904),(1193,69825498669118),(1194,1031441424804364421),(1195,46733808001044),(1196,106115624149152),(1197,118761685516423),(1198,972883634532098184),(1199,468430990658830343),(1200,67076719288349),(1201,67076719345693),(1202,14832607354),(1203,869298093920936096),(1204,136901278040116),(1205,972865490979455109),(1206,7822068051783042080809),(1207,981901280825409620),(1208,53332622934081),(1209,274854729019115366590001463342),(1210,69823350833184),(1211,761196308493156485),(1212,32039670540121858879045636),(1213,2150190453584585897409895756611588),(1214,9002970490152766119957),(1215,8523595841),(1216,554002134774620196),(1217,136901345706132),(1218,572010484829143110),(1219,55531511914578),(1220,572013784035156053),(1221,941305654608928785),(1222,1013431976714690720),(1223,118211795378312),(1224,99517480599709),(1225,572024227247915055),(1226,3837377660034230853670),(1227,2251617368972795316747496375877660),(1228,14966317121),(1229,16712007861),(1230,1013427027099844741),(1231,12953321629),(1232,69823350874141),(1233,1026926273861558336),(1234,9003056068993060806852),(1235,869299193498804257),(1236,140203303690433),(1237,130857454665901),(1238,136904768676053),(1239,959366238379032733),(1240,140204578291884),(1241,35737685065760),(1242,97311141625888),(1243,130300315705397),(1244,454892702174330888),(1245,15905800284),(1246,55531511914516),(1247,81920394960978),(1248,50583374045252),(1249,69825498677280),(1250,468429892288561160),(1251,16845873244),(1252,1026919676791791668),(1253,67076383940677),(1254,1071984270032773325),(1255,125358554259621),(1256,134153036538020),(1257,140203236507817),(1258,77077507502623843809411206),(1259,1099004215777730733),(1260,59379802611732),(1261,486445941139210300),(1262,106114684551325),(1263,12953493664),(1264,7084401004151520624668),(1265,121508518387858),(1266,6174695484),(1267,50583239688252),(1268,382843355278901268),(1269,1071986468787191953),(1270,1098977826827509908),(1271,71333560125763489279221905),(1272,8117414157133615865989),(1273,108311895253074),(1274,69825297104947),(1275,436895898602676292),(1276,554003234286264358),(1277,83019436843078),(1278,1040450275608535175),(1279,8560320698775009263749),(1280,572010484829167648),(1281,117661570228358),(1282,62870636653085369849487502),(1283,454914143926263849),(1284,50581561843732),(1285,69825498357789),(1286,5534315989077550432276),(1287,7674624745369370738828),(1288,8523620414),(1289,9371909852130196578344),(1290,1126034062429560979),(1291,8523395679932774531204),(1292,55531914207237),(1293,140204511576257),(1294,382841706011574301),(1295,1121520012810698900),(1296,35737685082148),(1297,53332622934045),(1298,8560329705971915210887),(1299,88517196365916),(1300,14899929301),(1301,53332488675393),(1302,53199193175658590463164552),(1303,140204511338671),(1304,12752216230),(1305,9371810778441053421718),(1306,864776894657568821),(1307,136904768684213),(1308,69825498677313),(1309,69825498619969),(1310,73751559406503730701631636),(1311,53332488675360),(1312,544758907138607916221928480809),(1313,9002984003701568995476),(1314,2251609936497483573855380341899308),(1315,69827176357953),(1316,69824693108765),(1317,1035941177349095574),(1318,1035953269896061033),(1319,47834460299284),(1320,47834460495901),(1321,7121298993149788815517),(1322,972894628238917765),(1323,4058752127208035762198),(1324,2040037),(1325,136905574064343),(1326,140200686035104),(1327,106115624075409),(1328,46734747344916),(1329,16711950549),(1330,16712106215),(1331,139650863194285),(1332,66497856833787026402869393),(1333,16443228326),(1334,77077544414117043620905126),(1335,8523409190731657134287),(1336,32040297616812779986280454),(1337,9408969986663605567636),(1338,1013430327178879174),(1339,118761685827731),(1340,468429892288282644),(1341,1117010915222388856),(1342,77075994671426125643939976),(1343,468430992672546863),(1344,7121253929659750842409),(1345,12953551008),(1346,53332018872340),(1347,97866602242142),(1348,13356122247),(1349,314470321470415540720478142508),(1350,468430991665971238),(1351,16711999704),(1352,1071984270167023791),(1353,8486475169637500076200),(1354,1035943924047462534),(1355,118758464290951),(1356,9002983985007522218117),(1357,140199679328406),(1358,9150620980291507626071),(1359,1013428677374115935),(1360,1010191112391524742975302721602),(1361,1013431976446255264),(1362,1013428677844263072),(1363,1013428677172789405),(1364,8302021240249377882269),(1365,1035932379846656168),(1366,1035932379846680744),(1367,69823804758733514997424190),(1368,12885778485),(1369,12818833502),(1370,1148546013587841184),(1371,801697365299544151),(1372,118757994446981),(1373,136904768790744),(1374,77077323035183657610887328),(1375,16711999713),(1376,106114818891936),(1377,9150287688079283757138),(1378,127006345150639),(1379,56631157776406),(1380,140200686010534),(1381,1148541614467752086),(1382,604181237950323944081884602404),(1383,103366240837765),(1384,8560329705968492011602),(1385,1013428124396994696),(1386,8523538494),(1387,56630687973398),(1388,972894630118334624),(1389,1013431426018943123),(1390,124807187701924),(1391,140204511650014),(1392,124806717800596),(1393,118211795779765),(1394,77078171684497385132818552),(1395,1067447680156934276),(1396,468427692124217361),(1397,140204176163009),(1398,3726535066004918345748),(1399,127005539614855),(1400,68917036327809877375901734),(1401,495453140528324646),(1402,1144019871287713966),(1403,12953477297),(1404,864795044049420444),(1405,1031423832416747653),(1406,140204511314031),(1407,16040476847),(1408,12148138134),(1409,16711590057),(1410,9372044973318794821780),(1411,9408852906269715611798),(1412,106115624304819),(1413,1148555358832672879),(1414,9003029036947452944562),(1415,106113610784913),(1416,106114617442454),(1417,140199880654998),(1418,8301827554674377588872),(1419,468430992873930790),(1420,468430992874070054),(1421,8523538497),(1422,140200686035094),(1423,140203705876652),(1424,16711876789),(1425,468422194566078471),(1426,1098994319703179412),(1427,46734747541533),(1428,103915929854108),(1429,140203706007731),(1430,262471398731841019023376564228),(1431,73752444949314401467441285),(1432,8523726910),(1433,140202632265900),(1434,125355601207437),(1435,1013431976714281105),(1436,56631627538470),(1437,6510329885),(1438,1031423831812767891),(1439,140203706032305),(1440,9002984002601855647813),(1441,69823350931488),(1442,292763116058705949),(1443,53332152950813),(1444,9408956494009484279928),(1445,57181383041069),(1446,1035926876180766772),(1447,490949539357368390),(1448,1787980734951604228),(1449,55530504822801),(1450,14942340133497879494722),(1451,1144039658134085701),(1452,35738289143825),(1453,1098977826223325317),(1454,1144039658134380649),(1455,98966516015165),(1456,950352440175247492),(1457,1013431976714764495),(1458,1148541614803321039),(1459,4645228938148338070026940874915892),(1460,7010438345135252815959),(1461,1026919679208005684),(1462,140202632290476),(1463,1148544909915242646),(1464,92369111253032),(1465,98966181019700),(1466,8560320691076750287017),(1467,140203236540585),(1468,140203236565161),(1469,4949452701289053749914950640992326),(1470,564567155771003225575670390932),(1471,486445941139406884),(1472,56826191711672146827321412),(1473,968389378672681031),(1474,382843355748802580),(1475,16711868629),(1476,752158315597078564),(1477,752191854459879465),(1478,53332488618001),(1479,869291495843684413),(1480,53332488708128),(1481,73752739953071405918896224),(1482,2150158270771006118244577152737324),(1483,106115624206397),(1484,9150454357554480742416),(1485,8412724196295184293984),(1486,53332421550148),(1487,53332153114653),(1488,53332421550112),(1489,121502545199136),(1490,77078171589914098054824056),(1491,631424382254966689310895898792),(1492,57181383303245),(1493,981897982156210240),(1494,62870636594536924620849285),(1495,1144034165945630846),(1496,53199119357155448965939336),(1497,8523595835),(1498,1121502421430075528),(1499,14429864102),(1500,53332018855968),(1501,876604),(1502,15302434957),(1503,876636),(1504,6174507067),(1505,6174498845),(1506,69827176046639),(1507,53332153114656),(1508,69825296998447),(1509,743151115872550920),(1510,32038895664264827462058000),(1511,1144050652847726657),(1512,262472305868950137102397882384),(1513,1026879545892315177),(1514,16711868597),(1515,468430990793400358),(1516,1013430876934627488),(1517,6174416941),(1518,6174548027),(1519,5704917069),(1520,4021845122763840700453),(1521,6510190624),(1522,3136216737647807332357),(1523,382838957232390173),(1524,468430992672809039),(1525,1148545463832150192),(1526,486445941273698372),(1527,140200686092464),(1528,1144037457097580609),(1529,140203236507838),(1530,468430992873545735),(1531,9003002018100078477460),(1532,572024229395554336),(1533,7969961822077259677844),(1534,69823350923296),(1535,108312969494662),(1536,3837377682025805750308),(1537,1783483730917580844),(1538,4362559520),(1539,109413353537668),(1540,76772102775332915108151304),(1541,468400752277233669),(1542,1026940575633997924),(1543,53332622827552),(1544,1148555359436914878),(1545,125355600846953),(1546,7010564445921127768072),(1547,14966317118),(1548,465521675725580317569332691084),(1549,137998776655966),(1550,262471398990104467996261335084),(1551,1071986467646316689),(1552,1144020420103487504),(1553,125906229428372),(1554,8412706195644597207197),(1555,4464607518428148318249),(1556,69826370871355),(1557,604182447060917304153515196564),(1558,126455112474729),(1559,269902968788186869195566759980),(1560,269902968788186869195566759997),(1561,33551602663459632861003820),(1562,127557308907629),(1563,53332622876704),(1564,32947139744644019507281964),(1565,1148545463832297638),(1566,14905446628855839596585),(1567,127558852821167),(1568,117110941851805),(1569,9150287688078209990709),(1570,981902380337037398),(1571,1148548762098712766),(1572,12953534641),(1573,21103644601263457654040081686669410348),(1574,6107603012),(1575,69826371108929),(1576,140203236270257),(1577,7121289988698373578900),(1578,116004651442244),(1579,113261375807631),(1580,73752998423698609201070285),(1581,73752887684684622807072900),(1582,4464575992129231691817),(1583,77077507502626044578029774),(1584,454892702778163205),(1585,140204444541150),(1586,67076719386653),(1587,122408425186410819356295234),(1588,55531511930965),(1589,9408965499558397796542),(1590,53332622442525),(1591,1148555359906676908),(1592,1044962122311188615),(1593,954842292349993041),(1594,1130537659036631188),(1595,140203706007675),(1596,140200484135007),(1597,959366236432547868),(1598,106115489857681),(1599,7674633752568625479820),(1601,136904768790743),(1602,8523726942),(1603,66498484090639526938181777),(1605,972865490509766791),(1606,12818833505),(1607,35737148137504),(1608,3837386693622905561120),(1609,57181383442509),(1610,16711983319),(1611,130307430326404),(1612,6510207008),(1613,3837386691975785865248),(1614,1765480330611507246),(1615,8781713156154913759408),(1616,7674638256168252850309),(1617,55531176370205),(1618,815218059786289237),(1619,1148538315999994054),(1620,116004651442196),(1621,722988418740655753939327975428),(1622,631416522428763731119649030182),(1623,67077457584181),(1624,131407076188294),(1625,119859250946199),(1626,16712106199),(1627,116008610938967),(1628,106114684666013),(1630,14832099388),(1631,16712106209),(1632,869294245563105428),(1633,126457663250569),(1634,69521536635570077949935753),(1635,1044961021390258340),(1636,118759202390151),(1637,122060287959250),(1638,8523620381),(1639,131404995559591),(1640,972877036052947077),(1641,118761685827750),(1642,69521204589672052039008390),(1643,6198763614035793461288),(1644,16711983320),(1645,140200685936800),(1646,16712106153),(1647,47834460635158),(1648,118757994430599),(1649,1182081070102560498963226379280519164936388631),(1650,32946955245681382145564691),(1651,73752887527039391577047172),(1652,62870636653085369849487496),(1654,53332488675408),(1655,117110606307506),(1656,468430992404308006),(1657,572023680042541143),(1658,12684615772),(1659,9003056068993060610221),(1660,756691059061342248),(1661,1148541614467711136),(1662,53332153073729),(1663,1099008066954502308),(1664,83722024154955344087973954),(1665,720662262109577349),(1666,972895731307823254),(1667,91816133959767),(1668,855781792648306775),(1669,12752167047),(1670,7248289851),(1671,1148548759816749222),(1672,83020040822869),(1673,468429893161099300),(1674,56631627522084),(1675,1013428127954018461),(1676,1035925232349929606),(1677,73753072152125359902728340),(1679,972895731307823239),(1680,53332421566496),(1681,50581897322528),(1682,106113677393948),(1683,9224471042172816867506),(1684,468427692258238472),(1685,9187469459386929922181),(1686,1013431976714764481),(1687,972870438983278725),(1688,6510256195),(1689,9002898420463094104198),(1690,118760477474949),(1691,495453140528414807),(1693,53332488675357),(1694,1148545463832068262),(1695,1013430876733325493),(1696,1013431976714305681),(1697,136904834859108),(1698,2398355985747239239697),(1699,1031427680908943508),(1700,614061785242566088755213836320),(1701,1148541613930717359),(1702,140202833731774),(1703,118761685328007),(1704,8560104494653659848837),(1705,1044961020786090148),(1706,2040021),(1707,60480052568151),(1708,66498889919009148548333701),(1709,119859586490514),(1710,972895731106570390),(1711,5172633489377868885745002412826758),(1712,97867676164243),(1713,140202833797265),(1715,1044941227764793480),(1716,9002984002601856114836),(1717,1044928033423761544),(1718,292768063391268881),(1719,1121499673456427156),(1720,1076417492459208774),(1722,127005539770518),(1723,999917878962176135),(1725,53330676531248),(1726,1121518367436087431),(1727,1121530463204942039),(1728,972895731106242695),(1730,140204444541154),(1731,77076142119242187397644375),(1732,69218973125751839574630450),(1733,1013428673951482004),(1734,12148064406),(1735,1130525566757953671),(1736,118209647952019),(1737,9408852908468806017232),(1738,9003002018649833898131),(1739,1035933475532513344),(1740,1071986467646464175),(1741,999917878962151559),(1742,1013428677844263047),(1743,1008928926910300366),(1744,11141300371),(1746,1013431976446263489),(1747,16711876777),(1748,999919528296767623),(1749,69826371133527),(1750,1121517267924459677),(1751,7563957791726800871560),(1752,122602056712224),(1753,1062977070777794597),(1754,1117020816129425449),(1755,436884902144081949),(1756,53332018757692),(1757,69521425955105635693084806),(1758,53330676531260),(1759,999919528296767638),(1760,1144037465621381325),(1761,959366236768223379),(1762,53332153114644),(1763,792726454291046533),(1764,140200685912214),(1765,67076383744045),(1766,6510329873),(1767,8412526037911579992116),(1768,74961665921338909939384468),(1769,752158319288533062),(1770,123709958054086),(1771,117110136520868),(1772,50581092057133),(1773,454896551270432809),(1774,463926292661051433),(1775,8523251537251001966679),(1776,106114818867350),(1777,53332622876737),(1778,53332153114689),(1779,83021651435585),(1780,56630687997974),(1781,67076719550524),(1782,15369412741),(1783,66526292647977),(1784,1076487319165960318),(1785,1044962122512654543),(1786,105007723020320),(1787,9372062948129247862844),(1788,35738288914461),(1789,53332488224785),(1790,16712007895),(1791,16711950517),(1792,1121513419298078901),(1793,118761685926086),(1794,77078245444430635421286422),(1795,7859258839086304477311),(1796,3837386691973906481161),(1797,118209446748295),(1798,7181320242),(1799,140202833797318),(1800,35738289086493),(1801,4362584093),(1802,53332622712861),(1803,69825498677277),(1805,46733808115741),(1806,69825498619933),(1807,1013406682913554568),(1808,17614380569785721819540063253036343300),(1809,1044962122311090348),(1810,454910295635566633),(1811,123709958062225),(1812,134704470204557),(1813,1103508367040241832),(1816,544758907139085345617897300116),(1817,54432000286740),(1818,8043739796121383903364),(1819,1144032512986611838),(1820,427877702889340951),(1821,1148538315932745878),(1822,67075914219597),(1823,1918587496001439842308),(1824,2576128490155799620174094575067180),(1825,831924723608170158329017245737),(1826,972895729160028307),(1827,1013427027099943048),(1828,117110136447109),(1829,6509797393),(1830,134705677934742),(1831,2150158270771006118239079124811820),(1832,9408852905719624155286),(1833,139652338819167),(1834,7895909078422180773920),(1835,1013431975707672733),(1836,972894627567829125),(1838,69826371084375),(1839,544991085618315332),(1840,1022438075987951764),(1841,53332622811168),(1842,2150175605558518084890695901233196),(1843,119311306784854),(1844,51133398310982),(1845,136903760986196),(1846,1116979029250982008),(1847,10847153946333620658216),(1848,1144037465621504206),(1850,262463237744553761983627837444),(1851,468430992672366599),(1853,1071984270166507670),(1854,130857387729065),(1855,8412679160296561352741),(1856,1071984268623061157),(1857,136904567349461),(1858,1121520017039032477),(1859,707147614802550920),(1860,1008926177124515936),(1861,1148545463832322223),(1862,122060287959187),(1863,140202833797333),(1864,1013430876867526849),(1865,14429962418),(1866,14430134462),(1867,69824827506767),(1868,29140413947945),(1869,122608030015634),(1870,144297005566904261862805316873531551170626),(1871,468400752277372935),(1872,5704687645),(1873,46733271146525),(1875,71335183677954199131553924),(1876,972894081436393632),(1877,8117526774614708363397),(1878,126457663250575),(1879,454900949316952105),(1880,138001461330070),(1881,55531042127892),(1882,292763115857453076),(1883,4021858607171692167176),(1884,74961370530209113467568248),(1885,1144031961619898430),(1886,7969714098256210960517),(1887,3959857188),(1888,117661570228361),(1889,815218059786330197),(1890,62569032400989367489888392),(1891,14905446626656480772140),(1892,3837377660034230853640),(1893,999917878961815702),(1894,1360019),(1895,67103315746162836037951583),(1896,118757994422408),(1897,3837377668281709010985),(1898,55531847475285),(1899,314473646016356425058098823212),(1900,1144006672785547369),(1901,118761685516424),(1902,15235268758),(1903,8523710556),(1904,589329282504707858800415850583),(1905,1652879341253935148),(1906,9371981942711529709673),(1907,549493036447842323),(1908,126459139006569),(1909,720662262109503621),(1910,127007955689495),(1911,69823350931504),(1912,572024229798355023),(1913,127006345175209),(1914,83020040822866),(1915,65289336770478926436827270),(1916,66498963746517840032841861),(1917,1144040757646008425),(1918,2150190453584401461496005454520324),(1919,56631157776469),(1920,17614137148688570892724093505833017390),(1921,9371981886636100870229),(1922,7248502869),(1923,1013427024885350535),(1924,1035926878462746676),(1925,1026943868463816800),(1926,572014334193705047),(1927,14429962406),(1928,569517707998579937306322583700),(1929,35738154770449),(1930,6778740821),(1931,572010483352510493),(1933,126457663250599),(1934,122105418783588687511167017),(1935,69825901322327),(1936,105015844151468),(1938,2150098845719447346883892655210500),(1939,125358352932996),(1940,7248535643),(1941,7248240693),(1942,3837377684772436910085),(1944,32989308690452),(1945,8523143429417253658646),(1946,292763115857379348),(1947,468410098126192657),(1948,67076048461901),(1949,1031444175731146949),(1950,8117540287059636330629),(1951,123160269340877),(1952,68916446482411162749247630),(1953,51683154124822),(1954,14315051718961883398148),(1955,3099179116718851145732),(1956,8117540287059636322436),(1957,1008923424519667808),(1958,8264843976389180268597),(1959,127006546428054),(1960,77077802691069118000906374),(1961,14161526950),(1962,436900847075721233),(1963,3837386685927398170694),(1964,32038895664264827327799312),(1965,1148555359436939483),(1966,631406847849362325410199158806),(1967,292768063793995808),(1968,571992889958408224),(1969,1008892084880941089),(1970,121502545199133),(1971,1144000075715584033),(1972,864776896872185889),(1973,4665266200863350616088533407465538),(1974,97926828761958442332684358),(1975,855781795802718343),(1976,554003234286264407),(1977,815244451823886469),(1978,1008927826794610843),(1979,1148554808674230422),(1980,118210252128422),(1981,1013431976379195590),(1982,954842291477225481),(1983,292763115588919313),(1984,896320791397974151),(1985,869298093988085920),(1986,1148555359034237121),(1987,486445941273698389),(1989,1013430876867502273),(1991,14610298738520363483168),(1992,468430992672677956),(1993,140203236565127),(1994,995412629462950021),(1996,972894631259168916),(1998,123314344747336098625716290),(1999,118207835963539),(2000,8117540287063797563573),(2001,7896071221203576725568),(2002,1144048460334801057),(2003,9002826357364987797565),(2004,126458267345030),(2005,5387097861545668386849),(2006,2150170653798176453410861072367660),(2007,50583239565331),(2008,869299194304921745),(2009,126457864577158),(2011,50583239622676),(2012,53332488618063),(2014,8302021240249378316448),(2015,14831550515),(2016,64383048409795003325096029),(2017,1126034062429536437),(2018,59379735519302),(2019,8302021240249378291847),(2020,963869836059918422),(2021,117657878691926),(2022,815218059786231837),(2023,963850594338021462),(2024,963863238788849750),(2025,414364154623983636),(2028,106114550431894),(2033,50581091942429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac2640ce4b0fb5 0x3442442b18926 0x124e29185291096 0x1164644c6dd07ed) (w 0x20a265dc4ed09de 0x3c245b5864916f2 0x25dc37e890896f3 0x104c32481af1052)) (q (w 0x4bc28c84b31e12 0x2de442c89171096 0x18d422a854b092a 0x10f42a0845b109a) (w 0x24262bf845b0afa 0x25de2a68f931405 0x21625bccf0916d6 0x23744e985710eb2))) (q (q (w 0x11542a586491052 0xdf23acc9091e12 0x3aa41e1833b066e 0x210c41482e1078a) (w 0x2dac32488dd0ae2 0x24242ed85d908b6 0x150466545db8eb2 0x15bc46e454191ba)) (q (w 0x39f2484c5db0eb3 0x20a422d8297090a 0x274e5b58f090c92 0x10f45bc891710b1) (w 0x21342a5849513a6 0x176c10a884b1212 0x16640d688588bb7 0x68c421490985ca)))) (q (q (q (w 0x17342e188251212 0x1f6a412c54b092a 0x12542e688250342 0x17642a048258a96) (w 0x1506412884d08aa 0x21322ecc8f311e1 0x152c24a875919da 0x1504425800d1092)) (q (w 0x25a442b45418bb6 0x12042ec45db8a82 0x318c7d94485890a 0x215c22a8da9194e) (w 0x152c33745d98a82 0x1b9a2ecc5d91096 0x176442486d90d42 0x11542a088570e4e))) (q (q (w 0x1a8439345d98a86 0x33642ec884e8cdf 0x212a2ecc54110ae 0x152c3d246a18a76) (w 0x1b64424854110ae 0x115433785d90dd2 0x11562a1854110ae 0x205a2a1c5990b91)) (q (w 0xe6c42185db092a 0x22142a0845510b2 0x152c4c5445588b6 0x15042ed839b1086) (w 0x150422a87da8a83 0x1474261851088ab 0x13b464484ee8a83 0x34707884a8bb3))))) (q (q (q (q (w 0x19be2cc8c4e8bb7 0x1462373cb8b0c11 0x24c2192c6d3064a 0x10cc6e04759825e) (w 0x205e0ff8b168f4b 0x37ca412c3db13ed 0x21ac38f48858c96 0x1c6c23b842290d7)) (q (w 0x1032478c595092e 0x242621184290092 0x165448bc4970b85 0x1c344cb8c8492d3) (w 0x1bcc46f88fb0666 0x2060408bac9317 0x11562f284550bc1 0x21624cbc5991b99))) (q (q (w 0x274e6e4832f1566 0xcb24fbc4130a29 0x27aa58bc2fb0262 0x44c59749eb85ca) (w 0x204c09b8f3c965f 0x44c79e41378a3e 0x2fec4bf88429717 0x316c2768cc51c9a)) (q (w 0x4dc5c587d30206 0x16ac5b382970aea 0x130c51485870b5e 0x16c68f4bad8a3e) (w 0x2eb628f8bad17f7 0x2eb442c812f160d 0x2e325d6c51f0986 0x152c3ed8b8d8942)))) (q (q (q (w 0x4de409813700fe 0x16ec49889711085 0x29dc20785870a7e 0x152c7d48a2905f6) (w 0x1092409c5bd0a3e 0xf6428a8c4f87f6 0x1f4c081881309da 0x854034851f0986)) (q (w 0x318e28f8bfa9027 0x12840d08db10a25 0x318c409807f0fb6 0x2132409c51f0986) (w 0x204e4098bad975a 0x119c6b4853f1c69 0x16c3e98103079e 0x17b459785151aba))) (q (q (w 0x130c40988570db2 0x4dc5d644678a3e 0x32044a2413788ce 0x2482233c8430376) (w 0x24ac3fb48138b1a 0x9cc3b78bc317ba 0x1bd42a787110e1a 0x211434587c50f06)) (q (w 0x52c0cb8c9b10a6 0x2cec48a492b888e 0x23f43eb82991256 0x1d2410a81370bd6) (w 0x2c1c42684d10e2e 0x14541fd85130b0e 0x856261812f0a3e 0x1f6c77b8b3b0fed)))))) (q (q (q (q (q (w 0x85442884131b9a 0x2c1c4268515026e 0x130c28f85130b0e 0x3d9448a4215825e) (w 0x1b7479d84f109d6 0x35742688215109e 0x16d42c38b07109a 0x4bc261851f0a26)) (q (w 0x1d260878950842b 0x53c0a884671229 0x4bc28f813709a2 0x24ae4cc8858826f) (w 0x4de10a8a29026e 0x4de09b8d5510ad 0x35f42f680d707a5 0x29fc38e42158a82))) (q (q (w 0x17b62c38a868a83 0x14746958215079d 0x6dc2ef42158986 0x141e283872e92a3) (w 0x26a543ce6709dd 0x2c1e0d980110216 0xee01d846307e9 0x118e39786cd0651)) (q (w 0x1eda5d6c46f1ead 0x3c82631c12b024e 0x1452640c33b04ee 0xcc264dcd5d1986) (w 0x84c30886310a1e 0x184c7b546318ca2 0x1bec14d8ee29987 0x166c72e88df10d6)))) (q (q (q (w 0x2146b5459b8de6 0x13ec35c8366998b 0x122463543678a02 0xe0c39d4c6b9406) (w 0xcec18c4ceb870e 0x38446d4d1d85e6 0x38636f80db1a3a 0xd1449e80d711b5)) (q (w 0x17bc07086d50682 0x1ffa06bc6df05e6 0x992070c85f06ba 0x1b7c2f7821919ee) (w 0xbcc6b04d1d81ae 0xa1418e4d2b9a3a 0x34e636f81f10c12 0x35c68e8d2b0646))) (q (q (w 0x2bea06bc2f30bde 0xc8e36f81f5007e 0xc7413284cf1619 0x280c01f867b087a) (w 0x1b7c00781f50c12 0x18ac548821b07a6 0x35c17985ef0c5a 0x34e2548c68d099f)) (q (w 0xbcc2f781f1007e 0x86c5124b0d8dbe 0x112a512c2f30bde 0x28943e487bb0de6) (w 0x2a44267868101ae 0xc8e17985ef0646 0x5a225c6df19ed 0x1b542628f3b134a))))) (q (q (q (q (w 0x280c0318331068a 0x99436f82f30c52 0xc8c2f78c3f0896 0x27fc1e843458d1e) (w 0x2ffc70344cf8c1a 0xf5434684d1005a 0x18bc10d84cf03ea 0x1b7c17980d7068a)) (q (w 0x133a1a2c3230bde 0x18ac10d83d303ea 0x35c36f85ef0c5a 0x2b8a191c3450646) (w 0xc8c06b84cf17fe 0x31c21a2c6df0bde 0x1a3c00944cf8826 0x3b3a314c3d107e2))) (q (q (w 0x1bc438d89a58b0e 0x10d41ea86d51be2 0x1c0c314860d03ea 0x8643408b0d04ca) (w 0x1b7c179862f0c56 0xc8c267834501ae 0x1c0c71146298bde 0x7d430683f10026)) (q (w 0x1b7c1798b0d07a6 0x17bc267834501ae 0x192c1918629081e 0xc8e09084fe81af) (w 0x1b7c0e4890713ad 0x13fe0958aee868b 0xbcc4f68a9b1609 0x1b561ae8fb68c53)))) (q (q (q (w 0x1f9a381c3990775 0x3cec30349d7833e 0x124e249885693ff 0x212442b800d1095) (w 0x27fe36e89fe9407 0x289625c85530871 0xa4c23d853312e5 0x2eec1d4871f0e3a)) (q (w 0x23ec3798caf08a6 0x44c21d471f86ae 0x15d40e34a918206 0xbe44a04b0d8ade) (w 0xa3c226892097ff 0x2f741d883ab0e2a 0xccc0e24c719a46 0x24cc2298900838b))) (q (q (w 0x14cc37988fb0e1e 0x237c23d86f30e22 0x16c459b49019662 0x2b7c15089b09267) (w 0x1b746934cf797d6 0x172c2a78e649a3b 0x1452693ce630b8e 0x34ae7058d750832)) (q (w 0x1bc43598d710e5d 0xea4136870e9a73 0x11345a74d6186b6 0x32125a7c2911dbe) (w 0x35ae46f8d658536 0x35c62b78575110d 0x249a6b9c12f1f95 0x6bc4f849278dc2))))))) (q (q (q (q (q (q (w 0x33ee0df8cfa93e3 0x24b26bcc6ff1f09 0x192c311492d825e 0x35f62648fc68c47) (w 0x1d22242c5b70909 0x196c66247498a52 0xd161cb8344998b 0x2712249c7af0925)) (q (w 0x4404d49c58c86 0x71633081c48137 0x2b92619c6631865 0xf8411b4ae58dbe) (w 0xf2e1e58b50846f 0x3c425a8cf931ea1 0x2efc7c74d839aba 0x31c65df8c709b47))) (q (q (w 0x32406082a30159 0x18043388db28547 0xd5c1ec84d908ae 0x23ae47580fa9b63) (w 0x5c00983d30a99 0x3d6a5d7cbaf0032 0xbec2084db38dfe 0x37060d987f48823)) (q (w 0x7ac3fd89f30c15 0xd24338817493e7 0x32124f9c73513e6 0x1ccc59946158c2a) (w 0x28c63998a309be3 0x12ac5d786431819 0x1a346d989ab094a 0x9225d7c7170c6a)))) (q (q (q (w 0x1ac425583f5006a 0xb5c33d833703ce 0x18d45d78c2d1dd2 0xd5c39a8f08866f) (w 0x1fac0cf83b10692 0xacc17082e310ce 0x3ba402684ab0772 0x2d44609404d985a)) (q (w 0x1321dcc68d0c62 0x16cc2d683b90c7a 0xcdc27b8df10e66 0x201a026c4d1001a) (w 0x234435f43378c7a 0x13dc24543b99c1a 0x192406b882887eb 0x17bc31a8ad08c63))) (q (q (w 0xfd476c800d096e 0x19da1fac04d001a 0x2cb43e18edf1b96 0x1bcc07a80ed0006) (w 0x1cc4139858491a3 0x3c40758edf0e22 0x2192078c6f30ad2 0x3c440280cf1636)) (q (w 0x3ce460988d116d6 0x1345ae8e970de6 0x190c43e88bf096e 0x3541e440cf801a) (w 0x10742a98cdf0772 0x3ce425b894f09ba 0x21f4067800d0c86 0x12dc74b8643117e))))) (q (q (q (q (w 0x184c0068b5d0de6 0x3bb466f40cf809a 0x13dc60980cf0806 0x219a067c3f5001a) (w 0x3a84403890d1636 0x3ba461689f31e12 0x13477d84b70c6a 0x136067800d0c7a)) (q (w 0x380a067c25915f1 0x231206ac3d307aa 0x18ec45940f18c76 0x14cc38843b99162) (w 0x19f423543f58dea 0xca220ec09d0807 0x134430446b8392 0x30ca2c2c86d10be))) (q (q (w 0x170c545829b08e6 0x11f243ec8df190a 0x4b43e848bf8732 0x44418a48d18252) (w 0xa9e55f82a6929f 0x36524f9c5b11aed 0x19546bf4107820e 0xfc61f882f095a3)) (q (w 0x177a57cc4b118fd 0x2d8a596c4a70b5e 0x11d43354b518b5e 0x11cc2388c8488eb) (w 0xbbe177826488e7 0xcc2335c35716b1 0xbe41774baf8266 0xa6c31042ef8da2)))) (q (q (q (w 0x12142f24c0d852a 0x178422d85e498ff 0x35fe3238ec899bf 0x2ad4560821d1591) (w 0x2e241944ac18256 0x355417f82a69713 0x2b362a58acc9b2b 0x2b02285c2130a15)) (q (w 0x2c841798b1d027a 0x152c2e24ac19336 0x2cbc3698a989be7 0x13142b78d3e9c07) (w 0x4440808c069c1b 0x165c3c24e1985e6 0x31d63608c749c47 0x332a716c6c51649))) (q (q (w 0x12ec1e44e2f8b0e 0x38d627184dd0972 0x25e231bc63717d9 0xf842718eb308a6) (w 0x154c2b28bd092f3 0x359e1098d6697db 0xf8403a86470851 0x333c2834e5b8942)) (q (w 0xa1c234867e8a0f 0x171c0ce898a999f 0x19d413781749cbb 0x23ec0b2898a84df) (w 0x16442a786f90b8e 0x1be62c88d6a82cb 0x1c424c5c39917e5 0xe6439586f1172e)))))) (q (q (q (q (q (w 0x158c48a4b9785ca 0x1a2a732c5c316f6 0x12743c287cb19e6 0x34dc14c8e65175a) (w 0x236467886b9097a 0x1004424884510a6 0x4844e988428f97 0xc4c125845493a7)) (q (w 0x197416b80088497 0x19c434086ad0d4e 0x1ae43878b670c36 0x236409086b5096a) (w 0x21243098401158e 0x263d78857009a 0x31da353c9b50d59 0x19f44dac70f0e66))) (q (q (w 0x214434686a70ce2 0x175c2c381970012 0x16cc2d682970baa 0x16c40d98b5f1096) (w 0x16cc5bc8945109a 0x21343d788570b62 0x23744d58cf68013 0x17563468db30e5a)) (q (w 0x1ebc42b86351e12 0x99c3de83008baf 0x37c402187150e62 0x261c4f380eb0052) (w 0x176c7db89e50832 0x1fdc422843316be 0x366c14b40eb8a96 0x106453a45db9afa)))) (q (q (q (w 0x160c5b246a7852e 0x4dc2ed86a7087a 0x21222edc4550366 0x13b2353c55b026e) (w 0xb7416843ef87de 0x1cc658d885885a3 0x2482568c6d715a1 0x1a9c4264b678b2e)) (q (w 0x25c442646a78f5e 0x210c35385870f5e 0x2a521cdc6e30736 0x144c28b86d31512) (w 0xe6c6d3864f025e 0x144c36286ec8d4f 0x15f21cdc6a70736 0xe6a353c433087a))) (q (q (w 0x156c4e0439b825e 0x156c1cd86a09383 0x21221cdc7af109a 0x14ea1cdc39b1aaa) (w 0x21243d7884d0ab6 0xe6c292884b0a56 0x237c1c08d088737 0x1a865c185c68a77)) (q (w 0x1f0c21886771e09 0x3b7c0e287108f5f 0x1b7467f41c58de6 0x283e04a8a0e952b) (w 0x2de620785af1ba9 0x332c50b86c507e1 0x27321f8c679025e 0xfc42c38c850d02))))) (q (q (q (q (w 0x2de414b88590c96 0xfc609785230156 0x1f4c50b82fb0bd9 0x21644a2895b1572) (w 0x17b64268523025e 0xcba1f8c3f11099 0x1f4c10d8a179566 0x21645b9814d0206)) (q (w 0x32dc2784b838a52 0x2e0c08983f31572 0x1b7439889450b4a 0x212c02688490a52) (w 0xe6c42b884d07e2 0x2e2c4ce43f190b2 0x1c447a7854b16e6 0x2a0c1e1834905b6))) (q (q (w 0x2b5442189450702 0x2164379884d1636 0x373c24981371096 0x215c426821f07e2) (w 0x11cc5e847318736 0x271472f8f1500ea 0xa5c1fd84471392 0x17b44cc80ab0a2e)) (q (w 0x2124501812f16f2 0x213c6e784930e62 0x2114429884d07e2 0x87c1cd885710b2) (w 0x216451d884887e3 0x1664435451787e2 0x3c544b487830f8a 0x1bcc309884510a6)))) (q (q (q (w 0x21242ad884f07ce 0x170a2f6c85907e2 0x249435547318ab6 0x1254325867b05b6) (w 0x4bc7a7888f0e62 0x210c2f686311406 0xfc410f88490a2e 0x145e42c839b10ae)) (q (w 0x1f4c1f981f310a9 0xe0450a832f0436 0x212c2c888df1836 0x17bc09b885907e2) (w 0x30ca0f9c5170dba 0x17b64b488fb0df6 0x13cc4b983d911e1 0x44c2f6854b0abe))) (q (q (w 0x1b4c17d821b0fa6 0xcbc6d586f90d8e 0x59446f83810656 0x3d3c13381f31b9e) (w 0x87c309884510a6 0x1bcc1f8884b0b22 0xe6c42b8517026e 0x30ca0f9c3a310b2)) (q (w 0x1cdc2808dab0812 0xe341c784bf0ee6 0x211442988df09fa 0x152c72e44098b22) (w 0x214c27e84b509e6 0x212c36e83f30b22 0x17f22f6c113026e 0x19d40e887318d72)))))))) (q (q (q (q (q (q (q (w 0x213c6e7840909fa 0x4845b9801d0bda 0x87c30983a303e6 0x21641f8884b0b22) (w 0xe6c42b8517026e 0x744523884283a3 0x145c09b884b0de6 0x2acc6ef41d190b2)) (q (w 0x194473d41f38b22 0xcbc1c0871d0d02 0x1bcc0f9884b025e 0x21640e888290426) (w 0x20c6e3814e83e7 0x334c48c84130fa6 0x20a410986fd025e 0x7cc426849303a2))) (q (q (w 0x744129882887e3 0x2c6c421425387e2 0x20c0898e470813 0x212c501825316e6) (w 0x21640f9884d07e2 0x7ce0e888290736 0x212c0418d670811 0x18d442c812f16e6)) (q (w 0x94e0e8882903e6 0x35d43fe82ef16d5 0x7cc31a82531c9a 0xe6c42b81d11052) (w 0x7ce1098b6f03a3 0x84c16b86510481 0x94c0f28b7284a7 0x143c397425383e6)))) (q (q (q (w 0xbe41328a6d0d32 0x1ccc45586cd0da2 0x7cc10981d104a6 0x94e758872e83e7) (w 0x124c12580090e59 0xf9460042ef909a 0x30f41e583b103ae 0x153c24b87850f42)) (q (w 0x28ac67e8c051cc6 0x214c32285930346 0x1a34177884b108a 0x7cc41486451406) (w 0xbbe0e8839b10ae 0x2ad40d684670fed 0x26a459f884303a2 0x74434682ef1086))) (q (q (w 0xfc632589a885df 0x26c433d8e810c11 0x25dc10c8c6b0902 0x23047c9864b0a9a) (w 0x280c36e81d10bde 0xe6c0f988570c62 0x74434682ef109e 0x10265f981d085df)) (q (w 0x210a209c7171501 0x16c442684131bc6 0x4dc42484090b0e 0xbbc0f9882903a2) (w 0x1f6c2498e2685df 0x10262ea863504ea 0x5ac16e82750fb5 0x10242d982970cfa))))) (q (q (q (q (w 0x349a0b5c84b1b66 0x164c1d782b5180a 0x212c0b5884d0346 0x21144298849026e) (w 0x378a0b5c82904ce 0x2e84602827b16ce 0x214c1d782b50346 0x20a40d18267108a)) (q (w 0x1ccc1cc884302d6 0x7440f982ef0702 0x1346b1884a852f 0x1ccc1cc884302d6) (w 0xbbc1c0839b10ae 0xa5c42681d103e6 0x210c41482750fb6 0x7cc17783810732))) (q (q (w 0x3ac2ee416b83a2 0x115446e81b30bb6 0x4bc29185d70156 0x3ae1cd885702d6) (w 0x152c5ee8e3d1515 0x9d43ed81bd0bbe 0x2cc446f859f1ac2 0x148c1c588451052)) (q (w 0x2d7c52441d18de6 0x2d8455c81b30fee 0x21640b5885103a2 0x2ac46e8e8d01d6) (w 0x4bc2918513096a 0x3ac2d8892a81d7 0xa4c4fc870c81d7 0x32441d78677051a)))) (q (q (q (w 0x30146918921070e 0x156c0e8c7850f82 0x3c245d0827b1932 0x214c075884d0346) (w 0x215c0b58851108a 0x1343a240eb8736 0xe6c42b80eb1096 0x7ce0858ebc81d7)) (q (w 0x212409b8b1b1095 0x14a423f429781d6 0x102636e884e85df 0x125c2df8cc30f96) (w 0x157c2a5884b108a 0x215c42481370a9e 0x18f45158cfd0736 0x4dc425839b10ae))) (q (q (w 0x3ac0b588511092 0x2eb42184413852e 0x119e63885cc88ab 0x213223fc56306ba) (w 0x2c2c6ab44138826 0x1b746fc884f0702 0x38c27587f70d82 0x14a409b884b0a96)) (q (w 0xec405a87da8903 0x15b42ef835d037a 0x108c0c68425092a 0x214c294848107b2) (w 0x16f414b8859108a 0x14cc2a585870826 0x4dc42584010522 0x215c31e80eb1092)))))) (q (q (q (q (q (w 0x12060b588510736 0x65c249c4930495 0x216407588490902 0x214431e8413052e) (w 0x12061cd885702d6 0x3ac42485290495 0x65c209829710b2 0x2d347bd884a8a1f)) (q (w 0xa4c310451387f6 0x2fa41114517851a 0x742111c63d0bd6 0x19dc7b68f2908e2) (w 0x1de43e682230f86 0x368c3c88bdd1a46 0x37e417745338c7a 0x1a2c2d48a570322))) (q (q (w 0x1f34299842b085a 0x211442987790f66 0x348c5ee85bd1092 0xbbe1cd88570c7a) (w 0x14ce6068517075d 0x212417782230811 0x214c29987790f9a 0x215c31e8bdd1a46)) (q (w 0x1204428850f0736 0xa5c20985870a26 0x88e0b580eb1092 0x37e438883811a71) (w 0x88c2bb87f716be 0x18f4240850f0a26 0x104c2c3816b10a2 0x3ac424829710b2)))) (q (q (q (w 0x94a111c39b10ae 0x186c30f868103fe 0x16f4004824a84a7 0x104c14b88590a52) (w 0x94a004c0eb1092 0x1ae40908df90702 0x100446c8ac70fee 0x92c2eb81970366)) (q (w 0x21640b588510012 0x104c2948223052e 0x3ac42481371096 0x44c041814e8013) (w 0x24263882916c2 0x2d32111c0eb1092 0x24261884b02d6 0x177a125c0eb1092))) (q (q (w 0x1f6c0de814b09ca 0x14a43a487f7009e 0x13c1fa8bd084a7 0xf6407187f716be) (w 0x109c21284710892 0x23642c3825300d2 0x211442982230c7e 0x212c25a816b10a2)) (q (w 0x16f41cd88570986 0x2426288dd0a52 0x3bd412580eb1092 0x212c25a816b10a2) (w 0x3ac42480090986 0x113438640098826 0x2162075c55f0b86 0x4840ff8dc919e6))))) (q (q (q (q (w 0x21447848ac719e2 0x210c1cd885702d6 0x2162111c5930012 0x1664540424b99b6) (w 0x20a2129c1a10b8e 0x171c12985990496 0x4dc42481a10ab6 0x2442182231096)) (q (w 0x210c2cc824a84a7 0x1b34283424b8012 0x24c46e485191996 0xa5e1cc812f1d2a) (w 0x161c2cc88590496 0x2442182231096 0x67458787f68497 0x156c12987db0b8e))) (q (q (w 0x88c42581371092 0x92e12580091086 0x6d43fb855d144d 0x212c09b88490496) (w 0x94e00488430446 0x161c2cc8b9710b1 0x1f6c0da87f70aba 0x212c09b88490496)) (q (w 0x94c00488430446 0x156c6fd42538fb6 0x92c0cb825305df 0x88c42581371092) (w 0x215c0b58f08826f 0x374c4e942238736 0x169446c8ac70d72 0x94e1cc8d0e8497)))) (q (q (q (w 0x6fc27b84931405 0x213400488430446 0x92a1cdc39b026e 0x21441cd8859169a) (w 0x88e111800902d6 0x2ae43e980db1935 0x25144ad814d02a2 0x240b58523025e)) (q (w 0x88c4258137109a 0x8c015822e8013 0x36e33c86aa8057 0x2b9a09bc1a908fd) (w 0x1164276416b850e 0x92e2bb89508447 0x2002143c48d1d59 0x3aec457439b8e86))) (q (q (w 0x37b46b988da8813 0x172c1358a448827 0x2f244a98bb31cc6 0x68c1d78b430cde) (w 0x16cc551426b8716 0x120652e80088893 0x2ab2249c5b31319 0x34b2272c3c315ee)) (q (w 0x22283c56f0b5a 0x113c4e5450f920e 0x16b42d98c44889f 0x15bc2528c448a27) (w 0x15b618985e10bca 0x18a22d4c51b1f79 0xd0413245d58d8a 0x1c7423d8c2e8683))))))) (q (q (q (q (q (q (w 0x16dc5d245d791be 0x2406b88648bb7 0x18262ba83ee8bdb 0x22318c12d13ed) (w 0x4ec701466f94e6 0x375a37ec6e1027e 0xaac6af472f85e6 0x4ac36086c715d6)) (q (w 0x3ddc37586250dde 0x2b047d246258732 0x1bae58189df0db6 0x138a3a2c59111bd) (w 0xe0420443018602 0x1ece1a78bc08813 0x290a3e1c5b51b7d 0x3b9a3e5c6e11a66))) (q (q (w 0x16c46f847d385da 0xf8e58483e28fb7 0x5d2232c4650cfd 0x2b3c00447f786c6) (w 0x22bc02688a08ffb 0x200402687fe9053 0x3114026896e9087 0x21264ef8008908b)) (q (w 0x212e02c8057065d 0x2262426cd730299 0x30ba427c8a7009a 0x1374271844f0972) (w 0x1c4439c827303aa 0xeea428c6f313b2 0x6045124853991a 0x1bec2e380eb10fa)))) (q (q (q (w 0x9cc379859911be 0x5da37dc55b1dbe 0x215e1b988559832 0x372242ccab51351) (w 0x3104004486b9b02 0x22ae36e8bf6911f 0xc420aec2fb02b9 0xd840ba88dd84e2)) (q (w 0x5e410483d4920f 0x21f20bcc6e109de 0xd941a8816501d6 0x5962b186f311f6) (w 0x23ea0f7c1ef129d 0xb9443ec8df171e 0x156c2b187fe9233 0x2254488800c924b))) (q (q (w 0x24ae2b48fb69223 0xef423e8c511a31 0x36ac43049459592 0x254635b8cae929f) (w 0x179a4b7c3570612 0xd6c3bc498d895a 0x25464a8830a9333 0x2726520854b140d)) (q (w 0x2b124e5c39f1589 0xad469349d3872e 0x68c60283b10576 0xd5c71249df8b26) (w 0xd5c32389c893ef 0x27dc4d688949407 0x26b63278a591162 0x2fc2513c3e11da5))))) (q (q (q (q (w 0xf640738e611b0a 0x180443b83110a96 0x22541ab864703aa 0x26b445188b113ee) (w 0x294445149ad94b2 0x225447685251006 0x218c5478a650db2 0x1b1c28549ad935a)) (q (w 0x20d466e8a8f0d86 0x22285c64f135a 0x193c28589ad9336 0x15e42b880128a17) (w 0x7541b18be693ef 0x142e55f850a948b 0x36e252ecebf1e49 0x9761ab825d16ae))) (q (q (w 0x97612e894f10dd 0x253e6d58ccd1001 0x23141318ca3115d 0x24c12e88ed129e) (w 0x36144cd800914b2 0x142c361837f0d02 0x8da12ec6d90c9e 0x193c6fe437f83aa)) (q (w 0x30ca12eca6504ba 0x2bbc63d447788ee 0x376a285c2f30c52 0x3dd40bb464f9d5e) (w 0x11fe1fa847e929f 0xf524cdc2850cfd 0x29960a581f300f2 0x1b642958e2d09dd)))) (q (q (q (w 0x29ce2c48f4294db 0x1b64261851d09d5 0x4c7ca83ee8a3b 0x2a0620b88a287df) (w 0x1fe43c4880b0bc1 0x1f2e3e58008951f 0x22551ca0b0ff1 0x13140654ab59702)) (q (w 0x2afe6b780088197 0x36e24c0c981195d 0x156c5c08ac18692 0x2b9e1f08830959f) (w 0x2c92575c01307a9 0x205640a811d0412 0x200229cc5391055 0x28257bc86106ba))) (q (q (w 0x28606380c104f2 0x2baa13cc1b71319 0x1bcc632498d802e 0xd84487870e95d7) (w 0x17940d98582921f 0x160e21e84330bba 0xa9a083c577020d 0x97441c84d11a22)) (q (w 0x2c8400442a785fe 0xa9e29682a71607 0x71a13cc57904f1 0x1b346844b098b56) (w 0x17ac47783990e52 0x22477c25d1072 0x1b94312437186e2 0x18e447746259bfa)))))) (q (q (q (q (q (w 0x97441c8a59106e 0x189465a46e59066 0x32d441946258dca 0x1b964188ae71382) (w 0x65c0d38a5f0fb1 0x284c46f83810b8e 0x2e1c2b186251082 0x29643728836834f)) (q (w 0x20c475080090db6 0x69e3fa8835034e 0x16646aa88c91061 0x267c3128841106a) (w 0x3c9c27541a7834e 0x232653181a68dcb 0x97441c85a51dfd 0x20cc7158a5a91df))) (q (q (w 0x974312884111de 0x14b44648831034e 0x3cec27541a7834e 0x232656c80088c4b) (w 0x33840948b2f0f61 0x6c4087826102a6 0x1bc44dd47b18986 0x22477c7270d5a)) (q (w 0xa5c41949bb9f82 0x197a4e0c5870b26 0xe646e687d905ca 0xbec49849c19382) (w 0x288e2c38a229427 0x2c324e0c9c11081 0x17962f285e70b66 0x296e26889c11205)))) (q (q (q (w 0x2c340e385ad0bc1 0x179618985e5094a 0x270441a8a5b037e 0x3ecc6534a5b9082) (w 0x12ac0e38db31b52 0x148c0df8cfb154a 0x20c402688330b62 0x20d40d3883f14b6)) (q (w 0x23ea4e0c8411382 0x248237dc55b0df6 0xe3c0c08473144a 0x171c2e180eb04e6) (w 0x1bcc76f88df0e22 0x6062cc8bb30ab6 0x281405f805b1f65 0x20ca143c287012a))) (q (q (w 0x3b7a512c831001a 0x156c5a78deb1862 0x296e2ca858b0de6 0x20fa135c59904d5) (w 0x2252fc83904ba 0x46c0044ad99a2e 0x46e415853906ae 0x152c2b48dc10bc1)) (q (w 0x33840948cd69617 0x2c860dd814d02a6 0x2c9634a8d990e51 0x20dc1ab8ae71b71) (w 0x20ac36d86d70012 0x2cbe65a8831034e 0x2cba5a6cbd50011 0x163c6074b2f970e))))) (q (q (q (q (w 0x2d862b18a0896bf 0x156c0d38a2b1055 0x2cbc4198d551062 0x4360868008965f) (w 0x225b3c3571411 0x12d454248db91b6 0x16d462f4b6b8a32 0xbdc0044b6f887a)) (q (w 0x1bb43018ce685ef 0x205447f84ed0da6 0x1b6429586ed94da 0x1b6437648ff8012) (w 0x393c18546ed8012 0xeac1d8828f1e6a 0x2dce2a785c694db 0x24825c0c6bd121d))) (q (q (w 0x1b7462c4b839a1a 0x14a40898608970f 0x2e3e0ce87fe8c13 0xec465782690999) (w 0x2dd2134c35309d2 0xd745d544cd8c9a 0x121467d44e9907a 0xdd61ba8008890b)) (q (w 0x220f1c1e30011 0xc6c0044317862e 0xc7e18f80088637 0x2218cc3190011) (w 0xdbc004436986d2 0x45608a800886df 0x2218ec31d0011 0x45c0044315862a)))) (q (q (q (w 0x47e17f811e822f 0x22082c1050011 0x42400441018202 0x44608880088213) (w 0x2208ec11d0011 0x1b8400446db8db6 0x1b7e36f80088dc3 0x220f4c1e90011)) (q (w 0xbfc1be42f385e6 0xbd617a800886fb 0x221b6c36d0011 0x7c400441eb83d6) (w 0x7d60fa800883e3 0x7f20fbc2ff03ed 0xbfc1bc41fd85fe 0xdde17f837686f3))) (q (q (w 0x2241ec95d0011 0x2784004495d93a2 0x239e473800893a3 0x224c1c9830011) (w 0x2c7400449e1946e 0x2b8e5718008946f 0x224f6c9ed0011 0x2c140044a3d947a)) (q (w 0x2c4e5898008960b 0x22580cb010011 0x2bec0044a999532 0x2b7656e800895f7) (w 0x2ca2570cae10011 0x2cf40044b1d85fe 0x24f649e80089653 0x224d7c9af0011))))))))) (q (q (q (q (q (q (q (q (w 0x2df40044b3d9a16 0x2df66a3800896eb 0x225cbcd330011 0x34fc0044ba598a6) (w 0x2f066c880089757 0x223cec79d0011 0x381c0044bc99aa2 0x2f9e6eb800897ab)) (q (w 0x2212fc2ff04bd 0x370c00447418e82 0x1fee3fd800897d3 0x225f8cc230011) (w 0x1f7c004479f8f3e 0x83e10780088fbf 0x225fbce450011 0x32940044c0d99a2))) (q (q (w 0x30667248008981f 0x2260dceab0011 0x37b400446a58d4a 0x30c676180089847) (w 0x225c9cb930011 0x3094004478d8f1a 0x31066c68008984b 0x2249dc93b0011)) (q (w 0x19a4004476b8ed6 0x64e0c980088cd3 0x22629ccc10011 0x1c4c00447358e6a) (w 0x1d3e3a780088e27 0x224c8c9910011 0x33bc0044ae595ca 0x317e779800898b3)))) (q (q (q (w 0x22632cf730011 0x1e8c0044c719f4e 0x31de6ff80088f47 0x3ea440c8810011) (w 0x3e8400440fb85fe 0x32367e1800898f7 0x223c5c78b0011 0x1d4c0044c919c02)) (q (w 0x249e49380088ea7 0x22030c0610011 0xd1400440d781ae 0x18a63148008868b) (w 0x2217fc2ff11d5 0x2554004444b8896 0x2556706800891d7 0x2263acc750011))) (q (q (w 0x2d6c0044c9b9c5a 0x328e70c800896b7 0x22652cfcd0011 0x1cbc00444138826) (w 0x329e7e480088e5f 0x22285c50b0011 0x7bc00445d58baa 0x1bf637e800883df)) (q (w 0x220bcc1790011 0x2b3c00446eb8dd6 0x205640a8008959f 0x3182004c4cd0011) (w 0x5221f4c3e912ae 0x34c7a244cd9ae6 0x148c5b744c18982 0x11cc23a842692af))))) (q (q (q (q (w 0x140e588850298c3 0x2c4607a8be50621 0x2124750890d1085 0x32de4498be5837e) (w 0x29045568d1d1149 0x25646248833067a 0x151c46f83810786 0x14a4541856d0b0e)) (q (w 0x32dc2b784c5037e 0x31146bc88af06c6 0x23ec457433d894a 0x179c289854b0a8f) (w 0x32dc0df85290ada 0xcf64008363067a 0xcf40df85290625 0x229219eccb7121a))) (q (q (w 0x190c45388330916 0xcf619e863d0c92 0xcf42b6c1bf1091 0x1ac422c860a867b) (w 0xe6455e44598cf2 0xcf445149598b66 0x267c5228800867b 0x1b5c452865b1066)) (q (w 0x298c65f8b030126 0xcf4456852d1502 0xcf645183a31292 0x317a520c1cd0629) (w 0xdb418e4a638e9e 0x15140af431d85ea 0x130c36e862486db 0x2b8430646258a36)))) (q (q (q (w 0x7ee29481fa9503 0x221a4ccc34d1331 0x317e29f8abd88b6 0x33062d68571166d) (w 0x30ca668c6f31dad 0x23dc4858475121e 0xc52485c6f30a02 0x392c3ff490f8222)) (q (w 0x339e0dd848099a7 0xd84113826d02e9 0x4bc2ea4cef839e 0x6f46064cf79996) (w 0x31fe2d88c7e9a17 0xc6a549c2f31525 0x210c4064d0f81ce 0x49c0428cd69a23))) (q (q (w 0x335e6e8815319c2 0x6843f08d2f0fb1 0x338466b81270b8e 0x164c27b81b1029a) (w 0x1fd4245880499af 0x13dc2978cd7066e 0x156c6e280e7173e 0x190c32484d1009a)) (q (w 0x122c4594b9f801a 0x13dc5cf88351162 0x18f43218649009a 0x31f43f7448b801a) (w 0x20340cb81a106d6 0x26a446b8ccd1402 0x232c2f7864b187e 0x2e7c76a88c2973f)))))) (q (q (q (q (q (w 0x30fe36f893c973f 0x12dc2c988d9173d 0x2e7c48688b8973f 0x6fc42484b71886) (w 0x122e2458b9f1172 0x122c5cfc3450825 0x335e0f18f829887 0x22e268bc1cd1a29)) (q (w 0x24c446b8e1d0ada 0x2ad268cc2f3025e 0x34644068c250a96 0x4bc580850f07c2) (w 0x310c4618647043e 0x314a55ac48b115a 0x382c0f1888d0202 0x143c0f78ab5107e))) (q (q (w 0x22b40978b011bc2 0xb620f7c2f30916 0x221c04384ad0132 0x5446ae80ad1a56) (w 0x132c0df85230156 0xbec6f0825b04b2 0x203216cc12f111a 0x16640a68e6d0e86)) (q (w 0x24c446b82d91172 0x2ad6097888d05f6 0x9640568abd1409 0x120c2488a04957b) (w 0x5fc55e840f0a32 0x514043815d012a 0x57644684cb025e 0xdcc0ae8e6d0291)))) (q (q (q (w 0x24c446b8e1d101a 0x87455a82d91172 0xbec6f08259162e 0x378416d812f111a) (w 0x576097888d05f6 0x214207cdcd0fdd 0x38744068e6d0292 0xb6445c859902ba)) (q (w 0x223417d893111ae 0x15742e2415d825e 0x6c43f7880d0942 0x16640ae81970376) (w 0x24c446b82d91172 0x576097888d05f6 0xb662ae84a10a85 0x235c14b85870b89))) (q (q (w 0x1fbc250819705b2 0x6c4406855d0376 0x235a14bc1bf1172 0x8446e48543999a) (w 0x6c445c880d052e 0x235a14bc12f037e 0x1e46e487ef05b2 0x67408f814900b2)) (q (w 0xb6600a84d102c6 0x68474d8df302f5 0x16c3f785190942 0x166400a814500f2) (w 0x5f22e2c5231172 0x17c28c8e9b18be 0x25405f80c91d8a 0x17144cb87ef1732))))) (q (q (q (q (w 0x141419781c906e6 0x22e400a812f0726 0x5f60ae895b0a46 0x96c3f78b991761) (w 0x16410b8fd91b9a 0x20342cc817d00ba 0x256c29188b905b2 0x5f6097815d052e)) (q (w 0x5f446b83990a05 0x148c45c82d9101a 0x4bc0ae829712b6 0x5f612d885682bb) (w 0xbc0be81c90a05 0x3c0088e6d0292 0xcbc58e896682fb 0x235a14bc1c91fb2))) (q (q (w 0xb6613b8ccd0442 0x150c38182ef1731 0x67414b825b05b2 0x148c45c817d101a) (w 0x5760ae812f1572 0x1fbc25081971771 0x5740df88b90376 0x3ada0aec48b115a)) (q (w 0x116c696417d839e 0x8da14bc5b119f6 0x19da16cc3e11802 0x1c4465782ef88a6) (w 0x352c622439386ae 0x4544aa852907da 0x392c67387e48917 0xdc424588011146)))) (q (q (q (w 0xb3c132448b8a1e 0xc640f882f51042 0x45436e848b062a 0x25247258800859f) (w 0x24f2245c8610362 0x228a281c1150dba 0x151c2a585631756 0xdc44008349059e)) (q (w 0x228c4a48f068a0b 0x23ac3e485470ac6 0x45428286d3098e 0xdc44008349059e) (w 0x228a167c8610a06 0xcf443045038c0a 0x291444945058b7a 0x6cc4008c771aaa))) (q (q (w 0x1e1c419852d02a6 0x150c66c88a48a87 0x2bb445245438a5a 0x42c65388010c0a) (w 0x1e1c419854301ce 0x3cda282c00f0a0a 0xcf44c188611cfe 0x3f3c3f280330062)) (q (w 0x19042de85030022 0x229c28280831066 0x35cc6ca403184ba 0x22b463b88ad0062) (w 0x140e6d388ac8063 0xb8c12481cd1fa5 0x15741aa80f30cb6 0x2fc25482a88a0b))))))) (q (q (q (q (q (q (w 0x39c26680390102 0xd5c2ad81cd1fa6 0x196c1718cc50492 0x2142828801035e) (w 0x228c43085031cd6 0x39aa01cc8ad0062 0x140c01888a30ab6 0x21840d585cd115a)) (q (w 0x228c01c87e50942 0x35cc49140398062 0x2061798111194e 0x2045ad8d730c51) (w 0xe645680390db6 0xaf2040ccdd1159 0x345c5da41ab839a 0xe4456825d114e))) (q (q (w 0x24c4204832a899b 0xe436380311146 0x35cc04184cc8073 0x1b5c44988a50072) (w 0xe645680810db2 0x2c0a040cc231ae5 0x377444944098dd6 0x20cc12e88a71aaa)) (q (w 0x133645288ad0072 0x2d9c1ab8db11b71 0x296426645038ab6 0x73468744cd915a) (w 0x1bb2282c237137a 0x156c48a88931cd6 0xc4451854b0ac6 0xbca018c8ad0072)))) (q (q (q (w 0x14144494543899a 0x1b6c52c8d55114a 0x20cc32084cd0062 0x22b412e88a70072) (w 0x73418d40318a86 0xb0405f87e48073 0x4543fd40bf8566 0x36f41c084128a0b)) (q (w 0x228c294884c8a87 0x151e16781150a86 0x151e2a381f50e5d 0x151c2e2c3491279) (w 0x1f922a3c1150dbe 0x150c45181bd1e26 0x14144198547059e 0x1b7c08a893d0692))) (q (q (w 0x30fc0868af6859f 0x228a282c3490746 0x434400454384d6 0x151e0cb819b0292) (w 0x151c1d5838111b5 0x1b663ef8fd10a0a 0x1b640958ca717e1 0xbdc01c46d983d6)) (q (w 0x5240348fcf0456 0x2204034822c8073 0x694197880103fe 0xea41d888a30702) (w 0x2be2332c2c10cca 0x5c40ff832f055a 0xe47e7874111ce 0x5246e885d50632))))) (q (q (q (q (w 0xe8c36f810d035e 0x18fc33287e505e6 0x20cc04080d7114e 0x1b8c16785050db2) (w 0x329c31440398062 0x1f941d186df00f2 0x35c453863f0cca 0x141436c88330102)) (q (w 0x151c6fa42ad8062 0x2822a3c05d065e 0x183a375c433094e 0x89c1c081cd1dba) (w 0xacc01d816b0752 0x7fc25880c70182 0x18fc375841500ce 0x2fa033c031114e))) (q (q (w 0x15741d8816f0112 0x151c03388a30352 0xab40a480e7194e 0x1f944498c230dbe) (w 0x35c453863f0cca 0x141436c88330102 0xe44008031059e 0x65c49483aa8073)) (q (w 0x141404082f30072 0xe45cf88608073 0x3cac0ea82ee8073 0x3952033c24f1d7e) (w 0x21642c381970362 0x2261cc833d17e6 0x21840dd848b0fc9 0x31e23e83e2817f)))) (q (q (q (w 0x22405f8cdb09c9 0x11fa044c8610732 0x14e43fa85c70b1e 0x2d8205fc833106a) (w 0x282c46b416b86c6 0xab6399872882df 0xb3e26384c51319 0x21ba031c0631f01)) (q (w 0xbbe1c081c91d76 0xe043998ebb0059 0x10561ab895087c7 0x960b680250621) (w 0x1fd40d4882d017d 0x158c05fc8351056 0x5920b6c5bd02c6 0x184c485447d8b22))) (q (q (w 0xbe46f08aab0242 0xf0c58e82db1892 0x6fc5d988491506 0x270446f83811ad6) (w 0x282c0b2447f9056 0x20ac4e0847f106a 0x5963fa882d1076 0x29605284990171)) (q (w 0x71c2148db31859 0x1c422383df093e 0x1bd42ab853c8173 0x2e44908155097a) (w 0xf2c038808b014a 0xe0460287731a9a 0xeac3ec828f057e 0x17940cb81bd0762)))))) (q (q (q (q (q (w 0x20d44818b1b1082 0x20ec0b2835d1c2a 0x1c63fa84d1105a 0x146c5528313038d) (w 0x29674788408117 0x28a40df85ab0115 0x38bc46f838b1056 0x22e28d84c3014a)) (q (w 0x44c03c80a90141 0x10cc54881bd021e 0x6f40a980a1894e 0x29403f8708814b) (w 0x2102050c1bd0142 0x155c72040a596ca 0x353442088fb0ad6 0xf41d582bf0702))) (q (q (w 0x20ec4158539034a 0x2a63fa846d105a 0x20cc2528a9f00e1 0x1f6405481bf0116) (w 0x6e45ec40a18142 0x20aa054c0a10aee 0x15dc05480a51636 0x28604588330142)) (q (w 0x27042d2890d00e1 0x20aa052c08b1066 0x20cc37980a5148e 0x9a443d40a98116) (w 0x13b463d80e70236 0x14cc1ec802300da 0x30b42008423084e 0xb3c3ec8db31072)))) (q (q (q (w 0x125425584b1038e 0x284586882d1076 0x17940cb80a51056 0x22c41980a91082) (w 0x161c0d980708047 0x22c41980230bba 0x21042f280a1161a 0x1cfa011c5290152)) (q (w 0x9ac42040718092 0x27b4416883b1536 0x8c41a81150dc2 0x2b3427e408b85e6) (w 0x20dc526859312e2 0x22c0908b711846 0x5b43fa89af158a 0x27b41f181cd0746))) (q (q (w 0x1cbc08a86e105e6 0x134427b8023106a 0x1bcc4b187f48117 0x22c41589c1111e) (w 0x20d41798c590692 0x126c161408b8046 0xa3c3bd80a19242 0x398c5b98c0519d6)) (q (w 0x33f413489b30756 0x164c1ab81a3014b 0xb9410c8a528153 0x1f6467988391bbe) (w 0x6c456a8dcd0702 0x164c054882b1382 0x20d4416883b0fea 0x2702054c08b0046))))) (q (q (q (q (w 0x22c054816d1416 0x22e011883509ee 0x161c33980a10b91 0x1d7c3bd8a2903be) (w 0xec41c38c0319d6 0x20cc416883b1b6e 0x20d40d485630116 0x18046ec80ef0046)) (q (w 0x20d42b1835702d6 0x1c4435b86f50046 0x20d42b184571786 0x270441583570046) (w 0x304c5a58d268143 0x71c6b486dd106e 0x332c2c385b70b6a 0x30141d883ab051e))) (q (q (w 0x20ec28f810f0346 0x130c0118835105a 0x2843fa808b1066 0x21044e0882b06ae) (w 0x2a62c58b728143 0x1cec6338d6512a5 0x25a43de87c1185e 0x2eca05cc70b0cee)) (q (w 0x20d4050811b8b32 0x13045f041558046 0x17fa0b2c30903b6 0x59435d83051826) (w 0x20dc27683d909a2 0x130c2a584ef0dba 0x20cc28f87f5021e 0x23c44b941658116)))) (q (q (q (w 0x321446f8a8b0536 0xc442fb8ccb0b0e 0x20ec0ba867502ca 0x157c0aa86f3105a) (w 0x20dc27683d90a9e 0x130c2a584ef0dba 0x28450587f5021e 0x20cc28f8023106a)) (q (w 0x6c471841558116 0x5541a483571056 0x20cc28f84c30a96 0x282c3fa810f0116) (w 0x55601188350142 0xd5c41581b11035 0x147c08781550e22 0x1fd4379808b1066))) (q (q (w 0x8c41a80a11416 0x2a4c097850a8143 0x58c28f86e10986 0x556050808b1066) (w 0x596615853f1451 0x147c08a879f02aa 0x130c01180a10dc2 0x37ea0aac08b1066)) (q (w 0x1ec459087d9127e 0x147c08a84e702aa 0x20cc2618023106a 0x8e05086e10116) (w 0x8e0118d55107d 0x3cc2028c051040d 0x12ac584408b8696 0x148c74885e1154a)))))))) (q (q (q (q (q (q (q (w 0x30b451280a1837e 0x69c41f80230c26 0x6020aac97f1056 0x8c418882d1076) (w 0xccc13980b882db 0x37ac2ad8edf01d6 0x20d205cc6f311be 0x5560aa81db82da)) (q (w 0x5544e08de31055 0x1772103c0231062 0xcce2d884ab0a46 0x148c4ab8b65038d) (w 0x2104199c3330c26 0x556103883502aa 0x20c402682a7107d 0x3bfc41942078046))) (q (q (w 0x556011883102aa 0x1a346d989cd038d 0x13441988850c96 0x97441f80231062) (w 0x2844bf882a854f 0x8c418804d1066 0x55441c825d107e 0x378c41841db83b6)) (q (w 0x140c06b43df8046 0x20ac1ef883487c7 0x76c42089c1054e 0x20c20aac1551072) (w 0x20ac0edc02307c6 0xa9c2cc89c0854f 0x148c66542a782aa 0x148c0d985e087c7)))) (q (q (q (w 0x5542c38ea10fea 0xa9c41a80231062 0x4b40a442a781ae 0x192c153407980f2) (w 0x29d46be8418854f 0xe3c598446d8a42 0xa9c41c847f8d0a 0xf6c24e84228917)) (q (w 0x23ec0d985388937 0x148c0508b0b0bc2 0x8c41881550b0e 0x1cf47638e3e8143) (w 0x10a425d8167003e 0xf6c24e8e3d04f6 0x10141398e35185e 0x156c6f58a5b1dbe))) (q (q (w 0x1bcc31e858b0b2a 0x30e423d8c2882cf 0x28441a449f985e 0x296441f848b02ce) (w 0x8c418882d1076 0xa9c41c81550be6 0x167c2d384308143 0x2f1414689f882cf)) (q (w 0x9c44128c2e8917 0x115c4f2860107ea 0x17cc416883b06ae 0x9c601188310ab6) (w 0x16340e8c1a303a1 0x20ac2ad882d1076 0x130601188311382 0x12ec202801f1c7d))))) (q (q (q (q (w 0x126c09b842909c6 0x10b41ed8825093a 0x9c426081378ab6 0x20b4597883f0c7a) (w 0x20ac153883902aa 0x8c41880a11382 0x20d2138c1550b2e 0x28442082710666)) (q (w 0x2272050c2a71072 0x2844198155009a 0x20ca0aac0231062 0x2cbc41a8271840e) (w 0x2860508155107e 0x55612e843d08d9 0x19544198a511359 0x1fd4011883115a2))) (q (q (w 0x20c436a87f4854f 0xcce050854b0046 0x30e441c8c2d14fd 0x19c42f9883b05e2) (w 0x12e41ec83db0bae 0xd4453084e30d72 0x2704379871106ca 0x20ec4ec83331056)) (q (w 0x2842a585f3105a 0x20fc3fa8ea10dbe 0xbc60118831054e 0x54c67081f5010d) (w 0x14e418a81bf1642 0x39c3fa8ea10692 0x13441982f10a46 0x8c41882a7107e)))) (q (q (q (w 0x27042d88cf68667 0x148c19988fb1082 0x152c75082f101ce 0x13441987f50142) (w 0x8c41882a7107e 0x23ec1ab8cf6854f 0x16bc1d180a10a96 0x148c6cd8cf90a46)) (q (w 0x15e42b881c70b5e 0x2102178c2a70142 0x20cc29182f118fe 0x15c40e381b3040e) (w 0x81e05082a70af2 0x148c6cd8cf91035 0x20fc02688330b5e 0x81c41581a70372))) (q (q (w 0xa9c2bc8571038e 0x81e05080231062 0x20ec153c1811381 0x20d40118831105a) (w 0x1d942aa42f1840e 0x1804412845703be 0xd5c2f98deb0d6a 0x3762199cb6701ea)) (q (w 0x37ac19983518d6e 0x20c4178882b06ae 0x20d4050854b0046 0x192c0ed42f1840e) (w 0x253a0edc207106a 0xcce2bf803b08be 0x7462c6859703a1 0x20b441d8597026e)))))) (q (q (q (q (q (w 0x8c1ef854b1062 0x2840ed8839185a 0x20d4597883f05e2 0xa9c41540a1840e) (w 0x20c4416883b0142 0x28610388350046 0x36e209bc2391c69 0x156c1ab84570c2e)) (q (w 0x81e07a83e883b7 0x1d6c3ba818d122d 0x8dc1ad802703ba 0x76c6dc83e709c6) (w 0x20fc6098b9d0ab6 0x1c5c4e0882b165e 0x20dc573882d1076 0x63601188310142))) (q (q (w 0x5b60c6816d1081 0x20dc01183e71061 0x18e452f418d8142 0x77605088371826) (w 0x71e5528aa7038d 0x5b441a852102aa 0xa9e0b688350366 0x2792178c3571709)) (q (w 0x2f8426d43df89aa 0xc1c1efc30507be 0x12d454942f185e2 0x1d94655802709be) (w 0x148c1788c4d0862 0x20fc31b82bd1f22 0x20ec30985eb054e 0x8c5738831105a)))) (q (q (q (w 0x5b441a80a1106e 0x2712153c18d03ba 0x32ac0008021081a 0x10c43c187650f2e) (w 0xbc635c8d130972 0xfa6214846f1389 0x6cc291810d02a5 0x20ec17883e900d2)) (q (w 0x2b9c27b8831105a 0x20d405088370046 0x97441f818d02da 0xbc60ee82a71072) (w 0x1d8c3a88ce501ed 0x136c0b185fb1956 0x20dc759802715ce 0x8c41881dd0142))) (q (q (w 0x276c1a48314885b 0x734573842d0bea 0x20dc1788eb301ce 0x8c41881dd0142) (w 0x103400380f6885b 0x11b64a1874d0f32 0x2d605980b50761 0x271423680010819)) (q (w 0x1ea448484a3016a 0x31344a187830f32 0x18cc1938e50816b 0x16c434688f30e5a) (w 0x11b61fd84751082 0x11cc3ec89331081 0x2d42368e5f0932 0x10b42ff85e905b2))))) (q (q (q (q (w 0xbc475984db0a96 0x58c418882d1076 0x20dc0118ae709ee 0x6340b688350142) (w 0xa9c41c825d107e 0xf7c5c240b583ba 0x20c41ab89db10e6 0x28441b802315ce)) (q (w 0x71a05ac0b503ba 0x5b441a81b91552 0x20d405a882b0a46 0x5b613880b582da) (w 0x2cbc41f8c131449 0x28405a816d106a 0x3cc63b40b58046 0x2d43fa80231062))) (q (q (w 0x2fc026883f09ba 0x15a425b84f70746 0x2d43fa80231062 0x20fc0ee8a24817f) (w 0x8c05f882b034e 0x1af450e40bf89ee 0x20c4581816d89c2 0x69c41580b50fea)) (q (w 0x28441b802315ce 0x15a405f88330a42 0x2d43fa80231062 0x69e0798b4c831b) (w 0x1fd40118831031a 0x63605f8833016a 0x1fd401181a71061 0x26f405f8833016a)))) (q (q (q (w 0x20c40c688350aba 0x20dc05a87f50046 0x3a8460740bf8142 0x28441b818d8ad2) (w 0x2d43fa80231062 0x3a7a011c0bf107e 0x2b1c45640a18c92 0x2fe2d58886816b)) (q (w 0x17520d3c1e90629 0x2eac10484ed1112 0x3db20dcc72f022a 0x71e3d08bd10f22) (w 0x11cc34185a108f1 0x9c6002818083bb 0x8a153c2d910ed 0x136479842d98e6a))) (q (q (w 0x2b72178c34d17ba 0x152c47743df8692 0x349c64c8812885b 0xdde19d837688db) (w 0x1c2237c6391f0d 0x1c62148423003e 0x108c00f80491c7d 0x156c4ec40498852)) (q (w 0xcce199817e8853 0x22b223cc523151d 0x126e29184999636 0x5b2251c6e30061) (w 0x224457416d81e6 0x130600286fa896b 0x45437085c511f5 0xe8c25a84c11126))))))) (q (q (q (w 0x158c6128800898b 0x224c10780390a96 0x16f41d184b50982 0x34d2262c33d098a) (w 0x4543708c5b025e 0x131457184c30a3e 0xda41b68bc089ab 0x1b845cb83d106e2)) (q (w 0x138608a8ae30f3e 0x4b40a7805b1a09 0x1352272c51f022a 0x2b8c27284e107e6) (w 0x4bc0a744d5898a 0x92401144e18222 0xf0c09d851489cf 0x1a6c34c82a50832))) (q (w 0x23ec45d88210e52 0xdbc28788030ad2 0x326c63a834906e2 0x44427080330ffa) (w 0x2a5912a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(4,8523427202929331085364),(5,69219305180665321144688788),(6,66527433515093),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(17,1376296),(18,18135842793222383572516869),(21,468412297619251205),(22,139649050722388),(24,14362280022),(28,125908443381812),(29,14228693133),(30,35737349365777),(31,73753035317191154599231637),(34,7248248883),(35,1324114368627269641),(36,31435023095305515913355282),(37,59379332644893),(38,123703179010133),(39,35736879603729),(40,32039153918680209994088487),(48,140200685658164),(49,109414159106183),(51,1639361395613409321),(56,123616502338688522714783762),(59,436884902143926289),(60,968361890748178567),(64,125904215523380),(68,140202094542912),(69,35738087759892),(70,32644391690834856225513489),(71,50582702825532),(73,16711843924),(77,8301958159064376705157),(80,544961945942671367),(82,17614238570640713485497660992020348960),(83,761165517469425716),(84,69825498669088),(85,1013430327178879126),(88,117571947095157762127659074),(90,9150548896857805537302),(91,8523210791),(92,38387305932921398081790018),(93,5756059760215013621788),(94,25388954971033592498561030),(95,74961702855361106359713912),(99,126456790761660),(101,9002997515050206601364),(102,3099179117818564100100),(103,105565801275548),(104,1148544911861424294),(106,972895726811005060),(107,15504023604),(108,69823915677937673894011027),(109,8781695140107338227888),(110,9003002018649834406045),(111,1099005318041018564),(112,954868684588482621),(113,123709353918621),(117,67076719624269),(120,76775201828336746610729001),(125,544751652071309446774061629493),(128,10000425012),(130,86321663205428),(131,9003024536647970824339),(132,117107988783156),(134,10537312308),(136,10000310324),(138,14295408692),(139,86321663090740),(141,8523620411),(142,117107988668468),(143,7822122130718134927413),(155,982956431121395484359301439494),(170,136904298946775),(172,1148545463832297670),(174,1116998818513723445),(178,4949462607229728929345420517408916),(179,15053115179580162408514),(181,53329870954516),(182,3394583752918641844253),(183,9372062948129247764509),(186,8523710524),(188,66498890031601887407554612),(190,4021858611570007154696),(192,572015433302581314),(194,292758717542432797),(196,69823149383703),(197,10884056434532395089986),(198,66527232172061),(201,127004935634996),(202,32039855025575894637199399),(211,846769648611401780),(213,743151120033816644),(214,140200685994141),(220,8302025743848871297076),(226,38386789261939053112442908),(227,144297005566901784471458764106455837065232),(228,12953575596),(229,564568365877355874538238672924),(232,2150192940648667375355135791743041),(237,454916894383153205),(238,572013783364001862),(239,10773348923201055662084),(240,725149365505286229),(241,95119098552372),(244,92919806599220),(245,125905424130100),(247,1116998818513723444),(248,125905692565556),(249,7969714102104635875461),(250,125905155432500),(251,774711505958502453),(253,1099002018432000148),(254,1026915284114505781),(256,123155436830816),(259,55531041890309),(260,990910679572848773),(263,1008923427472744500),(266,1121518367771648213),(272,140200685994144),(273,8117540287063730528404),(283,468429892758446116),(284,14647097636781151133702),(293,68010268680586249578455185),(294,7121298999746992775313),(296,954851642225360912),(297,140203706032294),(298,123705862881296),(299,1436706559140151340),(302,2040039),(303,105565801275445),(304,972894630453682326),(305,139650929770524),(306,12483674284),(308,35737685041184),(309,572015433302425665),(311,572014334059495469),(312,69826102698069),(314,35738288988177),(316,1013428677172764817),(317,53332018831392),(323,69520577224711166858862737),(328,57180846399558),(331,9408852906269715570881),(334,292766964349378577),(335,129757942767783),(337,62871743399174749788635270),(338,4543794606302530552284915987906612),(339,31435797935126603150729252),(340,13825794191),(342,140204511707308),(344,16040190086),(350,468430992873914404),(358,2576128492272046993798201285656620),(359,117112150016204),(360,12483698833),(364,125906698272808),(371,69825498456117),(375,9371909864779613478976),(376,382843905840209973),(377,1466420),(378,12550823988),(379,12013690932),(382,7748474768760792842387),(383,4462617919213631675222523984871477),(384,110016271425549869557055508),(393,1013428677710028960),(394,103365100077108),(395,1098981675118133300),(396,1098981675118002228),(397,1098976176620339252),(398,9002853371271070253108),(399,95118292983860),(400,77078244840900456597733398),(401,83021383000134),(402,999917328065257639),(409,554661217937153868244043595916),(410,7121168344774156394517),(411,1035913684323213340),(414,117660696969302),(416,138001394286764),(418,125907034955828),(424,67626139557933),(428,9150620954451239428178),(431,238715522013962260),(435,88859885128365020432351272),(436,106115557187636),(437,106115557081245),(438,121508518396059),(439,106115557072948),(440,106115556941876),(442,103915459944500),(443,864796144500572213),(444,105565801119797),(446,851282595698409525),(447,3837377681477190721577),(450,2576168108166656024956687278940204),(452,571992890830880815),(457,13429779179795036676140),(461,7895909078422180773973),(467,292768064666468369),(473,17282053276050488806731322601660006404),(476,69521647351997886754103337),(483,80273342496835),(484,32039855016569794759639046),(485,218259367059460),(486,105016044560416),(487,1121517267924459668),(488,108311694327940),(489,109411205955716),(490,116008275722372),(491,124804368744580),(495,124805576106036),(497,123709958054098),(499,6778691661),(500,36573843421020161032355848),(501,11953940565911115702276),(502,8449622214436684669076),(503,65894427121817113412665477),(504,140203236565185),(506,6376087612),(507,125358017388676),(508,125358554259588),(513,8117504253867792375948),(516,16711688244),(517,262474421489161483201370275844),(518,12027736550504854511622),(519,1116971880478941278),(520,986374640124461203),(521,125906832769076),(522,59377990410260),(523,16712007905),(524,126457663250566),(525,3837314625581896466439),(526,8117504253867792375965),(532,59380138156052),(534,9408911456363808948400),(536,15053020595190753755202),(538,112709740839044),(540,423388948615282714),(541,113809252466820),(543,42207248647614553676782130088520089747),(544,120406322233476),(545,6510272541),(546,9150287691928849522753),(548,1148541614534811808),(549,1044961022799355956),(551,8187912261),(554,8275485593014081778220100504617026),(555,59379802447925),(556,1044961021390094500),(558,130857454641328),(561,1148548761762906278),(562,130307430523052),(563,240188176235980160128348815392),(565,106114818867366),(566,262472607583828641704283832352),(567,59380540940373),(569,8523489359),(570,8523472967),(571,4095636590562067726380),(572,68010268676078800585883676),(574,314468810091766577252920623133),(575,8523669551),(576,140200685862964),(578,9408852906269715587265),(579,7637744768020833730696),(581,4685968447862754123823),(585,1148541614803247264),(588,1117010363855863873),(589,9150598489781631385665),(591,172881555277462343628405728030493577166892),(593,16711860310),(602,117656200593472),(608,8523620437),(610,117660696887348),(614,117655797940277),(615,1044962122311327879),(618,117110941073460),(626,118211795279924),(627,1044931881580167208),(628,8043708269823675039805),(630,990910679573102740),(634,9261364524272049627284),(636,4058752127208572772435),(639,15503605895),(641,8560320627847918526517),(643,9408852907919050186945),(646,876630),(647,106115557081140),(649,9408852910117939150934),(651,468430990793383983),(654,1121517267924459716),(659,17614238560735380151424584671998345233),(665,3837386676580475330592),(666,17046528094),(667,14905446628856040955950),(669,6567612904024904024151),(672,38387896273771601955930159),(673,67707741676898214035865665),(678,140203236565190),(680,436899197472735261),(684,35738154827823),(688,53331481591837),(691,468396903785209861),(694,15101075508),(704,75263897394257518854242500),(705,8302034751048059060431),(706,9150598488138068787264),(717,314468810276252043934337310764),(724,1013430327111753888),(745,50583239294981),(746,950365084558983220),(748,66498890031626630177390724),(749,9408956492909435781240),(758,1040437073750261812),(760,15436906723),(764,65289853238753650522161189),(768,50581561843748),(770,16711983329),(772,123709353992325),(773,1062977070777794724),(776,1071984270166614182),(778,4685945929314257789010),(780,13429680096205456506924),(785,127008962633926),(786,69219305198682468769243342),(787,149741855825782718108185127149784916967428),(788,1098983872262209588),(792,1040450275608510599),(795,544994935452770372),(797,463926291520200745),(807,454900949786730537),(809,1824030971037630470),(815,106115624206481),(819,69521536635570073923379337),(820,1031430429486587956),(821,35738289086481),(822,6107603004),(823,9408969986661927780404),(831,130307430383788),(835,114905944981512),(836,1648378493358686254),(837,1648386740299874350),(843,1148552610657870031),(846,1144045712428294318),(848,64987511112390552746254368),(849,140203370487985),(850,1026937824304201780),(851,123160135106767),(852,486445391383175204),(877,16712114228),(879,16443547700),(880,16443416628),(882,604183656060523895077528543364),(883,4949492321115697447272464794386473),(892,69825498636335),(893,69825498619970),(894,959349742952816692),(897,1148524020469465248),(905,66497303408946816979468340),(908,3837377677627222302761),(911,4685932398172464201781),(919,14295531572),(920,486445941139333156),(921,17114325164),(923,1787965337157812228),(924,414377898519330836),(925,1751958533056086060),(926,1823994134176776196),(927,1842008532686258180),(929,53332622876701),(930,69825498636350),(931,9150287688078344232980),(932,1013427024684040328),(935,9408699758039968940084),(936,3318037),(937,11342503988),(938,9150598491985956544632),(939,140204511649982),(940,140202162528434),(942,3219749),(943,3252517),(944,1008892638194090080),(948,3252519),(949,106115557040180),(950,3350823),(951,1769972931565568044),(952,67076987822125),(953,1783483730447679532),(954,14352044320389790793794),(955,1819512527466643500),(956,1842030525603495980),(959,75323526398020),(960,954869236693213268),(961,14499618272979467206722),(962,14942340130748496445506),(963,16711950505),(964,123705863176220),(965,990909030104334388),(966,9408852893623519445044),(968,3252549),(969,3318085),(974,81922609545268),(975,120960709206068),(976,14610298737421724516418),(977,532373459644927459483718492212),(978,139653010940109),(981,88519209394236),(982,80273342496875),(983,1010191112280821755587106193452),(985,6174498869),(986,1026900988382969956),(987,954843394345042004),(988,864771401797632064),(989,1143994578694602878),(991,302090316577803481804960055340),(993,1148538315999994006),(996,963850593599782998),(997,65289927318511755197464628),(999,1035908187637710950),(1000,1008886589873487968),(1001,549493036447866899),(1003,544992186539229222),(1005,140202833797292),(1008,657604719426961424),(1014,727940178934488086356751859717),(1017,544996034964398118),(1019,69826236555293),(1021,125905423990836),(1022,103363288014900),(1029,8302030241949530955840),(1032,106115489988753),(1034,9003002018649833775156),(1035,752158319288557638),(1036,123709823844497),(1037,118761685516436),(1038,8301958157414907936913),(1039,495453140528382039),(1040,140200686117036),(1041,544994935452770340),(1043,4362461201),(1044,9371959417022582866041),(1047,53332488495121),(1054,972883632921313332),(1057,8301998720048258031644),(1058,68010121097625910757654649),(1059,105563250786368),(1061,12751806599),(1063,8486515701484524347494),(1064,2576128490760520793405639545397268),(1065,7121289985949594280033),(1066,56826376431345253139759244),(1070,69218973125751846554730556),(1077,77076990962261833972629639),(1083,3837377668281373466665),(1085,2150098844208105591415719610859524),(1086,7121235933955757949020),(1087,1026915284316102793),(1088,1013396237888585780),(1089,1008889338652557408),(1090,127008962699471),(1091,1117012568181407864),(1092,13221683332),(1094,1116972980930379896),(1095,117110941655092),(1096,136349576364152),(1109,8449599695888791928980),(1115,2398315442904628437009),(1119,140200686092457),(1120,140203236565158),(1124,972894630118162484),(1128,1008924524165496928),(1130,702640713217327132),(1132,56631157776466),(1133,12751913012),(1134,490925348289355796),(1135,8523595838),(1136,51682885672982),(1137,6383316631413488566420),(1138,468430992672694351),(1139,103915527053364),(1140,69825297276990),(1142,1581213),(1143,9408911456362936270940),(1144,4686022491057880162372),(1145,140203706269907),(1146,66498963579883003948712076),(1147,51682885394454),(1148,50583374045204),(1149,8523579452),(1150,495453140528439366),(1151,9187469457734642073652),(1152,38387305941911552959955004),(1154,16712007893),(1155,69822545502228),(1158,15101075613),(1159,103365099954228),(1160,69521647352061661985636439),(1161,1044962122512515238),(1162,81919253839900),(1164,7121163868115382812764),(1165,106115489931424),(1166,6936696433976968110220),(1167,1143996227424780340),(1168,262470492037476332793191841836),(1170,116558702321757),(1171,117110606028852),(1172,11946606655),(1173,46733270949908),(1174,136904768676038),(1175,1148545463630962895),(1176,140200686010518),(1178,12751913107),(1179,468429890140741637),(1180,105007722922016),(1181,1144048455838236724),(1182,134153036267572),(1183,85771571437601),(1184,105015844151461),(1185,14610298739071461736514),(1186,9408708776786176393350),(1187,954851638131720256),(1189,1044941227764777096),(1190,88521222914112),(1193,69825498669118),(1194,123709756710964),(1195,1148544363917959383),(1196,9408852906269178601632),(1197,118761685516423),(1198,134153036398644),(1199,468430990658830343),(1200,67076719288349),(1202,14832607354),(1204,69825498677327),(1205,972865490979455109),(1206,7822068051783042080809),(1207,59377990410276),(1209,274854729019115366590001463342),(1210,69823350833184),(1211,1148544913942167758),(1212,269902968825057839341090422788),(1213,2150190453584585897409895756611588),(1214,9002970490152766119957),(1215,8523595841),(1216,3984965149812209393700),(1217,136900204724276),(1218,572010484829143110),(1219,55531511914578),(1220,572013784035156053),(1221,140203236507841),(1223,118211795378312),(1224,95668518756404),(1225,572024227247915055),(1226,3837377660034230853670),(1227,8523620369),(1228,1842030526073380910),(1229,130307430383805),(1230,1013427027099844741),(1231,12953321629),(1232,69823350874141),(1233,1026926273861558336),(1234,7932757550916841758815),(1235,869299193498804257),(1236,140203303690433),(1237,130857454665901),(1238,16712007732),(1239,959364588843016244),(1240,140204578291884),(1241,35737685065760),(1242,1148548758406791228),(1243,130300315705397),(1244,454892702174330888),(1245,64383048409769162318782516),(1246,55531511914516),(1247,81920394960978),(1249,69825498677280),(1251,16845873244),(1252,65289853040595266313822249),(1253,140203236147375),(1254,1071984270032773325),(1255,125358554259621),(1256,7084401000295847854108),(1257,127006546477231),(1258,77077507502623843809411206),(1259,1008885487811174433),(1260,59379802611732),(1262,106114684551325),(1263,32040113279987428610244649),(1264,136904768684084),(1265,121508518387858),(1266,6174695484),(1267,50583239688252),(1268,382843355278901268),(1269,1071986468787331217),(1270,1098976177224319028),(1271,71333560125763489279221905),(1272,990895282651799685),(1273,9408852906269715611783),(1274,69825297104947),(1275,1013431426018943109),(1276,554003234286264358),(1277,83019436843078),(1278,1040450275608535175),(1279,71335183677961896652873934),(1280,572010484829167648),(1281,7969952762092855926825),(1282,62870636653085369849487502),(1283,454914143926263849),(1284,50581561843732),(1285,69825498357789),(1286,5534315989077550432276),(1287,7674624745370176069774),(1288,8523620414),(1289,140200685781139),(1290,1126034062429560979),(1291,91269532475486),(1292,55531914207237),(1293,140204511576257),(1294,382841706011574301),(1295,1121520012810698900),(1296,35737685082148),(1297,122602056810525),(1299,3837377677627557847081),(1300,14899929301),(1301,53332488675393),(1302,53199193175658590463164552),(1303,140204511338671),(1304,140200283308198),(1305,9371810778441053421718),(1306,864776894657568821),(1307,140200685781044),(1308,69825498677313),(1309,69825498619969),(1310,73751559406502079957729332),(1311,53332488675360),(1312,103364025548837),(1313,9002984003701568995476),(1314,454910295165706269),(1315,69827176357953),(1316,69824693108765),(1317,1035941177349095574),(1319,47834460299284),(1320,47834460495901),(1321,7121298993149788815517),(1322,972894628238917765),(1323,4058752127208035762198),(1324,2040037),(1326,17613609744132201508398340241426006020),(1329,9408879902025063759924),(1330,534853873711934201647246491793),(1331,139650863194285),(1332,66497856833787026402869393),(1333,16443228326),(1334,17614096554156082120668584334258864148),(1335,8523409190731657134287),(1336,32040297616812779986280454),(1337,53332421566486),(1339,118761685827731),(1340,468429892288282644),(1341,1117010915222388856),(1342,77075994671426125643939976),(1343,468430992672546863),(1344,73753035317174658703458356),(1345,12953551008),(1346,53332018872340),(1347,73752592523266991143714902),(1348,13356122247),(1349,314470321470415540720478142508),(1350,468430991665971238),(1351,68010268680582400213254172),(1354,1062976521022120100),(1355,118758464290951),(1356,9002983983357046595636),(1357,140199679328406),(1358,9150620980291507626071),(1360,1010191112391524742975302721602),(1361,7084252355671836065845),(1362,1013428677844263072),(1364,8302021240249377882269),(1365,1035932379846656168),(1366,1035932379846680744),(1367,69823804758733514997424190),(1368,12885778485),(1369,12818833502),(1371,801697365299544151),(1372,118757994446981),(1373,136904768790744),(1375,1121499673254854708),(1376,103910359081028),(1377,9150287688079283757138),(1378,127006345150639),(1379,56631157776406),(1380,140200686010534),(1381,1148541614467752086),(1382,604179119931864728865178542116),(1383,3837377684225969913908),(1385,1013428124396994696),(1386,8523538494),(1387,56630687973398),(1388,1013428127953821748),(1389,1013431426018943123),(1391,140204511650014),(1392,124805576818740),(1393,118211795779636),(1394,9408956496203473682484),(1396,468427692124217361),(1397,69825498456093),(1399,127005539614855),(1400,68917036327809877375901734),(1401,495453140528324646),(1402,1144019871287713966),(1403,963875883843239997),(1405,1031422181135917108),(1406,140204511314031),(1407,16040476847),(1408,11745280052),(1409,16711876660),(1410,9372044973316714430516),(1411,123708816728197),(1415,106113610784913),(1416,46733271146501),(1417,140199276494900),(1418,8301827554674377588872),(1419,14429765779),(1420,468430992874070054),(1421,8523538497),(1422,103915594154037),(1423,140203705876652),(1425,468422194566078471),(1426,1148555359772344495),(1427,46734747541533),(1428,1031417233333706804),(1429,140203706007731),(1430,68010194893611054184792209),(1432,8523726910),(1433,140202632265900),(1434,125355601207437),(1435,1013431976714281105),(1436,56631627538470),(1437,6510329885),(1438,12751790132),(1439,140203706032305),(1440,9002984002601855647813),(1441,69823350931488),(1442,292763116058705949),(1443,53332152950813),(1444,9408956494009484279928),(1445,57181383041069),(1446,16711868468),(1447,69825968316486),(1448,1013430876934693071),(1449,55530504822801),(1450,14942340133497879494722),(1451,1144039658134085701),(1452,35738289143825),(1453,1098971227744149556),(1454,1144039658134380649),(1455,53332153065504),(1457,1013431976714764495),(1458,1148541614803321039),(1460,7010438345135252815959),(1461,67103315980358810405085204),(1462,140202632290476),(1463,1148544363515281623),(1465,53332622925856),(1466,564567155770944674382266662964),(1467,140203236540585),(1468,127008694264015),(1469,4949452701289053749914950640992326),(1470,1031427680103465012),(1471,486445941139406884),(1472,67075779764269),(1473,2190762707686417882119096800493612),(1474,382843355748802580),(1475,8523427206229543993549),(1476,7010564445921127768100),(1477,990910679572619397),(1478,6510313489),(1479,954848889419759649),(1480,53332488708128),(1481,73752739813446621720215604),(1482,2150158270771006118244577152737324),(1485,8412724196295184293984),(1488,53332421550112),(1489,121502545199136),(1490,7121289977153165885492),(1491,631424382254966689310895898792),(1492,57181383303245),(1494,468430991934496847),(1495,968378385436033159),(1497,8523595835),(1499,14429864102),(1500,53332018855968),(1501,876604),(1502,15302434957),(1503,876636),(1504,118207835955252),(1505,6174498845),(1506,69827176046639),(1507,53332153114656),(1508,8560050449807722979380),(1509,743151115872550920),(1510,32038895664264827462058000),(1511,1144050652847726657),(1512,262472305868950137102397882384),(1513,1026879545892315177),(1514,7859258839086102732852),(1515,468430990793400358),(1516,1013430876934627488),(1517,6174416941),(1518,6174548027),(1519,5704917069),(1521,6510190624),(1522,8301998720050741059669),(1523,117109935079476),(1524,959351393092788276),(1525,1148545463832150192),(1526,262472305979648617592566333456),(1527,140200686092464),(1529,140203236507838),(1530,468430992873545735),(1531,972895727750635572),(1532,572024229395554336),(1533,972895731307323527),(1534,69823350923296),(1535,105015374389413),(1537,1783483730917580844),(1538,4362559520),(1539,109413353537668),(1540,76772102775332915108151304),(1541,468400752277233669),(1542,972865490174124084),(1543,544991086423744564),(1544,1148555359436914878),(1545,125355600846953),(1546,7010564445921127768072),(1547,14966317118),(1548,117109330845748),(1549,8117526774614707970100),(1550,262471398990104467996261335084),(1551,1071986467646316689),(1552,1144020420103487504),(1553,15369019444),(1555,4464607518428148318249),(1557,604182447060917304153515196564),(1558,126455112474729),(1559,269902968788186869195566759980),(1560,544991086759288884),(1561,4095636594410358423596),(1562,127557308907629),(1563,53332622876704),(1564,32947139744644019507281964),(1565,1148545463832297638),(1566,14905446628855839596585),(1568,11141300276),(1571,1148548762098712766),(1572,12953534641),(1573,21103644601263457654040081686669410348),(1575,109408386842632),(1576,140203236270257),(1577,869290396601188404),(1578,116004651442244),(1579,113261375807631),(1580,117110606282804),(1582,4464575992129231691817),(1584,69825968332808),(1585,116558367064148),(1586,761194658420269108),(1587,122408425186410819356295234),(1588,55531511930965),(1589,9408965495159814340742),(1590,53332622442525),(1591,1148555359906676908),(1592,9002812794887784079412),(1593,954842292349993041),(1594,137999716352052),(1595,16711950388),(1596,140200484135007),(1598,106115489857681),(1600,12819341489),(1601,136904768790743),(1602,8523726942),(1603,66498484090639526938181777),(1604,1103499020385951876),(1605,972865490509766791),(1606,1126034062429536308),(1607,35737148137504),(1608,1121513419298078772),(1609,57181383442509),(1610,16711983319),(1611,130307430326404),(1612,6510207008),(1614,1765480330611507246),(1615,8781713156154913759408),(1616,7674638256168252850309),(1617,13355884596),(1618,544991085953712157),(1619,963852242866847796),(1620,116004651442196),(1621,722988418740655753939327975428),(1622,631416522428763731119649030182),(1623,67077457584181),(1624,131407076188294),(1625,119859250946199),(1626,16712106199),(1627,8301998720050741059670),(1628,106114684666013),(1629,66498890031626630512935044),(1630,14832099388),(1631,16712106209),(1632,1148541614735728785),(1633,311992023466418580665611681858),(1635,1044961021390258340),(1636,118759202390151),(1637,122060287959250),(1638,8523620381),(1639,15906668685),(1640,38387195144353520189653036),(1641,954848889419759633),(1642,69521204589672052039008390),(1643,58337607564904026695008308),(1644,16711983320),(1647,1013431976446238880),(1648,118757994430599),(1649,1182081070102560498963226379280519164936388631),(1652,62870636653085369849487496),(1653,1751958533525987372),(1654,53332488675408),(1655,4685941398223551012902),(1656,468430992404308006),(1657,572023680042541143),(1658,12684615772),(1659,8191327264456939044916),(1662,53332153073729),(1663,1099008066954502308),(1664,83722024154955344087973954),(1665,720662262109577349),(1666,972895731307823254),(1667,91816133959767),(1668,855781792648306775),(1669,1013428673146036276),(1670,7248289851),(1672,9150598488138068492316),(1673,468429893161099300),(1674,56631627522084),(1675,90716622331989),(1677,73753072152125359902728340),(1679,972895731307823239),(1680,53332421566496),(1682,106113677393948),(1683,262472608247911428357827690528),(1684,468427692258238472),(1688,6510256195),(1691,495453140528414807),(1693,53332488675357),(1694,1148545463832068262),(1696,1013431976714305681),(1697,136904834859108),(1698,2398355985747239239697),(1700,614061785242566088755213836320),(1702,140202833731774),(1703,118761685328007),(1705,1044961020786090148),(1706,2040021),(1707,60480052568151),(1708,66498889919009148548333701),(1709,119859586490514),(1710,972895731106570390),(1712,67074571878445),(1713,140202833797265),(1715,1044962120096358536),(1716,9002984002601856114836),(1717,8523595823),(1718,292768063391268881),(1720,9150598491986426708088),(1721,10134519894),(1723,999917878962176135),(1724,140202833830081),(1725,53330676531248),(1727,454892702644117512),(1728,972895731106242695),(1729,69521204589670399416123540),(1731,77076142119242187397644375),(1732,69218973125751839574630450),(1733,1013428673951482004),(1735,1130525566757953671),(1737,9408852908468806017232),(1739,1035933475532513344),(1742,1013428677844263047),(1743,1008928926910300366),(1744,11141300371),(1746,1013431976446263489),(1747,16711876777),(1749,69826371133527),(1750,1121517267924459677),(1751,7563957791726800871560),(1752,70126146529278156947759125),(1753,140203236532443),(1754,1117020816129425449),(1755,436884902144081949),(1756,53332018757692),(1757,69521425955105635693084806),(1758,53330676531260),(1764,140200685912214),(1765,67076383744045),(1766,6510329873),(1768,74961665921338909939384468),(1770,123709958054086),(1773,454896551270432809),(1774,463926292661051433),(1776,106114818867350),(1777,53332622876737),(1778,53332153114689),(1779,83021651435585),(1780,56630687997974),(1781,67076719550524),(1783,66526292647977),(1784,17114579116),(1786,105007723020320),(1787,9372062948129247862844),(1788,35738288914461),(1790,16712007895),(1794,77078245444430635421286422),(1796,3837386691973906481161),(1799,140202833797318),(1800,35738289086493),(1801,4362584093),(1802,53332622712861),(1803,69825498677277),(1805,46733808115741),(1806,69825498619933),(1807,1013406682913554568),(1808,17614380569785721819540063253036343300),(1809,122407650382626227061620802),(1811,123709958062225),(1812,134704470204557),(1813,1103508367040241832),(1816,544758907139085345617897300116),(1817,54432000286740),(1818,3911124121526621863942),(1819,1144032512986611838),(1820,427877702889340951),(1821,1148538315932745878),(1822,67075914219597),(1825,831924723608170158329017245737),(1829,6509797393),(1832,9408852905719624155286),(1833,139652338819167),(1835,1013431975707672733),(1836,972894627567829125),(1837,454916894382956561),(1841,53332622811168),(1843,119311306784854),(1844,51133398310982),(1845,136903760986196),(1846,1116979029250982008),(1847,10847153946333620658216),(1848,1144037465621504206),(1850,262463237744553761983627837444),(1851,468430992672366599),(1853,1071984270166507670),(1857,136904567349461),(1858,1121520017039032477),(1859,707147614802550920),(1860,1008926177124515936),(1861,1148545463832322223),(1862,122060287959187),(1865,14429962418),(1867,69824827506767),(1868,29140413947945),(1870,144297005566904261862805316873531551170626),(1872,5704687645),(1873,46733271146525),(1875,71335183677954199131553924),(1882,292763115857453076),(1884,74961370530209113467568248),(1887,3959857188),(1888,117661570228361),(1893,999917878961815702),(1894,1360019),(1896,118757994422408),(1901,118761685516424),(1902,15235268758),(1903,8523710556),(1904,589329282504707858800415850583),(1906,9371981942711529709673),(1908,126459139006569),(1909,720662262109503621),(1911,69823350931504),(1912,572024229798355023),(1914,83020040822866),(1916,66498963746517840032841861),(1917,1144040757646008425),(1918,2150190453584401461496005454520324),(1919,56631157776469),(1920,17614137148688570892724093505833017390),(1921,9371981886636100870229),(1922,7248502869),(1925,1026943868463816800),(1926,572014334193705047),(1927,14429962406),(1929,35738154770449),(1930,6778740821),(1931,572010483352510493),(1933,126457663250599),(1934,122105418783588687511167017),(1935,69825901322327),(1939,125358352932996),(1941,7248240693),(1942,3837377684772436910085),(1944,32989308690452),(1945,8523143429417253658646),(1949,1031444175731146949),(1951,123160269340877),(1952,68916446482411162749247630),(1955,3099179116718851145732),(1956,8117540287059636322436),(1957,1008923424519667808),(1958,8264843976389180268597),(1959,127006546428054),(1961,14161526950),(1962,436900847075721233),(1964,32038895664264827327799312),(1966,631406847849362325410199158806),(1967,292768063793995808),(1968,571992889958408224),(1969,1008892084880941089),(1971,1144000075715584033),(1972,864776896872185889),(1974,97926828761958442332684358),(1975,855781795802718343),(1976,554003234286264407),(1980,118210252128422),(1982,954842291477225481),(1983,292763115588919313),(1985,869298093988085920),(1989,1013430876867502273),(1992,468430992672677956),(1996,972894631259168916),(1998,123314344747336098625716290),(1999,118207835963539),(2001,7896071221203576725568),(2004,126458267345030),(2005,5387097861545668386849),(2006,2150170653798176453410861072367660),(2007,50583239565331),(2008,869299194304921745),(2011,50583239622676),(2012,53332488618063),(2015,14831550515),(2018,59379735519302),(2025,414364154623983636),(2028,106114550431894),(2033,50581091942429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bec0e682371161 0x1a5439486cd18ea 0x22e408880230c92 0xdbc410850f0a4a) (w 0x13861b888030ad2 0x8fc63a82ab0e51 0x13840f48083058e 0x4441b7850f1042)) (q (w 0x34942b482368557 0x7d44588b9b0902 0xaac18a81a7039a 0xaae29288b90222) (w 0x303c652854b0395 0xc540d381f51162 0x200a0e5c1110746 0x72c1a483711492))) (q (q (w 0x149445c82ab1176 0x13542628895054a 0x6fc291881a8397 0x72e26281110396) (w 0x21c2a58cf51235 0x237c2c38e270bc2 0x292400d42a5837e 0x3b6a155c34906e2)) (q (w 0xaac1df8381054a 0x148c0df8bf70f6e 0xaae0df8480854b 0x2fdc15582a50f75) (w 0xc52152c1bf0a46 0x2e945e042ab86e2 0x72c15287d10202 0x22ea270c4c509aa)))) (q (q (q (w 0x200c2b488fb0902 0x2254270834906e2 0x135426281cb054a 0xed61da88da89c3) (w 0x1b7c282cca51161 0x34941da83190a17 0xbdc468889509c2 0x72c15287d10202)) (q (w 0x22e21dac4c509aa 0x72c15283b5169a 0x22c20e5c4d5098a 0x190c45980230012) (w 0x1412004c63d0c92 0x22545a688b9068a 0xa962628d2509aa 0xa941dac12d11b5))) (q (q (w 0x8a152c4c50396 0xf840d544e185c2 0x14160f580228357 0x29e2285c50b12b9) (w 0x434401850b039a 0x164458814901ce 0x4b40048c41068a 0xed444a8b4d1172)) (q (w 0x131426a81cb054a 0x15a447d88ba8013 0xdc41b788031042 0x22541da80090692) (w 0x260e584d5098a 0x240df852312b5 0x203a004c4c50396 0x2f320e5c7f11c96))))) (q (q (q (q (w 0x203c2878bc30516 0x231436f86690632 0xbdc2ad8c3117b6 0xe8c3dd88a111a6) (w 0xd160d88480854b 0xc6a155c10d0555 0xa921dac10105ee 0x314c0e682291422)) (q (w 0x51406a42a58c92 0x21c05782a50202 0xe041b787fd18b2 0x7241cb839903fe) (w 0xbcc0978c4111b6 0x3102152c0690046 0x1314152812d00b2 0x125c71a42a58012))) (q (q (w 0x142e48c87e289ab 0x4544928a231229 0x30ba29cc009021a 0x137425c89bd092e) (w 0x2764330844d04e6 0x3edc2c385c3000a 0x4bc51b427381ce 0x40408887bb089b)) (q (w 0x249413985388a7b 0x9ce004810d022a 0x4b40738ca316d5 0x1437d853c8a73) (w 0x14e600484c50a72 0x6ec2408e17123d 0x249448a8e4b0fc6 0x9cc29c810d022a)))) (q (q (q (w 0x1e0446d42738012 0x20f40b24539825e 0x1b843cf851f0986 0x17320b2c5bd0a72) (w 0x14f60cb81bb18e6 0x23bc0f88281174d 0x2db41b782db062a 0x171c2e68587092a)) (q (w 0x1b8c2ad8481032e 0x1bec0e5453f82ca 0x4bc0a481b10376 0xa9413981650a7e) (w 0x59600484c5000a 0x9ce4628e1d1009 0x45428f84e50f95 0x113622684c4854b))) (q (q (w 0x1edc3f0855b1719 0x23144c388a089cb 0x249429fc8fb13ca 0x252c15583490cae) (w 0x83c08881e9034e 0xd9454545478b7a 0x12e41ed861d1786 0x38cc40288c5117a)) (q (w 0x155660784dd09c6 0x19cc34282cd10f9 0x3b7c5e183650fe6 0x1ffc44b88990a7a) (w 0x2efc00285551142 0xd2418a80e7124a 0x194432b81ff0a7e 0x1134170894b047e)))))) (q (q (q (q (q (w 0x16f40b2820f124a 0x303c13942cd8012 0x7ac139c9250a72 0x13142de820f059a) (w 0xb360048165089a 0x9240f58d671dd1 0x59417082cd0c6a 0xb3660787b683d7)) (q (w 0x4a409687a30f6a 0xaac5be8149139e 0x7ac08683710362 0x16f4107844d0a8e) (w 0x4a626281650012 0x22845ae8b571811 0x2ca427241eb9386 0x83c0cb814103d6))) (q (q (w 0x20c03e80690b7a 0x83c13941eb810a 0x9ce0808b290b7a 0xd963dd86fb0f6d) (w 0x119433f846902fd 0xabc2e684950d56 0xeec0f1823d04ca 0x9cc1b882ab02b6)) (q (w 0xd940808bc11652 0x1f410782e1000a 0x59409481eb0106 0x242de844d098a) (w 0xdc466b82aa847b 0x214170823d127e 0x594226812903d6 0x214c45041298012)))) (q (q (q (w 0x24942ad83710362 0x59410782e10252 0x2622680090b7a 0xf141df82f51281) (w 0x59660687ee8253 0x143c0f5c12f1601 0xa940f7889e847b 0x2d3400484c5047a)) (q (w 0x6ec6454009898a 0x301c2ea851883df 0x4b4007801505e6 0x7860f088d6847b) (w 0x1ed43db86450019 0x1b04366831884e7 0x12040cb8a3e854b 0x2e6a155c9250012))) (q (q (w 0xaac44a800d117e 0x31643c683450012 0x2fba155c3190dbe 0x123c44342af9892) (w 0x2ccc3948f3f0a92 0xabc12d8395068e 0xa9400484f7157e 0xaaa157c2f30f1a)) (q (w 0x2252155c2af05e6 0x1b8449d42af8b26 0x13dc297813f05c3 0x1f421a2c0090556) (w 0x534093834786ca 0x141a288c919c2 0xd1618a80330556 0x24f2094c129157d))))) (q (q (q (q (w 0xd140a9852f0dc2 0xc5400484f70252 0x22e40f0889e8253 0x1f8c669894683c3) (w 0xd1c0d38c13001a 0x53c0f08cc9024e 0x316418c852f0dbe 0x13dc00283a305e6)) (q (w 0xaac09481bb0362 0x78c04341a78012 0xcc1798cc91bc2 0x69c0a3813b062a) (w 0x15b420481290376 0x4a624088a08067 0x24fc40181990fcd 0x152c47f89248333))) (q (q (w 0x16842398b7a834f 0x308c63488b083c3 0x236c59e81270fa2 0x200c44a81c90ad2) (w 0xcc1b783710012 0x203469d80088557 0x2494204803306e2 0xd1601983710556)) (q (w 0xca1a3c093113d 0x14f409443658ed6 0xdc4492834911f6 0xd940118def0066) (w 0x4a600482ab068a 0x28dc0908aff1c09 0x2794388802d0de2 0x1e3a155c2f311f6)))) (q (q (q (w 0x147b68b7b0162 0x30b400486e109a2 0x4a428789d3041e 0x28da058c2f30066) (w 0x22ea1a2c0611106 0x7245648f5317aa 0xbcc019812906de 0x22c4020881706cb)) (q (w 0x83c616872f0d4a 0x143c4e988b30802 0x2417980330252 0x8a40ff8364872b) (w 0x30bc212826d07b2 0x2c45e8817500ea 0x2d3c2a5855703c2 0x308c1a288bb11f6))) (q (q (w 0x22cc20083950be6 0xd2400288b51006 0x73401186e106e2 0x274c1078c2d0e5e) (w 0xbcc01981290a1e 0x4f40bc40b18012 0xb405d848100c2 0x152c2b188071e1a)) (q (w 0xe8c61680b10556 0x13441b883490012 0xdbc0e4872f041e 0xcc094850f13a6) (w 0x69c40640b185e6 0x3bd451b40bb8ac6 0x2435a86f311ae 0x2c405d83490e22))))))) (q (q (q (q (q (q (w 0xcc1b88129041e 0x143c4e984091196 0x22e405882f30066 0xce2b680b10812) (w 0x2c601980610f39 0xe8c058847d1141 0x225444d8915000a 0x242b68033022a)) (q (w 0x2ee49288f88163 0x2ec094ca4f1005 0xcc08a810d01ce 0x26004856d0162) (w 0x8a019cf0311ad 0xbcc27f407d80fa 0x2ee32d80228163 0x20120bcc6a3082d))) (q (q (w 0x2c9c52c8c6911da 0x69e25b80090ab6 0x83e25b8b270011 0x200a114c7870045) (w 0x5e4110426d91da 0x69c1078d2504da 0x169455b880482f3 0x203c65f86c70dae)) (q (w 0x5e4476825d100e 0x262440741a784da 0x5e4476825d100e 0x38aa0bcc20f034e) (w 0x3e2a0d3ccb51b4e 0x9740d3420f8af2 0x5e401881a78a4a 0x5e66aa80930dc6)))) (q (q (q (w 0x1c520fdc10f03f5 0x21aa136c3630ac6 0x1ab2155c0d5025a 0xedc34e83458cf6) (w 0x54419781c9072e 0x39c425984eb07ee 0x36046828d5d0f4a 0x6fc0f782ab1aee)) (q (w 0x263c06a812d02a2 0x1b1c6038d0483df 0x354096863103de 0x914011412d931e) (w 0x1ca43668e9283df 0xef2122c3990d1a 0x10cc24186ad1336 0x1a341cc8bf318a2))) (q (q (w 0x1bfc5f985b907e2 0x91434683990e52 0xd960ea89808557 0xa221b8c12f1625) (w 0x148c242439585b6 0xefe23d8c32876f 0x239a066c0270199 0x102617983290416)) (q (w 0x215220bc3f310b9 0x96c1ba8095123a 0x20040978ad286eb 0x66c3ff8803014e) (w 0x9245f389910c6a 0xbcc12c82d503c6 0x3442053c085032e 0x31940f488031306))))) (q (q (q (q (w 0xb8c1548e1e8493 0x113604287d10876 0x11340888c190491 0x2c4c19481270336) (w 0xbcc053873306e2 0x662053c7530346 0x4bc19384091a22 0x243c0a4898314fa)) (q (w 0x4440f48c190106 0x14ba124c19705e6 0x1d3c36d86e11a22 0x102646d8629029a) (w 0x1d3c20485230331 0x49c46d8101029a 0x65c1d182491f56 0x29e053819b0ea6))) (q (q (w 0x318a0b2c1651119 0x4ac00d888901c6 0x1bf43f14199824e 0x24540a98199181a) (w 0x1f9460687c88493 0x2c0c0b28249009a 0x926093812b025e 0x19fc194829f1555)) (q (w 0xdd432e809b0e66 0xbcc3f280390f92 0x344409c81270256 0x67c124852d0a52) (w 0x4bc0cd8197014e 0x225c3998d088137 0x1340cc8c23063e 0x14a468882f3109e)))) (q (q (q (w 0x232a204c12f0a5a 0x102444f844d9bd2 0x924294852d0136 0x4840cb819b033e) (w 0xca45168aaa8137 0xdd403f8733155a 0x1f9c3e8810d0122 0x4ac093809b1006)) (q (w 0x29c0cd819f05e6 0x344204dc1970346 0x4544018e0f0a5a 0x19454b8149021a) (w 0x2c04620821d00b2 0x68c053819b0136 0x96c156409b832e 0x2cd40bb82a51966))) (q (q (w 0x4344e5899111ce 0x100a053c0d705e6 0x29a04ec09d0956 0x26c0cb868d1b66) (w 0x301c5e48b5a814f 0x2ddc06886510d86 0x26c053821305e6 0x14a412440a7824e)) (q (w 0x65c0cd819f1a22 0x4bc053809b04ba 0x30441ce89e2814f 0x1a9c59a8d9f02ee) (w 0x26bc4c882a516ea 0x4344e58a6311ce 0x35c0cb82f3024e 0x346053812f0136)))))) (q (q (q (q (q (w 0x49c6b982731119 0xdd60d18f628493 0x275a053c0d1014e 0x116c50280d18346) (w 0x1a9c2a282a90afa 0x2644389894111c6 0xbcc1ba810d135e 0x31045808193032e)) (q (w 0x29c589825b11b6 0x1a5c56d43758136 0x18a4471857102c2 0x64c08689910e26) (w 0x64e589825b1602 0x100e291819b1a21 0x974314814d0dc2 0x26c05383750326))) (q (q (w 0x6a204c3a3032e 0x116e08881010336 0x13fc1ba81930812 0xe8c179809b014e) (w 0x14b420140a7832e 0x1fc3ea41938a52 0x49c0cd819f0036 0x65c0a68ce102a6)) (q (w 0x4ac54b832c86eb 0xbcc0c9837508b6 0x1343f14193832e 0x21fa1bac7e50fde) (w 0x1b7c4c88a670466 0x2c1458088db065a 0xdd2201c10d05e6 0xe8c2014409833e)))) (q (q (q (w 0x221a22dc193014e 0x10ec220804d18ee 0x308c0408199086a 0x592040c1270256) (w 0x6620b2c197033e 0x1022232cd73009a 0x594232807f0dfa 0x4ac093813f18ee)) (q (w 0x64c0b1845b025e 0x12c421e82a280ff 0xdd42a5809111ea 0x2294449819f181e) (w 0x29c23288291636 0x204093812b025e 0x14b429481630292 0x4340cb807f02a6))) (q (q (w 0x126c46b40818326 0x1fc0a9852d0102 0x29c0cb8193021a 0x22ec58d88a280ff) (w 0x1fc09780a70346 0x43420181488103 0x2040cd81a31006 0x29c0cb83a300fe)) (q (w 0x19cc227863680ff 0x29e1fe81e08103 0x4fe3e4851f01a9 0x2a65fc80a91895) (w 0x11ba0b2c7fb0045 0x148c06a419392f2 0x100e2d885128547 0x7ca19ac3350011))))) (q (q (q (q (w 0x6bc68141f3835e 0x116e00485d48813 0x2e1a08cc11907dd 0x1b8440a43ef8866) (w 0xa5e291829688d3 0x11aa0dac1b5161d 0x198461c446b85e6 0x12060048cf688e7)) (q (w 0x31c2241c6df1501 0xf443d1448586ae 0x131633189728937 0x122a272c661185d) (w 0x3bc012448b8526 0x6e600481b8804b 0x2fb227fc0111df1 0x1bcc4c945138ab6))) (q (q (w 0x14fe0d78a648a73 0xfa221fc2fb087d 0x101c0ee43e98c86 0x10be217859a83bb) (w 0x1b044f683410549 0xb4c01142a58d9a 0xb5616a802285a7 0x8a16bc2d70045)) (q (w 0x78c01141e583ca 0xb1e163802283c7 0x8a16fc2df0045 0x195c01143418cb2) (w 0x151e32680228a8b 0x8a2a4c6510045 0x8c401142e385c6 0xb2e16580228463)))) (q (q (q (w 0x8a164c2c90045 0x20c0114085810a 0x1ee03d80228107 0x8a0f4c1e90045) (w 0x82c011423b8476 0x83610680228417 0x8a109c2130045 0x7b401141e783ce)) (q (w 0x8ce119802283db 0x8a11ac2350045 0x90401142118422 0x8fe11f80228483) (w 0x8a123c2470045 0x87c10e40238486 0x7e610f81f8843b 0x21a0fbc21f03ed))) (q (q (w 0x1ccc1774087843e 0x39444bf87ba843f 0xf541e98de30fa2 0x1a8c0d6801a8487) (w 0x148c74485bb0e86 0x161c21d8441086a 0x14642c382430f72 0x13dc1ea83d31ae6)) (q (w 0x5d2177c7b701aa 0x2e420bec36102fa 0x192c7d445558a9e 0x141430642ef85de) (w 0x7442e3455d8dbe 0x15343e785cd093a 0xf1c3d68a390f76 0x74624d81a307a6)))))))) (q (q (q (q (q (q (q (w 0x159466880d70f9d 0xd341ad8ad90f6e 0xe2c76f817509d2 0x7443e887db0f76) (w 0x110421a83c70746 0x181c338844b0876 0xbbc1eb83d10dbe 0x74400487b883a3)) (q (w 0x7de14081f683a3 0x3a240c087590f75 0x1b743db80d50a46 0x10d41e387ad0d8e) (w 0x181a24dc43b0882 0x1f420fbc60d03ee 0x1ee406a85030a46 0x7dc36e87b70936))) (q (q (w 0xf5c1e882ef03a2 0x126e109862e83a3 0xf4c1eb84e98f9e 0x243400d456d85de) (w 0x1eb40c08ea10fa2 0x3ea43db457d878e 0x184c1c587b90afa 0xf5c1e882ef0aba)) (q (w 0x37522b6c1d10ada 0x237c3e8858707a6 0x91a2b6c56d1422 0x6b43dc457d89c2) (w 0x1edc75082430036 0x8c42c3851f0a12 0x1ccc097832f0a32 0x147c3db81810f76)))) (q (q (q (w 0xf4c1e387ad01aa 0x18340f3855d07aa 0x90e17783d707a2 0x4bc49885030f71) (w 0x1b743db81810f76 0xf1c3d682430d8e 0xf5c1e882ef0aba 0x126e1eb849a8487)) (q (w 0x1eec3ed81e71aa5 0x126c3e7863d0ada 0x126e17783d307a2 0x126c0e8c64903a1) (w 0x320c446449b8fa2 0x7460e882ef85de 0x74417782430935 0x90e342854083a3))) (q (q (w 0xcaa177c2110f71 0xba42a584ed027a 0xeac1c08a210c02 0x1ed224dc357032e) (w 0x1f242738b390a8a 0x2a82284c51f028e 0x1f5c33987790dea 0x1ed45ee87110e2a)) (q (w 0x13b442e87c90a96 0x126c0e6850901aa 0xeac13482b3051e 0x7fc00281971366) (w 0x1f3c1ab83d10f5a 0x183224dc2110426 0x294a284c5450dba 0x16ea2a0c1b10392))))) (q (q (q (q (w 0x35cc1b885191102 0x223431e800d0f92 0x4344d78abf0f6e 0xf540fe82f311ce) (w 0x82c21d844107a6 0x15b610987cf0466 0x17ac0e6863d1a25 0x2ce43e4457f8f6e)) (q (w 0x15fc446892d0b17 0x8d40ff83d30f6a 0x5fa2bfc2130f9e 0x2234300854b0936) (w 0xd5c2bf8905021e 0x15b413e81e304fe 0x1f4224dc235039a 0x158c07384ed0a52))) (q (q (w 0x6c30083110a96 0x7341e8849b06ae 0x2044259449b83c6 0x12ce21d84350a52) (w 0x1ac425980d50b15 0xa0413e849b0f72 0x8c411a81ff0f6a 0x7f4571858a8503)) (q (w 0x7fc3da83d10502 0xa0410987ce8503 0x1a0458f449b83ce 0xd8c0ba8621005a) (w 0x25bc3dc85410036 0x27fc2ae84010ce2 0x3ea4140863d0f92 0x126c109820b0f9e)))) (q (q (q (w 0x10ec22081cd07ae 0x8d411881ff09a2 0x2414446423187a2 0x31a118c2350462) (w 0x1c1c3e940c78732 0x2ce477e897b0612 0x3afc33a8fa90f92 0xf1c0ea8a191046)) (q (w 0x8d62f586130f5a 0xd241ab80c70f71 0x126e59583288503 0x118a259c3811b79) (w 0x94c3dc84b30b72 0x2ce434081ff0502 0x11047d487c91aae 0x12ce3e886130876))) (q (q (w 0x1f222a0c5631e8d 0x15b657187b91456 0xf4425989bb0012 0xcba259c7d107aa) (w 0x19c4399870f0646 0x14244ff823103ce 0xc8e1eb83d10a8a 0x15fe300897d0621)) (q (w 0x19c434f867b1369 0x7dc2bf81cd0c1e 0x1b743e484010646 0x12cc14087b51f52) (w 0x184c2de83d707a2 0xa0621d844107aa 0x13cc36e82350f69 0x8d608783d507a2)))))) (q (q (q (q (q (w 0xb9411780750fc1 0x254c1c083bb0566 0x2040ea82431242 0x3bc43d683c70bd6) (w 0x1f22121c6f30c7e 0x90c3da81d11e1a 0xd5c1a787b90362 0x152c3888dcb0692)) (q (w 0x18fc505801b046a 0x8d614087bb0de6 0xf141e1833b06f9 0x5da121c0e3037e) (w 0x1c541a483bb1ab6 0x43c0d884f30a96 0x90c3e8826d0036 0x13841238085013e))) (q (q (w 0xf54220896f0f72 0x8c40f386710cf2 0x15142848607039a 0x27e1eb83d10dba) (w 0xf5c25981590f9d 0x26943e4415987a6 0x18ac3408dab0e36 0x5de37983d307ae)) (q (w 0x1eec6798fa90f91 0x1ed42de87cf0966 0x5dc3dd4231813e 0x1ed4118854902b2) (w 0x1f820acc5bd013e 0x138417187b9053a 0x38c00d83630566 0x5de1e881590fa2)))) (q (q (q (w 0xf745d4856b0119 0x1dec5aa82c30ce6 0x1ddc3b9873b0796 0xe1c1c183b104d2) (w 0x3543e48e130336 0x190c3d683c7126e 0x6c1b1809f0f6a 0x5643e8852901c6)) (q (w 0x2b543dd408d87a2 0x1f2204fc3810732 0x6fc1e1809f01aa 0x14a40bb808d0f72) (w 0x1f42046c1590fa2 0x14a4014841b0a82 0x281c18886bd05da 0x7546ed89c910ee))) (q (q (w 0x25f420a409f89a2 0x734307867108ae 0x27c3da86dd0afe 0xf443dc835707aa) (w 0x4fc046864907ae 0x192c11a87ce82b3 0xf5c1e886dd03ee 0x74c7104177811a)) (q (w 0x39c188830b06be 0x14a400d84f106c6 0x10040bb87d101c6 0x7dc32587cf07aa) (w 0xf443d683c70dba 0x4fc046864907ae 0x23432489c882ef 0xd8c29481770f6a))))) (q (q (q (q (w 0x7de1e880e30036 0x2340fb82350fa1 0x1eec62887028463 0x19cc4b484c4846b) (w 0x1cc474b424396fe 0x10bc1218c330e16 0x1f3c11a86f91b56 0xd8400d81b10462)) (q (w 0x27c75f834906c6 0x1eb41e381f70fa2 0x7540ac813f0c92 0x23604681770f6a) (w 0x15b204fc2f318b1 0x14a43c587d10a96 0x1b8400483d509e2 0x2361e8808d022a))) (q (q (w 0xb3209fc5450ab9 0xf5c09f87b5011a 0xa8c422415987a2 0x5642ad81778fa2) (w 0x110421a808d0f6e 0xa8c3e441598876 0x56404685f304e6 0x3dc680804883ef)) (q (w 0x36e40eb80d306ba 0x8dc78a89bd130e 0x34e1f3855b07c2 0xf1c32281f70fa2) (w 0x56404687b70f5a 0x1eea07bc0090f72 0x1f3c338854d1dbe 0x156c31a863f0c0e)))) (q (q (q (w 0x21143e487d1001a 0x3dc3da86df03a2 0x10d4220843b02b2 0x1edc1eb83d107a6) (w 0x7443e440f7811a 0x2343db8649001a 0xf8415341598f6a 0x3dc0ea86450f6e)) (q (w 0x26f20acc08d02b2 0x156c11b8db9060e 0x1ed432181f787c2 0x18f427441d183a2) (w 0x7443e4800d0c6a 0x3dc04687b707ae 0x10ec0bb815907a6 0x23604684350882))) (q (q (w 0x1ed436d863903ed 0x16043db8a590dd2 0xf4405d82290fa2 0x110421a83d50f9e) (w 0x3de046888d04ba 0x156c6348a590f69 0x14ac3e487d10f6e 0x23444685250a5a)) (q (w 0x23444686ef02b3 0x2345a6888c82ef 0x31dc2ad87d08463 0x1edc11887c918d2) (w 0x1ed41ea83d11922 0x23444681770caa 0x39c50f87d08463 0x6c26f855b0242))))))) (q (q (q (q (q (q (w 0x291425b8c691bd2 0x1f3c6aa87b707c2 0x1ed407b823104ba 0x23444681770caa) (w 0x6c06a84cc8037 0x6e04681590462 0x23610985491875 0xf5c34683d30c55)) (q (w 0x1c2c2fe40d58f76 0x3de18683110d76 0x8bc1158b4b1eb1 0x3562a480d482b3) (w 0x5de1598d7f09c1 0x119a118c6dd0c1d 0x8d62e6847107ea 0x2c52121c3e1159d))) (q (q (w 0x9ce17181b7836e 0xa060418b170035 0x64a14ec3490511 0x84400d419387fe) (w 0x9740bc88668547 0x134c26b8738854f 0x139a161c1d518ba 0xb2c13242cd85ae)) (q (w 0xa84197430d85ae 0x76c45c42a18416 0x148c733889f0647 0x156c22b433b8062) (w 0xf16109824686fb 0x1f411d8da10035 0x84424d423b8106 0x2fe2d780be878f)))) (q (q (q (w 0x2d421e8c2131591 0x2d543bb43d38a42 0x32402a80c487ab 0xf5e0ba88ae80ab) (w 0x26721eec1030299 0x4ac00d43f58106 0x10d67688151085f 0x6a1eec12707b9)) (q (w 0x119221dc4351096 0x43c1308153006a 0xd629481bf01c6 0x54e2008a8d15ad) (w 0xcb41c086d1155d 0x9867998121065e 0x1f400d44418426 0x1cc3f64467886a))) (q (q (w 0x63b483cb0002 0x77e185802703bd 0x1dbc1a782eb1d7e 0x3fc00d44718eba) (w 0x206c55c895b0967 0x134e09781b1099b 0x2ae40a78113128d 0x1c7a26bc12f0106)) (q (w 0x1f409644df8716 0x844099832e89d3 0x34146ae8a4a89e3 0x199c3db44f38986) (w 0x4bc26b895b086a 0x542284c895128e 0x353c2594541810a 0x12ce0978151029a))))) (q (q (q (q (w 0x6a2aec2ab10c5 0x27222b6c12b024e 0x15742bfc64506ae 0x56e0ad82fc8abb) (w 0x332a17ec12f0f85 0x130c17e8e890b6e 0x360a17ec8951146 0x1b842bf855d129a)) (q (w 0x10dc219811911a2 0x130c6b486dd1162 0xc34355455d821e 0x18c406a854902b6) (w 0x2eda06ac7170d1a 0x34142ae80d51e36 0x13b44688c971e4e 0x15ec7cc81190dba))) (q (q (w 0xbf421984371ad2 0x2254451810f0986 0x1b3457e87f281ab 0xe646e4893103fe) (w 0x24c409a8c2a8233 0x1b0436586cd0dfe 0x10de09784f285fb 0x1b4c2638cc90035)) (q (w 0x157610e832889e7 0x27c6648a3d019e 0x1b8408a800905e6 0x16060938c06819f) (w 0x70a2c5c1e90e5d 0x16560a7814d010a 0x30a2cbc0831cb1 0x70c16a8099095e)))) (q (q (q (w 0x17c0a887330133 0x16547a5807d09e2 0x16d42db8d051d12 0xb561d18a29025e) (w 0x165609582111b91 0x134443184d70259 0xfcc52144d78986 0x13bc4b283188b37)) (q (w 0x353c09645a18dc2 0x13b2096c4c3001e 0x130c27445c59912 0xbe418644e9801e) (w 0x17565db82470b93 0x3c6a2ebca550869 0xd0455d45e58912 0x4440f483148683))) (q (q (w 0x1cbc2798d1a8beb 0x13ce4f086db022a 0xa022fbc4c319a9 0x7fc58c45fb8426) (w 0x1f4409382fb065a 0x22cc31c807d0106 0x26fc0a7460784ba 0x22cc6f484b70242)) (q (w 0xd04458860704ba 0x183e05d89048683 0x22ca1a0c341112a 0x225425b825d1dea) (w 0x24d230bc3410a56 0x2ffc12346218702 0x992315c32f065a 0x1ccc17c832f0416)))))) (q (q (q (q (q (w 0x2ec166462f9536 0x296445886071a2e 0x218c58d88bb0c5e 0x225412e88b302f2) (w 0xb3630b83410a56 0xb346aa8ddd1129 0x18a2166c25d1166 0x15a40908803021a)) (q (w 0x355444a8c691bd2 0x1b6c12e88b302f2 0x296445842cd859a 0x169473742cd859a) (w 0x3c7c5a784310eda 0x22d443c84010683 0x16941e5460783ba 0x10045a78f1f0f42))) (q (q (w 0x185e45a887903ba 0x8bc1018e431241 0x1cc75f822b084e 0x22d43ba87a703a6) (w 0x3c7c5a7861710f2 0x2430381dd0802 0x22e431e8b1b10c6 0x7b400d4607859a)) (q (w 0x22cc2d284408c2f 0x3b3400d46378c0e 0x218a31cc07d0106 0x22ca321c0091636) (w 0x3a6423b426184c2 0x321432188f70a02 0x18dc2d28bb31ad6 0x194c3e844778c0e)))) (q (q (q (w 0xcac13382fb0eee 0x48409281231e9e 0xe04130821b08ee 0x2b546b58bb310c6) (w 0x22d443c85a5148e 0x48e30388b30de6 0x225436f8f0b0019 0x22e4179809f0632)) (q (w 0x2140a44261859a 0x43409488948633 0xf12094c0e7022a 0x1f9c4598549010a) (w 0xa4c14682b90fe6 0x59445883ad0566 0x9841a482cd1172 0x3d7c1c3807f0252))) (q (q (w 0x91a130c07f070e 0x18ba1d6c2130a92 0x79c0f682111106 0x22c42a284e7048e) (w 0x2141d688b30fe6 0xa4c14682b90fce 0xae61ab85590566 0x15621e2c6451329)) (q (w 0x9841ab82b9056a 0x22ec16688b910c6 0xaac45d42618246 0x156613084778246) (w 0x874366812b1261 0x2bcc34082530e52 0x22cc101863f0732 0x22ec16688b90ab2))))) (q (q (q (q (w 0x1566130828b0246 0x1b3417e813d1261 0x13843948cb90786 0x295a303c28b0d02) (w 0x7fc6e481210802 0x3444a860715e6 0x48c45d82cd1172 0x22e431e855904c2)) (q (w 0x22ec1cc88b3059a 0x98415582610246 0x3cc2130c1231176 0x2bf45794559869e) (w 0x24c46e486cd03fe 0x48c45d83990c0f 0x22e423b88b30c7e 0x190e0908637859a))) (q (q (w 0xf0c0d6813d05f9 0x2bcc3408b3f0e52 0xe6431f800d112a 0x22cc31b81231176) (w 0x4f616688b908ee 0x295c2c3868108c5 0x7fc17ec4010a02 0x18fc3218399027a)) (q (w 0x48c45d82cd1172 0x2b1a09ec4771166 0xbf2231c4630b0e 0x22ec1cc8dc90242) (w 0x7fc23b88b30246 0x22cc16688b90c7a 0x2f5c18442fd88ee 0x100417e84e7039a)))) (q (q (q (w 0xd8c23b88b30c7a 0x22ec09e81ad1006 0xb3445c80090246 0xbf42a28af08c6f) (w 0x4f423b88b30c7a 0x284a17ec2cd1172 0x20c00d8477824e 0x22ec17e863700fa)) (q (w 0x4f4270813d0246 0x11c423d8c9c827b 0x22d45798b3911b2 0x22ca17ec2610246) (w 0x1b4417982fd011a 0x22c2046c1231176 0x3d2c59c82fd02ca 0xcb410982111166))) (q (q (w 0x22e40068895011a 0x22ec3178267059a 0x84c73d408d8246 0x33217ec5490d1a) (w 0x384c184830b024a 0xcb41ab838105d2 0x218c0068c41065e 0x48416688b9027a)) (q (w 0x7fc546808c8c6f 0xbf445984010c6e 0x23609188bb0242 0x7fc10981531165) (w 0x1dbc1488bdc82a7 0x1ccc3e282670f06 0x12f423d84630d16 0x295c56b8ac70d02))))))))) (q (q (q (q (q (q (q (q (w 0x20c2c044638802 0xeb417e8d3d0c22 0x118c45985490d1a 0x22d443c808d02a6) (w 0x22ec09e886304c2 0x18f4459408d8246 0x18e412341538426 0x22e4046863502a6)) (q (w 0x2304458408d859a 0x162c611891082a7 0x49c00d80d11366 0x22e431782130422) (w 0x218c09188bb059a 0x22ea123c2b3027a 0xb8c12381231462 0x23604682d7061a))) (q (q (w 0x2b5c46c81911c71 0x19ec4d88c6a8323 0x86410d8a950a9a 0x13dc0c888b31182) (w 0x48c45d813d10c6 0xbf60c888b2848f 0x4f44318357048d 0xf9433a8e74848f)) (q (w 0xd9420d8ebf05da 0x19140ea8ddb10ee 0xd5c13088b510f2 0xb3445c813d10c6) (w 0xaec3998b888b03 0xba4229847304ce 0xd5c51086011d7e 0xbf654a82fc8c6f)))) (q (q (q (w 0x22ec3388637039a 0x218c1ab82610246 0x2344588649027a 0xbf231bc2cd1172) (w 0x73412387330cf6 0x1604458863712de 0xd5c04681231176 0x91e44a813d10c6)) (q (w 0x192447284071ed9 0x2a543c287931166 0x22c433884530f82 0x32bc3888393039a) (w 0x12f45108e991bb6 0x91c35e86b50d72 0x23445a8879112a 0x22e409e886306ae))) (q (q (w 0xc143df4247859a 0x26c463742fd839e 0x11cc10c8267060b 0x22cc38282fd1d7e) (w 0x34340e783d485fb 0x13ec2c382fd12de 0x15344f383fb0aca 0x22cc6d8868d1182)) (q (w 0x18d4322863f1162 0xd5c123800d096e 0x48c45d88b510f2 0x4f4431808d04c2) (w 0x22ca123c2cd1172 0x191431f88b101ae 0xb3445c808d05fb 0x308c1008628880f))))) (q (q (q (q (w 0x225437080e7027a 0xb3445c8407001a 0xf545634201848e 0xec435482bb0ce6) (w 0x301424281cd0242 0x1fc179872f0c52 0x218c13088b510f2 0x3444a86e1027a)) (q (w 0x160645882cd1172 0x91c20380e7011a 0x313c31946378402 0x7c0ff85ff0bd2) (w 0x7e0eb85670052 0x38143a884bf01f9 0xec439982a5187a 0x12144f689cb0242))) (q (q (w 0x1fc1798b93180a 0x18dc459868d003e 0x225437082011162 0x39c1238407001a) (w 0x23409188bb116a 0xb3445c813d10c6 0x381456689e4803f 0x22cc34689cb054a)) (q (w 0x1f440fa88b10b02 0x48409581270e66 0x18a424289ed039a 0x48c45d82f30e5e) (w 0x4f44318129011a 0x101c00688950dc2 0x183207ec2cd1172 0x17bc32581ff1796)))) (q (q (q (w 0x114c23941239182 0x1054504855903aa 0x3f41ab83111d6a 0x218c130808d003e) (w 0x151c489401f827a 0x18ac0f740fd8426 0x321453f8fac8253 0x17ac545871d11fa)) (q (w 0x7642fe413d8de6 0x91445941d98cea 0x8c20fac8bb10c6 0xcd445888951e76) (w 0x3b74004830b0232 0xa1449882e90732 0x16d42db83c304fa 0x28bc50d8c4904ca))) (q (q (w 0xe6449886cd05f2 0xd2415588b3025e 0xbcc03089448233 0x46406342018732) (w 0x82c23541198556 0x13c2118c36f0a1e 0x78c27342458732 0x836106805904ca)) (q (w 0x28bc394868d0439 0x3c3c09789310d9a 0x78c12042478732 0x1a54105849a84c3) (w 0x29dc2f28e8c859b 0x51c140801b066b 0x6a0a3c07d0106 0x4e00980170032)))))) (q (q (q (q (q (w 0x1ac200bcca30901 0x662a2867b05ae 0x182a1b7c4a50b05 0x36ea203c5450a0a) (w 0x101a235c5b113e6 0x2732203cf3b0cf2 0x255c009449b8c96 0x159e14b83b7876e)) (q (w 0x1a4c35783451b69 0x8341204345894a 0xc4c2838012841b 0x178a283c529037e) (w 0x4a2c0c56f0b5a 0x19f43564583894a 0x14a46d245e58956 0xc8609083208bd3))) (q (q (w 0x117435686791b69 0x8c42878c490d2a 0x4a100c20106d2 0x15bc00943698626) (w 0x17a418985e1094a 0x157222ec529037e 0x1384624800f05f2 0x15761ee83c30876)) (q (w 0x6fc1ee83f508cd 0x16a41b443f58a52 0x7221b4c51b154a 0x8c41de895d03c6) (w 0x212c11f43bd89c2 0xbe40348c148adf 0x10ec1598c49133a 0xf760df83dd0786)))) (q (q (q (w 0x2a94554820f0025 0x20c00d420f837e 0xa8a2d4c07d0877 0x16a22f4c62b03ca) (w 0x40431445fd85f6 0x2a6423345ff824e 0x444151446785e6 0x4462ff86291882)) (q (w 0x1ee108807b047d 0x183610881331881 0x121a315c08519d1 0x3e8c42f4633812a) (w 0x18e600f88a28c6f 0x1c607684d900e1 0x1b2c6c78cb10a21 0x171a288c72b0e5a))) (q (q (w 0xd5c2ad8643846a 0x2644402464d800a 0xdc40f582d903c6 0x6bc21a42438486) (w 0x1f942978af7010a 0xd742fa882f0486 0x156c2e382350692 0x3400286e30c9a)) (q (w 0x4d423342358346 0x59408885ff0272 0x18d428141398dbe 0x59611a8ee90272) (w 0x120c18a83d91581 0xcca11ac5450a0a 0x36e4271834901ce 0x90e2ad83d90076))))) (q (q (q (q (w 0xeac1478c0508d9 0x226c4d98be30667 0x18bc133835710e2 0x1a8221ac1a3025e) (w 0x1b144c887d7124a 0x225c08881e303fe 0xdc40f5807f1882 0x139a088c139025e)) (q (w 0xc74165820d0876 0xed42a2810d1322 0x190a106c5050dbe 0xb2e438892501c2) (w 0x59444c84350221 0x330c2728b828223 0x2f8c5af85331a42 0x68c31e840104d2))) (q (q (w 0x2ada18ec8711136 0x4e41798897055e 0x1c5c0888893063a 0x18ba088c1651132) (w 0x21409784e703ce 0x173425087dd05c6 0x7dc43285450ab6 0xde414441658c7a)) (q (w 0x79c305803b0486 0xee2a282d70cf6 0x3ee20f3c12f0c5d 0xec0f34243892e) (w 0x7dc4328165032e 0x217c433863d0c6e 0xf7c495403b8222 0x8d43fc80e7007e)))) (q (q (q (w 0x151428286df041a 0x217c01d8c3110ca 0x28c029403b8222 0x22c45fa840500da) (w 0x1f9c60185450472 0x16a40f2840909ce 0xbec0ff801b0616 0xcac19784f105d2)) (q (w 0x99c45a88790702 0xfe097862f05ae 0x21ea029c08501a1 0x52407387610086) (w 0xfc1d5819700a6 0xae4097862f04ce 0x3445188b510f2 0x200c1ab8b110c7a))) (q (q (w 0x200a01fc8631d42 0x22c40f18ca51322 0xfc09c837103d6 0x22cc31e800d1146) (w 0xe4201dc03b112a 0x15e4009403f84ae 0x6cc66f801280a7 0x16c4291895706de)) (q (w 0x1b4c544841880db 0x148c1f18dd506de 0x34601d80a38b62 0x353439586ff1089) (w 0x21404a82728223 0x4441c0866b06ea 0x6cc3718e571be2 0x641fc841c82cb))))))) (q (q (q (q (q (q (w 0x15e458384650c5e 0x210c0b284030956 0xec02680d11d42 0xd7460788048033) (w 0x152c22f813f0756 0x12ac66f8d93032e 0xe0423580130d9e 0x255c036851106de)) (q (w 0xec2d880190a46 0x2c94010868680db 0x1d7c4c88c751956 0x210c4a181cd021a) (w 0x303c15e8f910ce2 0xf842f5846f194a 0x21d44548039114a 0x1b4427804d0c7a))) (q (q (w 0x330a00cc03b0032 0x324c010c59d0b46 0x4e444b85eb156e 0x1b6438871705e6) (w 0xa6423181250765 0x34dc30f802703fe 0x1ae425f8a210616 0x1b41ab81910d7a)) (q (w 0x18f4438889b0e2e 0x226406888930802 0x28c2c240198032 0x6600c803b0dc6) (w 0x4bc00d85a91dd5 0x18bc2f484e6804f 0x11dc09785450b52 0x18f475081f7100a)))) (q (q (q (w 0xee27081ad0012 0x67461b858713a9 0x201c1cc8245025e 0x6401d84e1035a) (w 0x642b380190232 0x1b633d8ea68077 0xf0c1b589250a79 0x13841cc80c7059a)) (q (w 0x159c01d88950032 0x16a4273403b8032 0xd8c7e98477039a 0x6b42ad833701e6) (w 0x3431a84e1011a 0xec00c83a30112 0x398c25e818a811b 0x67464c88d906ce))) (q (q (w 0x226c0d687ff055e 0x18f4200889510e2 0x23444c889309c2 0xc82046c03b0032) (w 0xb1c051cfd91362 0x6fc1cc83c305a6 0x32dc42784010c7a 0x23601d8019011a)) (q (w 0x3477486df0779 0x23401d83a30112 0x2ce444b40d18032 0x8c456482d903fe) (w 0x34444c889305e6 0x6600c808d0076 0xee2ac84730829 0x217c3ff81a90595))))) (q (q (q (q (w 0xeac5d68b94811b 0x9a44d98b73180a 0xabc0d18cfd1cc6 0xd5c44a88711136) (w 0x16c400b8e0e81a3 0x344457b804a802f 0x6a42a8404b8dc6 0xc9c640823e8273)) (q (w 0x59616f824c827f 0x3b2a0f3c1f710c9 0xeb211ac523025e 0x49c1ce85a9061a) (w 0x84c3088e7b0652 0x6412bc68d0a92 0xa26255801284e7 0xab420182d70bc9))) (q (q (w 0x84c31686c90e4e 0xf42156c5490d1a 0x16c411a42b985e6 0x1ccc1868260846b) (w 0xbcc1098329073a 0x3c741d542618a92 0x81405042bd875e 0xc760cd8b448597)) (q (w 0x21ea190c1af190d 0x1bdc6f543678472 0x1ecc3b94379869e 0xe460028faf0e6e) (w 0x1fc09789390655 0x43411e43ad85e6 0x31040ce821d0ff2 0xece00481eb025e)))) (q (q (q (w 0x1b2c37f8a6f0025 0x5e2918016877b 0x7fc6538a41044d 0xbcc46d83290256) (w 0xf7e60585d287a3 0x102a20acbe308d9 0x7435a84bf01d6 0x318c53984fd0a02)) (q (w 0x197a205c89b0242 0x32643c244198732 0x27a221acba104f6 0xae0e980f50056) (w 0x300a21dc64904e5 0x3de222fc38706ce 0x3a6411382e903fe 0x7fc0a94463839e))) (q (q (w 0x22cc03780a11afe 0x68c231845f0596 0xe0458883b1000a 0x13dc286835704e6) (w 0xb2e0d189b282a7 0x18e4139864902a5 0x155471141538596 0x1ddc698827b1bc6)) (q (w 0x14340d183b106b6 0x156c1c183871456 0x341d688a28597 0x9cc0a982cb05fa) (w 0x1d5c4e383c082a7 0x23b440342cb98a2 0x90c27242fd90ce 0x1c543008451039e)))))) (q (q (q (q (q (w 0xf062ad8db90cda 0x12e412180a10791 0x89c1838a8509c6 0xd841a7803f052a) (w 0x156c7d780050782 0xa541b0803e88c7 0x7544ca8a071d7e 0x1c5c324855b08c6)) (q (w 0xfe27b850d04e6 0xfc231c12f11b5 0xa54023403f8702 0x11e0ea8995045e) (w 0x30da01fc153007d 0x2242c988e1030e 0x228a01fc153007e 0x22cc31f800d0232))) (q (q (w 0x54c01f88630556 0x1144239403f84e6 0x156c30c8db882a7 0x156c1808428852b) (w 0x1c3c2b284728557 0x1b2c1f143018e22 0x10a61c085b10e56 0x1a043134451807e)) (q (w 0x1d5c3948007109e 0x1bc4359802b06ce 0xe041d8830100fe 0x9cc01f804d10ea) (w 0x1e60183870706 0xf461a4835707a1 0xfc0268381000e 0xe041e8400784e6)))) (q (q (q (w 0x11c102845e87a3 0xec403f8207132a 0x1434601876907a2 0x1144003827310ea) (w 0x1e01f804d0a1a 0x1c02684290111 0x16c45994007807e 0x25c07380fa840f)) (q (w 0xdd44218eb50af2 0x3c4c0cb819b00fe 0x9cc371835b0762 0x37c42018be50112) (w 0x10ec0038267040e 0x1e1c0803f009a 0xebc1d4835700fd 0x3822103c007007f))) (q (q (w 0xc1c26e84e30d72 0x25ec113822d195a 0x156c7d7802b06f2 0x1434139846307a3) (w 0x1b9a214c85b001a 0x1c3432588c10ce2 0x118c2ad827303ce 0x304462386c10de2)) (q (w 0x218c21488670d1a 0xf4417e4429840e 0x14341398ea1000a 0x4642318bf3001a) (w 0x138a1e8c2070852 0x8b41e083070842 0xde44bd83c5044e 0x10862ad8faf0056))))) (q (q (q (q (w 0x230439f81ff0141 0xf7c12181e70f5e 0x170c210886703ee 0x216c2ad84631f5e) (w 0x34286827310c6 0x4c2238587040e 0xf7e1e885b50b6e 0x14750842105f9)) (q (w 0x34286842184e6 0xb2c2c3855b0b86 0x156c2c385c7032e 0xf441ef811908c6) (w 0x46443142cb840e 0x73433d829c87a3 0x25416e88650782 0x25ec3ee83c5044e))) (q (q (w 0x173401583790342 0x3ebc69888670842 0x9cc75087f90ab6 0x2841838e348057) (w 0x23041e081ff044e 0xac0f381f70486 0x156c006850d0e66 0xf22015c2731a62)) (q (w 0xe6401540a180de 0x173407384d48057 0xecc10e8043047a 0x4bc620800d0a1a) (w 0x21944d18ace83cf 0x9cc1cf81e701ae 0xac00481e78ab6 0x19f460f87dc8057)))) (q (q (q (w 0x4c39287330342 0x12541cc85b50b6e 0x8f62c385c30b8e 0xfc1e8855b0056) (w 0x228a015c2cb000e 0x1c01580891af6 0xd843004007801a 0xae13981cf0ab6)) (q (w 0xa7600683d10111 0x22414e802b08c5 0xb2e0038207001a 0x79e1cc823d03cd) (w 0xa74015855b0596 0x341038089000e 0x16c414b8478800f 0xac1db8a8e8057))) (q (q (w 0x8f62d8852306de 0x148c1b7802b0779 0x3a8411e85b115be 0x34015c089002e) (w 0x17b2003c007040e 0x10ec00342079352 0x8f621a82bc800f 0xdf46dc8bdd02a5)) (q (w 0x10920a9c3570ab6 0x114c272822507fe 0x34345ee82f11d7e 0xd5c33680050576) (w 0xd9c3598e76852f 0xad414b87730602 0xd5c58880050576 0xa762b2803a852f)))))))) (q (q (q (q (q (q (w 0x17cc0a982971165 0x8f20a9c2bb056a 0x54a11ec0050346 0x9cc003800d0a1a) (w 0x173424b87ae82a7 0x1ef414a83a504f6 0x156c5ee873b0ef2 0x3420942bd9a62)) (q (w 0x200c1a489ee8597 0x37e41d5867b03e2 0x26c16583810e66 0xaec0a982bd0fce) (w 0xacc13982c1056a 0x17cc006850d000e 0x25ec035822a82a7 0x3d4183823905fa))) (q (q (w 0x2f343de82ab052a 0x1475087730e76 0x1ecc0038bdb1f5e 0xbf2035c55b04e6) (w 0xaae2ad871113f2 0x136c183841f0455 0x187428b86b9150a 0xb2e149828d0ab6)) (q (w 0x1fac403824d10cd 0xadc15583490596 0xacc035828d0526 0x3a84006850d000e) (w 0xb2c1e0424d84e6 0x9341cc806b10ce 0x14340038273000a 0x17cc231806b801a)))) (q (q (q (w 0x156c03581e702a6 0x54c1e881530be6 0xaf40ed80d282a7 0x342868d3101a7) (w 0xc420edc2bb056a 0xee40ea8a0709b2 0x872126c8b106ae 0x4340d78c4100f2)) (q (w 0xe7c6fc8803025e 0x93404d84630702 0x9cc16081db0fce 0x1afa0a9c153000e) (w 0xc0c17e85eb0586 0x2dfc30087390e0e 0x9cc750806b03aa 0x79c231406b8ab6))) (q (q (w 0xf442ad806b03cf 0xaec069406b82a6 0x2244518875056a 0x9cc006850d00d6) (w 0x1ae1398649000e 0x1b0437f80df0025 0x4c24a80da81a7 0x36e2c385b50b86)) (q (w 0x34c009867b193d 0x3a2c60886ff1362 0x156c325888501b6 0x1c159806b0d1a) (w 0x108c2c680a081a7 0x90c24a85c3084e 0x34c399867b0d56 0x156c34682b31f5e))))) (q (q (q (q (w 0x1c0ed80890a1a 0xfec325800d04e6 0x192c103806b0a9a 0x1c0ed806b0be6) (w 0x269c1e040a184e6 0xe645f985870b8e 0x7dc698855b10ca 0x1c0ed806b0566)) (q (w 0x2240f380a104e6 0x34003827303b6 0x2443240a18ab6 0x8940378a5c81a7) (w 0x36e0768db1084a 0x2c4406d829d1411 0x153406b83fb06ae 0x22d443c85f30c96))) (q (q (w 0x1c5c0fa82bb056a 0x239c53440db8c26 0x7ac1b8810d035e 0x152c2b4880301bf) (w 0x22c451382c10fce 0x7d4139800701b6 0x228c03586130e2e 0xfa20a9c00d0142)) (q (w 0x8dc78a8f01044a 0x54c1f382b507c2 0x21e400380db1162 0x184c38b81f5116a) (w 0x3405088a300d6 0x1ae139864904e6 0x30d2029c57100a5 0x2862f9846f1b6a)))) (q (q (q (w 0x36e34688f307c5 0xb0414b8d630fd5 0x1434139806b000e 0x1ac00b806b009a) (w 0x9cc513801682a7 0x36a0a9c15300d6 0x19240a9806b0b62 0xa5c01c40db84e6)) (q (w 0xacc37180a1114a 0xdd4258804d1152 0x1c13982c10dc6 0x28603580db109e) (w 0xf84490806907d1 0x3c1468681b707ce 0x19c466788a50096 0x1a345f586ad0c96))) (q (q (w 0xad41d182b30142 0x13443a88a90576 0x1b8c06d83750962 0x1ac00382730582) (w 0x18fc5f5884e8097 0xdd4258804b0c6a 0x9cc37182c101b6 0x1e03580070566)) (q (w 0x1ac003804d0055 0xae2d8898a800f 0xec4134828f0829 0x12e0d18dbd0706) (w 0x21c444d846306ae 0x301420a406b800e 0x99c15a81a30143 0x1ac1c08733007e)))))) (q (w 0x1c44a88711136 0x34444c403f84e6 0x1ae003803f1126 0x225446d82af0815) (w 0x224c44c838100d6 0x68c007007e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,119989724978938122053525545),(1,15089819494550180372486),(2,67),(3,140201960611925),(4,1581108),(5,69219305180665321144688788),(6,66527433515093),(9,14631420108),(11,140202833797172),(12,1148544363044741160),(13,9798992004),(15,15033172055),(16,38084963802055798176710722),(17,8560081975006121230376),(18,2213847997219529244677),(19,7932820613956948246568),(21,1148544913673740481),(22,139649050722388),(24,14362280022),(25,9372063008604333727829),(26,8301994206003337306140),(28,125908443381812),(29,30225949688228049144086548),(30,35737349365777),(31,9408848402120130371649),(34,7248248883),(35,727940178934704271236513792041),(36,31435023095305515913355282),(37,3911146629078526165045),(38,123703179010133),(39,35736879603729),(40,32039153918680209994088487),(41,123709890871453),(42,7674638256168252833927),(48,140200685658164),(49,109414159106183),(51,1639361395613409321),(53,631418941535267956046413963317),(54,70126147101309533907353732),(56,1012666387638228292889223798805),(59,436884902143926289),(60,968361890748178567),(61,792723704102576168),(62,9195020328),(63,4362502177),(64,549505681905721421),(65,9195003944),(66,9731907624),(67,648593671881523241),(68,140202094542912),(69,35738087759892),(70,954868684588589140),(71,50582702825532),(73,16711843924),(76,4543767364668903820993908263944232),(77,1148544353179172897),(78,8302025737800416338077),(79,14295728180),(80,32040113185411285404450848),(81,631407757126581960024582185030),(82,17614238570640713485497660992020348960),(83,604181237950323956726469681231),(84,172883715272948066173715475661048672256032),(85,1013430327178879126),(88,15503253556),(90,9150548896857805537302),(91,8523210791),(92,38387305932921398081790018),(93,16712015912),(94,25388954971033592498561030),(95,9150598493086072537208),(99,140203169161404),(101,9002997515050206601364),(102,3099219652964123844614),(103,8486475168534363537449),(104,631418941535267956046413963327),(105,125351036977204),(106,631417127851142930943257002068),(107,15504023604),(108,69823915677937673894011027),(110,9003002018649834406045),(111,9408830387717930098740),(112,954868684588482621),(113,123709353918621),(117,67076719624269),(120,76775201828336746610729001),(123,3837377682024798912532),(125,544751652071309446774061629493),(126,127008962560040),(128,10000425012),(130,86321663205428),(131,9003024536647970824339),(132,117107988783156),(134,10537312308),(136,631417430304215518698853089401),(138,14295408692),(139,86321663090740),(140,9408848402118855303264),(141,8523620411),(142,117107988668468),(143,7822122130718134927413),(145,631423173033967626705810300936),(148,1044926383082504232),(150,972895731307782279),(155,982956431121395484359301439494),(156,436899197473005597),(158,21103644626026188297274718012517597228),(159,7047507506656709771304),(163,1035946122600849448),(170,136904298946775),(172,2150192940042986813777729930002440),(173,7748474770410060284051),(174,1116998818513723445),(178,7121298999745717608488),(179,15053115179580162408514),(181,53329870954516),(182,3394583752918641844253),(183,9372062948129247764509),(186,8523710524),(187,869292041639993352),(188,2040001),(190,4685941398223551012872),(192,572015433302581314),(194,292758717542432797),(196,69823149383703),(197,10884056434532395089986),(198,66527232172061),(200,463918595878428732),(201,262474421894980842871523950596),(202,32039855025575894637199399),(204,1013392938145316892),(211,2040023),(213,743151120033816661),(214,140200685994141),(218,12953297041),(220,1013430876934676532),(226,38386789261939053112442908),(227,144297005566901784471458764106455837065232),(228,12953575596),(229,1144000076923781217),(232,532358347629451405603436666933),(236,468429893160837165),(238,69825901289551),(239,722987208302000453386596843557),(240,4949452701289053853503239628644422),(241,95118829191208),(242,95118829854760),(244,90718635196456),(245,14429839412),(246,125905155432488),(247,1044926384022028328),(248,125905692565556),(249,972863841242325125),(252,1026915284114505769),(253,134155519828125),(254,1026915284114505781),(256,77078171621435447088521268),(260,990910679572848773),(261,11745419304),(262,125904617898024),(263,1013428677844148381),(264,11208286248),(265,15503515688),(266,1121518367771648213),(271,963875335161258048),(272,140200685994144),(273,8117540287063730528404),(276,16711950376),(280,106115556081704),(281,91820295004200),(282,140202833797286),(284,14647097636781151133702),(285,128103172087848),(286,32040113270979679398305833),(287,792724804889280552),(288,1044931881714614312),(290,1148536115432579112),(291,1148536115432570921),(292,74961813486250763511431209),(293,68010268680586249578455185),(296,954851642225360912),(297,140203706032294),(298,123705862881296),(299,17114652712),(302,2040039),(303,105565801275445),(304,140203235115048),(305,139650929770524),(306,12483674284),(308,35737685041184),(309,572015433302425665),(310,59380137893917),(311,572014334059495469),(312,69826102698069),(313,140201960611880),(314,35738288988177),(316,1013428677172764817),(317,53332018831392),(320,968365188544774184),(323,69520577224711166858862737),(324,123709689569486),(328,57180846399558),(330,13429680098955309318188),(335,129757942767783),(336,97318524338216),(337,91819019894824),(338,138000387440692),(339,16710942784),(340,13825794191),(342,1148544913672683560),(343,1008922871139590228),(344,16040190086),(348,1148544911524921384),(355,106114751782952),(356,97318524297256),(358,140200484659240),(359,117112150016204),(360,12483698833),(361,106114751766568),(362,5172569111358703126963863406780456),(363,11879686184),(364,125906698272808),(367,106114751537192),(368,1144031413408006196),(369,11879456808),(371,69825498456117),(375,7084301905715446415400),(377,1466420),(378,12550823988),(379,12013690932),(382,126450682822684),(383,4462617919213631675222523984871477),(384,36875927229899889306877996),(386,1148548761762775212),(390,12483698728),(393,1013428677710028960),(394,103365100077108),(395,1098981675118133300),(396,720658413684662312),(397,1098976176620339252),(398,35737685065757),(399,95118292983860),(400,8117490733720443977873),(401,74961665497939517037355061),(402,999917328065257639),(409,2150175601326724264374387463258144),(410,1035946675980787859),(411,1035913684323213340),(413,74961407243522485170741301),(414,117660696969302),(416,2576128494387962375575175470530600),(418,631424381922875744841203294249),(419,14228062292),(424,67626139557933),(428,9150620954451239428178),(431,238715522013962260),(434,3984965149812209393705),(436,123709488275616),(437,106115557081245),(438,121508518396059),(439,1013431976446296271),(440,140202162356276),(443,864796144500572213),(447,3837377681477190721577),(450,2576168108166656024956687278940204),(452,571992890830880815),(456,262471096758536963352227266564),(457,13429779179795036676140),(458,8707732500884695056524),(461,7895909078422180773973),(467,292768064666468369),(470,118201862488112),(474,134151425646644),(479,4095636603756207259692),(482,4464566958540355608614),(483,1148548759614971944),(484,32039855016569794759639046),(485,218259367059460),(486,105016044560416),(487,1121517267924459668),(489,1121520017039089871),(490,262472003526792244406432153644),(491,1144031960344739900),(494,68010047306135569857052713),(497,123709958054098),(501,11953940565911115702276),(502,8449622214436684669076),(503,1040457422635442381),(504,140203236565185),(506,123709353893928),(507,125358017388676),(508,125358554259588),(513,1148541615004549206),(515,69219046912733641701752872),(516,86321730297989),(517,64078639820209700786069588),(518,12027736550504854511622),(519,1116971880478941278),(520,986374640124461203),(523,69218973125734253294821436),(524,140200685994129),(525,3837314625581896466439),(526,8117504253867792375965),(534,9408911456363808948400),(535,10134634628),(536,15053020595190753755202),(538,14942340134597256822816),(539,1035946675981164734),(540,423388948615282714),(543,5152252032179510928849073786224787),(544,1040401339219894312),(545,6510272541),(546,9150287691928849522753),(548,1148541614534811808),(549,1044961022799355956),(550,9150620954450769649686),(551,8187912261),(554,8275485593014081778220100504617026),(555,59379802447925),(556,1044961021390094500),(557,116008544272436),(558,123709958037697),(561,14429962292),(562,1013392938145619996),(564,990910679572586548),(566,262472607583828641704283832352),(568,118780872937270045722378280),(569,4021840609816753848364),(570,8523472967),(571,17114341523),(574,314468810091766577252920623133),(575,8523669551),(576,999917878961668148),(578,1098976171250950205),(579,7637744768020833730696),(581,572014334193311791),(585,1148541614803247264),(588,1117010363855863873),(589,1071983720276959437),(591,172881555277462343628405728030493577166892),(593,16711860310),(601,972895727750717572),(602,117656200593472),(608,8523620437),(610,33551455035463848864268334),(614,972895727750717590),(615,1044962122311327879),(617,118761685786781),(619,554662427527168846319212560424),(623,572013232198787125),(624,12953460776),(626,32946918338680239438708780),(627,1044931881580167208),(628,7969961830873352429608),(630,990910679573102740),(632,118210251776040),(633,1121515068766322740),(634,9261364524272049627284),(636,4058752127208572772435),(639,8117549285463603519621),(641,8560320627847918526517),(642,125905154768936),(643,1148541614333477057),(644,569517707998588884027336818728),(645,524944913231327754837862023184),(646,876630),(647,106115557081140),(649,32039965697035886888763408),(654,1121517267924459716),(659,17614238560735380151424584671998345233),(665,3837386676580475330592),(666,17046528094),(667,14905446628856040955950),(668,69823350931503),(669,6567612904024904024151),(671,65289779492336695667474577),(672,972865490509766696),(673,67707741676898214035865665),(674,15638241320),(675,128108608659496),(676,15638257704),(678,140203236565190),(682,6510305312),(684,3959857172),(686,69521204580653856326008992),(688,53331481591837),(691,1148544363917926593),(694,1237124),(695,7010555472814518886440),(702,1044941227563221032),(703,65289853117156460314665001),(704,9408852907918848819360),(705,123709689569484),(706,9150598488138068787264),(709,117106914263080),(714,140200685658152),(715,972894627567804456),(717,73752924578173869939130501),(720,65289853518019163918909492),(724,9799016488),(738,74054823991683100345270404),(740,12013936680),(746,1044953322191126568),(747,118761551298696),(748,66498890031626630177390724),(749,9408956492909435781240),(754,1071980420131061933),(760,15436906723),(762,103363018915880),(763,8486475169637701173382),(764,65289853238753650522161189),(765,1040449720617582632),(766,12013609000),(767,134153304694836),(768,50581561843748),(770,16711983329),(771,77076142299411461327085655),(772,123709353992325),(774,118206560108584),(775,16711852072),(776,1071984270166614182),(778,4685945929314257789010),(779,1031415034176127016),(784,10067533887),(785,127008962633926),(786,69219305198682468769243342),(788,1098983872262209588),(789,62870636653085369849487400),(791,140199276494888),(792,1040450275608510599),(793,62568405198181712555810952),(795,7896161332229927927872),(796,15034138720),(797,463926291520200745),(807,454900949786730537),(815,106115624206481),(819,69521536635570073923379337),(821,35738289086481),(822,6107603004),(823,9408969986661927780404),(836,1648378493358686254),(837,1648386740299874350),(877,16712114228),(879,16443547700),(880,16443416628),(882,604183656060523895077528543364),(892,69825498636335),(893,69825498619970),(908,3837377677627222302761),(919,14295531572),(921,17114325164),(925,1751958533056086060),(926,1823994134176776196),(927,1842008532686258180),(930,69825498636350),(931,9150287688078344232980),(932,1013427024684040328),(938,9150598491985956544632),(939,140204511649982),(943,3252517),(944,1008892638194090080),(950,3350823),(951,1769972931565568044),(952,67076987822125),(953,1783483730447679532),(955,1819512527466643500),(956,1842030525603495980),(959,75323526398020),(962,14942340130748496445506),(964,123705863176220),(968,3252549),(969,3318085),(976,14610298737421724516418),(978,139653010940109),(981,88519209394236),(983,1010191112280821755587106193452),(985,6174498869),(989,1143994578694602878),(996,963850593599782998),(1000,1008886589873487968),(1003,544992186539229222),(1019,69826236555293),(1029,8302030241949530955840),(1036,123709823844497),(1038,8301958157414907936913),(1039,495453140528382039),(1043,4362461201),(1044,9371959417022582866041),(1047,53332488495121),(1058,68010121097625910757654649),(1059,105563250786368),(1061,12751806599),(1063,8486515701484524347494),(1064,2576128490760520793405639545397268),(1083,3837377668281373466665),(1086,7121235933955757949020),(1090,127008962699471),(1091,1117012568181407864),(1095,117110941655092),(1096,136349576364152),(1109,8449599695888791928980),(1115,2398315442904628437009),(1120,140203236565158),(1130,702640713217327132),(1132,56631157776466),(1133,12751913012),(1134,490925348289355796),(1135,8523595838),(1139,103915527053364),(1140,69825297276990),(1142,1581213),(1144,4686022491057880162372),(1146,66498963579883003948712076),(1149,8523579452),(1152,38387305941911552959955004),(1155,69822545502228),(1158,15101075613),(1168,262470492037476332793191841836),(1170,116558702321757),(1171,117110606028852),(1172,11946606655),(1175,1148545463630962895),(1176,140200686010518),(1179,468429890140741637),(1183,85771571437601),(1187,954851638131720256),(1190,88521222914112),(1194,123709756710964),(1196,9408852906269178601632),(1197,118761685516423),(1198,134153036398644),(1199,468430990658830343),(1200,67076719288349),(1205,972865490979455109),(1206,7822068051783042080809),(1210,69823350833184),(1211,1148544913942167758),(1213,2150190453584585897409895756611588),(1217,136900204724276),(1218,572010484829143110),(1219,55531511914578),(1224,95668518756404),(1227,8523620369),(1228,1842030526073380910),(1229,130307430383805),(1231,12953321629),(1232,69823350874141),(1237,130857454665901),(1238,16712007732),(1239,959364588843016244),(1240,140204578291884),(1241,35737685065760),(1243,130300315705397),(1244,454892702174330888),(1252,65289853040595266313822249),(1253,140203236147375),(1256,7084401000295847854108),(1257,127006546477231),(1262,106114684551325),(1263,32040113279987428610244649),(1266,6174695484),(1269,1071986468787331217),(1270,1098976177224319028),(1272,990895282651799685),(1274,69825297104947),(1275,1013431426018943109),(1276,554003234286264358),(1277,83019436843078),(1278,1040450275608535175),(1280,572010484829167648),(1281,7969952762092855926825),(1282,62870636653085369849487502),(1283,454914143926263849),(1285,69825498357789),(1286,5534315989077550432276),(1287,7674624745370176069774),(1288,8523620414),(1290,1126034062429560979),(1291,91269532475486),(1294,382841706011574301),(1296,35737685082148),(1300,14899929301),(1301,53332488675393),(1304,140200283308198),(1305,9371810778441053421718),(1306,864776894657568821),(1308,69825498677313),(1309,69825498619969),(1310,73751559406502079957729332),(1314,454910295165706269),(1316,69824693108765),(1320,47834460495901),(1324,2040037),(1331,139650863194285),(1333,16443228326),(1334,17614096554156082120668584334258864148),(1336,32040297616812779986280454),(1341,1117010915222388856),(1345,12953551008),(1347,73752592523266991143714902),(1348,13356122247),(1354,1062976521022120100),(1355,118758464290951),(1356,9002983983357046595636),(1357,140199679328406),(1358,9150620980291507626071),(1361,7084252355671836065845),(1368,12885778485),(1369,12818833502),(1372,118757994446981),(1377,9150287688079283757138),(1378,127006345150639),(1379,56631157776406),(1381,1148541614467752086),(1383,3837377684225969913908),(1387,56630687973398),(1391,140204511650014),(1392,124805576818740),(1394,9408956496203473682484),(1396,468427692124217361),(1397,69825498456093),(1399,127005539614855),(1401,495453140528324646),(1402,1144019871287713966),(1408,11745280052),(1411,123708816728197),(1419,14429765779),(1421,8523538497),(1422,103915594154037),(1425,468422194566078471),(1426,1148555359772344495),(1430,68010194893611054184792209),(1432,8523726910),(1435,1013431976714281105),(1436,56631627538470),(1437,6510329885),(1440,9002984002601855647813),(1441,69823350931488),(1442,292763116058705949),(1443,53332152950813),(1444,9408956494009484279928),(1447,69825968316486),(1449,55530504822801),(1450,14942340133497879494722),(1451,1144039658134085701),(1452,35738289143825),(1454,1144039658134380649),(1455,53332153065504),(1457,1013431976714764495),(1458,1148541614803321039),(1460,7010438345135252815959),(1463,1148544363515281623),(1468,127008694264015),(1472,67075779764269),(1474,382843355748802580),(1477,990910679572619397),(1479,954848889419759649),(1489,121502545199136),(1494,468430991934496847),(1495,968378385436033159),(1497,8523595835),(1499,14429864102),(1500,53332018855968),(1501,876604),(1502,15302434957),(1504,118207835955252),(1506,69827176046639),(1507,53332153114656),(1511,1144050652847726657),(1513,1026879545892315177),(1516,1013430876934627488),(1519,5704917069),(1521,6510190624),(1523,117109935079476),(1524,959351393092788276),(1529,140203236507838),(1531,972895727750635572),(1533,972895731307323527),(1534,69823350923296),(1537,1783483730917580844),(1538,4362559520),(1539,109413353537668),(1544,1148555359436914878),(1547,14966317118),(1549,8117526774614707970100),(1550,262471398990104467996261335084),(1552,1144020420103487504),(1553,15369019444),(1555,4464607518428148318249),(1557,604182447060917304153515196564),(1560,544991086759288884),(1561,4095636594410358423596),(1563,53332622876704),(1566,14905446628855839596585),(1568,11141300276),(1576,140203236270257),(1578,116004651442244),(1579,113261375807631),(1584,69825968332808),(1585,116558367064148),(1587,122408425186410819356295234),(1588,55531511930965),(1590,53332622442525),(1591,1148555359906676908),(1595,16711950388),(1596,140200484135007),(1598,106115489857681),(1600,12819341489),(1602,8523726942),(1606,1126034062429536308),(1607,35737148137504),(1609,57181383442509),(1610,16711983319),(1612,6510207008),(1616,7674638256168252850309),(1620,116004651442196),(1623,67077457584181),(1625,119859250946199),(1627,8301998720050741059670),(1629,66498890031626630512935044),(1630,14832099388),(1632,1148541614735728785),(1633,311992023466418580665611681858),(1635,1044961021390258340),(1638,8523620381),(1644,16711983320),(1649,1182081070102560498963226379280519164936388631),(1653,1751958533525987372),(1654,53332488675408),(1655,4685941398223551012902),(1656,468430992404308006),(1657,572023680042541143),(1663,1099008066954502308),(1666,972895731307823254),(1667,91816133959767),(1668,855781792648306775),(1669,1013428673146036276),(1672,9150598488138068492316),(1673,468429893161099300),(1674,56631627522084),(1679,972895731307823239),(1682,106113677393948),(1683,262472608247911428357827690528),(1684,468427692258238472),(1696,1013431976714305681),(1697,136904834859108),(1698,2398355985747239239697),(1700,614061785242566088755213836320),(1702,140202833731774),(1703,118761685328007),(1706,2040021),(1708,66498889919009148548333701),(1710,972895731106570390),(1712,67074571878445),(1713,140202833797265),(1716,9002984002601856114836),(1717,8523595823),(1718,292768063391268881),(1720,9150598491986426708088),(1721,10134519894),(1724,140202833830081),(1727,454892702644117512),(1729,69521204589670399416123540),(1731,77076142119242187397644375),(1732,69218973125751839574630450),(1733,1013428673951482004),(1737,9408852908468806017232),(1739,1035933475532513344),(1742,1013428677844263047),(1744,11141300371),(1749,69826371133527),(1750,1121517267924459677),(1751,7563957791726800871560),(1753,140203236532443),(1754,1117020816129425449),(1755,436884902144081949),(1764,140200685912214),(1765,67076383744045),(1766,6510329873),(1768,74961665921338909939384468),(1770,123709958054086),(1773,454896551270432809),(1774,463926292661051433),(1776,106114818867350),(1778,53332153114689),(1779,83021651435585),(1784,17114579116),(1786,105007723020320),(1787,9372062948129247862844),(1788,35738288914461),(1790,16712007895),(1799,140202833797318),(1800,35738289086493),(1801,4362584093),(1802,53332622712861),(1805,46733808115741),(1811,123709958062225),(1812,134704470204557),(1816,544758907139085345617897300116),(1819,1144032512986611838),(1821,1148538315932745878),(1822,67075914219597),(1829,6509797393),(1833,139652338819167),(1835,1013431975707672733),(1837,454916894382956561),(1841,53332622811168),(1843,119311306784854),(1844,51133398310982),(1845,136903760986196),(1846,1116979029250982008),(1847,10847153946333620658216),(1848,1144037465621504206),(1857,136904567349461),(1858,1121520017039032477),(1859,707147614802550920),(1862,122060287959187),(1867,69824827506767),(1868,29140413947945),(1870,144297005566904261862805316873531551170626),(1872,5704687645),(1873,46733271146525),(1882,292763115857453076),(1884,74961370530209113467568248),(1887,3959857188),(1888,117661570228361),(1901,118761685516424),(1903,8523710556),(1904,589329282504707858800415850583),(1906,9371981942711529709673),(1908,126459139006569),(1911,69823350931504),(1912,572024229798355023),(1914,83020040822866),(1917,1144040757646008425),(1918,2150190453584401461496005454520324),(1919,56631157776469),(1927,14429962406),(1929,35738154770449),(1931,572010483352510493),(1933,126457663250599),(1935,69825901322327),(1939,125358352932996),(1941,7248240693),(1942,3837377684772436910085),(1949,1031444175731146949),(1952,68916446482411162749247630),(1955,3099179116718851145732),(1956,8117540287059636322436),(1958,8264843976389180268597),(1959,127006546428054),(1961,14161526950),(1962,436900847075721233),(1966,631406847849362325410199158806),(1968,571992889958408224),(1971,1144000075715584033),(1972,864776896872185889),(1974,97926828761958442332684358),(1975,855781795802718343),(1976,554003234286264407),(1982,954842291477225481),(1983,292763115588919313),(1985,869298093988085920),(1996,972894631259168916),(1998,123314344747336098625716290),(1999,118207835963539),(2004,126458267345030),(2007,50583239565331),(2008,869299194304921745),(2015,14831550515),(2018,59379735519302),(2033,50581091942429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6bc157840b1ba1 0x224c44a86e3021a 0x1dc3f1806b000e 0x22541d1808d01a2) (w 0x1c139803f1132 0x1ae1c1846c807f 0x304437887110abe 0xeac1d88381056a)) (q (w 0xd5c438889b04d2 0x1c1398895007e 0x34600388950346 0xeb413382b50141) (w 0x224c068807f06e2 0x9cc44a88711136 0x9440bf40a1800e 0x31bc1c0827f00ee))) (q (q (w 0x264447382a51822 0x28ac2a5810d1396 0x1c13988950d1a 0x23405080d105e6) (w 0xe8c0038895007e 0x21c444d804a80ef 0x286003889506ae 0x224c1d680df12d9)) (q (w 0x3742068c273000e 0x1f8c0d789f10492 0x4344e588e70a4e 0x226c3718c050162) (w 0xbcc06b827310e2 0x225406884f700fe 0x152c2a78c8f000e 0x1fc2e385cb1cc6)))) (q (q (q (w 0x23403b85870142 0xfc44a82730746 0x358c3f1403f800e 0x9cc01f80071e26) (w 0x27940c8407786ae 0xfc0de8d410a96 0x1c1398f130fc6 0x314154832e811b)) (q (w 0x58c583809708ca 0x92050c1bd0962 0x1ffc56383cb031e 0xacc1c08c030142) (w 0x226c13489b30756 0x961ab8f130fc6 0x288418581d31e8d 0x2b1c35e84bf024a))) (q (q (w 0x2114012819b11b2 0x2342c385b30b5a 0x224c1ab8273007e 0x1c44c8077000e) (w 0x1de01f8017004b 0xe040d98e570221 0x1c789827501c2 0x286139803f0746)) (q (w 0x15c41a28e571089 0x6f40468d4101c2 0xfc1d182730dc6 0xb7400388931132) (w 0x1dc00380a10fc6 0x66446d40779be2 0xf40708381160e 0xe8c1608f1304ea))))) (q (q (q (q (w 0x32cc58088e6807b 0x43440e8321067e 0xaa4650408d8af2 0xacc46d832918c6) (w 0x38470983b10702 0xe8c0de808d0ffe 0x12ac01e87e305e6 0x16c42d68845007b)) (q (w 0x9404d80770b66 0x96139803f000e 0xb7437889b70d59 0x1de3468df115be) (w 0x300c20d8e111e8d 0x41f286bd05da 0x376c50380f70cea 0x225c0ea836510ee))) (q (q (w 0x16c400988930936 0x12c403b85870b66 0x226c1ab8f130fc6 0x36cc346861304e6) (w 0x1de003803f004a 0xacc258842d166d 0xeac1d787e301c2 0xe8c396838104ea)) (q (w 0xfc012868d04e6 0x236003807700fe 0x2342d9803d0025 0x946d9807700fe) (w 0x1924139803f000e 0x2cec3ff402584e6 0x194192836b0b0e 0x31c7878931042e)))) (q (q (q (w 0xe64139812f048e 0x2254003802510be 0x102c6c3403d800e 0x9442f82730c7e) (w 0x226444a82af000e 0xf6003803d1126 0x9cc129821b048d 0x1a34003802510be)) (q (w 0x3df44dc403f807a 0x3b840ff80090832 0x225c2c386c90d9a 0xe641f88bf30e52) (w 0x1a34628803f1126 0x1c012885f007a 0x1004051403d84e6 0x2c741e1889305b6))) (q (q (w 0x251c48680c70ace 0x217c1cc88990b7a 0x353400984ab0402 0x226431f83991af2) (w 0xf4139885f0dc6 0x26c201fc007004a 0x1b342f28ee10432 0x1ca400985870d92)) (q (w 0x224c1cc8d4d17e6 0x1a346288db30056 0x9442f803d007e 0x1e4c7b64007800e) (w 0xae28f8436804b 0x139a01ecbe300d5 0xccc1d8403f83da 0x3caa032c35704d2)))))) (q (q (q (q (q (w 0x1a035c24f09ca 0x1b742cd40779452 0xebc1c38998811b 0x10c43c28c3d0762) (w 0x2f8c2aa8c051932 0x28608783208137 0x22aa051c1130035 0x147c06e40b19e76)) (q (w 0x15ec261832d0d8e 0x1dc2db85b50026 0x3460998211000e 0x34406dc2571f51) (w 0x31b43fc40d1800e 0x1f476d406580ca 0x1c03281970a3e 0x16d400984470b0e))) (q (q (w 0x13dc28680770b6e 0x1c06d80d1000a 0x147c06a82d481a3 0x16c400384d109ee) (w 0x16c4068886300ee 0x91406d40d180ee 0x35a2068c00701a2 0x1b84261851f022a)) (q (w 0xa9408e801a81b7 0x1c8c46d82cd0262 0x183413085f1191a 0x16d400984c3080e) (w 0x34437080770b6e 0x272443240d1800e 0x284058834901bb 0x26c03287dd021e)))) (q (q (q (w 0x152c2e584a1088e 0x192455885870b8e 0x16dc2da801301a2 0x14003851f00ee) (w 0x1b04592836a80cb 0x13b46b48e3108c2 0x1062050c10f0362 0x2843ea80b185ca)) (q (w 0x4c00384c30a3e 0x125463685b70b6a 0x171c2a585cb0942 0x19603280770b0e) (w 0x23d412c8c57141d 0x25c2bd810f01f6 0x68c3ee87f9095e 0x65c0098dcd033a))) (q (q (w 0x88c05040df8b0e 0x24fa050c57b021e 0x130c28f80a10162 0x16dc2da8013000e) (w 0x16d403280df00ee 0x36c00380770b6e 0x16dc2da8013000e 0x1b746b4406580ee)) (q (w 0x272401d88b101ce 0xeac1d883870576 0x111c261886306ae 0x16d400980db0a3e) (w 0x34432480070b6e 0x28603b85b100ca 0x1dc2d880650231 0x66c06a880281a3))))) (q (q (q (q (w 0x147c06888630142 0x19400384d109ee 0x28d2032c0770b62 0x68c7b4407786ae) (w 0x34620281928143 0x35607f810b0f75 0x84c2ea8b170b51 0x3540a440db8a92)) (q (w 0x16343d081370086 0x3240488e3711a6 0x1fc404281af05c6 0x125425084970b7e) (w 0x10e13d80651772 0x171c25084970a25 0x228402180918b96 0x10e002806511a6))) (q (q (w 0x10a06ac12f0291 0x15140fe40df8b32 0xbbc03d85d501c3 0x21406a80ff03a2) (w 0x24207bc2e3035e 0x19406f80918a6a 0x226c13540df800a 0x5940b981488223)) (q (w 0x217c46f8381025e 0x6bc17180c90222 0x125425087e3010a 0x10c06f85990b96) (w 0x3a844074043800a 0x10c2cc806501bf 0x24603280050122 0x1ffc0328a0b1141)))) (q (q (q (w 0x9a021c0430122 0x9e278832b05f6 0x3da048c1a30085 0x9c3ee8a670812) (w 0x65c03281a1025e 0x10c0488197133e 0xe042e088de8123 0x1f8c24a862a81ef)) (q (w 0xb4c2cc81a10b86 0x3dc0d1885f0392 0x10c0cb812f004e 0x9e03280911142) (w 0x1664048c0651ecd 0x23a207bc043004e 0xdc26e811f0c42 0x21406a80c901ce))) (q (q (w 0x24fc05082df025e 0x24942e18495032e 0x10c013809101ee 0x9e0218027171e) (w 0x1427b850d04d5 0x10e0d883ba806f 0xec2048c8710221 0xe1c1c18c3d0a6e)) (q (w 0x143411e81a3086a 0x58c13140c989ee 0x9c00280c910de 0xf2462a40c980ca) (w 0xffc3598c2681ef 0x8aa088cef10d06 0x146208cc06f040a 0x3de1fd840501ee))))))) (q (q (q (q (q (q (w 0xdfc05c85990191 0x143401380050ab6 0x9aa05cc0c909ee 0x47e28680c9800a) (w 0x19405c84c101bd 0x3a646ed84728173 0x2e404888a081bf 0x11c7b6409180ca)) (q (w 0x11d40888dcd058a 0x319c3b3877d092e 0x1ddc3b789210f26 0x226c1c78559120e) (w 0x11e2a7855f1422 0x102403c82fb0035 0x1f8c09781b10656 0x23c2099c5991b9a))) (q (q (w 0x74c272879307d6 0x19c75f8ddb0f82 0x93c1758f2b069e 0x4de2a7855f0de6) (w 0x228442f83810265 0x284407380650172 0x9c0028091008e 0x11e05c80651142)) (q (w 0x399c7d48a891a3d 0x1b1c12b84f7113e 0x203427b810f150e 0x152c46b889f0986) (w 0x24617385630ab6 0x244099c0bb1bf9 0x22141f788868123 0xf6432788c282a7)))) (q (q (q (w 0x43c27784ed0dba 0x130c1ab84f71cce 0x201a0b2c89f101a 0x43c4024173821e) (w 0xf640b9863b19b2 0xd1c12e851d079e 0x156c2b181651cd6 0x246048854b09ee)) (q (w 0x24820b2c5250999 0x4bc0b2418f86be 0x64e0aa828882cb 0x3bba0cec3d31d0a) (w 0x7b401141a186ae 0x1f9c1ab8f128047 0x2440998165035e 0x129c25680128267))) (q (q (w 0x4cc2a5819c82cb 0x17745b181928267 0x22c20c9c5210b62 0x974459863b1d06) (w 0x225428e860f07b2 0x12ac3d585e6836f 0xf4c0aa801303a3 0x74e0db83570a4a)) (q (w 0x16ac1ec8f3b01e1 0x233410a851d0b5e 0x64c12e81d31142 0x3c60db8229036e) (w 0x7420dbc5691005 0xf4c0aa801306ae 0x5560db85250a96 0x64c0aa8569101d))))) (q (q (q (q (w 0x4cc078854b036e 0x1fba078c0910a96 0xacc0d0413396b2 0x55402a8eb882ab) (w 0xe2c53d8133012e 0x2fc46b8b070956 0x148c0d983570b62 0x221c26483e2817f)) (q (w 0x2fc2ef84a50956 0x22e405fc5230366 0x4ce078854b0122 0x15020aac12f0999) (w 0x26844064193837a 0x2dba099c0f10266 0x2d9425580131b66 0x148c09988d71b26))) (q (q (w 0x152c04880f11172 0x3c62ad88628123 0x16bc312413390be 0x23b440641a18b56) (w 0x203473384d2836f 0x22e42ad8563113e 0x746048886d09ee 0x6fc2b48369113d)) (q (w 0x74e0e8809110da 0x20340edc523041d 0x24443681d103a6 0x218c2b187f883a3) (w 0x74e0e881790122 0x152c0e98dad0265 0x4ce04881d102f2 0x1fe42b48d5510bd)))) (q (q (q (w 0x744099819d02f2 0x4a048c54b0122 0x1dca099c57b0ae6 0x13920cec34f06c2) (w 0x138c38684b907b6 0x24447d41d189ba 0x31415889ea83a7 0x724141828500aa)) (q (w 0x12c40e08c7d0786 0x70633d8394818b 0x74e406835503a5 0x6a0f3c8fb11ad) (w 0x40c2d440d981b2 0x364089808c83eb 0x13dc733863102a6 0x3a8444f408d8986))) (q (q (w 0x399c0968fa881b3 0x57444f411389ee 0x27d2089c11302a7 0x22e20fbc2e91252) (w 0x399c096824702de 0x44c06d880d09ee 0x54a089c86d02a6 0x21b408981bf06d2)) (q (w 0x44c78b880c8227 0x3b6c04c862e8403 0x1c944d54099825e 0x18c6da84af0e66) (w 0x360c7cc86dd0386 0x2640b580e71856 0x80446b8b6f0bb6 0x28a46828bfb00be)))))) (q (q (q (q (q (w 0x13dc2618e671f52 0x4bc08983a3101a 0x17e40680d91172 0x18e0488acb03cd) (w 0xdbc78d4099825e 0x235c2d88e0f046a 0x44c1aa809903a6 0x26602f8523101a)) (q (w 0x230a0b5c0db00bd 0xd54048808d140e 0x44c0b5805f101a 0x26202fc80d01b2) (w 0xd5403140d981b6 0x4bc089805f101a 0x7343258cc680c7 0x5b418888c307b2))) (q (q (w 0x227c44380f3148a 0x4bc0318b790156 0x148c40683550122 0x26408980d900be) (w 0x53407f85a880bf 0x147c0a9406382a2 0x21b402f84d310da 0x360c265853e8133)) (q (w 0x235c0488a3881b3 0x121c44340f38132 0xa1c04a8daf1c76 0x20bc3f78085035e) (w 0x244097862f05ae 0x3ce079809900be 0x1f0430081cf0529 0xcec0d1843506ae)))) (q (q (q (w 0x13dc28f889f01e6 0x264467888b0122 0x6bc41787ee81e7 0x26402f809102aa) (w 0x3672048c8b901e6 0x6cc0aa40f38a46 0x246048805f0a46 0x280c46140ff81b6)) (q (w 0x264048851f011a 0x140c44f408d81fe 0x227c19188c30c96 0x26445c8091011a) (w 0x2fc5bc8754811b 0x17c04681db10da 0x122c116405f8122 0x15d4009408d8406))) (q (q (w 0x24651485af0342 0x13d202fc1a700bd 0x151c31640998d82 0x31205fc5ef0426) (w 0x18444e940c585ca 0x3fe1b586910432 0x221a089c67b0391 0x13840d641558dfe)) (q (w 0x5b62c98dcc82d7 0x2d20b7c16f036d 0x2d602f88ad0b26 0x31440d684431019) (w 0x22b40b780b51196 0x190467840b580be 0x2d605a886c82df 0x43c0a48085081d))))) (q (q (q (q (w 0x484666880d0362 0x22b40ae889f0b26 0x158c7aa41a180be 0x106440681970fde) (w 0x68446b816b0442 0x138402f88ad0b26 0x2da20d0c0b510da 0x6b62c88ab30c82)) (q (w 0xb6c1b98ab30775 0x6c40d688cb1e9e 0x235c2c88563101a 0x2d409081a110da) (w 0x1bcc388805f115a 0x5bc46541ad91ae 0x7fc39587570b0e 0x24c46e483990d9a))) (q (q (w 0x21b402f88ad035a 0x2d60d080b50242 0x68617280951f05 0x2d44368363036d) (w 0xcb42fe8128816b 0x28a0d6c5490426 0x37dc05a40a38206 0x8a0dbc0b506ae)) (q (w 0x2d1c05a40238a8a 0x22b20e7c05f115a 0x5220b6c05f02da 0x1fbc0d7808513f6) (w 0x232c200859302da 0x17c45681b704ae 0x5b60e7880d021e 0x222c0b6835713bd)))) (q (q (q (w 0x17c45680b5119e 0x5b45e3889e82db 0x2d40d1805f115a 0x16740ab8438816b) (w 0x5b609385a882af 0x6de0d980630bae 0x2d445c83f502a5 0x17c5e788ac839f)) (q (w 0x73418741d390da 0xb5c17481e7847e 0x8440e9862f065a 0xd540a780e70146) (w 0x14a42eb81b3101a 0x73c43680b51172 0x35340aa872a8403 0xb5c0f2823f064e))) (q (q (w 0x2c6c46b8b491be2 0x22b410088910c12 0x22e40e7886d00be 0x32ec2ee4155816a) (w 0x96c0af836d0b5a 0x6cc58d88d70c5e 0x49c17d80e5029a 0x16a40418103098e)) (q (w 0x17c456852902aa 0x73c43680b51172 0x55668a88c281cb 0x73c0afcb1b10d9) (w 0x5520f2c05f115a 0x4a411f8545039a 0x6cc0a48e6d0422 0x18bc16b8a51101a)))))))) (q (q (q (q (q (q (q (w 0x6b446581e511ae 0x39444f80b51172 0x11320aac05f115a 0x48458d88d704ae) (w 0x227c0e7886d02aa 0x55602f88ad01ca 0x221a036c45900d9 0xfe44978755013a)) (q (w 0x2034736841100da 0xcb416b823314a2 0x79446b862f0476 0x1f4041812705f6) (w 0x39444f81550b52 0x2d445c805f115a 0xc4c5a4845c80db 0x230a03ec529037e))) (q (q (w 0x1a3c357864b130e 0xd1402f88ad096e 0x235c0ae815e813b 0x2b2072c05f115a) (w 0x9dc04a8a0500aa 0x2b60bf80fb04be 0x14a407dca51113d 0x2d445c805f115a)) (q (w 0xd541c58d4482ab 0x6fc0de886d0fde 0x2d445c806d032e 0x2c74559855c82bb) (w 0x55422e8a830b0e 0x17c4568a51113e 0x2d445c880d02ba 0x13c436415d91ae)))) (q (q (q (w 0x1b4406815d009f 0x17c24c415d8fde 0x57406281d2839f 0x1b920aec0b51172) (w 0x9f414286c7152a 0x22440438f4f15de 0x2f642f38b8b059e 0x6fc54185d70626)) (q (w 0x2d445c806d02a6 0x266c0bb86ac83a7 0x123c24486231186 0x11741898d710b9e) (w 0x2d445c81bf1506 0x5dc072889e82ef 0x1fbc03a815503a6 0x1b43f7804f00da))) (q (q (w 0x13c062815e809f 0x17c45688d702ba 0x13e40680b51172 0x2d445c807d02a5) (w 0x69445b806c80fb 0x2034027807d10da 0xc4c5a48e2680fb 0x1fbc07d81bd0a52)) (q (w 0x2d445c88ad00fa 0x13e02f804f101a 0x13c48681cf10d9 0x1f646b80b51172) (w 0x664083853f09dd 0x12447a084ff0dba 0x6cc0b18433087a 0x38c294824b09a2))))) (q (q (q (q (w 0x190421340e5821e 0x221c6d988cb0802 0x124c2f18e57092a 0x230c4bb835881f7) (w 0x14a444f84b71afe 0x161c5a484ab0bce 0x22b403a82c101f6 0x2434436805f00da)) (q (w 0x13c0d9807d0926 0x28c207dc0b51172 0x30416e82d10552 0x2b4736814500aa) (w 0x330440c8887012e 0x124c07d87ef0962 0x13c03e81b3121a 0xe9a02ac0b51172))) (q (q (w 0x21b41ab806d0582 0x1f46a68381121a 0x22e402780550eaa 0xb7404e4097816a) (w 0x12946f880970fde 0x15e43aa889f1692 0x1f402a854b0aee 0x1b405a88b9009e)) (q (w 0x1566aa8092809f 0x175a036c17910c9 0x4a03ec1bd010a 0x26ac3994097895e) (w 0x13a04ecd4d0d26 0x16fc74e405580aa 0x16242c78cc2816b 0x12dc4c3806c8183)))) (q (q (q (w 0x296403640fb8ab6 0x17cc07d4153809e 0x17c018804f02a6 0x1542ad8a2b00aa) (w 0x18e207dc05f0062 0x13c02f80fb0452 0x3a145ec828882a7 0x296402741558a5a)) (q (w 0x5746ee806c82bb 0x54c02a804f054e 0x17c0188b1b00db 0x18d438c8d4282bb) (w 0x1b41ab81530dde 0x18e4027852d00aa 0x23120bbc05f01f6 0x3ec31c815d0c0a))) (q (q (w 0x5520aec04f00be 0x6cc29685e10b5a 0x20140d9844900a6 0xc40ae8cd914a2) (w 0x18e4027852d00aa 0x190438c805f01f6 0x54c036835702ee 0x3d74563404f80aa)) (q (w 0x60c19c40538802 0xd3c1758bb3071a 0x14430e40558de6 0x82c19440518c36) (w 0x116022830a80bf 0x224a036c1870311 0x3ee0278895004e 0x228445d80b9115d)))))) (q (q (q (q (q (w 0x229a0a9c04f000e 0x5d20aac8cd00ca 0x8b20aec3610cea 0x5de3798bc5016e) (w 0x5e63318dab1169 0x60e437806510c1 0x61e45180651175 0x13ba0c4c4ab0b05)) (q (w 0x130c28d84ed1c52 0xd8446e80448333 0x73e00284de808b 0x74e09882fb1bc1) (w 0xd020ecc5eb03b1 0x23c21141e583ba 0x2612047c49d0abe 0x1cea100c6f31702))) (q (q (w 0x3e4037874b02ee 0x21dc17680291e8e 0x75475f83090622 0xf12014c04f0c92) (w 0x1bcc0278bc5016e 0x3e61c58900816f 0x13c32481370f65 0x11d40368500826f)) (q (w 0x36ac09b8d271866 0x3400286f90b22 0x272036c04f0c92 0x2764bb864b094a) (w 0x3437c81370eed 0x2482103c04f0c92 0x71c0358075011a 0x2360278649169e)))) (q (q (q (w 0x2340ea8ebf0279 0x7745a78785040e 0x13c324800d1e3e 0x3f1422a408d8802) (w 0x13c00684731eda 0x81e3bc87950802 0x81c24e855f19d9 0x83e0278649000a)) (q (w 0x2d4066820519e1 0x1ecc75f855f0ac6 0x192400680050ab2 0x5ba05ac401009e) (w 0x92066caf318f2 0x19c27287c1175a 0x1ecc79582911cd2 0x10040278649001a))) (q (q (w 0x14c0908606804b 0x80403a81c680a7 0x2d3c04681d902fa 0x19240068f1f03ba) (w 0x3dc2033c401009e 0xa443e687110d16 0x9410387790856 0x19c200804f0c92)) (q (w 0x376c1f28efc804b 0x96012863b1672 0x23646280651149 0x1a1410189f90e35) (w 0x203c0328800838f 0x81600388a083b3 0x372a10ac55f1f39 0x32dc430421786a2))))) (q (q (q (q (w 0xee022803a8437 0x34022c4b70c29 0xab407c88ae843b 0xd5c45388a9000a) (w 0x21841fa821a81f3 0x3e6027863901f2 0x73c0aa422181b6 0x292444c4223809e)) (q (w 0x6fc403836906c6 0x554111886703b6 0x76e07c804f0442 0x3e40ed80db1165) (w 0x35cc041896a81b7 0x42c0fe406380c6 0x16a41508149047e 0x299c17c82fb0742))) (q (q (w 0x6b207cc32f065a 0x32f20edc0db1bce 0x7bc4a6820900ee 0xfd442380830bae) (w 0x7c2948213035a 0x5b42be41fd8a92 0x16142a48213035a 0x13dc37181db03fa)) (q (w 0x76e02780db003e 0xb409385a903dd 0x15241098257035a 0x7c02681db03fb) (w 0x5fa0edc04f01b6 0x7d40a84209977a 0xf541e5414d829a 0x7d6002893716a6)))) (q (q (q (w 0x300c0fa81b7100d 0x19ac4138c0504d2 0x231c03e87eb033e 0x13dc00f884f0a52) (w 0x76c45e80db1dd2 0x77c51041b7809e 0x1d7c3de83930d6e 0x19ac1348c0319d6)) (q (w 0x231c03e87eb033e 0x6dc2f983570a52 0x76c00f84f7109e 0x219a0cfc04f01b6) (w 0x76c427819f07ea 0x13c06d84f7003e 0x4bc2fd814e833f 0x76e26881fc836f))) (q (q (w 0x147c4fe80a3036d 0x1413581da836f 0xe8c309819f1562 0x68c2c980a483bf) (w 0x21416f84e6814b 0x6ec2c988d483eb 0x164422041bb8362 0x184c0cf81db03fb)) (q (w 0x6de0db886083b7 0x6b42be80831ae5 0x77c0ed81b70a92 0x7f40cf41ad8426) (w 0x73c43041b78c26 0x21bc6f288ae839f 0x184c0cf80071142 0x6dc0edc04f035a))))))) (q (q (q (q (q (q (w 0x6de0ed8613039e 0x2fc2be868f1d81 0x18d41098b5d01fa 0x1c45088af001a) (w 0x7f40db804f035a 0x18a05fc613033e 0x14bc1cd80fd8362 0x6dc05f88931ca6)) (q (w 0x184c0cf85bd0dc6 0x9c02781ad000e 0x13c309819f035a 0x21469487dc817f) (w 0xe8c25a41ad80d2 0x48474387dc836f 0x43c2c98ac71b9a 0x338a0e7c0bf10ce))) (q (q (w 0x1c4446c8ad70d66 0x1dc2b1808f13ca 0x140d681cf0ff2 0x2fc433840110d2) (w 0x175c0b6814c835b 0x17e43bf823e82db 0xc2c18480e7039a 0x16a409d8da0839f)) (q (w 0x39c18681e68277 0x76e197814f073a 0x140908021158d 0x76a010c5eb1926) (w 0x4ec010832d05d2 0x860b68b3903fe 0x50421284c71681 0x4a209dc0690b52)))) (q (q (q (w 0x165c08182ef0a8a 0x7b420b4103829e 0x4ec0818847026a 0x1dc01088650dba) (w 0x18e4294816d129a 0x365c4378401035a 0x8602780bf10ce 0x14463804b033d)) (q (w 0x292081c357017e 0x841ab80051562 0xcbc35e8ef4814b 0xeac1598381039e) (w 0x7fc0b681971366 0x100429483571672 0x9a42b58206826b 0x66c602828f13ca))) (q (q (w 0x1418e8e110322 0x1a2c27c413b86ae 0x39bc1ab81910b46 0x14cc23887670f8a) (w 0x4d40b6819704d2 0x4d655885290802 0x1ca41e380a30131 0x1acc2f583928133)) (q (w 0x4d2028c68100a2 0x40c05286390c7a 0x1faa010c04f0042 0x197c02988071c96) (w 0x138405f839902d6 0x48418c87f080a7 0x43c7298ac71b9a 0x233401083f50c72))))) (q (q (q (q (w 0x30446240a5817e 0x23c4f2854511b2 0x72c2b1836303ea 0x23342008005101e) (w 0x6c4052408f817e 0x1344029802d011e 0x14e01083f50c72 0x11dc2d4803f0035)) (q (w 0x3ba477d84e10b2a 0x2fc02780530c6a 0x1402540218042 0x12e1ab80211152) (w 0x14a439685d10131 0xafc67587bd00a2 0x30141d583b10702 0x5b43f28197104e))) (q (q (w 0x12c451852900fa 0x18f445488af06ae 0x13c05f802102aa 0x840db802110c2) (w 0x2fc08188668043 0x146679804e8097 0x155c0ee818b1cdd 0x10042d28b4f11f6)) (q (w 0x1dc00288690f12 0x2c6c294816d0366 0x14c58d8d9680a7 0x2fc02580510c72) (w 0x782025c021009e 0x131410583fd14d6 0xeec2a5854f06d6 0x5cc40384e110fa)))) (q (q (q (w 0xa6c50580eb0376 0x143a28c850702 0x14605f85910de6 0x10c197820b06d5) (w 0x2146e687ea8087 0x185a029c591017e 0x52427381270256 0xcdc0b981b100a6)) (q (w 0x18d477484e1199a 0x33cc02780bf00a2 0x12c1fa8639009e 0x22a4064404b8042) (w 0x5b2028c04b0042 0x14445185290f56 0x146025802106ae 0x394c6e681b50fc9))) (q (q (w 0x8438b8a0b1002 0x12c0288861067a 0x1b8c01988a08043 0x13c05f80210032) (w 0x12e13888988067 0x11431b4051918e 0xb9c2c8804f10be 0xcc01080bf00a2)) (q (w 0x18e458d8584808b 0x8402786e3008a 0x12c0cf40458066 0xcc01080bf118e) (w 0x102c02187fe8097 0x843a283811416 0x12c019859109c2 0x13c2c8821d008a)))))) (q (q (q (q (q (w 0x792021c04b0066 0xcc002863d0802 0x18e4026889b0096 0xce010804f0086) (w 0x59c02a8d610ef1 0x1bcc002838b1686 0x1594454804386ae 0x224c1ab85390e22)) (q (w 0x8400c88af0de6 0x11602780bf0066 0x101428980b30849 0x10c400184d900e2) (w 0xe143418269120e 0x154c31e8045190a 0x22a400287110aca 0x1bcc4498357114e))) (q (q (w 0x2fc0108019115e 0x22ba001c033009e 0x86c022c6390982 0x224c02780190006) (w 0xe05f80330042 0x114c1c5804311bd 0x1bcc1ab8caf11f6 0x130c087800a8033)) (q (w 0xb24301807a8017 0x43c1d083f70386 0x1b1c17c87a509d6 0x2a247388f490252) (w 0x165c6ae81470422 0x3ea40158a291a0a 0x9c28f84c3029a 0x13c03280bf0b7a)))) (q (q (q (w 0x382010c003025e 0x13c411f812914ce 0x1d84159802b8422 0x6cc0a789750216) (w 0x18c0cb8147129a 0x13c05f806509ee 0xce0108003025e 0x844094854501f1)) (q (w 0x13c03280d50ec2 0xaa021c003025e 0x4bc0278065001e 0x82c1d0402b8006) (w 0x132c58b815b0656 0x6ac458404b85f6 0xfa011c023047e 0xc1c068403f8a8a))) (q (q (w 0x22c42f58d130fae 0x7401181ff007e 0xacc015804b0fa2 0x65c0a189750756) (w 0x36c286812f0086 0xe2c28f889509ee 0xcc010852310c6 0x8e027800300ca)) (q (w 0x1942d481450095 0x8c001812f009e 0x3d3443140238066 0x268433587d48067) (w 0xc09781930716 0xac2e48bb6807f 0x217a015c0030422 0x2fc0158fa91d42))))) (q (q (q (q (w 0x16a2015c7f90006 0xc09780bf0cce 0x10c01f802a8087 0x148c01080230066) (w 0x8400180230066 0x65c0738a0c8047 0xc0978edb029e 0x148c0d980628057)) (q (w 0x13dc0278021030e 0x147c015403f8006 0xbec50e85a91142 0x13c001806505d2) (w 0x148c0c9402b86aa 0x36dc0d281870fe2 0xac19583810756 0x60c01f81d906aa))) (q (q (w 0x13c03284f70046 0x36a011c003025e 0x13dc02780210c7a 0x3ea2010c0230006) (w 0x2fc027802709d2 0x1422011c0210006 0x200c1d184d71d42 0xc05f84f701fa)) (q (w 0xcd4140402b8042 0x8c0158d4f0b52 0x3b6a011c003017e 0x8400181bf0086) (w 0x277440140238046 0x842708ea11a4a 0x147c29180fb004e 0x13c001802309ee)))) (q (q (q (w 0x43c2e280ca8007 0x39c731818e8043 0x842ec80a10ff2 0x16ec738811b0a62) (w 0x161c00180050f4a 0x219c00781c70222 0x13dc28680650bee 0x130c6ae804f0006)) (q (w 0xdc5148587025e 0x1f740f98aa2801f 0x1e947388dcd0bb2 0x3c4fe80a30b0e) (w 0x130c5148d5d006e 0x3e027812f00ca 0x3c05c826b10bd 0x13c27b850d000a))) (q (q (w 0x7cc0d784b2801f 0xe2c01982750fce 0x3c4318003025e 0xc15a8388801f) (w 0xc002809a8043 0x13dc011c1a30a1a 0x60c02780651176 0x3e02784f7001e)) (q (w 0x13dc28680c902a5 0x3c28f80b910be 0x3d8400c4027809e 0xc27b81530a1a) (w 0xce1ab88628057 0x1de44fa83db02cd 0xcc010830b170a 0x1434002808b1d6a))))))))) (q (q (q (q (q (q (q (q (w 0x218c1c588950006 0x3c28f8153004e 0xa4426d403389ee 0x59c35a840d0792) (w 0x1c8438e85a70b3e 0x29c439f82990f36 0x89c117897b00de 0xd4c1a583a5060e)) (q (w 0xe2c001850d000a 0x257a01bc0f501da 0x8400c403f80de 0xcc01580370087) (w 0x13dc43181530a1a 0x3c28f8027112a 0x3c9c0568086801f 0x2fec6ae81991716))) (q (q (w 0x130c005857701c6 0x6cc291814b0006 0x2cb419080128017 0x62013c1b30a46) (w 0xd5c01084f70a1a 0x2de413c80128033 0xd5c78987f101b2 0x2ac02780650006)) (q (w 0x3c0d98523025e 0x148c25940218032 0xae085800f0366 0x3c4c00140218042) (w 0xde1ab80428067 0x232021cf7f0005 0x3a8445080911392 0x13dc0ec80650006)))) (q (q (q (w 0x148c09780ab009e 0x13c27b81d906aa 0x66010800f0032 0x1b4c0b083430661) (w 0x164405851502f6 0x2ac00a80f300b6 0x148c2de894d0296 0x32a46ae4021825e)) (q (w 0x148c6ac89f70a96 0x6400785bd129a 0x21c001404b825e 0x14609785230296) (w 0x219c08c81770721 0x12c2a58b79060e 0x148c00e8d5913ee 0x3c2de894d10d2))) (q (q (w 0x21bc034817d025e 0x13c00180650032 0x16bc405401d8692 0x6c0288e8d004e) (w 0x2ac1a48021003a 0x2c42f85230296 0x3c2de894d025e 0xddc5d7400b8032)) (q (w 0x23d428a82830da6 0x5402d80590042 0x4bc291814b0156 0x152c00785bd129a) (w 0x21bc379800b0e22 0x5602780650032 0x46008802f11e9 0x9c59681710159))))) (q (q (q (q (w 0x6c0288f9f02ca 0x1c442a580150022 0x19443786f30016 0x148c0a580ab009e) (w 0x642de894d025e 0x31843d7400b801e 0x1403a81770ef2 0xac00540118006)) (q (w 0x217c04880dc8017 0x1fe400180771d42 0x4bc05580190016 0xc324800f0a46) (w 0x2e2c0a7400b809e 0x1e9473880a30bb2 0x130c514812d1aba 0x21a007c12f0a3e))) (q (q (w 0x2ae40a8895b018a 0x142a00ac1bf0a46 0x1ffc6e681b1008e 0x2e437989610b32) (w 0x13dc2de800f02a6 0x66005804f00ca 0x113c428803f0471 0x140088c1d0ee6)) (q (w 0x5f46308ddd0de6 0x1392008c00300ea 0x1ecc795859f0aca 0x31840be80111766) (w 0x377423f800500ea 0x3a6460e40118006 0x7dc5d9887d0d06 0xc23f8005190a)))) (q (q (q (w 0x59c0388906803b 0x1594289806b1242 0x862cf85a7000a 0x1ecc07b8b4f1241) (w 0x167c0108faf042e 0xb9400e85870b4e 0x11fc6ee80110fce 0x14340978003000a)) (q (w 0x2c7508d2509ee 0x4602780651176 0x30cc26285650f65 0x133c3b0401d800a) (w 0x22c40a485ef0c96 0x740bb80b700d2 0x237c59885a70b3e 0xb6c1b983bb0702))) (q (q (w 0x444598f4f04ce 0x2c692812f0006 0x19445d8ea11006 0x1940078895009e) (w 0x5400c800b009e 0x1924097800b0006 0x3d1a005c04f0006 0x1af417683e50836)) (q (w 0x7546ed88770622 0x153c0ca400f8006 0x1b41008cef1b96 0x1bcc001800500ce) (w 0x1af474b40118df2 0x1f1c3b986891d32 0x35ac00280670002 0xc46f838d190a)))))) (q (q (q (q (q (w 0x1af474c820e802b 0x660b78299016a 0x7600589970969 0x5f4176806f0179) (w 0xf5c23980df120e 0xe041c783bb0692 0x6c42cc8a1101d6 0x4dc04486f31002)) (q (w 0xb940028003096a 0x8c430801d0fca 0x7626885f30016 0x37341c08fb10fc9) (w 0xa42cc8a110692 0x134400e88a502ba 0x21840d884b51152 0xc00580231002))) (q (q (w 0x740228892803b 0x2c31c80230112 0xbfc02c8a32803b 0x1f2429f874916ca) (w 0x41c6b986d3059e 0x1b741f683f309de 0x2c2de833d0366 0x14a42bb80e3021e)) (q (w 0x13c2bf80028043 0x9c01088a4804f 0xcf443088010a52 0x86005801d0b7a) (w 0xcf443088a9006d 0x1c00e88290b7a 0x76005804f0042 0x6f418940219342)))) (q (q (q (w 0x844578e270806 0x14a400e80430fca 0x8600580230c72 0xcf400e8a0b0969) (w 0x86010800b10c2 0xd8c0108ea31125 0x3cea00ec00b003a 0x392010c6dd0196)) (q (w 0xc12011c577094e 0x864244848d141e 0x25dc460854d0952 0x144ef40278d1a) (w 0x2ac4005863906ae 0xa6001801d0746 0xad401286230fd5 0xcc41c083a90582))) (q (q (w 0xbfc02d805904ce 0x6c01186d30e92 0xfcc79d84ef08ca 0x38c2bb81070196) (w 0x2ac4002810f0366 0x13c00e80030746 0x1b74014852906ae 0xae1ab80328047)) (q (w 0x112418985810025 0x4c01b880e8027 0xac12a87d50962 0x14a41d18ab10046) (w 0x3c4c3f440238052 0x14a42bf802306ae 0xae0148003009e 0x12c40098b1b1189))))) (q (q (q (q (w 0x8c40281b30056 0x7401485290afe 0x1d22011c003009e 0x119400d86d31ede) (w 0x1b741f9810709de 0x38c0878529009e 0x6ec4cf40298aee 0x742c98dcd0fba)) (q (w 0x164407580108057 0xbf2008c01d0de6 0xf6421381230802 0xc57484a100ea) (w 0x8c015402f803a 0xce00586390057 0xeec0d081c10391 0x236435e8e98806f))) (q (q (w 0xc00e8005004a 0x233432580fe804b 0xd241b5828b004a 0x21bc0168c21006e) (w 0x2bc027801d001a 0x207a012c011035e 0xc56388d90032 0x9c17e4019803a)) (q (w 0x640d7800b004a 0x267c43440198be6 0xcc2c981af0032 0x2c31c8023003a) (w 0x961018b388033 0x26c42dc82d10c65 0x1d5c39687010dfe 0x121c09940278d1a)))) (q (q (q (w 0xce04a82dd02fe 0xa2c012802705f9 0x6bc2c983cb033a 0x7410f800d001e) (w 0x2c02786390006 0x56403480730066 0x3c4378ebf0692 0x34432801103aa)) (q (w 0x13c00e8bd3021e 0xac0d780af0006 0x8c00586390032 0x640da802a8033) (w 0x203a00cc00b0c72 0x964048011005e 0x441728419101d 0x943ea88090ff2))) (q (q (w 0x6400586390dba 0xd2454140118046 0x6ec0088805001e 0x2c31c80190ff2) (w 0x8c027801d001a 0x21bc60b85de8023 0x841c08b65094a 0x43c3c485290052)) (q (w 0x4401a857701c6 0x82200cc04f0046 0x34432800f0692 0xd400c801d009e) (w 0x13c08780e30aee 0x3e01180110f12 0x203c00cc9590a0d 0x7422e8587002a))))))) (q (q (q (q (q (q (w 0x1e243fc88090a52 0x3e00780230022 0x1cfc6ed83eb1645 0x1e4407780e905d6) (w 0x10c43d08a6d1242 0x15840c28b5f056a 0xd540d48ab1168a 0x3400283a30272)) (q (w 0x2c31c800f0006 0x187a008c04f003a 0x86200820f0406 0x85c5588a9510ce) (w 0x1acc13686710f66 0x21947f181cd12c2 0x2c31c8563140e 0xc007816300ee))) (q (q (w 0x83a008c011003a 0xe643f580cd0406 0x1fa43f886dd19fe 0x2eec7258a0b0022) (w 0x1ecc10b8363140e 0x3f8c0e6826d0ce2 0xc00586390ac6 0x72011c01d001e)) (q (w 0x2332010c0030042 0x2c4012c8c5152a 0x19c450580110046 0x847f181cd04da) (w 0x85c3d989610d66 0xd8c5dd8563140e 0x2c31c8003001e 0x6145fe84728023)))) (q (q (q (w 0x14e42b5803b02d2 0xd8c00187f711f6 0x42b58b548043 0x30f4338877308ae) (w 0xe0c01283870576 0x1409d8e13063a 0x2eec00885291392 0xb4001800f06c6)) (q (w 0x84027801d001a 0xd8c00885291392 0x1faa000c00f0006 0x4429489c90276) (w 0x10c00183631776 0x4a010c00f003a 0x8e29481bd0962 0x8c3f4809d0041))) (q (q (w 0x272400580430002 0x3c1b180110a52 0x169400a40018006 0xd8c5dd8015803a) (w 0xf646c44021801e 0x100446c84250d7a 0xd8c00e80110a52 0x44c1ee4027801e)) (q (w 0x1a42c38027004a 0xb40df85d708ba 0x2724006802110de 0x3c1b180110a52) (w 0x40278003003a 0x8400a88c48043 0x2eec00885291392 0x86001800f06c6))))) (q (q (q (q (w 0x161c6c48fbf0bb9 0x109c01383d9092a 0x1f742008075084a 0x44294800310ce) (w 0x960078363003a 0x6629481bf0031 0x64432809d0049 0x2c00080210046)) (q (w 0xd8c00885291392 0x2282000c003001e 0x444d8007002a 0x1924027801d001a) (w 0xb82000c04f0006 0x4540328003825e 0x4447400b8002 0x460008038801f))) (q (q (w 0x1514106844b06f5 0x131200ac2f50002 0x662a5854f014e 0x2f9c57080150629) (w 0x12f42ab8156802b 0xbdc084831a803b 0x15ac76f40218002 0x131431e8e6e8047)) (q (w 0x5e410a854f0eda 0x3ac2e38b5f0df2 0x1bcc2de85911b56 0x4540048014804b) (w 0xa00ac0010a0a 0x42001c001022a 0x3ac00c400b8016 0x1be42c88cf311f6)))) (q (q (q (w 0x45432486f31b56 0x66000809f0692 0xb454d85ff085d 0x1cbc61181f10032) (w 0xbcc26886df0012 0x5400286390002 0x33a005c00b09ee 0x2c000852903f6)) (q (w 0x400a86df01ae 0x7bc640884a8017 0x562a282110482 0x22b40048bcf10d9) (w 0x2c08a8ae50006 0x2182005ca590002 0xc5a00cc0010012 0x418d40278002))) (q (q (w 0xae000831e8053 0x402017c0010629 0x408440338002 0xde000811c806b) (w 0x1b8201cc0010db5 0x436f403b8002 0x10e00082f2807f 0x2572022c00103e1)) (q (w 0x44e840478002 0x13e00088e68097 0x143a028c0011305 0x44f640538002) (w 0x16e0008a9880ab 0x26ba031c0010cdd 0x45e040678002 0x1ae0008be880d3)))))) (q (q (q (q (q (w 0x306a036c00117ed 0x4611406f8002 0x1ce0008c3080e3 0x28f203ac0011881) (w 0x457240778002 0x1f60008c7680f7 0x182042c001124d 0x431440618002)) (q (w 0x22600080d6810f 0x1cba045c0010389 0x44d6408d8002 0x246000845a811f) (w 0x255204ac00108f9 0x408240998002 0x2760008ace8137 0x452050c0010219))) (q (q (w 0x423440a58002 0x2ae0008116814f 0x1202056c0011a15 0x428240af8002) (w 0x2600080088163 0xa92024c0010091 0x40f440b38002 0x1fe000807e816b)) (q (w 0xdc205bc0010371 0x40f140b98002 0x2fe00084f2817b 0xed2060c00103d5) (w 0x416c40c58002 0x27e000809e8193 0x17fa065c0010be9 0x42d040cd8002)))) (q (q (q (w 0x346000860c819f 0x162a06ac0010461 0x415c40d78002 0x34e00080d281b3) (w 0x118a00bc001002d 0x19b424f40018002 0x36e3d7899902ea 0x2cc41a6835b077d)) (q (w 0x6a06ec90111be 0x12ec02440ab8156 0x38f42278bdf03a2 0x358434180db0aca) (w 0x1263798b3111be 0x22e206dc205113d 0x1c45740df830e 0x7c06f40e1915a))) (q (q (w 0x3960c1886c81c7 0x6a074c0071051 0x2c401f8071018a 0x5606480b1002a) (w 0xfc00084851be9 0x122058c07f0086 0x6041c588b30c92 0xd7400284f70a1a)) (q (w 0x323c37985f30602 0x2c47b08bfd0112 0x3752024c01500fe 0x305c0218071180e) (w 0xfc00080cd0702 0x1261d18049018b 0x2841d5835d03b1 0x35cc00080870702))))) (q (q (q (q (w 0x1fc1d1803f00e2 0x1112024c4f70092 0x1c444880870142 0x12405883a3007e) (w 0x30c25480968163 0xd7464082831a92 0x17402c880d008e 0x6c05080451c76)) (q (w 0x1ec05c8c0700ea 0x1c44488001019a 0xe8c00a8043007e 0x12405888d700fe) (w 0xfc1c08000807f 0x2c6c008403f992a 0x30dc06d4045807e 0x164c03f800b008a))) (q (q (w 0x12601f80110c72 0x164c0248c370125 0x4403f800b0c72 0x2c6c06d4049807e) (w 0x16601f80110016 0x1ec07380a10e8d 0x164026804511ae 0x1814024803f0022)) (q (w 0x2442f403f8092 0x12601f800b008b 0xfc00486fb10c5 0x312024c049000a) (w 0x4600880490012 0x219c436863f0c6d 0x22400584f70012 0x392005c03f002a)))) (q (q (q (w 0x44005803f0012 0xa2005ca590016 0x4601d8037016a 0x6c01a8131010d) (w 0xec02180d10022 0x225400188a2802b 0x2182014c717023e 0x1c5c014885f0006)) (q (w 0xd0c05e82648053 0x6c0198069005e 0x63440140338196 0x22c40688033009e) (w 0xd600580c10002 0x24403c843f0035 0x4bc05081af0812 0x200a01fc0c10002))) (q (q (w 0xb043f3803f1bf2 0x41c08035075e 0xa438b811f00fe 0x218c42d86fa806b) (w 0xca01ac029006a 0x30400080d115ea 0xfc72d87ee8093 0xfe00580491186)) (q (w 0x21b401f8aeb1019 0xa401a88b90e2e 0x21d445485428053 0xba014c02910c2) (w 0xd600d8037016a 0x2f405a81d30035 0x21401a403781a2 0xfe04d80aa806b)))))))) (q (q (q (q (q (w 0x23a014c0090051 0x28ec049404d8176 0x128c0d3802880b3 0x1fc01240298052) (w 0x11044334025800a 0x962c8802519e6 0x1762c8820b142d 0xcfc197806b0545)) (q (w 0x174132806700ee 0x35c04f80550ada 0x176021803b014a 0x1fc02e8a01113d) (w 0x96014802510da 0xca202ec0430a75 0x1644033820b1566 0x385440240698086))) (q (q (w 0x14ec403406b8016 0x1a4021806b1c2a 0x219a034c25d0b22 0x1644034886500ba) (w 0x94005825d0052 0x16477f82a680bb 0x17401485910126 0x323c0544025804a)) (q (w 0x164437980eb0df2 0x14014817900fe 0x19c414f8f5280bb 0x5d4020806f1b6a) (w 0x19c1a481f9158a 0x10c04f808d00aa 0xa6c3fc808b0a96 0x237c04a8c850702)))) (q (q (q (w 0x1402e8869014a 0xec01480250b22 0x191431b40418016 0x1a6005886510da) (w 0xa427b804100ba 0x2e8c0534041804a 0xe4028805503f2 0x16a028c00b0086)) (q (w 0x10c05f8051032e 0xe42c8852b014a 0x9602080250052 0x219a01cc04100b2) (w 0x9401c885f1dfe 0xa42c8804104ba 0x7e014801f0012 0x20142c380a1015d))) (q (q (w 0x148c03f8df911be 0x2c0008381003e 0x9600588a501a6 0x2c0128b1b01a5) (w 0xa654b801a804b 0x167c06e80811241 0x2cc446f8bc508f6 0x1dc45fe838b12ea)) (q (w 0x1403f80250de6 0x2846c540398a1a 0x4bc44f84450083 0x7c29187170006) (w 0xe601c8031034e 0x217c020818d0ff1 0x242918003025e 0x64012801f0e2e))))) (q (q (q (q (w 0x69c43640038072 0xe400c80030012 0x6600480488007 0x24201ccb1b0005) (w 0x10c06b80cf108e 0x161429480a50de6 0xe427b801f0012 0x240af40418006)) (q (w 0x243fc40498006 0x8e339802280a3 0x7ea02cc00910d1 0x9bc09e405b8076) (w 0x3cb4115405d8bd6 0x1ddc39e8a7103ae 0x1ae425f812504de 0x131423a84fb0a02))) (q (q (w 0x2ecc642801d00ba 0x16400285a51ad6 0x9400186450046 0x10400f805b00a2) (w 0x24034401d8072 0xc02084f7003a 0x7c03e80490072 0x76004886c8007)) (q (w 0x11200fc0b5027d 0x35401a4023813e 0x22bc6b9862e804b 0x54052801100aa) (w 0x5600180430076 0x54003801901c1 0x285200ac0030746 0x21a00cc01b00c6)))) (q (q (w 0xec00880a50ada 0x3b9400640358086 0x5401a80db000e 0xc00586130746) (w 0x10c1cf805e802b 0xec05180188073 0x2f409f80468033 0xcb419480570e66)) (q (w 0x4403380190422 0x6601c80430076 0x1fc00083cd0065 0x5446b803901a2) (w 0x235c00c80e10006 0xe8c30985f1002a 0x19c00b0006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1761470),(1,127),(2,67),(3,17114497145),(4,193),(5,229),(6,66527433515093),(7,14295769245),(8,117109934825512),(9,9408852906269581377696),(10,1116959234954108968),(11,17114603735),(12,1148542164089176104),(13,9798992004),(14,16643981376),(15,7047507499508877533224),(16,134154714120339),(17,12617154624),(18,117110941466664),(19,134153036513444),(20,972869339471560836),(21,11611119749),(22,139649050722388),(23,12617810068),(24,14362280022),(25,1116949338208608296),(26,14295760936),(27,118210453348392),(28,17114193960),(29,2007253),(30,262472607214889259379244498976),(31,10537312390),(33,179),(35,16376103076),(37,864795043981426716),(38,2039848),(39,12685000861),(40,10469507100),(41,12953559214),(42,134152365383828),(48,17114341511),(50,17114521721),(54,118761685516435),(57,66527232270421),(58,1360022),(62,2040033),(63,532513),(65,9195003944),(70,1745060),(73,16711843924),(76,15101288661),(78,468429893093990468),(79,1745084),(80,1286293),(82,1745045),(86,123709554827397),(89,16845750420),(91,123709823844565),(92,17114521772),(94,11611185192),(99,140203169161404),(101,12617556008),(104,14429511720),(105,15301640256),(106,12953559080),(108,140203236270120),(109,136353669955668),(111,1117015861346697302),(112,1117010369560166486),(113,136354475262048),(116,1013427578130645113),(120,1008911875889078336),(159,7047507506656709771304),(196,15101280465),(198,66527232172061),(211,2040023),(264,11208286248),(265,15503515688),(299,17114652712),(355,106114751782952),(382,126450682822684),(508,125358554259588),(526,8117504253867792375965),(602,117656200593472),(694,1237124),(695,7010555472814518886440),(760,15436906723),(796,15034138720),(921,17114325164),(1096,136349576364152),(1253,140203236147375),(1357,140199679328406),(1358,9150620980291507626071),(1377,9150287688079283757138),(1391,140204511650014),(1411,123708816728197),(1437,6510329885),(1444,9408956494009484279928),(1451,1144039658134085701),(1501,876604),(1588,55531511930965),(1667,91816133959767),(1668,855781792648306775),(1672,9150598488138068492316),(1706,2040021),(1718,292768063391268881),(1778,53332153114689),(1784,17114579116),(1805,46733808115741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753348 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x230c4488d0700e9 0x13c56140418016 0xe446180410196 0x6406d8033096e) (w 0x184c2f8801511ae 0x5600580030746 0xc4668035000d 0x20c00f80ca8067)) (q (w 0x84c19683290ada 0xe8c00a80430066 0x6c02b813e803f 0x10c01d8021004e) (w 0x235c12b88ca804f 0x1340018015003e 0xb1c1cb856e802b 0x8400d80530422))) (q (q (w 0xb401d8011008e 0x10c00a886f01b6 0x1cc46b401b8006 0x2c001801b118a) (w 0xfc0c6880e803f 0x34401b80d5005e 0x134400f88bb01d2 0x21bc46b88c50036)) (q (w 0x6e0058003002a 0xcb439980bd004d 0x10c00882130652 0x6403080248023) (w 0x6c06d80110be2 0x31a008c0030016 0x1c43680d901aa 0x5400d801109a2)))) (q (q (q (w 0xb40464011809a 0x6600188a1002b 0xf200ac0030029 0xeac15d82b51776) (w 0x1404f83490762 0x1b8c071801100fe 0x13c40640058006 0x171c46585631396)) (q (w 0x2e401885931a12 0x9f407188c30e66 0x10c046809f1aaa 0x14001800b00fe) (w 0x342417e4005802a 0x8c025839f1396 0x34c0218163001e 0x2cec028400f8016))) (q (q (w 0x38c25a8593001e 0x1400a86e300ca 0x355400e400f8006 0x36a002c005001e) (w 0x1600180050126 0x3e001807d01b5 0x2dc6f885d10025 0x26429480550312)) (q (w 0x3c01d8043014a 0x1344002c0050032 0x37c5ab809c801f 0x235c4628645001a) (w 0x2c0088003000a 0x2b403680288027 0xe046b687f1037a 0x1fc097800100ea))))) (q (q (q (w 0x34070886f0a46 0x4c46b88c50c8a 0x1400780110006 0xf8404e40018016) (w 0x1c45c88c30c8e 0x2c0078011000a 0x400b800d8002 0x2b7c54e80748023)) (q (w 0x96401580b31122 0x28400388c31be2 0x2a6a009c00f0016 0x15e41fc8891083a) (w 0x4c5a484ab160e 0x2c0078043000e 0x34001800f01c2 0x3442001c0110002))) (q (q (w 0xf8400880031c36 0x400388c310da 0x2c0078005001a 0x18e2001c1a70003) (w 0xc37180311bca 0x31a2003c0050002 0xc430886501e2 0xe0058005000e)) (q (w 0x24001807d0001 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h62 h64 h76 h81 h91 h92 h100 h120 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u126 := (R u62 Z3158 62)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3951,(R u1 Z3 1),(R u1 Z3 1)⟩,Z942,(R u36 Z1773 36),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z179,Z4089,Z179,Z179⟩,(R u85 Z1109 85),(R u101 Z1985 101),Z2806⟩,⟨(R u76 Z488 76),Z1293,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u15 Z727 15),Z1553,(R Z2379 u126 126),Z3551⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4003,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,(R u36 Z1831 36),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z298 u69 69),Z4123,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R u36 Z2029 36),(R u120 Z2891 120)⟩,⟨Z512,(R u91 Z1378 91),Z2255,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z786 15),(R Z1603 u79 79),Z2399,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4033,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1037 u92 92),(R u101 Z1898 101),(R u36 Z2657 36)⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,Z1199,Z2086,(R u121 Z2931 121)⟩,⟨(R u76 Z602 76),(R u85 Z1482 85),(R u101 Z2307 101),Z3328⟩,⟨Z823,(R Z1656 u128 128),Z2439,Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨(R u65 Z447 65),(R u120 Z1226 120),(R (R Z2142 u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R u62 Z1518 62),Z2344,Z3493⟩,⟨Z908,(R u36 Z1726 36),(R Z2484 u128 128),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3955,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z962 u27 27),Z1783,Z2589⟩,⟨⟨Z247,Z4094,Z247,Z247⟩,Z1128,(R u101 Z1995 101),(R Z2829 u56 56)⟩,⟨Z495,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2203,(R u62 Z3168 62)⟩,⟨(R u15 Z731 15),Z1562,Z2383,Z3604⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1012 u148 148),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2639⟩,⟨⟨Z333,Z4127,Z333,Z333⟩,(R u85 Z1167 85),(R u120 Z2047 120),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u76 Z542 76),(R (R (R u91 Z1389 91) u92 92) u123 123),(R u76 Z2262 76),(R (R Z3259 u123 123) u128 128)⟩,⟨Z793,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2403,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4039,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1041 u92 92),(R u37 Z1906 37),(R u36 Z2667 36)⟩,⟨⟨Z405,Z4149,Z405,Z405⟩,Z1214,(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨(R (R u76 Z612 76) u92 92),Z1500,(R u101 Z2317 101),Z3390⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),(R (R Z2459 u64 64) u176 176),Z3823⟩⟩,⟨⟨⟨Z141,Z4073,Z141,Z141⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z465,Z1235,Z2160,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨Z684,Z1527,(R u62 Z2348 62),Z3501⟩,⟨Z923,Z1732,Z2488,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3981,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z970 91),Z1809,Z2593⟩,⟨⟨Z284,Z4102,Z284,Z284⟩,(R u21 Z1132 21),(R u101 Z1999 101),(R u120 Z2839 120)⟩,⟨(R u76 Z499 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2217 u123 123),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z743 15),(R Z1575 u27 27),Z2388,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1016,(R u37 (R Z1888 u5 5) 37),(R Z2645 u123 123)⟩,⟨⟨Z363,Z4133,Z363,Z363⟩,(R u85 Z1171 85),(R u120 Z2057 120),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u91 Z554 91),(R (R u91 Z1393 91) u123 123),Z2276,Z3317⟩,⟨(R u76 Z815 76),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2414,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1049 21),(R u37 Z1911 37),(R u120 Z2680 120)⟩,⟨⟨(R u1 Z414 1),Z4157,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1218 120),Z2117,(R u121 Z2943 121)⟩,⟨(R (R u76 Z616 76) u92 92),(R u62 Z1510 62),Z2333,Z3418⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),Z2465,Z3866⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4081,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z2753⟩,⟨Z477,(R Z1256 u27 27),Z2167,Z3105⟩,⟨Z705,Z1538,Z2359,Z3519⟩,⟨Z927,Z1757,(R Z2537 u81 81),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z980 91),(R Z1814 u100 100),Z2613⟩,⟨⟨Z289,Z4117,Z289,Z289⟩,(R u21 Z1142 21),(R u36 Z2018 36),Z2850⟩,⟨Z503,(R Z1337 u92 92),(R Z2222 u123 123),Z3231⟩,⟨(R u15 Z779 15),(R u91 Z1586 91),(R u15 Z2392 15),Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4027,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R u101 Z1892 101),(R u36 Z2650 36)⟩,⟨⟨(R Z375 u136 136),Z4138,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1190,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨(R u76 Z595 76),(R Z1470 u157 157),(R u37 Z2287 37),Z3322⟩,⟨Z819,Z1646,(R Z2430 u79 79),Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u101 Z1932 101),Z2688⟩,⟨(R u65 Z440 65),Z1222,Z2135,(R u121 Z2975 121)⟩,⟨(R Z643 u5 5),Z1514,Z2340,Z3475⟩,⟨Z901,Z1712,Z2472,Z3900⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4085,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1105 85),(R u37 Z1971 37),(R u120 Z2791 120)⟩,⟨(R Z481 u12 12),(R u121 (R u91 Z1274 91) 121),Z2181,(R u57 Z3117 57)⟩,⟨Z719,(R Z1549 u126 126),Z2370,Z3525⟩,⟨(R Z932 u81 81),(R Z1762 u100 100),Z2560,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3952,(R u1 Z6 1),(R u1 Z6 1)⟩,Z943,(R u36 Z1774 36),Z2583⟩,⟨⟨(R u76 Z181 76),Z4090,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1110 85),(R u101 Z1986 101),Z2823⟩,⟨(R u76 Z489 76),Z1294,(R (R Z2196 u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u15 Z728 15),(R u15 Z1556 15),(R Z2380 u126 126),Z3559⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u15 Z305 15),Z4124,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1158 85),(R Z2035 u56 56),(R u120 Z2892 120)⟩,⟨(R u15 Z525 15),(R u91 Z1379 91),(R u76 Z2256 76),Z3253⟩,⟨(R u15 Z787 15),Z1606,(R u15 Z2400 15),Z3668⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,Z1038,(R u101 Z1901 101),(R u36 Z2661 36)⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,(R Z1205 u56 56),(R u121 Z2093 121),(R u121 Z2932 121)⟩,⟨(R u76 Z604 76),(R u85 Z1487 85),(R u101 Z2310 101),Z3352⟩,⟨(R Z827 u79 79),(R (R Z1657 u92 92) u128 128),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),(R u101 Z1938 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨(R u65 Z449 65),(R u120 Z1227 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3052⟩,⟨Z671,(R u62 Z1519 62),(R u62 Z2345 62),Z3495⟩,⟨Z920,(R u36 Z1727 36),(R Z2485 u128 128),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3956,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z967 91),Z1785,Z2590⟩,⟨⟨Z258,Z4097,Z258,Z258⟩,Z1129,(R u101 Z1996 101),(R Z2830 u56 56)⟩,⟨(R u76 Z496 76),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2205,(R u62 Z3178 62)⟩,⟨(R u15 Z733 15),(R u15 Z1563 15),Z2385,Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4019,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1873 37),(R Z2641 u123 123)⟩,⟨⟨Z336,Z4128,Z336,Z336⟩,(R u85 Z1168 85),(R u120 Z2051 120),(R u120 Z2908 120)⟩,⟨(R u91 (R u76 Z546 76) 91),(R (R (R u91 Z1390 91) u92 92) u123 123),(R u76 Z2265 76),(R (R Z3260 u123 123) u128 128)⟩,⟨Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2409,Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R u120 Z2674 120)⟩,⟨⟨Z406,Z4151,Z406,Z406⟩,(R u120 Z1215 120),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨(R u76 Z613 76),Z1501,Z2329,Z3412⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3824⟩⟩,⟨⟨⟨Z147,Z4074,Z147,Z147⟩,(R u21 Z1078 21),Z1957,(R u101 (R u85 Z2742 85) 101)⟩,⟨Z466,(R u57 Z1242 57),Z2164,(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨Z690,Z1529,(R u62 Z2349 62),Z3505⟩,⟨Z924,Z1737,(R u57 Z2490 57),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z971 91),Z1811,Z2594⟩,⟨⟨Z285,Z4114,Z285,Z285⟩,(R u21 Z1133 21),(R u101 Z2000 101),(R u120 Z2840 120)⟩,⟨(R u76 Z500 76),Z1322,(R Z2219 u123 123),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R (R u15 Z745 15) u143 143),(R u91 Z1580 91),(R u15 Z2389 15),Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,(R u101 Z1889 101),(R Z2646 u123 123)⟩,⟨⟨Z371,Z4134,Z371,Z371⟩,Z1182,(R Z2059 u100 100),(R u57 Z2923 57)⟩,⟨(R u91 Z558 91),(R u21 Z1449 21),(R u37 Z2278 37),Z3318⟩,⟨(R u76 Z816 76),Z1634,Z2416,Z3757⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4044,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1050 21),(R u37 Z1913 37),Z2682⟩,⟨⟨(R u1 Z415 1),Z4160,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1219,Z2122,(R u121 Z2944 121)⟩,⟨(R (R u76 Z617 76) u92 92),Z1511,(R u62 Z2335 62),Z3420⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),Z2466,Z3868⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4082,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u62 Z2770 62)⟩,⟨Z478,(R u121 (R u91 Z1265 91) 121),Z2168,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z714,Z1540,Z2362,Z3521⟩,⟨Z928,Z1758,Z2541,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3997,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u91 Z982 91),(R u36 Z1819 36),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z291,Z4118,Z291,Z291⟩,(R u21 Z1144 21),Z2020,Z2852⟩,⟨Z504,(R Z1338 u92 92),Z2250,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z780 15),Z1588,Z2394,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1025,(R u101 Z1894 101),Z2651⟩,⟨⟨(R Z376 u136 136),Z4140,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1193,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨(R u76 Z596 76),(R u85 Z1475 85),(R u37 Z2296 37),Z3323⟩,⟨(R u76 Z820 76),(R Z1653 u92 92),(R Z2432 u79 79),Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4065,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R u120 Z2691 120)⟩,⟨(R u65 Z441 65),(R u120 Z1223 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2976 121)⟩,⟨Z650,(R u62 Z1515 62),(R u62 Z2341 62),Z3488⟩,⟨Z903,(R u36 Z1723 36),Z2476,Z3901⟩⟩,⟨⟨⟨Z173,Z4086,Z173,Z173⟩,(R u85 Z1106 85),(R u37 Z1972 37),(R u120 Z2792 120)⟩,⟨(R Z482 u12 12),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z720,(R Z1550 u126 126),Z2373,Z3545⟩,⟨(R Z933 u81 81),Z1765,(R (R Z2562 u58 58) u178 178),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3953,(R u1 Z7 1),(R u1 Z7 1)⟩,Z946,(R u36 Z1775 36),Z2586⟩,⟨⟨(R u76 Z184 76),Z4092,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z2824⟩,⟨Z491,Z1296,Z2200,(R u62 Z3166 62)⟩,⟨(R u15 Z729 15),Z1557,(R Z2381 u126 126),Z3560⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4011,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1001,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2627⟩,⟨⟨(R u15 Z309 15),Z4125,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1159 85),(R u120 Z2045 120),(R u120 Z2904 120)⟩,⟨(R u15 Z530 15),(R u91 Z1381 91),(R u76 Z2259 76),Z3257⟩,⟨Z791,Z1620,(R u15 Z2401 15),Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4036,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1039 u92 92),(R u101 (R Z1904 u69 69) 101),Z2662⟩,⟨⟨Z403,Z4147,Z403,Z403⟩,(R Z1206 u56 56),(R u121 Z2096 121),(R u121 Z2933 121)⟩,⟨(R u76 Z606 76),(R u85 Z1488 85),(R u101 Z2311 101),Z3357⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1658 u92 92) u128 128),(R (R Z2457 u44 44) u176 176),Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4071,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1939 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z455,(R u120 Z1228 120),Z2150,Z3092⟩,⟨Z674,(R u62 Z1520 62),(R u62 Z2346 62),Z3496⟩,⟨Z921,(R u36 Z1728 36),(R Z2486 u128 128),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3958,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,Z1791,Z2591⟩,⟨⟨Z262,Z4098,Z262,Z262⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u120 Z2837 120)⟩,⟨(R u76 Z497 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2211,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z734 15),(R u15 Z1569 15),(R u15 Z2386 15),Z3613⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4020,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1875 37),(R Z2642 u123 123)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4130,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1169 85),Z2052,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u76 Z547 76),(R (R (R u91 Z1391 91) u92 92) u123 123),(R u76 Z2268 76),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z803 u12 12),(R (R Z1630 u64 64) u160 160),Z2411,Z3697⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1045 21),(R u37 Z1908 37),Z2677⟩,⟨⟨(R u1 Z408 1),Z4153,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨(R (R u76 Z614 76) u92 92),(R u62 Z1504 62),Z2330,Z3415⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3825⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4076,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1080 21),Z1958,(R u101 (R u85 Z2745 85) 101)⟩,⟨Z469,(R u57 Z1245 57),Z2165,(R (R Z3102 u92 92) u123 123)⟩,⟨(R Z692 u142 142),Z1532,Z2351,Z3506⟩,⟨Z925,Z1755,Z2511,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3987,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R Z1812 u100 100),Z2600⟩,⟨⟨Z287,Z4115,Z287,Z287⟩,(R u21 Z1140 21),Z2011,(R u120 Z2841 120)⟩,⟨(R u76 Z501 76),(R Z1335 u92 92),(R Z2220 u123 123),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R u15 Z748 15) u143 143),Z1583,Z2390,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4025,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,(R u101 Z1890 101),Z2647⟩,⟨⟨Z372,Z4135,Z372,Z372⟩,Z1187,Z2064,(R u57 Z2924 57)⟩,⟨(R u76 Z592 76),(R u21 Z1455 21),(R u37 Z2281 37),Z3319⟩,⟨Z817,Z1635,Z2420,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4045,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1057 21),(R u37 Z1915 37),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z420 1),Z4161,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1220,Z2124,(R (R u121 Z2945 121) u123 123)⟩,⟨(R u15 Z621 15),Z1512,Z2336,Z3449⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),Z2468,Z3896⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4083,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R u62 Z2771 62)⟩,⟨Z479,(R u121 Z1268 121),Z2169,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z715,Z1543,Z2366,Z3522⟩,⟨Z929,(R Z1760 u100 100),Z2548,Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z3999,Z35,Z35⟩,(R Z985 u81 81),(R u36 Z1821 36),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z293,Z4119,Z293,Z293⟩,(R Z1154 u151 151),(R u36 Z2022 36),Z2858⟩,⟨Z505,Z1339,Z2252,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z781 15),(R u91 Z1592 91),(R u15 Z2395 15),Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4029,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1031,(R u101 Z1895 101),(R u36 Z2655 36)⟩,⟨⟨Z392,Z4141,Z392,Z392⟩,Z1194,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨(R u76 Z598 76),(R u85 Z1478 85),(R Z2299 u173 173),Z3325⟩,⟨(R u76 Z821 76),(R (R Z1654 u92 92) u128 128),Z2435,Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R Z2697 u100 100)⟩,⟨(R u65 Z443 65),(R u120 Z1224 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨Z651,(R u62 Z1516 62),Z2342,Z3489⟩,⟨Z904,(R u36 Z1724 36),(R Z2482 u128 128),Z3903⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4087,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1107 85),(R u37 Z1974 37),(R u120 Z2795 120)⟩,⟨(R Z483 u12 12),(R u121 Z1280 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨Z721,(R Z1551 u126 126),(R Z2376 u126 126),Z3546⟩,⟨(R Z934 u81 81),(R u36 Z1770 36),(R (R Z2563 u58 58) u178 178),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z957 u27 27),Z1782,Z2588⟩,⟨⟨(R Z190 u100 100),Z4093,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R Z2827 u56 56)⟩,⟨Z492,Z1305,Z2201,(R u62 Z3167 62)⟩,⟨(R u15 Z730 15),(R u15 Z1561 15),Z2382,Z3598⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4015,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1011 u28 28) u148 148),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2630⟩,⟨⟨(R Z323 u5 5),Z4126,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1166 85),Z2046,(R (R u120 Z2906 120) u128 128)⟩,⟨(R u91 (R u76 Z541 76) 91),(R u91 Z1384 91),Z2261,(R (R Z3258 u123 123) u128 128)⟩,⟨Z792,(R (R Z1627 u28 28) u160 160),(R u15 Z2402 15),Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1040 u92 92),Z1905,(R u36 Z2663 36)⟩,⟨⟨Z404,Z4148,Z404,Z404⟩,Z1213,(R u121 Z2100 121),(R u121 Z2934 121)⟩,⟨(R u76 Z609 76),Z1496,(R u101 Z2316 101),Z3375⟩,⟨(R u21 (R u1 Z842 1) 21),Z1659,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3821⟩⟩,⟨⟨⟨Z139,Z4072,Z139,Z139⟩,Z1076,(R u101 Z1940 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z459,Z1229,Z2158,(R (R Z3099 u123 123) u128 128)⟩,⟨Z683,Z1521,Z2347,Z3500⟩,⟨Z922,Z1729,(R Z2487 u128 128),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,Z1808,Z2592⟩,⟨⟨(R Z272 u5 5),Z4101,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u120 Z2838 120)⟩,⟨(R u76 Z498 76),(R (R Z1313 u58 58) u154 154),Z2214,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z736 15),(R u15 Z1573 15),Z2387,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4021,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1879 37),(R Z2644 u123 123)⟩,⟨⟨Z353,Z4132,Z353,Z353⟩,(R u85 Z1170 85),(R u120 Z2053 120),(R (R u120 Z2910 120) u128 128)⟩,⟨(R u91 (R u76 Z548 76) 91),(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2270 u100 100),(R Z3263 u123 123)⟩,⟨(R u76 Z814 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2413,Z3742⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R u120 Z2678 120)⟩,⟨⟨(R u1 Z411 1),Z4156,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1217 120),Z2112,(R u121 Z2942 121)⟩,⟨(R (R u76 Z615 76) u92 92),(R u62 Z1507 62),(R u62 Z2332 62),Z3417⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2463,Z3854⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4078,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1081 21),(R u37 Z1959 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z476,(R u57 Z1254 57),Z2166,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨(R Z697 u142 142),Z1537,Z2356,Z3517⟩,⟨Z926,Z1756,(R u121 Z2516 121),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z979 91),(R Z1813 u100 100),Z2610⟩,⟨⟨Z288,Z4116,Z288,Z288⟩,(R u21 Z1141 21),(R u36 Z2016 36),Z2849⟩,⟨Z502,(R Z1336 u92 92),(R Z2221 u123 123),Z3211⟩,⟨Z777,(R u91 Z1584 91),(R u15 Z2391 15),Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4026,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1021,(R u101 Z1891 101),Z2649⟩,⟨⟨Z373,Z4136,Z373,Z373⟩,Z1188,(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨(R u76 Z593 76),(R u21 Z1456 21),(R u37 Z2284 37),Z3321⟩,⟨Z818,Z1640,Z2425,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1931 u166 166),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z434 65),Z4166,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1221 120),Z2126,(R u121 Z2974 121)⟩,⟨(R u15 Z622 15),(R u62 Z1513 62),(R u62 Z2339 62),Z3471⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),Z2470,Z3898⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4084,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R Z2776 u56 56)⟩,⟨(R Z480 u12 12),(R u121 Z1271 121),Z2170,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z718,(R Z1548 u126 126),Z2368,Z3524⟩,⟨(R Z930 u81 81),(R Z1761 u100 100),Z2554,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4001,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R u36 Z1822 36),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z296 u69 69),Z4121,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),(R u36 Z2024 36),(R u120 Z2886 120)⟩,⟨Z510,(R Z1340 u92 92),(R u76 Z2253 76),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z785 15),(R u91 Z1597 91),(R u15 Z2398 15),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4031,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1036 u92 92),(R u101 Z1896 101),Z2656⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,Z1196,(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z600 76),(R u85 Z1481 85),(R u101 Z2304 101),Z3327⟩,⟨(R u76 Z822 76),(R (R Z1655 u92 92) u128 128),Z2437,Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4068,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u101 Z1936 101),Z2700⟩,⟨(R u65 Z446 65),Z1225,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1517,(R u62 Z2343 62),Z3491⟩,⟨Z906,(R u36 Z1725 36),Z2483,Z3904⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4088,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1108 85),(R Z1983 u167 167),(R Z2804 u126 126)⟩,⟨(R u76 Z486 76),Z1288,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z723,(R Z1552 u126 126),(R Z2378 u126 126),Z3548⟩,⟨Z936,(R u36 Z1771 36),(R (R Z2565 u58 58) u178 178),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
